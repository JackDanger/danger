use crate::fx::FxHashMap;
use crate::mir::*;
use crate::terms::{Concrete, Node, Terms};
use std::sync::Arc;

const MAX_TYPE_BYTES: u64 = i64::MAX as u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Niche {
    pub offset: u64,
    pub size: u64,
    pub first: u128,
    pub count: u128,
}

#[derive(Clone, Copy, Debug)]
pub enum Tagging {
    Absent(Option<u32>),
    InFront { size: u64 },
    InNiche { host: u32, lowest: u32, count: u64, offset: u64, size: u64, first: u128 },
}

#[derive(Clone, Debug)]
pub struct VariantLayout {
    pub fields: Vec<Concrete>,
    pub offsets: Vec<u64>,
    pub tag: Option<u64>,
}

#[derive(Clone, Debug)]
pub enum Shape {
    Scalar,
    Composite { variants: Vec<VariantLayout>, tagging: Tagging },
    Array { element: Concrete, count: u64 },
    Simd { lane: Concrete },
    MaybeUninit,
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub niche: Niche,
    pub inhabited: bool,
    pub shape: Shape,
}

impl Layout {
    /// The value's bytes as stretches with no padding between two fields, each an offset and a size.
    /// One stretch, the whole value, unless every value has the same fields at the same offsets.
    pub fn stretches(&self, mut size_of: impl FnMut(Concrete) -> Option<u64>) -> Vec<(u64, u64)> {
        let whole = vec![(0, self.size)];
        let Shape::Composite { variants, tagging: Tagging::Absent(_) } = &self.shape else { return whole };
        let [only] = variants.as_slice() else { return whole };
        let mut fields = Vec::new();
        for (&ty, &offset) in only.fields.iter().zip(&only.offsets) {
            match size_of(ty) {
                Some(0) => {}
                Some(size) => fields.push((offset, offset + size)),
                None => return whole,
            }
        }
        fields.sort_unstable();
        let mut stretches: Vec<(u64, u64)> = Vec::new();
        for (start, end) in fields {
            match stretches.last_mut() {
                Some(last) if start <= last.1 => last.1 = last.1.max(end),
                _ => stretches.push((start, end)),
            }
        }
        let (Some(first), Some(last)) = (stretches.first().copied(), stretches.last_mut()) else { return whole };
        last.1 = self.size;
        if first.0 != 0 {
            return whole;
        }
        stretches.into_iter().map(|(start, end)| (start, end - start)).collect()
    }

    pub fn tag_location(&self) -> Option<(u64, u64)> {
        match &self.shape {
            Shape::Composite { tagging: Tagging::InFront { size }, .. } => Some((0, *size)),
            Shape::Composite { tagging: Tagging::InNiche { offset, size, .. }, .. } => Some((*offset, *size)),
            _ => None,
        }
    }

    pub fn untagged(&self) -> Option<u32> {
        match &self.shape {
            Shape::Composite { tagging: Tagging::Absent(sole), .. } => *sole,
            Shape::Composite { tagging: Tagging::InNiche { host, .. }, .. } => Some(*host),
            _ => None,
        }
    }

    pub fn variants(&self) -> &[VariantLayout] {
        match &self.shape {
            Shape::Composite { variants, .. } => variants,
            _ => &[],
        }
    }
}

fn modulus(size: u64) -> u128 {
    match size {
        0 => 1,
        1 => 0x100,
        2 => 0x1_0000,
        4 => 0x1_0000_0000,
        8 => 0x1_0000_0000_0000_0000,
        _ => unreachable!("a tag of {size} bytes"),
    }
}

fn wrap(number: u128, modulus: u128) -> u128 {
    number % modulus
}

pub fn round_up(number: u64, align: u64) -> u64 {
    number.div_ceil(align) * align
}

fn scalar_layout(ty: Ty) -> Layout {
    let (size, niche) = match ty {
        Ty::Unit => (0, Niche::default()),
        Ty::Bool => (1, Niche { offset: 0, size: 1, first: 2, count: 254 }),
        Ty::Usize | Ty::Isize | Ty::RawPointer => (8, Niche::default()),
        Ty::NonNull => (8, Niche { offset: 0, size: 8, first: 0, count: 1 }),
        Ty::Int(int) => ((int.bits() / 8) as u64, Niche::default()),
        Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => (4, Niche::default()),
        Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64) => (8, Niche::default()),
        Ty::Term(_) => unreachable!(),
    };
    Layout { size, align: size.max(1), niche, inhabited: true, shape: Shape::Scalar }
}

struct Field {
    ty: Concrete,
    size: u64,
    align: u64,
    niche: Niche,
    inhabited: bool,
    offset: u64,
}

struct Variant {
    fields: Vec<Field>,
    order: Vec<u32>,
    size: u64,
    align: u64,
    niche: Niche,
    inhabited: bool,
    discriminant: i64,
    index: u32,
    is_absent: bool,
}

fn takes_no_room(field: &Field) -> bool {
    field.size == 0 && field.align == 1
}

fn field_at(order: &[u32], position: usize) -> usize {
    order.get(position).map(|&n| n as usize).unwrap_or(position)
}

fn place(variant: &mut Variant, start: u64) {
    let mut end = start;
    for position in 0..variant.fields.len() {
        let field = &mut variant.fields[field_at(&variant.order, position)];
        field.offset = round_up(end, field.align);
        end = field.offset + field.size;
    }
}

fn first_align(variant: &Variant) -> u64 {
    for position in 0..variant.fields.len() {
        let field = &variant.fields[field_at(&variant.order, position)];
        if !takes_no_room(field) {
            return field.align;
        }
    }
    32
}

fn fields_end(variant: &Variant) -> u64 {
    variant.fields.iter().map(|f| f.offset + f.size).max().unwrap_or(0)
}

fn best_niche(size: u64, fields: &[Field]) -> Niche {
    let mut first = Niche::default();
    let mut last = Niche::default();
    for field in fields {
        let gap = Niche { offset: field.offset + field.niche.offset, ..field.niche };
        if gap.count > first.count {
            first = gap;
            last = gap;
            continue;
        }
        if gap.count < first.count || gap.count == 0 {
            continue;
        }
        let is_after_first = size - gap.offset < size - first.offset;
        let new_first = if is_after_first { first } else { gap };
        let new_last = if gap.offset < last.offset { last } else { gap };
        first = new_first;
        last = new_last;
    }
    let room_after = size - first.offset - first.size;
    if first.offset > 0 && room_after < last.offset { last } else { first }
}

fn prepare(variant: &mut Variant, least_align: u64) -> Result<(), String> {
    place(variant, 0);
    let align = least_align.max(1).max(variant.fields.iter().map(|f| f.align).max().unwrap_or(0));
    let size = round_up(fields_end(variant), align);
    if size > MAX_TYPE_BYTES {
        return Err("a type too large".into());
    }
    variant.size = size;
    variant.align = align;
    variant.niche = best_niche(size, &variant.fields);
    variant.inhabited = variant.fields.iter().all(|f| f.inhabited);
    variant.is_absent = !variant.inhabited && variant.fields.iter().all(takes_no_room);
    Ok(())
}

fn split(discriminant: i64) -> (u64, u64) {
    if discriminant < 0 { ((-(discriminant as i128)) as u64, 0) } else { (0, discriminant as u64) }
}

fn fits_between(size: u64, below_zero: u64, above_zero: u64) -> bool {
    let count = modulus(size);
    if below_zero == 0 {
        return (above_zero as u128) < count;
    }
    (below_zero as u128) <= count / 2 && (above_zero as u128) < count / 2
}

fn tag_number(discriminant: i64, size: u64) -> u64 {
    wrap(discriminant as i128 as u128, modulus(size)) as u64
}

fn tag_size(variants: &[Variant]) -> u64 {
    let room = variants.iter().map(first_align).min().unwrap_or(32).min(32);
    let (mut below, mut above) = (0, 0);
    for variant in variants.iter().filter(|v| v.inhabited) {
        let (b, a) = split(variant.discriminant);
        below = below.max(b);
        above = above.max(a);
    }
    let narrowest = [1, 2, 4].into_iter().find(|&s| fits_between(s, below, above)).unwrap_or(8);
    if room > 16 { narrowest } else { narrowest.max(room.min(8)) }
}

fn niche_in_front(size: u64, first: u128, count: u128) -> Niche {
    Niche { offset: 0, size, first, count }
}

fn steps_to(count: u128, from: u64, to: u64) -> u128 {
    wrap(to as u128 + count - from as u128 - 1, count)
}

fn longest_gap(size: u64, used: &[u64]) -> Option<Niche> {
    let count = modulus(size);
    let taken = used.len() as u128;
    if taken == 0 {
        return Some(niche_in_front(size, 1, count - 1));
    }
    if taken > count {
        return None;
    }
    if used.iter().enumerate().all(|(i, &n)| n == i as u64) {
        return Some(niche_in_front(size, wrap(taken, count), count - taken));
    }
    for (i, n) in used.iter().enumerate() {
        if used[i + 1..].contains(n) {
            return None;
        }
    }
    let greatest = *used.iter().max().unwrap();
    let gap_after = |from: u64| -> (u64, u128) {
        (from, used.iter().map(|&n| steps_to(count, from, n)).min().unwrap_or(count).min(count))
    };
    let score = |gap: (u64, u128)| gap.1 * count + steps_to(count, gap.0, greatest);
    let mut best = gap_after(used[0]);
    for &n in &used[1..] {
        let later = gap_after(n);
        if score(later) >= score(best) {
            best = later;
        }
    }
    Some(niche_in_front(size, wrap(best.0 as u128 + 1, count), best.1))
}

fn from_zero(number: u128, count: u128) -> u128 {
    let wrapped = wrap(number, count);
    wrapped.min(count - wrapped)
}

fn takes_the_end(gap: Niche, wanted: u64) -> bool {
    let count = modulus(gap.size);
    let start = gap.first;
    let end = start + gap.count;
    let first_valid = wrap(end, count);
    let last_valid = wrap(start + count - 1, count);
    if wanted == 1 && (first_valid != 0 || last_valid != 1) {
        return from_zero(end - 1, count) <= from_zero(start, count);
    }
    if first_valid > last_valid {
        return false;
    }
    if first_valid + last_valid < count {
        return wanted as u128 <= first_valid;
    }
    count < last_valid + wanted as u128
}

fn take_tags(gap: Niche, count: u64) -> (u128, Niche) {
    let left = gap.count - count as u128;
    if takes_the_end(gap, count) {
        return (gap.first + left, Niche { count: left, ..gap });
    }
    (gap.first, Niche { count: left, first: gap.first + count as u128, ..gap })
}

struct Plan {
    size: u64,
    align: u64,
    niche: Niche,
    tagging: Tagging,
}

fn variants_align(variants: &[Variant]) -> u64 {
    variants.iter().map(|v| v.align).max().unwrap_or(1).max(1)
}

fn tag_of(tagging: &Tagging, variant: &Variant) -> Option<u64> {
    match *tagging {
        Tagging::Absent(_) => None,
        Tagging::InFront { size } => variant.inhabited.then(|| tag_number(variant.discriminant, size)),
        Tagging::InNiche { host, lowest, count, size, first, .. } => {
            let index = variant.index;
            if index == host || index < lowest || (index - lowest) as u64 >= count {
                return None;
            }
            Some(wrap(first + (index - lowest) as u128, modulus(size)) as u64)
        }
    }
}

fn start_of(tagging: &Tagging, variant: &Variant) -> u64 {
    match *tagging {
        Tagging::Absent(_) => 0,
        Tagging::InFront { size } => size,
        Tagging::InNiche { host, offset, size, .. } => start_beside(host, offset, size, variant),
    }
}

fn start_beside(host: u32, offset: u64, size: u64, variant: &Variant) -> u64 {
    if variant.index == host || variant.size <= offset {
        return 0;
    }
    round_up(offset + size, variant.align)
}

fn with_no_tag(variants: &[Variant]) -> Plan {
    let align = variants_align(variants);
    let size = round_up(variants.iter().map(|v| v.size).max().unwrap_or(0), align);
    let sole = variants.iter().find(|v| !v.is_absent);
    Plan {
        size,
        align,
        niche: sole.map(|v| v.niche).unwrap_or_default(),
        tagging: Tagging::Absent(sole.map(|v| v.index)),
    }
}

fn overlaid(variants: &[Variant]) -> Plan {
    let align = variants_align(variants);
    let size = round_up(variants.iter().map(|v| v.size).max().unwrap_or(0), align);
    Plan { size, align, niche: Niche::default(), tagging: Tagging::Absent(None) }
}

fn put_payloads_after(variants: &mut [Variant], size: u64) -> Option<Plan> {
    let plain = put_tag_in_front(variants, size)?;
    let start = round_up(size, variants_align(variants));
    for variant in variants.iter_mut() {
        place(variant, start);
    }
    let end = start.max(variants.iter().map(fields_end).max().unwrap_or(0));
    Some(Plan { size: round_up(end, plain.align), ..plain })
}

fn put_tag_in_front(variants: &mut [Variant], size: u64) -> Option<Plan> {
    let used: Vec<u64> =
        variants.iter().filter(|v| v.inhabited).map(|v| tag_number(v.discriminant, size)).collect();
    let gap = longest_gap(size, &used)?;
    let align = size.min(16).max(variants_align(variants));
    let tagging = Tagging::InFront { size };
    for variant in variants.iter_mut() {
        place(variant, size);
    }
    let end = size.max(variants.iter().map(fields_end).max().unwrap_or(0));
    Some(Plan { size: round_up(end, align), align, niche: gap, tagging })
}

fn with_tag_in_niche(variants: &[Variant]) -> Option<Plan> {
    let mut best = 0;
    for index in 1..variants.len() {
        if variants[index].size >= variants[best].size {
            best = index;
        }
    }
    let host = &variants[best];
    let align = variants_align(variants);
    let size = round_up(host.size, align);
    let mut lowest = variants.len() as u32;
    let mut highest = 0u32;
    for variant in variants.iter().filter(|v| !v.is_absent && v.index != host.index) {
        lowest = lowest.min(variant.index);
        highest = highest.max(variant.index);
    }
    let count = highest as u64 + 1 - lowest as u64;
    let gap = host.niche;
    if count as u128 > gap.count {
        return None;
    }
    for variant in variants {
        let start = start_beside(host.index, gap.offset, gap.size, variant);
        if !(start <= size && variant.size <= size - start) {
            return None;
        }
    }
    let (first, left) = take_tags(gap, count);
    Some(Plan {
        size,
        align,
        niche: left,
        tagging: Tagging::InNiche { host: host.index, lowest, count, offset: gap.offset, size: gap.size, first },
    })
}

fn arrange(variants: &mut [Variant]) -> Option<Plan> {
    if variants.iter().filter(|v| !v.is_absent).count() <= 1 {
        return Some(with_no_tag(variants));
    }
    let size = tag_size(variants);
    let in_niche = with_tag_in_niche(variants);
    let plain = put_tag_in_front(variants, size)?;
    let Some(other) = in_niche else {
        return Some(plain);
    };
    if !(other.size < plain.size || (other.size == plain.size && plain.niche.count < other.niche.count)) {
        return Some(plain);
    }
    Some(other)
}

pub struct Layouts<'b> {
    base: Option<&'b Layouts<'b>>,
    memo: Vec<Option<Arc<Layout>>>,
    local: FxHashMap<Concrete, Arc<Layout>>,
}

impl<'b> Layouts<'b> {
    pub fn new() -> Self {
        Layouts { base: None, memo: Vec::new(), local: FxHashMap::default() }
    }

    pub fn fork(&'b self) -> Layouts<'b> {
        Layouts { base: Some(self), memo: Vec::new(), local: FxHashMap::default() }
    }

    pub fn merge_local(&mut self, local: FxHashMap<Concrete, Arc<Layout>>, base_len: usize, remap: &FxHashMap<Concrete, Concrete>) {
        let map_c = |c: Concrete| -> Option<Concrete> {
            if (c as usize) < base_len {
                Some(c)
            } else {
                remap.get(&c).copied()
            }
        };
        for (ty, layout) in local {
            let Some(mapped_ty) = map_c(ty) else { continue };
            let idx = mapped_ty as usize;
            if self.memo.get(idx).is_some_and(Option::is_some) {
                continue;
            }
            let Some(remapped) = remap_layout(&layout, &map_c) else { continue };
            if idx >= self.memo.len() {
                self.memo.resize(idx + 1, None);
            }
            self.memo[idx] = Some(remapped);
        }
    }

    pub fn take_local(&mut self) -> FxHashMap<Concrete, Arc<Layout>> {
        std::mem::take(&mut self.local)
    }

    pub fn of(&mut self, terms: &mut Terms, ty: Concrete) -> Result<Arc<Layout>, String> {
        let idx = ty as usize;
        if let Some(base) = self.base {
            if let Some(Some(found)) = base.memo.get(idx) {
                return Ok(found.clone());
            }
            if let Some(found) = self.local.get(&ty) {
                return Ok(found.clone());
            }
            let layout = Arc::new(self.compute(terms, ty)?);
            self.local.insert(ty, layout.clone());
            return Ok(layout);
        }
        if let Some(Some(found)) = self.memo.get(idx) {
            return Ok(found.clone());
        }
        let layout = Arc::new(self.compute(terms, ty)?);
        if idx >= self.memo.len() {
            self.memo.resize(idx + 1, None);
        }
        self.memo[idx] = Some(layout.clone());
        Ok(layout)
    }

    fn compute(&mut self, terms: &mut Terms, ty: Concrete) -> Result<Layout, String> {
        match terms.node(ty).clone() {
            Node::Scalar(scalar) => Ok(scalar_layout(scalar)),
            Node::Array(element, count) => {
                let inner = self.of(terms, element)?;
                let size = inner.size.checked_mul(count).filter(|&s| s <= MAX_TYPE_BYTES).ok_or("an array too large")?;
                Ok(Layout {
                    size,
                    align: inner.align,
                    niche: if count == 0 { Niche::default() } else { inner.niche },
                    inhabited: count == 0 || inner.inhabited,
                    shape: Shape::Array { element, count },
                })
            }
            Node::Simd(lane, count) => {
                let inner = self.of(terms, lane)?;
                let size = inner.size * count;
                Ok(Layout {
                    size,
                    align: size.max(1),
                    niche: if count == 0 { Niche::default() } else { inner.niche },
                    inhabited: count == 0 || inner.inhabited,
                    shape: Shape::Simd { lane },
                })
            }
            Node::MaybeUninit(inner_ty) => {
                let inner = self.of(terms, inner_ty)?;
                Ok(Layout {
                    size: inner.size,
                    align: inner.align,
                    niche: Niche::default(),
                    inhabited: true,
                    shape: Shape::MaybeUninit,
                })
            }
            Node::Named(id, arguments) => self.named(terms, id, &arguments),
            other => Err(format!("{other:?} has no layout")),
        }
    }

    fn named(&mut self, terms: &mut Terms, id: ItemId, arguments: &[Concrete]) -> Result<Layout, String> {
        let program = terms.program;
        let (_, definition) = program.types.get(&id).ok_or_else(|| format!("no type {id:#x}"))?;
        let environment = terms.type_environment(id, arguments)?;
        let repr = &definition.repr;
        let mut variants = Vec::new();
        for (index, field_types) in definition.variants.iter().enumerate() {
            let mut fields = Vec::new();
            for &field_ty in field_types {
                let ty = terms.resolve(&environment, field_ty)?;
                let inner = self.of(terms, ty)?;
                fields.push(Field {
                    ty,
                    size: inner.size,
                    align: repr.pack.map_or(inner.align, |most| inner.align.min(most.max(1))),
                    niche: inner.niche,
                    inhabited: inner.inhabited,
                    offset: 0,
                });
            }
            let order = repr.orders.get(index).cloned().unwrap_or_default();
            let discriminant = repr.discriminants.get(index).copied().unwrap_or(index as i64);
            let mut variant = Variant {
                fields,
                order,
                size: 0,
                align: 1,
                niche: Niche::default(),
                inhabited: true,
                discriminant,
                index: index as u32,
                is_absent: false,
            };
            prepare(&mut variant, repr.align)?;
            variants.push(variant);
        }
        let tag_size = repr.tag.map(|int| (int.bits() / 8) as u64);
        let plan = match (repr.form, tag_size) {
            (Form::Overlaid, _) => Some(overlaid(&variants)),
            (Form::CPayloads, Some(size)) => put_payloads_after(&mut variants, size),
            (Form::CPayloads, None) => None,
            (Form::Rust, Some(size)) => put_tag_in_front(&mut variants, size),
            (Form::Rust, None) => arrange(&mut variants),
        }
        .ok_or("a repr with no plan")?;
        if let Tagging::InNiche { .. } = plan.tagging {
            for variant in variants.iter_mut() {
                let start = start_of(&plan.tagging, variant);
                place(variant, start);
            }
        }
        let inhabited = repr.form == Form::Overlaid || variants.iter().any(|v| v.inhabited);
        let mut niche = plan.niche;
        if let Some((first, last)) = repr.valid {
            let count = modulus(plan.size);
            let past = (last as u128 + 1).min(count);
            niche = niche_in_front(plan.size, wrap(past, count), count - (past - first as u128));
        }
        if definition.hides_niche {
            niche = Niche::default();
        }
        let laid_out = variants
            .iter()
            .map(|v| VariantLayout {
                fields: v.fields.iter().map(|f| f.ty).collect(),
                offsets: v.fields.iter().map(|f| f.offset).collect(),
                tag: tag_of(&plan.tagging, v),
            })
            .collect();
        Ok(Layout {
            size: plan.size,
            align: plan.align,
            niche,
            inhabited,
            shape: Shape::Composite { variants: laid_out, tagging: plan.tagging },
        })
    }
}

fn remap_layout(layout: &Arc<Layout>, map_c: &impl Fn(Concrete) -> Option<Concrete>) -> Option<Arc<Layout>> {
    match &layout.shape {
        Shape::Scalar | Shape::MaybeUninit => Some(layout.clone()),
        Shape::Array { element, count } => {
            let mapped = map_c(*element)?;
            if mapped == *element {
                Some(layout.clone())
            } else {
                Some(Arc::new(Layout { shape: Shape::Array { element: mapped, count: *count }, ..(**layout).clone() }))
            }
        }
        Shape::Simd { lane } => {
            let mapped = map_c(*lane)?;
            if mapped == *lane {
                Some(layout.clone())
            } else {
                Some(Arc::new(Layout { shape: Shape::Simd { lane: mapped }, ..(**layout).clone() }))
            }
        }
        Shape::Composite { variants, tagging } => {
            let mut changed = false;
            let mut out = Vec::with_capacity(variants.len());
            for v in variants {
                let mut fields = Vec::with_capacity(v.fields.len());
                for &f in &v.fields {
                    let mapped = map_c(f)?;
                    if mapped != f {
                        changed = true;
                    }
                    fields.push(mapped);
                }
                out.push(VariantLayout { fields, offsets: v.offsets.clone(), tag: v.tag });
            }
            if !changed {
                Some(layout.clone())
            } else {
                Some(Arc::new(Layout { shape: Shape::Composite { variants: out, tagging: *tagging }, ..(**layout).clone() }))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stretches(size: u64, tagging: Tagging, variants: &[&[(u64, u64)]]) -> Vec<(u64, u64)> {
        let sizes: Vec<u64> = variants.iter().flat_map(|fields| fields.iter().map(|&(_, size)| size)).collect();
        let mut next = 0;
        let variants = variants
            .iter()
            .map(|fields| VariantLayout {
                fields: fields.iter().map(|_| { next += 1; next - 1 }).collect(),
                offsets: fields.iter().map(|&(offset, _)| offset).collect(),
                tag: None,
            })
            .collect();
        let shape = Shape::Composite { variants, tagging };
        Layout { size, align: 8, niche: Niche::default(), inhabited: true, shape }
            .stretches(|field| sizes.get(field as usize).copied())
    }

    #[test]
    fn a_copy_leaves_out_the_padding_between_fields_alone() {
        let absent = Tagging::Absent(Some(0));
        assert_eq!(stretches(40, absent, &[&[(8, 24), (0, 2), (32, 4)]]), [(0, 2), (8, 32)]);
        assert_eq!(stretches(16, absent, &[&[(0, 8), (8, 4)]]), [(0, 16)]);
        assert_eq!(stretches(16, absent, &[&[(0, 8), (0, 2), (0, 16)]]), [(0, 16)]);
        assert_eq!(stretches(8, absent, &[&[(0, 0), (4, 4)]]), [(0, 8)]);
        assert_eq!(stretches(8, absent, &[&[]]), [(0, 8)]);
        assert_eq!(stretches(24, Tagging::InFront { size: 1 }, &[&[(8, 2), (16, 8)]]), [(0, 24)]);
        assert_eq!(stretches(24, absent, &[&[(0, 2), (8, 8)], &[(0, 1), (16, 8)]]), [(0, 24)]);
    }
}
