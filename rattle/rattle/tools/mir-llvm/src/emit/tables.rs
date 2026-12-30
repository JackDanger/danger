use super::*;

/// Past this many tables a query loads its answer from the table. Up to it, comparing the table's
/// address with each one leaves LLVM direct calls that it can inline.
pub(super) const COMPARED_TABLES: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Column {
    Method(DispatchKey),
    PartSize(u32),
    PartAlign(u32),
    PartTable(u32),
    Opened(ItemId),
}

/// The words that follow the size and alignment in each table, as a vtable's methods do. A column
/// is one question that the program asks of tables, and it has the same slot in every table that
/// can answer it. Columns that share no table share slots.
#[derive(Default)]
pub(super) struct Columns {
    slots: BTreeMap<Column, usize>,
    rows: BTreeMap<Concrete, Vec<Option<String>>>,
}

impl Columns {
    fn add(&mut self, column: Column, entries: Vec<(Concrete, String)>) {
        let slot = (0..)
            .find(|&slot| entries.iter().all(|(table, _)| self.rows.get(table).is_none_or(|row| row.get(slot).is_none_or(Option::is_none))))
            .unwrap();
        for (table, value) in entries {
            let row = self.rows.entry(table).or_default();
            if row.len() <= slot {
                row.resize(slot + 1, None);
            }
            row[slot] = Some(value);
        }
        self.slots.insert(column, slot);
    }

    pub(super) fn slot(&self, column: &Column) -> Option<usize> {
        self.slots.get(column).copied()
    }

    /// A table's type and value.
    pub(super) fn table_constant(&self, table: Concrete, size: u64, align: u64) -> String {
        let mut types = String::from("i64, i64");
        let mut values = format!("i64 {size}, i64 {align}");
        for word in self.rows.get(&table).into_iter().flatten() {
            let word = word.as_deref().unwrap_or("i64 0");
            write!(types, ", {}", word.split(' ').next().unwrap()).unwrap();
            write!(values, ", {word}").unwrap();
        }
        format!("{{ {types} }} {{ {values} }}")
    }
}

/// Loads the word in `slot` of `%table` as `%found`.
fn load_slot(slot: usize, ty: &str) -> String {
    format!(
        "  %slot = getelementptr inbounds i8, ptr %table, i64 {}\n  %found = load {ty}, ptr %slot, align 8, !invariant.load !2\n",
        16 + 8 * slot
    )
}

impl<'p> Module<'p> {
    pub(super) fn part_layouts(&mut self, part: u32, is_size: bool) -> Vec<(Concrete, u64)> {
        let tables: Vec<Concrete> = self.tables.keys().copied().collect();
        let mut entries = Vec::new();
        for witness in tables {
            let Ok(ty) = self.terms.part(witness, part) else { continue };
            let Ok(layout) = self.layout(ty) else { continue };
            entries.push((witness, if is_size { layout.size } else { layout.align }));
        }
        entries
    }

    pub(super) fn part_table_entries(&mut self, part: u32) -> Vec<(Concrete, String)> {
        let tables: Vec<Concrete> = self.tables.keys().copied().collect();
        let mut entries = Vec::new();
        for witness in tables {
            let Ok(part_witness) = self.terms.part(witness, part) else { continue };
            entries.push((witness, self.table_for(part_witness)));
        }
        entries
    }

    /// Gives each question with many answers its slot. The set of tables is final by now.
    pub(super) fn arrange_columns(&mut self) -> Result<()> {
        let mut columns = Columns::default();
        for (part, is_size) in self.part_queries.clone() {
            let entries = self.part_layouts(part, is_size);
            if entries.len() > COMPARED_TABLES {
                let column = if is_size { Column::PartSize(part) } else { Column::PartAlign(part) };
                columns.add(column, entries.into_iter().map(|(table, value)| (table, format!("i64 {value}"))).collect());
            }
        }
        for part in self.part_tables.clone() {
            let entries = self.part_table_entries(part);
            if entries.len() > COMPARED_TABLES {
                columns.add(Column::PartTable(part), entries.into_iter().map(|(table, name)| (table, format!("ptr {name}"))).collect());
            }
        }
        for trait_id in self.opened_traits.clone() {
            let entries = self.tables_of_trait(trait_id);
            if entries.len() > COMPARED_TABLES {
                let numbered = entries.into_iter().enumerate();
                columns.add(Column::Opened(trait_id), numbered.map(|(index, (table, _))| (table, format!("i64 {index}"))).collect());
            }
        }
        let tables: Vec<Concrete> = self.tables.keys().copied().collect();
        for (key, (name, candidates)) in self.dispatchers.clone() {
            if candidates.len() <= COMPARED_TABLES {
                continue;
            }
            let mut entries = Vec::new();
            for &witness in &tables {
                if candidates.contains(&witness) {
                    let target = self.dispatch_target(&key, witness)?;
                    entries.push((witness, format!("ptr {}", self.instance_name(target))));
                } else if self.has_trait(witness, &key) {
                    entries.push((witness, format!("ptr {}", refusal_name(&name))));
                }
            }
            columns.add(Column::Method(key), entries);
        }
        self.columns = columns;
        Ok(())
    }

    /// Whether a value of `witness`'s table could reach the dispatcher, though no method of it can.
    fn has_trait(&mut self, witness: Concrete, key: &DispatchKey) -> bool {
        let part = match key.part {
            None => Ok(witness),
            Some(part) => self.terms.part(witness, part),
        };
        part.is_ok_and(|witness| self.terms.check_trait(witness, key.trait_id).is_ok())
    }

    /// Which of `tables_of_trait` a table is.
    pub(super) fn opened_index_text(&mut self, trait_id: ItemId) -> Result<String> {
        let slot = self.columns.slot(&Column::Opened(trait_id)).ok_or_else(|| format!("no slot for trait {trait_id:#x}"))?;
        Ok(self.slot_query_text(&opened_index(trait_id), slot, "i64"))
    }

    pub(super) fn slot_query_text(&mut self, name: &str, slot: usize, ty: &str) -> String {
        let suffix = self.definition_suffix("inlinehint ");
        format!("define internal {ty} {name}(ptr %table) {suffix} {{\nstart:\n{}  ret {ty} %found\n}}\n", load_slot(slot, ty))
    }

    /// The dispatcher that calls the method in the table's slot, and what tables without one hold.
    pub(super) fn slot_dispatcher_texts(&mut self, name: &str, slot: usize, ret: &str, parameters: &str, suffix: &str) -> Vec<String> {
        self.declare_abort("@rattle_unsupported");
        let call = if self.unwind.is_none() { "tail call" } else { "call" };
        let comma = if parameters.is_empty() { "" } else { ", " };
        let mut text = format!("define internal {ret} {name}(ptr %table{comma}{parameters}) {suffix} {{\nstart:\n{}", load_slot(slot, "ptr"));
        if ret == "void" {
            writeln!(text, "  {call} void %found({parameters})\n  ret void\n}}").unwrap();
        } else {
            writeln!(text, "  %result = {call} {ret} %found({parameters})\n  ret {ret} %result\n}}").unwrap();
        }
        let cold = self.definition_suffix("cold ");
        let refusal = format!(
            "define internal {ret} {}({parameters}) {cold} {{\n  call void @rattle_unsupported()\n  unreachable\n}}\n",
            refusal_name(name)
        );
        vec![text, refusal]
    }
}

pub(super) fn opened_index(trait_id: ItemId) -> String {
    format!("@table.opened.{trait_id:x}")
}

fn refusal_name(dispatcher: &str) -> String {
    format!("{dispatcher}.none")
}
