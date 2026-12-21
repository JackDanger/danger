fn show(label: &str, value: f64) {
    if value.is_nan() {
        println!("{label}: NaN");
    } else {
        println!("{label}: {:?} bits {:016x}", value, value.to_bits());
    }
}

fn show32(label: &str, value: f32) {
    if value.is_nan() {
        println!("{label}: NaN");
    } else {
        println!("{label}: {:?} bits {:08x}", value, value.to_bits());
    }
}

fn main() {
    let values: [f64; 14] = [
        0.5,
        1.5,
        2.5,
        -0.5,
        -2.5,
        -0.0,
        2.7,
        -2.7,
        4503599627370495.5,
        1e300,
        5.0e-324,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
    ];
    for (i, x) in values.iter().enumerate() {
        show(&format!("floor {i}"), x.floor());
        show(&format!("ceil {i}"), x.ceil());
        show(&format!("round {i}"), x.round());
        show(&format!("trunc {i}"), x.trunc());
        let narrow = *x as f32;
        show32(&format!("floor32 {i}"), narrow.floor());
        show32(&format!("ceil32 {i}"), narrow.ceil());
        show32(&format!("round32 {i}"), narrow.round());
        show32(&format!("trunc32 {i}"), narrow.trunc());
    }
    let triples: [(f64, f64, f64); 5] = [
        (0.1, 10.0, -1.0),
        (1.0 + f64::EPSILON, 1.0 - f64::EPSILON, -1.0),
        (1e308, 10.0, -1e308),
        (5.0e-324, 0.5, 0.0),
        (-3.0, 7.0, 21.0),
    ];
    for (i, (a, b, c)) in triples.iter().enumerate() {
        show(&format!("mul_add {i}"), a.mul_add(*b, *c));
        show32(&format!("mul_add32 {i}"), (*a as f32).mul_add(*b as f32, *c as f32));
    }
    let above_one = f32::from_bits(0x3f80_0001);
    show32("mul_add32 halfway", above_one.mul_add(above_one, -1.0));
}
