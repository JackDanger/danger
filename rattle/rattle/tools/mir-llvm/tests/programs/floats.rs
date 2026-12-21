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
    let pairs: [(f64, f64); 9] = [
        (7.5, 2.0),
        (-7.5, 2.0),
        (7.5, -2.0),
        (1e300, 3.0),
        (5.0e-324, 2.0e-323),
        (2.0e-323, 5.0e-324),
        (0.1, 0.01),
        (f64::INFINITY, 1.0),
        (1.0, f64::INFINITY),
    ];
    for (i, (x, y)) in pairs.iter().enumerate() {
        show(&format!("rem {i}"), x % y);
    }
    show("rem by zero", 1.0 % 0.0);
    show("rem of -0", -0.0 % 3.0);
    let narrow: [(f32, f32); 4] = [(7.5, 2.0), (-1e30, 7.0), (1.0e-45, 3.0e-45), (3.25, 0.5)];
    for (i, (x, y)) in narrow.iter().enumerate() {
        show32(&format!("rem32 {i}"), x % y);
    }
    let nan = f64::NAN;
    show("min nan 1", nan.min(1.0));
    show("min 1 nan", 1.0f64.min(nan));
    show("max nan 1", nan.max(1.0));
    show("max 1 nan", 1.0f64.max(nan));
    show("min -0 0", (-0.0f64).min(0.0));
    show("max 2 3", 2.0f64.max(3.0));
    let mut walk = 1.0f64;
    let mut total = 0.0f64;
    for step in 0..1000 {
        walk = (walk * 1.618 + step as f64) % 97.0;
        total += walk.min(50.0).max(3.0);
    }
    show("walk", total);
}
