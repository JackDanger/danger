use std::process::Command;

fn run(command: &mut Command) {
    assert!(command.status().expect("a C compiler and an archiver").success());
}

fn main() {
    println!("cargo:rerun-if-changed=native.c");
    let out = std::env::var("OUT_DIR").unwrap();
    let (object, archive) = (format!("{out}/native.o"), format!("{out}/libhosted_native.a"));
    run(Command::new("cc").args(["-O2", "-fPIC", "-c", "native.c", "-o", &object]));
    run(Command::new("ar").args(["rcs", &archive, &object]));
    println!("cargo:rustc-link-search=native={out}");
    println!("cargo:rustc-link-lib=static=hosted_native");
}
