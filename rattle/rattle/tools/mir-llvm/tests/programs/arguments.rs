fn main() {
    let arguments: Vec<String> = std::env::args().collect();
    println!("{} argument(s), the first ends in {:?}", arguments.len(), arguments[0].rsplit('/').next().map(|name| name.len() > 0));
}
