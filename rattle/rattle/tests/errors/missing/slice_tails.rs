//! A struct that ends in an array can't be lent as one that ends in a slice.

struct Row<T: ?Sized> {
    number: usize,
    seats: T,
}

fn lent(row: &Row<[u64; 2]>) -> &Row<[u64]> {
    row
}

fn of_any_length<const N: usize>(row: &mut Row<[u64; N]>) -> &mut Row<[u64]> {
    row
}

fn pointed(row: *const Row<[u64; 2]>) -> *const Row<[u64]> {
    row as *const Row<[u64]>
}

fn main() {}
