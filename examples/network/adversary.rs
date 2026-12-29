// A weakly fair GST action eventually makes stable true. A weakly fair
// delivery action drains pending honest messages before time passes the bound.
pub fn may_tick(stable: bool, pending: bool, age: u64, bound: u64) -> bool {
    !stable || !pending || age < bound
}

// The set of compromised identities only grows. Check a candidate before
// adding it, so repeated messages by one faulty sender cost no extra budget.
pub fn may_corrupt(faulty: u64, sender: u64, budget: u32) -> bool {
    sender < 64 && (faulty | (1u64 << sender)).count_ones() <= budget
}

// A pending multicast is complete when all honest senders reached both peers.
pub fn pending(members: u64, faulty: u64, left: u64, right: u64) -> bool {
    members & !faulty & !(left & right) != 0
}
