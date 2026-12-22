// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//= undecided: a dyn's bound mentions Self

trait Compare<T> { fn less(&self, other: &T) -> bool; }
trait Key: Compare<Self> { fn size(&self) -> u8; }

impl Compare<u8> for u8 { fn less(&self, other: &u8) -> bool { *self < *other } }
impl Key for u8 { fn size(&self) -> u8 { *self } }

fn main() -> u8 { let n = 9u8; let key: &dyn Key = &n; key.size() }
