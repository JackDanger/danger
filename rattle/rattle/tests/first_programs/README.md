# First programs

These are ordinary programs. The only edit is each one's first line, `#![dialect(Rust)]`. Don't regenerate `expected.txt` with the compiler that it tests.

Each gets a verdict with no contract and no proof by hand. So the verdict says only that the program is safe: it may panic, run forever or print anything. Six do end in a panic: `bowling_night`, `dungeon_crawl`, `grocery_receipt`, `matrix_product`, `meter_ring_buffer` and `weekly_timesheet`.
