// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread local that only tests have gets its destructor's level from `specs/ForTests.antt`.

#[cfg(test)]
mod tests {
    struct LocalKey;

    #[thread_local]
    static KEY: access::ThreadLocal<u8>;

    impl LocalKey {
        fn access<level l>(value: Option<u8>) -> Option<u8>
            logic l
            total_if { MayLockAtExit ForTests.tests-KEY-exit_level this-call }
        {
            unsafe {
                access::replace(
                    &raw const KEY,
                    value,
                    access::destroy::<u8>,
                    access::stage(&raw const KEY),
                )
            }
        }
    }

    #[test]
    fn starts_empty() {
        assert!(LocalKey::access(Some(1)).is_none());
    }
}
