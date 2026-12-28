use crate::system_calls::SystemCall;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    X86_64,
    Aarch64,
    Riscv64,
}

impl Target {
    pub fn parse(name: &str) -> Option<Target> {
        match name {
            "x86_64" | "x86-64" => Some(Target::X86_64),
            "aarch64" | "arm64" => Some(Target::Aarch64),
            "riscv64" => Some(Target::Riscv64),
            _ => None,
        }
    }

    pub fn triple(self) -> &'static str {
        match self {
            Target::X86_64 => "x86_64-unknown-linux-gnu",
            Target::Aarch64 => "aarch64-unknown-linux-gnu",
            Target::Riscv64 => "riscv64-unknown-linux-gnu",
        }
    }

    pub fn datalayout(self) -> &'static str {
        match self {
            Target::X86_64 => "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
            Target::Aarch64 => "e-m:e-i8:8:32-i16:16:32-i64:64-i128:128-n32:64-S128-Fn32",
            Target::Riscv64 => "e-m:e-p:64:64-i64:64-i128:128-n32:64-S128",
        }
    }

    pub fn spin_hint(self) -> &'static str {
        match self {
            Target::X86_64 => "pause",
            Target::Aarch64 => "yield",
            // `pause`, which a processor without Zihintpause runs as a fence that orders nothing.
            Target::Riscv64 => ".4byte 0x0100000f",
        }
    }

    /// How a function whose frame is larger than the guard below the stack is kept from stepping over it.
    /// LLVM 19 has no stack probes for RISC-V, so there the guard is large and compile.sh refuses a
    /// larger frame.
    pub fn stack_check(self) -> String {
        match self {
            Target::X86_64 | Target::Aarch64 => "\"probe-stack\"=\"inline-asm\"".to_string(),
            Target::Riscv64 => format!("\"warn-stack-size\"=\"{RISCV64_GUARD_BYTES}\""),
        }
    }

    pub fn write_number(self) -> u32 {
        match self {
            Target::X86_64 => 1,
            Target::Aarch64 | Target::Riscv64 => 64,
        }
    }

    /// The function that runtime.c gives this call: on AArch64 and RISC-V, where asm-generic's table has
    /// no `open`, `stat` or `pipe`, each such call is made by its successor, such as `openat`,
    /// `newfstatat` or `pipe2`, and the four `stat` calls write x86-64's `struct stat`, which std reads.
    pub fn runtime_system_call(self, name: &str) -> Option<String> {
        if self == Target::Riscv64 && RISCV64_RUNTIME_SYSTEM_CALLS.contains(&name) {
            return Some(format!("rattle_riscv64_{name}"));
        }
        let generic = self != Target::X86_64 && AARCH64_RUNTIME_SYSTEM_CALLS.contains(&name);
        generic.then(|| format!("rattle_aarch64_{name}"))
    }

    pub fn system_call_number(self, call: &SystemCall) -> Option<u32> {
        match self {
            Target::X86_64 => Some(call.x86_64),
            // Both take their numbers from asm-generic.
            Target::Aarch64 | Target::Riscv64 => call.aarch64,
        }
    }
}

/// `GUARD_SIZE` in runtime.c.
const RISCV64_GUARD_BYTES: u64 = 16 << 20;

/// What differs from AArch64: the kernel has no `renameat`, and its `struct sigaction` no restorer.
const RISCV64_RUNTIME_SYSTEM_CALLS: &[&str] = &["renameat", "rt_sigaction"];

const AARCH64_RUNTIME_SYSTEM_CALLS: &[&str] = &[
    "fstat", "newfstatat", "stat", "lstat", "open", "dup2", "access", "readlink", "getdents", "rename",
    "unlink", "mkdir", "rmdir", "link", "symlink", "mknod", "chmod", "chown", "lchown", "utime", "utimes",
    "futimesat", "pipe", "eventfd", "epoll_create", "inotify_init", "epoll_wait", "time", "getpgrp",
    "poll", "select", "openat", "openat2", "pipe2", "mq_open", "fcntl_getfl", "semctl_stat", "epoll_pwait",
    "epoll_pwait2", "epoll_ctl_add", "epoll_ctl_mod",
    "fork", "openat_raw",
];

#[cfg(test)]
const AARCH64_SAME_ABI_SYSTEM_CALLS: &[&str] = &[
    "accept", "accept4", "accept4_no_address", "adjtimex", "bind", "cachestat", "capget", "capset",
    "chdir", "chroot", "clock_adjtime", "clock_getres", "clock_gettime", "clock_nanosleep",
    "clock_settime", "close", "close_range_cloexec", "connect", "copy_file_range", "dup", "dup3",
    "epoll_create1", "epoll_ctl_del", "eventfd2", "exit_group", "faccessat", "faccessat2", "fadvise64",
    "fallocate", "fchdir", "fchmod", "fchmodat", "fchmodat2", "fchown", "fchownat", "fcntl_add_seals",
    "fcntl_dupfd", "fcntl_dupfd_cloexec", "fcntl_get_seals", "fcntl_getfd", "fcntl_getlk",
    "fcntl_getpipe_sz", "fcntl_ofd_getlk", "fcntl_ofd_setlk", "fcntl_ofd_setlkw", "fcntl_setfd",
    "fcntl_setlk", "fcntl_setlkw", "fcntl_setpipe_sz", "fdatasync", "fgetxattr", "file_getattr",
    "file_setattr", "flistxattr", "flock", "fremovexattr", "fsetxattr", "fstatfs", "fsync",
    "ftruncate", "getcpu", "getcwd", "getdents64", "getegid", "geteuid", "getgid", "getgroups",
    "getpeername", "getpgid", "getpid", "getppid", "getpriority", "getrandom", "getresgid",
    "getresuid", "getrusage", "getsid", "getsockname", "getsockopt_broadcast", "getsockopt_error",
    "getsockopt_ip_multicast_loop", "getsockopt_ip_multicast_ttl", "getsockopt_ip_ttl",
    "getsockopt_ipv6_multicast_hops", "getsockopt_ipv6_multicast_loop", "getsockopt_ipv6_unicast_hops",
    "getsockopt_ipv6_v6only", "getsockopt_keepalive", "getsockopt_keepcnt", "getsockopt_keepidle",
    "getsockopt_keepintvl", "getsockopt_linger", "getsockopt_nodelay", "getsockopt_peercred",
    "getsockopt_quickack", "getsockopt_rcvbuf", "getsockopt_rcvtimeo", "getsockopt_reuseaddr",
    "getsockopt_reuseport", "getsockopt_rto_max_ms", "getsockopt_rto_min_us", "getsockopt_sndbuf",
    "getsockopt_sndtimeo", "getsockopt_tcp_info", "getsockopt_type", "getsockopt_user_timeout",
    "gettid", "gettimeofday", "getuid", "getxattr", "getxattrat", "inotify_add_watch", "inotify_init1",
    "inotify_rm_watch", "ioctl_ficlone", "ioctl_fionbio", "ioctl_fionread", "ioctl_tcgets",
    "ioctl_tiocgwinsz", "ioctl_tiocoutq", "ioprio_get", "kcmp_file", "keyctl_get_keyring_id",
    "keyctl_read", "landlock_add_rule_net_port", "landlock_add_rule_path_beneath",
    "landlock_create_ruleset", "landlock_restrict_self", "lgetxattr", "linkat", "listen", "listmount",
    "listxattr", "listxattrat", "llistxattr", "lremovexattr", "lseek", "lsetxattr",
    "lsm_get_self_attr", "lsm_list_modules", "memfd_create", "mkdirat", "mknodat", "mq_getsetattr",
    "mq_timedreceive", "mq_timedsend", "mq_unlink", "msgctl_rmid", "msgctl_stat", "msgget", "msgrcv",
    "msgsnd", "name_to_handle_at", "nanosleep", "pidfd_open", "ppoll", "prctl_get_dumpable",
    "prctl_get_name", "prctl_get_no_new_privs", "prctl_set_dumpable", "prctl_set_name",
    "prctl_set_no_new_privs", "pread64", "preadv", "preadv2", "prlimit64", "pselect6", "pwrite64",
    "pwritev", "pwritev2", "quotactl_fd_get_user", "quotactl_get_user", "read", "readahead",
    "readlinkat", "readv", "recvfrom", "recvfrom_no_address", "recvmsg", "removexattr",
    "removexattrat", "renameat", "renameat2", "rt_sigprocmask_block", "sched_get_priority_max",
    "sched_get_priority_min", "sched_getaffinity", "sched_getattr", "sched_getparam",
    "sched_getscheduler", "sched_rr_get_interval", "sched_setaffinity", "semctl_getval", "semctl_rmid",
    "semctl_setval", "semop", "semtimedop", "sendfile", "sendmsg", "sendto", "setdomainname",
    "sethostname", "setpriority", "setsid", "setsockopt_broadcast", "setsockopt_ip_add_membership",
    "setsockopt_ip_drop_membership", "setsockopt_ip_multicast_loop", "setsockopt_ip_multicast_ttl",
    "setsockopt_ip_ttl", "setsockopt_ipv6_add_membership", "setsockopt_ipv6_drop_membership",
    "setsockopt_ipv6_multicast_hops", "setsockopt_ipv6_multicast_loop", "setsockopt_ipv6_unicast_hops",
    "setsockopt_ipv6_v6only", "setsockopt_keepalive", "setsockopt_keepcnt", "setsockopt_keepidle",
    "setsockopt_keepintvl", "setsockopt_linger", "setsockopt_nodelay", "setsockopt_quickack",
    "setsockopt_rcvbuf", "setsockopt_rcvtimeo", "setsockopt_reuseaddr", "setsockopt_reuseport",
    "setsockopt_rto_max_ms", "setsockopt_rto_min_us", "setsockopt_sndbuf", "setsockopt_sndtimeo",
    "setsockopt_user_timeout", "settimeofday", "setxattr", "setxattrat", "shutdown", "signalfd4",
    "socket", "socketpair", "splice", "statfs", "statmount", "statx", "symlinkat", "sync",
    "sync_file_range", "syncfs", "syslog_read_all", "syslog_size_buffer", "tee", "timerfd_create",
    "timerfd_gettime", "timerfd_settime", "times", "truncate", "umask", "uname", "unlinkat",
    "utimensat", "write", "writev",
    "execve", "kill", "rt_sigaction", "rt_sigprocmask", "wait4",
    "mmap_raw", "munmap", "mprotect", "mremap", "mlock", "munlock",
    "mbind", "set_mempolicy", "get_mempolicy",
    "shmget", "shmat", "shmdt", "shmctl",
    "process_vm_readv", "process_vm_writev", "memfd_create_raw",
    "ioctl_raw", "sendmsg_raw", "recvmsg_raw",
    "set_flush_to_zero",
];

#[cfg(test)]
mod tests {
    use super::*;
    use crate::system_calls::SYSTEM_CALLS;

    #[test]
    fn every_call_has_an_aarch64_route() {
        for call in SYSTEM_CALLS {
            let routed = Target::Aarch64.system_call_number(call).is_some() || Target::Aarch64.runtime_system_call(call.name).is_some();
            assert!(routed, "{} has neither an AArch64 number nor a runtime function", call.name);
        }
        for name in AARCH64_RUNTIME_SYSTEM_CALLS {
            assert!(SYSTEM_CALLS.iter().any(|call| call.name == *name), "{name} is no system call");
        }
    }

    #[test]
    fn riscv64_guards_as_much_as_a_frame_may_take() {
        let runtime = include_str!("../runtime/runtime.c");
        assert!(runtime.contains(&format!("GUARD_SIZE = {} << 20", RISCV64_GUARD_BYTES >> 20)));
    }

    #[test]
    fn riscv64_converts_what_its_kernel_lacks() {
        let name = |call: &str| Target::Riscv64.runtime_system_call(call);
        assert_eq!(name("rt_sigaction").as_deref(), Some("rattle_riscv64_rt_sigaction"));
        assert_eq!(name("open").as_deref(), Some("rattle_aarch64_open"));
        assert_eq!(name("write"), None);
        for call in RISCV64_RUNTIME_SYSTEM_CALLS {
            assert!(SYSTEM_CALLS.iter().any(|it| it.name == *call), "{call} is no system call");
        }
    }

    #[test]
    fn every_call_was_compared_with_the_arm64_abi() {
        for call in SYSTEM_CALLS {
            let converted = AARCH64_RUNTIME_SYSTEM_CALLS.contains(&call.name);
            let same = AARCH64_SAME_ABI_SYSTEM_CALLS.contains(&call.name);
            assert!(converted != same, "{} is in {} of the two lists", call.name, if converted { "both" } else { "neither" });
            assert!(same || Target::Aarch64.runtime_system_call(call.name).is_some());
            assert!(!same || Target::Aarch64.system_call_number(call).is_some(), "{} has no AArch64 number", call.name);
        }
        for name in AARCH64_SAME_ABI_SYSTEM_CALLS {
            assert!(SYSTEM_CALLS.iter().any(|call| call.name == *name), "{name} is no system call");
        }
    }
}
