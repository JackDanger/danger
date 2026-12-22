-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! The system calls of Linux on x86-64 that the model or the runner knows. -/

@[expose] public section
namespace X86.User

inductive Sysno
  | read | write | open_ | close | stat | fstat | lstat | poll | lseek | mmap | mprotect | munmap
  | brk | rt_sigaction | rt_sigprocmask | rt_sigreturn | ioctl | pread64 | pwrite64 | readv | writev
  | access | pipe | select | sched_yield | mremap | msync | mincore | madvise | shmget | shmat
  | shmctl | dup | dup2 | pause | nanosleep | getitimer | alarm | setitimer | getpid | sendfile
  | socket | connect | accept | sendto | recvfrom | sendmsg | recvmsg | shutdown | bind | listen
  | getsockname | getpeername | socketpair | setsockopt | getsockopt | clone | fork | vfork | execve
  | exit | wait4 | kill | uname | semget | semop | semctl | shmdt | msgget | msgsnd | msgrcv
  | msgctl | fcntl | flock | fsync | fdatasync | truncate | ftruncate | getdents | getcwd | chdir
  | fchdir | rename | mkdir | rmdir | creat | link | unlink | symlink | readlink | chmod | fchmod
  | chown | fchown | lchown | umask | gettimeofday | getrlimit | getrusage | sysinfo | times
  | getuid | syslog | getgid | setuid | setgid | geteuid | getegid | setpgid | getppid | getpgrp
  | setsid | setreuid | setregid | getgroups | setgroups | setresuid | getresuid | setresgid
  | getresgid | getpgid | setfsuid | setfsgid | getsid | capget | capset | rt_sigpending
  | rt_sigtimedwait | rt_sigqueueinfo | rt_sigsuspend | sigaltstack | utime | mknod | personality
  | statfs | fstatfs | getpriority | setpriority | sched_setparam | sched_getparam
  | sched_setscheduler | sched_getscheduler | sched_get_priority_max | sched_get_priority_min
  | sched_rr_get_interval | mlock | munlock | mlockall | munlockall | vhangup | pivot_root | prctl
  | arch_prctl | adjtimex | setrlimit | chroot | sync | settimeofday | mount | umount2 | sethostname
  | setdomainname | quotactl | gettid | readahead | setxattr | lsetxattr | fsetxattr | getxattr
  | lgetxattr | fgetxattr | listxattr | llistxattr | flistxattr | removexattr | lremovexattr
  | fremovexattr | tkill | time | futex | sched_setaffinity | sched_getaffinity | epoll_create
  | getdents64 | set_tid_address | restart_syscall | semtimedop | fadvise64 | timer_create
  | timer_settime | timer_gettime | timer_getoverrun | timer_delete | clock_settime | clock_gettime
  | clock_getres | clock_nanosleep | exit_group | epoll_wait | epoll_ctl | tgkill | utimes | mbind
  | set_mempolicy | get_mempolicy | mq_open | mq_unlink | mq_timedsend | mq_timedreceive | mq_notify
  | mq_getsetattr | waitid | add_key | request_key | keyctl | ioprio_set | ioprio_get | inotify_init
  | inotify_add_watch | inotify_rm_watch | openat | mkdirat | mknodat | fchownat | futimesat
  | newfstatat | unlinkat | renameat | linkat | symlinkat | readlinkat | fchmodat | faccessat
  | pselect6 | ppoll | unshare | set_robust_list | get_robust_list | splice | tee | sync_file_range
  | utimensat | epoll_pwait | signalfd | timerfd_create | eventfd | fallocate | timerfd_settime
  | timerfd_gettime | accept4 | signalfd4 | eventfd2 | epoll_create1 | dup3 | pipe2 | inotify_init1
  | preadv | pwritev | rt_tgsigqueueinfo | recvmmsg | prlimit64 | name_to_handle_at | clock_adjtime
  | syncfs | sendmmsg | setns | getcpu | process_vm_readv | process_vm_writev | kcmp | sched_setattr
  | sched_getattr | renameat2 | seccomp | getrandom | memfd_create | execveat | membarrier | mlock2
  | copy_file_range | preadv2 | pwritev2 | pkey_alloc | statx | rseq | pidfd_send_signal | open_tree
  | move_mount | fsopen | fsconfig | fsmount | fspick | pidfd_open | clone3 | close_range | openat2
  | pidfd_getfd | faccessat2 | epoll_pwait2 | mount_setattr | quotactl_fd | landlock_create_ruleset
  | landlock_add_rule | landlock_restrict_self | futex_waitv | set_mempolicy_home_node
  | cachestat | fchmodat2
  | statmount | listmount | lsm_get_self_attr | lsm_list_modules | mseal | setxattrat | getxattrat
  | listxattrat | removexattrat | open_tree_attr | file_getattr | file_setattr
  deriving DecidableEq

def Sysno.numbers : List (Nat × Sysno) := [
  (0, .read), (1, .write), (2, .open_), (3, .close), (4, .stat), (5, .fstat), (6, .lstat),
  (7, .poll), (8, .lseek), (9, .mmap), (10, .mprotect), (11, .munmap), (12, .brk),
  (13, .rt_sigaction), (14, .rt_sigprocmask), (15, .rt_sigreturn), (16, .ioctl), (17, .pread64),
  (18, .pwrite64), (19, .readv), (20, .writev), (21, .access), (22, .pipe), (23, .select),
  (24, .sched_yield), (25, .mremap), (26, .msync), (27, .mincore), (28, .madvise), (29, .shmget),
  (30, .shmat), (31, .shmctl), (32, .dup), (33, .dup2), (34, .pause), (35, .nanosleep),
  (36, .getitimer), (37, .alarm), (38, .setitimer), (39, .getpid), (40, .sendfile), (41, .socket),
  (42, .connect), (43, .accept), (44, .sendto), (45, .recvfrom), (46, .sendmsg), (47, .recvmsg),
  (48, .shutdown), (49, .bind), (50, .listen), (51, .getsockname), (52, .getpeername),
  (53, .socketpair), (54, .setsockopt), (55, .getsockopt), (56, .clone), (57, .fork), (58, .vfork),
  (59, .execve), (60, .exit), (61, .wait4), (62, .kill), (63, .uname), (64, .semget), (65, .semop),
  (66, .semctl), (67, .shmdt), (68, .msgget), (69, .msgsnd), (70, .msgrcv), (71, .msgctl),
  (72, .fcntl), (73, .flock), (74, .fsync), (75, .fdatasync), (76, .truncate), (77, .ftruncate),
  (78, .getdents), (79, .getcwd), (80, .chdir), (81, .fchdir), (82, .rename), (83, .mkdir),
  (84, .rmdir), (85, .creat), (86, .link), (87, .unlink), (88, .symlink), (89, .readlink),
  (90, .chmod), (91, .fchmod), (92, .chown), (93, .fchown), (94, .lchown), (95, .umask),
  (96, .gettimeofday), (97, .getrlimit), (98, .getrusage), (99, .sysinfo), (100, .times),
  (102, .getuid), (103, .syslog), (104, .getgid), (105, .setuid), (106, .setgid), (107, .geteuid),
  (108, .getegid), (109, .setpgid), (110, .getppid), (111, .getpgrp), (112, .setsid),
  (113, .setreuid), (114, .setregid), (115, .getgroups), (116, .setgroups), (117, .setresuid),
  (118, .getresuid), (119, .setresgid), (120, .getresgid), (121, .getpgid), (122, .setfsuid),
  (123, .setfsgid), (124, .getsid), (125, .capget), (126, .capset), (127, .rt_sigpending),
  (128, .rt_sigtimedwait), (129, .rt_sigqueueinfo), (130, .rt_sigsuspend), (131, .sigaltstack),
  (132, .utime), (133, .mknod), (135, .personality), (137, .statfs), (138, .fstatfs),
  (140, .getpriority), (141, .setpriority), (142, .sched_setparam), (143, .sched_getparam),
  (144, .sched_setscheduler), (145, .sched_getscheduler), (146, .sched_get_priority_max),
  (147, .sched_get_priority_min), (148, .sched_rr_get_interval), (149, .mlock), (150, .munlock),
  (151, .mlockall), (152, .munlockall), (153, .vhangup), (155, .pivot_root), (157, .prctl),
  (158, .arch_prctl), (159, .adjtimex), (160, .setrlimit), (161, .chroot), (162, .sync),
  (164, .settimeofday), (165, .mount), (166, .umount2), (170, .sethostname), (171, .setdomainname),
  (179, .quotactl), (186, .gettid), (187, .readahead), (188, .setxattr), (189, .lsetxattr),
  (190, .fsetxattr), (191, .getxattr), (192, .lgetxattr), (193, .fgetxattr), (194, .listxattr),
  (195, .llistxattr), (196, .flistxattr), (197, .removexattr), (198, .lremovexattr),
  (199, .fremovexattr), (200, .tkill), (201, .time), (202, .futex), (203, .sched_setaffinity),
  (204, .sched_getaffinity), (213, .epoll_create), (217, .getdents64), (218, .set_tid_address),
  (219, .restart_syscall), (220, .semtimedop), (221, .fadvise64), (222, .timer_create),
  (223, .timer_settime), (224, .timer_gettime), (225, .timer_getoverrun), (226, .timer_delete),
  (227, .clock_settime), (228, .clock_gettime), (229, .clock_getres), (230, .clock_nanosleep),
  (231, .exit_group), (232, .epoll_wait), (233, .epoll_ctl), (234, .tgkill), (235, .utimes),
  (237, .mbind), (238, .set_mempolicy), (239, .get_mempolicy), (240, .mq_open), (241, .mq_unlink),
  (242, .mq_timedsend), (243, .mq_timedreceive), (244, .mq_notify), (245, .mq_getsetattr),
  (247, .waitid), (248, .add_key), (249, .request_key), (250, .keyctl), (251, .ioprio_set),
  (252, .ioprio_get), (253, .inotify_init), (254, .inotify_add_watch), (255, .inotify_rm_watch),
  (257, .openat), (258, .mkdirat), (259, .mknodat), (260, .fchownat), (261, .futimesat),
  (262, .newfstatat), (263, .unlinkat), (264, .renameat), (265, .linkat), (266, .symlinkat),
  (267, .readlinkat), (268, .fchmodat), (269, .faccessat), (270, .pselect6), (271, .ppoll),
  (272, .unshare), (273, .set_robust_list), (274, .get_robust_list), (275, .splice), (276, .tee),
  (277, .sync_file_range), (280, .utimensat), (281, .epoll_pwait), (282, .signalfd),
  (283, .timerfd_create), (284, .eventfd), (285, .fallocate), (286, .timerfd_settime),
  (287, .timerfd_gettime), (288, .accept4), (289, .signalfd4), (290, .eventfd2),
  (291, .epoll_create1), (292, .dup3), (293, .pipe2), (294, .inotify_init1), (295, .preadv),
  (296, .pwritev), (297, .rt_tgsigqueueinfo), (299, .recvmmsg), (302, .prlimit64),
  (303, .name_to_handle_at), (305, .clock_adjtime), (306, .syncfs), (307, .sendmmsg), (308, .setns),
  (309, .getcpu), (310, .process_vm_readv), (311, .process_vm_writev), (312, .kcmp),
  (314, .sched_setattr), (315, .sched_getattr), (316, .renameat2), (317, .seccomp),
  (318, .getrandom), (319, .memfd_create), (322, .execveat), (324, .membarrier), (325, .mlock2),
  (326, .copy_file_range), (327, .preadv2), (328, .pwritev2), (330, .pkey_alloc), (332, .statx),
  (334, .rseq), (424, .pidfd_send_signal), (428, .open_tree), (429, .move_mount), (430, .fsopen),
  (431, .fsconfig), (432, .fsmount), (433, .fspick), (434, .pidfd_open), (435, .clone3),
  (436, .close_range), (437, .openat2), (438, .pidfd_getfd), (439, .faccessat2),
  (441, .epoll_pwait2), (442, .mount_setattr), (443, .quotactl_fd), (444, .landlock_create_ruleset),
  (445, .landlock_add_rule), (446, .landlock_restrict_self), (449, .futex_waitv),
  (450, .set_mempolicy_home_node),
  (451, .cachestat), (452, .fchmodat2), (457, .statmount), (458, .listmount),
  (459, .lsm_get_self_attr), (461, .lsm_list_modules), (462, .mseal), (463, .setxattrat),
  (464, .getxattrat), (465, .listxattrat), (466, .removexattrat), (467, .open_tree_attr),
  (468, .file_getattr), (469, .file_setattr)]

def Sysno.decode (number : Nat) : Option Sysno := numbers.lookup number

def Sysno.number (call : Sysno) : Nat := ((numbers.find? (·.2 == call)).map (·.1)).getD 0

abbrev Sysno.among (calls : List Sysno) (n : Nat) : Bool := (calls.map number).contains n

/-- Numbers that have a name, such as `uselib`, `_sysctl` or `set_thread_area`, and no call behind
them. -/
def Sysno.unimplemented : List Nat :=
  [134, 156, 174, 177, 178, 180, 181, 182, 183, 184, 185, 205, 211, 212, 214, 215, 236]

/-- `uretprobe` and `uprobe`, which are for code that tracing adds to a program. -/
def Sysno.probes : List Nat := [335, 336]

/-- Set in the number of a call that uses the x32 convention, which has 32-bit pointers. -/
abbrev X32_SYSCALL_BIT : Nat := 2 ^ 30

end X86.User
