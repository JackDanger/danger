-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

/-! Commands and options of the calls about the outside world. -/

@[expose] public section
namespace X86.User.Linux

abbrev UIO_MAXIOV : Nat := 1024
abbrev FD_SETSIZE : Nat := 1024
abbrev MAX_RW_COUNT : Nat := 0x7FFFF000
abbrev NR_OPEN_DEFAULT : Nat := 64

/-- What made an open file. One that was opened by name may be anything that has a name. -/
inductive FileKind
  | named | pipe | socket | epoll | eventfd | timerfd | signalfd | inotify | pidfd | memfd
  deriving DecidableEq

abbrev O_RDONLY : Nat := 0
abbrev O_WRONLY : Nat := 1
abbrev O_RDWR : Nat := 2
abbrev FD_CLOEXEC : Nat := 1
abbrev FSOPEN_CLOEXEC : Nat := 1
abbrev PIPE_BUF : Nat := 4096

abbrev CLOSE_RANGE_UNSHARE : Nat := 2
abbrev CLOSE_RANGE_CLOEXEC : Nat := 4

abbrev MFD_CLOEXEC : Nat := 1
abbrev MFD_ALLOW_SEALING : Nat := 2
abbrev MFD_NOEXEC_SEAL : Nat := 8
abbrev MFD_EXEC : Nat := 16

abbrev AT_HANDLE_MNT_ID_UNIQUE : Nat := 1
abbrev MAX_HANDLE_SZ : Nat := 128

abbrev IPC_RMID : Nat := 0
abbrev IPC_SET : Nat := 1
abbrev IPC_STAT : Nat := 2
abbrev IPC_INFO : Nat := 3
abbrev IPC_CREAT : Nat := 0x200
abbrev IPC_EXCL : Nat := 0x400
abbrev IPC_NOWAIT : Nat := 0x800
abbrev GETPID : Nat := 11
abbrev GETVAL : Nat := 12
abbrev GETALL : Nat := 13
abbrev GETNCNT : Nat := 14
abbrev GETZCNT : Nat := 15
abbrev SETVAL : Nat := 16
abbrev SETALL : Nat := 17
abbrev SEM_STAT : Nat := 18
abbrev SEM_INFO : Nat := 19
abbrev SEM_STAT_ANY : Nat := 20
abbrev MSG_STAT : Nat := 11
abbrev MSG_INFO : Nat := 12
abbrev MSG_STAT_ANY : Nat := 13
abbrev MSG_NOERROR : Nat := 0x1000
abbrev MSG_EXCEPT : Nat := 0x2000
abbrev SHM_LOCK : Nat := 11
abbrev SHM_UNLOCK : Nat := 12
abbrev SHM_STAT : Nat := 13
abbrev SHM_INFO : Nat := 14
abbrev SHM_STAT_ANY : Nat := 15
abbrev SHM_NORESERVE : Nat := 0x1000

abbrev SIGEV_THREAD : Nat := 2

abbrev F_DUPFD : Nat := 0
abbrev F_GETFD : Nat := 1
abbrev F_SETFD : Nat := 2
abbrev F_GETFL : Nat := 3
abbrev F_SETFL : Nat := 4
abbrev F_GETLK : Nat := 5
abbrev F_SETLK : Nat := 6
abbrev F_SETLKW : Nat := 7
abbrev F_SETOWN : Nat := 8
abbrev F_GETOWN : Nat := 9
abbrev F_SETSIG : Nat := 10
abbrev F_GETSIG : Nat := 11
abbrev F_SETOWN_EX : Nat := 15
abbrev F_GETOWN_EX : Nat := 16
abbrev F_GETOWNER_UIDS : Nat := 17
abbrev F_OFD_GETLK : Nat := 36
abbrev F_OFD_SETLK : Nat := 37
abbrev F_OFD_SETLKW : Nat := 38
abbrev F_SETLEASE : Nat := 1024
abbrev F_GETLEASE : Nat := 1025
abbrev F_NOTIFY : Nat := 1026
abbrev F_DUPFD_QUERY : Nat := 1027
abbrev F_CREATED_QUERY : Nat := 1028
abbrev F_CANCELLK : Nat := 1029
abbrev F_DUPFD_CLOEXEC : Nat := 1030
abbrev F_SETPIPE_SZ : Nat := 1031
abbrev F_GETPIPE_SZ : Nat := 1032
abbrev F_ADD_SEALS : Nat := 1033
abbrev F_GET_SEALS : Nat := 1034
abbrev F_GET_RW_HINT : Nat := 1035
abbrev F_SET_RW_HINT : Nat := 1036
abbrev F_GET_FILE_RW_HINT : Nat := 1037
abbrev F_SET_FILE_RW_HINT : Nat := 1038

abbrev TCGETS : Nat := 0x5401
abbrev TCSETS : Nat := 0x5402
abbrev TCSETSW : Nat := 0x5403
abbrev TCSETSF : Nat := 0x5404
abbrev TCSBRK : Nat := 0x5409
abbrev TCXONC : Nat := 0x540A
abbrev TCFLSH : Nat := 0x540B
abbrev TIOCEXCL : Nat := 0x540C
abbrev TIOCNXCL : Nat := 0x540D
abbrev TIOCSCTTY : Nat := 0x540E
abbrev TIOCGPGRP : Nat := 0x540F
abbrev TIOCSPGRP : Nat := 0x5410
abbrev TIOCGWINSZ : Nat := 0x5413
abbrev TIOCSWINSZ : Nat := 0x5414
abbrev TIOCOUTQ : Nat := 0x5411
abbrev TIOCMGET : Nat := 0x5415
abbrev TIOCMBIS : Nat := 0x5416
abbrev TIOCMBIC : Nat := 0x5417
abbrev TIOCMSET : Nat := 0x5418
abbrev FIONREAD : Nat := 0x541B
abbrev TIOCGSERIAL : Nat := 0x541E
abbrev TIOCPKT : Nat := 0x5420
abbrev FIONBIO : Nat := 0x5421
abbrev TIOCNOTTY : Nat := 0x5422
abbrev TIOCGETD : Nat := 0x5424
abbrev TCSBRKP : Nat := 0x5425
abbrev TIOCSBRK : Nat := 0x5427
abbrev TIOCCBRK : Nat := 0x5428
abbrev TIOCGSID : Nat := 0x5429
abbrev TIOCVHANGUP : Nat := 0x5437
abbrev TIOCGPTPEER : Nat := 0x5441
abbrev FIONCLEX : Nat := 0x5450
abbrev FIOCLEX : Nat := 0x5451
abbrev TIOCSPTLCK : Nat := 0x40045431
abbrev FIOASYNC : Nat := 0x5452
abbrev TIOCGLCKTRMIOS : Nat := 0x5456
abbrev TIOCSLCKTRMIOS : Nat := 0x5457
abbrev TIOCGICOUNT : Nat := 0x545D
abbrev FIOQSIZE : Nat := 0x5460
abbrev VT_OPENQRY : Nat := 0x5600
abbrev VT_GETMODE : Nat := 0x5601
abbrev VT_GETSTATE : Nat := 0x5603
abbrev VT_ACTIVATE : Nat := 0x5606
abbrev VT_WAITACTIVE : Nat := 0x5607
abbrev VT_DISALLOCATE : Nat := 0x5608
abbrev FIGETBSZ : Nat := 2
abbrev BLKSSZGET : Nat := 0x1268
abbrev BLKROGET : Nat := 0x125E
abbrev BLKGETSIZE : Nat := 0x1260
abbrev BLKPBSZGET : Nat := 0x127B
abbrev BLKDISCARDZEROES : Nat := 0x127C
abbrev BLKRRPART : Nat := 0x125F
abbrev BLKFLSBUF : Nat := 0x1261
abbrev BLKDISCARD : Nat := 0x1277
abbrev BLKIOMIN : Nat := 0x1278
abbrev BLKIOOPT : Nat := 0x1279
abbrev BLKALIGNOFF : Nat := 0x127A
abbrev BLKROTATIONAL : Nat := 0x127E
abbrev BLKBSZGET : Nat := 0x80081270
abbrev BLKGETDISKSEQ : Nat := 0x80081280
abbrev BLKGETZONESZ : Nat := 0x80041284
abbrev HDIO_GETGEO : Nat := 0x301
abbrev CDROM_GET_CAPABILITY : Nat := 0x5331
abbrev CDROM_LAST_WRITTEN : Nat := 0x5395
abbrev FDGETFDCSTAT : Nat := 0x80280215
abbrev FDGETPRM : Nat := 0x80200204
abbrev FDFLUSH : Nat := 0x24B
abbrev KDGKBTYPE : Nat := 0x4B33
abbrev KDSETMODE : Nat := 0x4B3A
abbrev KDGETMODE : Nat := 0x4B3B
abbrev KDGKBMODE : Nat := 0x4B44
abbrev KDSKBMODE : Nat := 0x4B45
abbrev KDGKBLED : Nat := 0x4B64
abbrev FICLONE : Nat := 0x40049409
abbrev FS_IOC_SETFLAGS : Nat := 0x40086602
abbrev FS_IOC_FSSETXATTR : Nat := 0x401C5820
abbrev FICLONERANGE : Nat := 0x4020940D
abbrev TCSETS2 : Nat := 0x402C542B
abbrev TCSETSW2 : Nat := 0x402C542C
abbrev TCSETSF2 : Nat := 0x402C542D
abbrev TIOCGPTN : Nat := 0x80045430
abbrev TIOCGDEV : Nat := 0x80045432
abbrev TIOCGPKT : Nat := 0x80045438
abbrev TIOCGPTLCK : Nat := 0x80045439
abbrev TIOCGEXCL : Nat := 0x80045440
abbrev RNDGETENTCNT : Nat := 0x80045200
abbrev F2FS_IOC_GET_FEATURES : Nat := 0x8004F50C
abbrev FS_IOC_GETFLAGS : Nat := 0x80086601
abbrev FS_IOC_GETVERSION : Nat := 0x80087601
abbrev FS_IOC_FSGETXATTR : Nat := 0x801C581F
abbrev FS_IOC_FIEMAP : Nat := 0xC020660B
abbrev FS_IOC_GETFSUUID : Nat := 0x80111500
abbrev FS_IOC_GETFSSYSFSPATH : Nat := 0x80811501
abbrev FS_IOC_GETFSLABEL : Nat := 0x81009431
abbrev BLKGETSIZE64 : Nat := 0x80081272
abbrev TCGETS2 : Nat := 0x802C542A
abbrev PIDFD_GET_INFO_64 : Nat := 0xC040FF0B
abbrev PIDFD_GET_INFO_72 : Nat := 0xC048FF0B
abbrev PIDFD_GET_INFO_80 : Nat := 0xC050FF0B
abbrev PIDFD_GET_INFO_88 : Nat := 0xC058FF0B
abbrev PROCMAP_QUERY : Nat := 0xC0686611
abbrev NS_GET_USERNS : Nat := 0xB701
abbrev NS_GET_PARENT : Nat := 0xB702
abbrev NS_GET_NSTYPE : Nat := 0xB703
abbrev NS_GET_OWNER_UID : Nat := 0xB704
abbrev NS_GET_MNTNS_ID : Nat := 0x8008B705
abbrev NS_GET_ID : Nat := 0x8008B70D
abbrev PIDFD_GET_CGROUP_NAMESPACE : Nat := 0xFF01
abbrev PIDFD_GET_IPC_NAMESPACE : Nat := 0xFF02
abbrev PIDFD_GET_MNT_NAMESPACE : Nat := 0xFF03
abbrev PIDFD_GET_NET_NAMESPACE : Nat := 0xFF04
abbrev PIDFD_GET_PID_NAMESPACE : Nat := 0xFF05
abbrev PIDFD_GET_PID_FOR_CHILDREN_NAMESPACE : Nat := 0xFF06
abbrev PIDFD_GET_TIME_NAMESPACE : Nat := 0xFF07
abbrev PIDFD_GET_TIME_FOR_CHILDREN_NAMESPACE : Nat := 0xFF08
abbrev PIDFD_GET_USER_NAMESPACE : Nat := 0xFF09
abbrev PIDFD_GET_UTS_NAMESPACE : Nat := 0xFF0A

abbrev SIOCATMARK : Nat := 0x8905
abbrev SIOCGSTAMP : Nat := 0x8906
abbrev SIOCGSTAMPNS : Nat := 0x8907
abbrev SIOCGIFNAME : Nat := 0x8910
abbrev SIOCGIFCONF : Nat := 0x8912
abbrev SIOCGIFFLAGS : Nat := 0x8913
abbrev SIOCSIFFLAGS : Nat := 0x8914
abbrev SIOCGIFADDR : Nat := 0x8915
abbrev SIOCSIFADDR : Nat := 0x8916
abbrev SIOCGIFDSTADDR : Nat := 0x8917
abbrev SIOCSIFDSTADDR : Nat := 0x8918
abbrev SIOCGIFBRDADDR : Nat := 0x8919
abbrev SIOCSIFBRDADDR : Nat := 0x891A
abbrev SIOCGIFNETMASK : Nat := 0x891B
abbrev SIOCSIFNETMASK : Nat := 0x891C
abbrev SIOCGIFMETRIC : Nat := 0x891D
abbrev SIOCGIFMTU : Nat := 0x8921
abbrev SIOCSIFMTU : Nat := 0x8922
abbrev SIOCSIFNAME : Nat := 0x8923
abbrev SIOCSIFHWADDR : Nat := 0x8924
abbrev SIOCGIFHWADDR : Nat := 0x8927
abbrev SIOCGIFINDEX : Nat := 0x8933
abbrev SIOCGIFTXQLEN : Nat := 0x8942
abbrev SIOCSIFTXQLEN : Nat := 0x8943
abbrev SIOCETHTOOL : Nat := 0x8946
abbrev SIOCGMIIPHY : Nat := 0x8947
abbrev SIOCOUTQNSD : Nat := 0x894B
abbrev SIOCGSKNS : Nat := 0x894C
abbrev SIOCDARP : Nat := 0x8953
abbrev SIOCGARP : Nat := 0x8954
abbrev SIOCSARP : Nat := 0x8955
abbrev SIOCGIFMAP : Nat := 0x8970
abbrev SIOCGIWNAME : Nat := 0x8B01

abbrev ETHTOOL_GSET : Nat := 1
abbrev ETHTOOL_GDRVINFO : Nat := 3
abbrev ETHTOOL_GWOL : Nat := 5
abbrev ETHTOOL_GLINK : Nat := 10
abbrev ETHTOOL_GRINGPARAM : Nat := 16
abbrev ETHTOOL_GTSO : Nat := 30
abbrev ETHTOOL_GPERMADDR : Nat := 32
abbrev ETHTOOL_GUFO : Nat := 33
abbrev ETHTOOL_GGSO : Nat := 35
abbrev ETHTOOL_GFLAGS : Nat := 37
abbrev ETHTOOL_GGRO : Nat := 43
abbrev ETHTOOL_GRXRINGS : Nat := 45
abbrev ETHTOOL_GCHANNELS : Nat := 60
abbrev ETHTOOL_GET_TS_INFO : Nat := 65
abbrev ETHTOOL_GLINKSETTINGS : Nat := 76

abbrev AF_UNIX : Nat := 1
abbrev AF_INET : Nat := 2
abbrev AF_INET6 : Nat := 10
abbrev AF_NETLINK : Nat := 16
abbrev AF_PACKET : Nat := 17
abbrev AF_VSOCK : Nat := 40
abbrev SS_MAXSIZE : Nat := 128

abbrev EP_MAX_EVENTS : Nat := 0xAAAAAAA
abbrev EPOLL_CTL_DEL : Nat := 2
abbrev POLLERR : Nat := 8
abbrev POLLHUP : Nat := 0x10
abbrev POLLNVAL : Nat := 0x20

abbrev PIDFD_NONBLOCK : Nat := 0x800
abbrev PIDFD_SIGNAL_THREAD_GROUP : Nat := 2
abbrev PIDFD_SIGNAL_PROCESS_GROUP : Nat := 4
abbrev KCMP_FILE : Nat := 0
abbrev KCMP_VM : Nat := 1
abbrev SECCOMP_SET_MODE_STRICT : Nat := 0
abbrev SECCOMP_SET_MODE_FILTER : Nat := 1
abbrev SECCOMP_GET_ACTION_AVAIL : Nat := 2
abbrev SECCOMP_GET_NOTIF_SIZES : Nat := 3
abbrev SECCOMP_MODE_STRICT : Nat := 1
abbrev SECCOMP_MODE_FILTER : Nat := 2
abbrev SECCOMP_FILTER_FLAG_TSYNC : Nat := 1
abbrev SECCOMP_FILTER_FLAG_LOG : Nat := 2
abbrev SECCOMP_FILTER_FLAG_SPEC_ALLOW : Nat := 4
abbrev SECCOMP_FILTER_FLAG_TSYNC_ESRCH : Nat := 16
abbrev LSM_FLAG_SINGLE : Nat := 1
abbrev Q_GETQUOTA : Nat := 0x800007
abbrev Q_SETQUOTA : Nat := 0x800008
abbrev MAXQUOTAS : Nat := 3
abbrev SYSLOG_ACTION_READ_ALL : Nat := 3
abbrev SYSLOG_ACTION_SIZE_BUFFER : Nat := 10
abbrev FSCONFIG_SET_BINARY : Nat := 2
abbrev AT_EMPTY_PATH : Nat := 0x1000

abbrev PR_SET_PDEATHSIG : Nat := 1
abbrev PR_GET_PDEATHSIG : Nat := 2
abbrev PR_SET_DUMPABLE : Nat := 4
abbrev PR_GET_DUMPABLE : Nat := 3
abbrev PR_GET_KEEPCAPS : Nat := 7
abbrev PR_SET_KEEPCAPS : Nat := 8
abbrev PR_GET_TIMING : Nat := 13
abbrev PR_SET_TIMING : Nat := 14
abbrev PR_SET_NAME : Nat := 15
abbrev PR_GET_NAME : Nat := 16
abbrev PR_GET_SECCOMP : Nat := 21
abbrev PR_SET_SECCOMP : Nat := 22
abbrev PR_CAPBSET_READ : Nat := 23
abbrev PR_SET_CHILD_SUBREAPER : Nat := 36
abbrev PR_GET_CHILD_SUBREAPER : Nat := 37
abbrev PR_SET_NO_NEW_PRIVS : Nat := 38
abbrev PR_CAPBSET_DROP : Nat := 24
abbrev PR_GET_TSC : Nat := 25
abbrev PR_GET_SECUREBITS : Nat := 27
abbrev PR_SET_SECUREBITS : Nat := 28
abbrev PR_SET_TIMERSLACK : Nat := 29
abbrev PR_GET_TIMERSLACK : Nat := 30
abbrev PR_TASK_PERF_EVENTS_DISABLE : Nat := 31
abbrev PR_TASK_PERF_EVENTS_ENABLE : Nat := 32
abbrev PR_MCE_KILL : Nat := 33
abbrev PR_MCE_KILL_GET : Nat := 34
abbrev PR_SET_MM : Nat := 35
abbrev PR_SET_MM_BRK : Nat := 7
abbrev PR_SET_MM_AUXV : Nat := 12
abbrev PR_GET_NO_NEW_PRIVS : Nat := 39
abbrev PR_GET_TID_ADDRESS : Nat := 40
abbrev PR_SET_THP_DISABLE : Nat := 41
abbrev PR_GET_THP_DISABLE : Nat := 42
abbrev PR_CAP_AMBIENT : Nat := 47
abbrev PR_GET_SPECULATION_CTRL : Nat := 52
abbrev PR_SET_SPECULATION_CTRL : Nat := 53
abbrev PR_SET_IO_FLUSHER : Nat := 57
abbrev PR_GET_IO_FLUSHER : Nat := 58
abbrev PR_SCHED_CORE : Nat := 62
abbrev PR_SCHED_CORE_GET : Nat := 0
abbrev PR_SET_MDWE : Nat := 65
abbrev PR_GET_MDWE : Nat := 66
abbrev PR_GET_MEMORY_MERGE : Nat := 68
abbrev PR_FUTEX_HASH : Nat := 78
abbrev PR_GET_AUXV : Nat := 0x41555856
abbrev PR_SET_VMA : Nat := 0x53564D41
abbrev PR_SET_PTRACER : Nat := 0x59616D61

abbrev LINUX_CAPABILITY_VERSION_1 : Nat := 0x19980330
abbrev LINUX_CAPABILITY_VERSION_2 : Nat := 0x20071026
abbrev LINUX_CAPABILITY_VERSION_3 : Nat := 0x20080522

abbrev KEYCTL_GET_KEYRING_ID : Nat := 0
abbrev KEYCTL_JOIN_SESSION_KEYRING : Nat := 1
abbrev KEYCTL_UPDATE : Nat := 2
abbrev KEYCTL_REVOKE : Nat := 3
abbrev KEYCTL_CHOWN : Nat := 4
abbrev KEYCTL_SETPERM : Nat := 5
abbrev KEYCTL_DESCRIBE : Nat := 6
abbrev KEYCTL_CLEAR : Nat := 7
abbrev KEYCTL_LINK : Nat := 8
abbrev KEYCTL_UNLINK : Nat := 9
abbrev KEYCTL_SEARCH : Nat := 10
abbrev KEYCTL_READ : Nat := 11
abbrev KEYCTL_SET_TIMEOUT : Nat := 15
abbrev KEYCTL_INVALIDATE : Nat := 21
abbrev KEYCTL_GET_PERSISTENT : Nat := 22

abbrev LANDLOCK_RULE_PATH_BENEATH : Nat := 1
abbrev LANDLOCK_RULE_NET_PORT : Nat := 2

abbrev PER_LINUX32 : Nat := 8
abbrev UNAME26 : Nat := 0x20000
abbrev ADDR_NO_RANDOMIZE : Nat := 0x40000
abbrev ADDR_COMPAT_LAYOUT : Nat := 0x200000

abbrev RLIMIT_STACK : Nat := 3
abbrev RLIMIT_NOFILE : Nat := 7
abbrev RLIM_NLIMITS : Nat := 16
abbrev SCHED_ATTR_SIZE_VER0 : Nat := 48
abbrev SCHED_ATTR_SIZE_VER1 : Nat := 56

abbrev SOL_IP : Nat := 0
abbrev SOL_SOCKET : Nat := 1
abbrev SOL_TCP : Nat := 6
abbrev SOL_UDP : Nat := 17
abbrev SOL_IPV6 : Nat := 41
abbrev SOL_ICMPV6 : Nat := 58
abbrev SOL_UDPLITE : Nat := 136
abbrev SOL_RAW : Nat := 255
abbrev SOL_PACKET : Nat := 263
abbrev SOL_NETLINK : Nat := 270
abbrev SOL_MPTCP : Nat := 284

abbrev IFNAMSIZ : Nat := 16

abbrev SO_ATTACH_FILTER : Nat := 26
abbrev SO_ATTACH_REUSEPORT_CBPF : Nat := 51
abbrev SO_PEERPIDFD : Nat := 77
abbrev SO_DEVMEM_DONTNEED : Nat := 80
abbrev SO_INQ : Nat := 84

abbrev SCM_RIGHTS : Nat := 1
abbrev SCM_PIDFD : Nat := 4
abbrev SCM_MAX_FD : Nat := 253

abbrev IPV6_FLOWLABEL_MGR : Nat := 32
abbrev IP_MSFILTER : Nat := 41
abbrev MCAST_MSFILTER : Nat := 48
abbrev IP_PROTOCOL : Nat := 52
abbrev IP6T_SO_GET_INFO : Nat := 64
abbrev IP6T_SO_GET_ENTRIES : Nat := 65
abbrev IP6T_SO_GET_REVISION_MATCH : Nat := 68
abbrev IP6T_SO_GET_REVISION_TARGET : Nat := 69
abbrev SO_ORIGINAL_DST : Nat := 80

abbrev TCP_REPAIR : Nat := 19
abbrev TCP_REPAIR_OPTIONS : Nat := 22
abbrev TCP_ZEROCOPY_RECEIVE : Nat := 35
abbrev TCP_AO_INFO : Nat := 40
abbrev TCP_AO_GET_KEYS : Nat := 41
abbrev TCP_DELACK_MAX_US : Nat := 46
abbrev MPTCP_INFO : Nat := 1

abbrev PACKET_RX_RING : Nat := 5
abbrev PACKET_HDRLEN : Nat := 11
abbrev PACKET_TX_RING : Nat := 13
abbrev PACKET_FANOUT_DATA : Nat := 22
abbrev PACKET_VNET_HDR_SZ : Nat := 24

abbrev MSG_OOB : Nat := 0x1
abbrev MSG_PROBE : Nat := 0x10
abbrev MSG_TRUNC : Nat := 0x20
abbrev MSG_DONTWAIT : Nat := 0x40
abbrev MSG_EOR : Nat := 0x80
abbrev MSG_NOSIGNAL : Nat := 0x4000
abbrev MSG_WAITFORONE : Nat := 0x10000
abbrev MSG_SOCK_DEVMEM : Nat := 0x2000000
abbrev MSG_ZEROCOPY : Nat := 0x4000000
abbrev MSG_CMSG_CLOEXEC : Nat := 0x40000000
abbrev MSG_CMSG_COMPAT : Nat := 0x80000000

/-- Options of `prctl` below `PR_FUTEX_HASH` that are unused (0, 17, 18, 48, 49), removed (43, 44)
or for other processors. -/
def foreignPrctls : List Nat :=
  [0, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 43, 44, 45, 46, 48, 49, 50, 51, 54, 55, 56, 60, 61, 63,
   64, 69, 70, 71, 72, 73, 74, 75, 76]

abbrev LONG_MAX : Nat := 0x7FFFFFFFFFFFFFFF

abbrev O_APPEND : Nat := 0x400
abbrev O_NONBLOCK : Nat := 0x800
abbrev O_DIRECT : Nat := 0x4000
abbrev SETFL_MASK : Nat := 0x44C00
abbrev O_CLOEXEC : Nat := 0x80000
abbrev O_PATH : Nat := 0x200000

abbrev S_IRWXUGO : Nat := 0x1FF

abbrev SEEK_SET : Nat := 0
abbrev SEEK_CUR : Nat := 1
abbrev SEEK_MAX : Nat := 4
abbrev GRND_RANDOM : Nat := 2

abbrev F_WRLCK : Nat := 1
abbrev F_UNLCK : Nat := 2

abbrev EFD_SEMAPHORE : Nat := 1
abbrev EPOLL_CTL_ADD : Nat := 1
abbrev EPOLLERR : Nat := 8
abbrev EPOLLHUP : Nat := 0x10

abbrev NGROUPS_MAX : Nat := 65536

end X86.User.Linux
