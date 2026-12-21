-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import X86User.Abi.Wait
public import X86User.Linux.External.Checks

/-! The table of calls about the outside world. A call may have several rows, and the first that
accepts its arguments counts. Where a size or an address is kept in memory, the model reads it first
and passes it to the row as an argument. More rules by call are in `Replies` (results and output),
`FdPromises` and `OpenFiles` (descriptors) and `AttrUses` (users).

How a row reads: `fd` and `lateFd` say when Linux looks up a descriptor. A result may be any error
unless it is `infallible` or `failsWith` a list. `cutWith`, `prompt` and `noWait` say what a signal
does. -/

@[expose] public section
namespace X86.User.Linux

namespace Rows
open Signature Checks Check Param Extent Result Raise FdNeed NewFile Mark

/-! ## Files -/

/-- Moving data. `splice` and `tee` of no bytes take no lock. `doSyscall` lets `process_vm_writev`
name only processes outside the model or, with a last argument of one, that of the caller. -/
def transfers : List Signature := [
  (locking .read wide [fd readable, outReceived 2, long]).onFds .reads,
  ((locking .write wide [fd writable, inCounted 2, long]).raising [sigpipe, sigxfsz]).onFds
    .writes,
  locking .pread64 wide [lateFd seekable, outReceived 2, long, long],
  mayGrowFile .pwrite64 wide [lateFd seekable, inCounted 2, long, long],
  (locking .readv wide [fd readable, outIovec 2, iovcnt 1]).onFds .scatters,
  (locking .writev wide [fd writable, inIovec 2, iovcnt 1]).raising [sigpipe, sigxfsz],
  locking .preadv wide [lateFd seekable, outIovec 2, iovcnt 1, long],
  mayGrowFile .pwritev wide [lateFd seekable, inIovec 2, iovcnt 1, long],
  (locking .preadv2 wide [lateFd file, outIovec 2, iovcnt 1, long, long, int]).onFds .scatters,
  (locking .pwritev2 wide
    [lateFd file, inIovec 2, iovcnt 1, long, long, int]).raising [sigpipe, sigxfsz],
  (locking .sendfile wide
    [lateFd writable, fd readable, position, maxCount]).raising [sigpipe, sigxfsz],
  mayGrowFile .copy_file_range wide [fd file, position, fd file, position, maxCount, int],
  locking .getdents wide [fd file, outShaped 2 .dirents, int],
  locking .getdents64 wide [fd file, outShaped 2 .dirents, int],
  lockless .process_vm_readv wide
    [int, outIovec 2, iovcnt 1, perhaps (inArray (items 4 16)), long, long],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, perhaps (inArray (items 4 16)), long, long, null],
  lockless .process_vm_writev wide
    [int, inIovec 2, iovcnt 1, outIovec 4, perhaps (iovcnt 3), long, long],
  lockless .getrandom (cutWith [ERESTARTSYS] (failsWith [] (sameOrPages 1)))
    [outCounted 1 1, long, flags GRND_RANDOM],
  lockless .getrandom (failsWith [EAGAIN] (sameOrPages 1))
    [outCounted 1 1, long, checked randomFlags int],
  lockless .splice zero [int, long, int, long, null],
  lockless .tee zero [int, int, null, int],
  (locking .splice wide
    [lateFd file, position, lateFd file, position, maxCount, int]).raising [sigpipe, sigxfsz],
  (locking .tee wide [lateFd file, lateFd file, maxCount, int]).raising [sigpipe]]

/-- Making, adjusting and closing descriptors. `flock` with unknown flags takes no lock. -/
def descriptors : List Signature := [
  (opening .open_ (opened 1) (ifCloexec 1) [cString, int, int]).raising [sigxfsz],
  (opening .creat (made .named O_WRONLY) no [cString, int]).raising [sigxfsz],
  (opening .openat (opened 2) (ifCloexec 2) [dirFd, cString, int, int]).raising [sigxfsz],
  (opening .openat2 (opened 2) (ifCloexec 2) [dirFd, cString, inSized 3, long]).raising [sigxfsz],
  (lockingAlone .close (cutWith [EINTR] zero) [fd any]).onFds (.closes 0 0),
  (lockingAlone .close_range (noWait zero)
    [int, int, flags CLOSE_RANGE_UNSHARE]).onFds (.closes 0 1),
  (locking .close_range (prompt zero)
    [int, int, flags (CLOSE_RANGE_UNSHARE + CLOSE_RANGE_CLOEXEC)]).onFds (.marks 0 1 yes),
  (lockingAlone .dup (prompt small) [fd entry]).onFds (.returns none copy no),
  (lockingAlone .dup2 (prompt (same 1)) [fd entry, int]).onFds (.replaces 1 no),
  (lockingAlone .dup3 (prompt (same 1)) [lateFd entry, int, int]).onFds (.replaces 1 (ifCloexec 2)),
  making .pidfd_getfd taken yes [lateFd file, int, int],
  (lockingAlone .pipe (prompt zero) [outStruct 8]).onFds (.fills 0 2 pipeEnds no),
  (lockingAlone .pipe2 (prompt zero) [outStruct 8, int]).onFds (.fills 0 2 pipeEnds (ifCloexec 1)),
  making .eventfd (made .eventfd O_RDWR) no [int],
  making .eventfd2 (made .eventfd O_RDWR) (ifCloexec 1) [int, int],
  making .memfd_create (made .memfd O_RDWR) (ifFlag 1 MFD_CLOEXEC)
    [cString, flags (MFD_CLOEXEC + MFD_ALLOW_SEALING + MFD_NOEXEC_SEAL + MFD_EXEC)],
  (locking .lseek wide [fd seekable, long, checked (range 0 SEEK_MAX) int]).onFds .uses,
  locking .flock zero [lateFd file, flags 15],
  lockless .flock zero [int, int]]

/-- Flushing files, their size, and advice on caching them. -/
def storage : List Signature := [
  locking .fsync zero [fd file],
  locking .fdatasync zero [fd file],
  lockless .msync zero [long, null, int],
  locking .msync zero [long, long, int],
  locking .sync zero [],
  locking .syncfs zero [fd file],
  locking .sync_file_range zero [fd file, long, long, int],
  mayGrowFile .ftruncate zero [lateFd writable, long],
  mayGrowFile .fallocate zero [fd file, int, long, long],
  locking .fadvise64 zero [fd file, long, long, int],
  locking .readahead zero [fd file, long, long]]

/-- Locks and leases, which file systems serve, and the owner, which may be negative. -/
def fileLocks : List Signature := [
  locking .fcntl zero [fd file, const F_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLKW, inStruct 32],
  locking .fcntl wide [fd file, const F_GETOWN],
  locking .fcntl zero [fd file, const F_OFD_GETLK, inout (fixed 32)],
  locking .fcntl zero [fd file, const F_OFD_SETLK, inStruct 32],
  locking .fcntl zero [fd file, const F_OFD_SETLKW, inStruct 32],
  locking .fcntl zero [fd file, const F_SETLEASE, int]]

/-- One row for each other command that Linux has, then rows for numbers that use no memory. -/
def fcntls : List Signature := prompts [
  (lockingAlone .fcntl (atLeast 2)
    [fd entry, const F_DUPFD, int]).onFds (.returns (some 2) copy no),
  (locking .fcntl (failsWith [EBADF] (passing (bits FD_CLOEXEC)))
    [fd entry, const F_GETFD]).onFds .getsMark,
  (locking .fcntl (failsWith [EBADF] zero) [fd entry, const F_SETFD, int]).onFds
    (.marks 0 0 (ifFlag 2 FD_CLOEXEC)),
  (locking .fcntl unsigned [fd entry, const F_GETFL]).onFds .getsAccess,
  locking .fcntl zero [fd file, const F_SETFL, int],
  locking .fcntl zero [fd file, const F_SETOWN, int],
  locking .fcntl zero [fd file, const F_SETSIG, int],
  locking .fcntl small [fd file, const F_GETSIG],
  locking .fcntl zero [fd file, const F_SETOWN_EX, inStruct 8],
  locking .fcntl zero [fd file, const F_GETOWN_EX, outStruct 8],
  locking .fcntl zero [fd file, const F_GETOWNER_UIDS, outStruct 8],
  locking .fcntl small [fd file, const F_GETLEASE],
  locking .fcntl zero [fd file, const F_NOTIFY, int],
  locking .fcntl small [fd entry, const F_CREATED_QUERY],
  (lockingAlone .fcntl (atLeast 2)
    [fd entry, const F_DUPFD_CLOEXEC, int]).onFds (.returns (some 2) copy yes),
  locking .fcntl small [fd entry, const F_DUPFD_QUERY, lateFd entry],
  locking .fcntl unsigned [fd file, const F_SETPIPE_SZ, int],
  locking .fcntl unsigned [fd file, const F_GETPIPE_SZ],
  locking .fcntl zero [fd file, const F_ADD_SEALS, int],
  locking .fcntl small [fd file, const F_GET_SEALS],
  locking .fcntl zero [fd file, const F_GET_RW_HINT, outStruct 8],
  locking .fcntl zero [fd file, const F_SET_RW_HINT, inStruct 8],
  locking .fcntl zero [fd file, const F_CANCELLK],
  locking .fcntl zero [fd file, const F_GET_FILE_RW_HINT],
  locking .fcntl zero [fd file, const F_SET_FILE_RW_HINT],
  locking .fcntl zero [fd file, flags (F_SETLEASE - 1)]]

/-- `ioctl` on terminals. `FIONREAD` and `TIOCOUTQ` also serve other descriptors. -/
def terminalIoctls : List Signature := [
  locking .ioctl zero [fd file, const TCGETS, outStruct 36],
  locking .ioctl zero [fd file, const TCSETS, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSW, inStruct 36],
  locking .ioctl zero [fd file, const TCSETSF, inStruct 36],
  locking .ioctl small [fd file, const TCSBRK, long],
  locking .ioctl small [fd file, const TCSBRKP, long],
  locking .ioctl small [fd file, const TIOCSBRK],
  locking .ioctl small [fd file, const TIOCCBRK],
  locking .ioctl zero [fd file, const TCXONC, long],
  locking .ioctl zero [fd file, const TCFLSH, long],
  locking .ioctl zero [fd file, const TCGETS2, outStruct 44],
  locking .ioctl zero [fd file, const TCSETS2, inStruct 44],
  locking .ioctl zero [fd file, const TCSETSW2, inStruct 44],
  locking .ioctl zero [fd file, const TCSETSF2, inStruct 44],
  locking .ioctl zero [fd file, const TIOCGPGRP, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSPGRP, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGSID, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSCTTY, int],
  locking .ioctl zero [fd file, const TIOCNOTTY],
  locking .ioctl zero [fd file, const TIOCVHANGUP],
  locking .ioctl zero [fd file, const TIOCGETD, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGDEV, outStruct 4],
  locking .ioctl zero [fd file, const TIOCEXCL],
  locking .ioctl zero [fd file, const TIOCNXCL],
  locking .ioctl zero [fd file, const TIOCPKT, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGEXCL, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGPKT, outStruct 4],
  locking .ioctl zero [fd file, const TIOCGPTLCK, outStruct 4],
  locking .ioctl zero [fd file, const VT_OPENQRY, outStruct 4],
  locking .ioctl zero [fd file, const VT_GETMODE, outStruct 8],
  locking .ioctl zero [fd file, const VT_ACTIVATE, long],
  locking .ioctl zero [fd file, const VT_WAITACTIVE, long],
  locking .ioctl zero [fd file, const VT_DISALLOCATE, long],
  locking .ioctl zero [fd file, const KDGETMODE, outStruct 4],
  locking .ioctl zero [fd file, const KDSETMODE, long],
  locking .ioctl zero [fd file, const KDSKBMODE, int],
  locking .ioctl zero [fd file, const VT_GETSTATE, outPartial 6],
  locking .ioctl zero [fd file, const KDGKBTYPE, outStruct 1],
  locking .ioctl zero [fd file, const KDGKBMODE, outStruct 4],
  locking .ioctl zero [fd file, const KDGKBLED, outStruct 1],
  locking .ioctl zero [fd file, const TIOCGLCKTRMIOS, outStruct 36],
  locking .ioctl zero [fd file, const TIOCSLCKTRMIOS, inStruct 36],
  locking .ioctl zero [fd file, const TIOCGWINSZ, outStruct 8],
  locking .ioctl zero [fd file, const TIOCSWINSZ, inStruct 8],
  locking .ioctl zero [fd file, const TIOCGPTN, outStruct 4],
  locking .ioctl zero [fd file, const TIOCSPTLCK, inStruct 4],
  opening .ioctl (opened 2) (ifCloexec 2) [fd file, const TIOCGPTPEER, int],
  locking .ioctl zero [fd file, const FIONREAD, outStruct 4],
  locking .ioctl zero [fd file, const TIOCOUTQ, outStruct 4],
  locking .ioctl zero [fd file, const TIOCMGET, outStruct 4],
  locking .ioctl zero [fd file, const TIOCMBIS, inStruct 4],
  locking .ioctl zero [fd file, const TIOCMBIC, inStruct 4],
  locking .ioctl zero [fd file, const TIOCMSET, inStruct 4],
  locking .ioctl zero [fd file, const TIOCGSERIAL, outStruct 72],
  locking .ioctl zero [fd file, const TIOCGICOUNT, outStruct 80]]

/-- `ioctl` on files and other descriptors. The size of the buffer of `FS_IOC_FIEMAP` is added as a
fourth argument. -/
def fileIoctls : List Signature := [
  locking .ioctl zero [fd file, const FIONBIO, inStruct 4],
  locking .ioctl zero [fd file, const FIOASYNC, inStruct 4],
  (locking .ioctl zero [fd file, const FIONCLEX]).onFds (.marks 0 0 no),
  (locking .ioctl zero [fd file, const FIOCLEX]).onFds (.marks 0 0 yes),
  mayGrowFile .ioctl zero [fd file, const FICLONE, lateFd file],
  mayGrowFile .ioctl zero [fd file, const FICLONERANGE, inStruct 32],
  locking .ioctl zero [fd file, const FS_IOC_GETFLAGS, outPartial 4],
  locking .ioctl zero [fd file, const FS_IOC_GETVERSION, outPartial 8],
  locking .ioctl zero [fd file, const FS_IOC_FSGETXATTR, outStruct 28],
  locking .ioctl small [fd file, const FS_IOC_FIEMAP, inout (items 3 1), long],
  mayGrowFile .ioctl zero [fd file, const FS_IOC_SETFLAGS, inStruct 4],
  mayGrowFile .ioctl zero [fd file, const FS_IOC_FSSETXATTR, inStruct 28],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_64, inout (fixed 64)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_72, inout (fixed 72)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_80, inout (fixed 80)],
  locking .ioctl zero [fd file, const PIDFD_GET_INFO_88, inout (fixed 88)],
  locking .ioctl zero [fd file, const PROCMAP_QUERY, inout (fixed 104)],
  locking .ioctl zero [fd file, const FIGETBSZ, outStruct 4],
  locking .ioctl zero [fd file, const FIOQSIZE, outStruct 8],
  locking .ioctl zero [fd file, const FS_IOC_GETFSUUID, outStruct 17],
  locking .ioctl zero [fd file, const FS_IOC_GETFSSYSFSPATH, outStruct 129],
  locking .ioctl zero [fd file, const FS_IOC_GETFSLABEL, outPartial 256],
  locking .ioctl zero [fd file, const F2FS_IOC_GET_FEATURES, outStruct 4]]

/-- `ioctl` on disks and on the source of random bytes. -/
def deviceIoctls : List Signature := [
  locking .ioctl zero [fd file, const BLKSSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETSIZE64, outStruct 8],
  locking .ioctl zero [fd file, const BLKROGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETSIZE, outStruct 8],
  locking .ioctl zero [fd file, const BLKPBSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKDISCARDZEROES, outStruct 4],
  locking .ioctl zero [fd file, const BLKIOMIN, outStruct 4],
  locking .ioctl zero [fd file, const BLKIOOPT, outStruct 4],
  locking .ioctl zero [fd file, const BLKALIGNOFF, outStruct 4],
  locking .ioctl zero [fd file, const BLKROTATIONAL, outStruct 2],
  locking .ioctl zero [fd file, const BLKBSZGET, outStruct 4],
  locking .ioctl zero [fd file, const BLKGETDISKSEQ, outStruct 8],
  locking .ioctl zero [fd file, const BLKGETZONESZ, outStruct 4],
  locking .ioctl zero [fd file, const BLKDISCARD, inStruct 16],
  locking .ioctl zero [fd file, const BLKFLSBUF],
  locking .ioctl zero [fd file, const BLKRRPART],
  locking .ioctl zero [fd file, const HDIO_GETGEO, outStruct 16],
  locking .ioctl small [fd file, const CDROM_GET_CAPABILITY],
  locking .ioctl zero [fd file, const CDROM_LAST_WRITTEN, outStruct 8],
  locking .ioctl zero [fd file, const FDGETFDCSTAT, outStruct 40],
  locking .ioctl zero [fd file, const FDGETPRM, outStruct 32],
  locking .ioctl zero [fd file, const FDFLUSH],
  locking .ioctl zero [fd file, const RNDGETENTCNT, outStruct 4]]

/-- Asking about files. The model adds the size of a handle as a sixth argument, and that of a
question about mounts as a fifth. Rows for `getxattrat` and `setxattrat` end with the parts of
the header. -/
def queries : List Signature := [
  locking .stat zero [cString, outStruct 144],
  (locking .fstat zero [fd any, outStruct 144]).onFds .uses,
  locking .lstat zero [cString, outStruct 144],
  locking .newfstatat zero [dirFd, optional cString, outStruct 144, int],
  locking .statx zero [dirFd, optional cString, int, int, outStruct 256],
  locking .statfs zero [cString, outStruct 120],
  locking .fstatfs zero [fd any, outStruct 120],
  locking .statmount zero [inSized 4, outPartialSized 2, long, int, long],
  locking .listmount wide [inSized 4, outCounted 2 8, long, int, long],
  locking .file_getattr zero [dirFd, optional cString, outPartialSized 3, long, int],
  locking .cachestat (prompt zero) [fd file, inStruct 16, outStruct 40, int],
  locking .access zero [cString, int],
  locking .faccessat zero [dirFd, cString, int],
  locking .faccessat2 zero [dirFd, cString, int, int],
  locking .readlink wide [cString, outCounted 2 1, int],
  locking .readlinkat wide [dirFd, cString, outCounted 3 1, int],
  locking .getxattr wide [cString, cString, outOrCount 3 1, long],
  locking .lgetxattr wide [cString, cString, outOrCount 3 1, long],
  locking .fgetxattr wide [dirFd, cString, outOrCount 3 1, long],
  locking .getxattrat wide [dirFd, optional cString, int, cString, outOrCount 5 1, int, const 0],
  locking .listxattr wide [cString, outOrCount 2 1, long],
  locking .llistxattr wide [cString, outOrCount 2 1, long],
  locking .flistxattr wide [fd file, outOrCount 2 1, long],
  locking .listxattrat wide [dirFd, optional cString, int, outOrCount 4 1, long],
  locking .name_to_handle_at zero
    [dirFd, cString, inout (items 5 1), outPartial 4, flagsBut AT_HANDLE_MNT_ID_UNIQUE, long],
  locking .name_to_handle_at zero [dirFd, cString, inout (items 5 1), outPartial 8, int, long],
  lockless .getcwd (prompt (passing (range 2 PATH_MAX))) [outShaped 1 .string, long]]

/-- Quotas of users, groups and projects. A new one may be read after a wait. -/
def quotas : List Signature := (List.range MAXQUOTAS).flatMap fun kind => [
  locking .quotactl zero [const (Q_GETQUOTA * 256 + kind), cString, int, outStruct 72],
  locking .quotactl zero [const (Q_SETQUOTA * 256 + kind), cString, int, inout (fixed 72)],
  locking .quotactl_fd zero [fd any, const (Q_GETQUOTA * 256 + kind), int, outStruct 72],
  locking .quotactl_fd zero [fd any, const (Q_SETQUOTA * 256 + kind), int, inout (fixed 72)]]

/-- Changing directories and file attributes. -/
def changes : List Signature := [
  locking .chdir zero [cString],
  locking .fchdir zero [int],
  locking .chroot zero [cString],
  locking .umask (infallible (passing (bits S_IRWXUGO))) [int],
  mayGrowFile .truncate zero [cString, long],
  mayGrowFile .rename zero [cString, cString],
  mayGrowFile .renameat zero [dirFd, cString, dirFd, cString],
  mayGrowFile .renameat2 zero [dirFd, cString, dirFd, cString, int],
  locking .mkdir zero [cString, int],
  locking .mkdirat zero [dirFd, cString, int],
  mayGrowFile .mknod zero [cString, int, int],
  mayGrowFile .mknodat zero [dirFd, cString, int, int],
  locking .rmdir zero [cString],
  mayGrowFile .unlink zero [cString],
  mayGrowFile .unlinkat zero [dirFd, cString, int],
  mayGrowFile .link zero [cString, cString],
  mayGrowFile .linkat zero [dirFd, cString, dirFd, cString, int],
  locking .symlink zero [cString, cString],
  locking .symlinkat zero [cString, dirFd, cString],
  mayGrowFile .chmod zero [cString, int],
  mayGrowFile .fchmod zero [fd file, int],
  mayGrowFile .fchmodat zero [dirFd, cString, int],
  mayGrowFile .fchmodat2 zero [dirFd, cString, int, int],
  mayGrowFile .chown zero [cString, int, int],
  mayGrowFile .fchown zero [fd file, int, int],
  mayGrowFile .lchown zero [cString, int, int],
  mayGrowFile .fchownat zero [dirFd, cString, int, int, int],
  mayGrowFile .utime zero [cString, optional (inStruct 16)],
  mayGrowFile .utimes zero [cString, optional (inStruct 32)],
  mayGrowFile .futimesat zero [dirFd, optional cString, optional (inStruct 32)],
  mayGrowFile .setxattr zero [cString, cString, inSized 3, long, int],
  mayGrowFile .lsetxattr zero [cString, cString, inSized 3, long, int],
  mayGrowFile .fsetxattr zero [dirFd, cString, inSized 3, long, int],
  mayGrowFile .setxattrat zero [dirFd, optional cString, int, cString, inSized 5, int, int],
  mayGrowFile .removexattr zero [cString, cString],
  mayGrowFile .lremovexattr zero [cString, cString],
  mayGrowFile .fremovexattr zero [lateFd file, cString],
  mayGrowFile .removexattrat zero [dirFd, optional cString, int, cString],
  mayGrowFile .file_setattr zero [dirFd, optional cString, inSized 3, long, int],
  (lockless .utimensat zero [int, perhaps cString, optional (inStruct 32), int]).raising [sigxfsz]]

/-- Descriptors for events. -/
def events : List Signature := [
  making .epoll_create1 (made .epoll O_RDWR) (ifCloexec 0) [int],
  making .epoll_create (made .epoll O_RDWR) no [int],
  (locking .epoll_ctl (prompt zero) [fd file, const EPOLL_CTL_DEL, fd file]).onFds .uses,
  (locking .epoll_ctl (prompt zero) [fd file, int, fd file, inStruct 12]).onFds .uses,
  (locking .epoll_wait (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int]).onFds .uses,
  (locking .epoll_pwait (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, int, null]).onFds .uses,
  (locking .epoll_pwait2 (cutWith [EINTR] (failsWith [EBADF, EINVAL] wide))
    [fd (ofKind .epoll), outCounted 2 12, eventCount, optional (checked timespec (inStruct 16)),
     null]).onFds .uses,
  making .inotify_init (made .inotify O_RDONLY) no [],
  making .inotify_init1 (made .inotify O_RDONLY) (ifCloexec 0) [int],
  locking .inotify_add_watch small [lateFd file, cString, int],
  locking .inotify_rm_watch (prompt zero) [fd file, int],
  making .signalfd (made .signalfd O_RDWR) no [const 0xFFFFFFFF, inStruct 8, long],
  (locking .signalfd (prompt (same 0)) [lateFd (ofKind .signalfd), inStruct 8, long]).onFds .uses,
  making .signalfd4 (made .signalfd O_RDWR) (ifCloexec 3) [const 0xFFFFFFFF, inStruct 8, long, int],
  (locking .signalfd4 (prompt (same 0))
    [lateFd (ofKind .signalfd), inStruct 8, long, int]).onFds .uses,
  making .timerfd_create (made .timerfd O_RDWR) (ifCloexec 1) [int, int],
  (locking .timerfd_settime (prompt zero)
    [lateFd (ofKind .timerfd), int, inStruct 32, optional (outChecked 32 itimerspec)]).onFds .uses,
  (locking .timerfd_gettime (prompt zero)
    [fd (ofKind .timerfd), outChecked 32 itimerspec]).onFds .uses]

/-- Mounting. The row for `mount` holds if its options are text. -/
def mounts : List Signature := [
  locking .mount small [optional cString, cString, optional cString, long, optional cString],
  locking .umount2 zero [cString, int],
  locking .pivot_root zero [cString, cString],
  opening .open_tree other (ifCloexec 2) [dirFd, cString, int],
  opening .open_tree_attr other (ifCloexec 2) [dirFd, cString, int, inSized 4, long],
  locking .move_mount zero [dirFd, optional cString, dirFd, optional cString, int],
  lockless .mount_setattr zero [int, perhaps cString, int, inSized 4, long],
  opening .fsopen other (ifFlag 1 FSOPEN_CLOEXEC) [cString, int],
  opening .fspick other (ifFlag 2 FSOPEN_CLOEXEC) [dirFd, cString, int],
  locking .fsconfig small [lateFd file, const FSCONFIG_SET_BINARY, cString, inSized 4, int],
  locking .fsconfig small [lateFd file, int, optional cString, optional cString, int],
  opening .fsmount other (ifFlag 1 FSOPEN_CLOEXEC) [lateFd file, int, int]]

/-! ## Sockets -/

/-- Asking about a network interface, and changing it. -/
def interfaces : List Signature :=
  [SIOCGIFNAME, SIOCGIFFLAGS, SIOCGIFADDR, SIOCGIFDSTADDR, SIOCGIFBRDADDR, SIOCGIFNETMASK,
   SIOCGIFMETRIC, SIOCGIFMTU, SIOCGIFHWADDR, SIOCGIFINDEX, SIOCGIFTXQLEN, SIOCGIFMAP,
   SIOCGMIIPHY, SIOCSIFNAME].map
    (fun command => locking .ioctl zero [fd file, const command, inout (fixed 40)])
  ++ [SIOCSIFFLAGS, SIOCSIFADDR, SIOCSIFDSTADDR, SIOCSIFBRDADDR, SIOCSIFNETMASK, SIOCSIFMTU,
      SIOCSIFHWADDR, SIOCSIFTXQLEN].map
    fun command => locking .ioctl small [fd file, const command, inStruct 40]

/-- All flags below `MSG_CMSG_COMPAT`, but those that change what is read, written or returned. -/
def sendFlags : Param := flags (MSG_CMSG_COMPAT - 1 - MSG_PROBE - MSG_ZEROCOPY)

def recvFlagBits : Nat := MSG_CMSG_COMPAT - 1 - MSG_OOB - MSG_TRUNC - MSG_SOCK_DEVMEM

def recvFlags : Param := flags recvFlagBits

/-- The result may count bytes that are dropped. -/
def recvTruncFlags : Param := flags (recvFlagBits + MSG_OOB + MSG_TRUNC)

/-- Rows that receive an address hold if nothing else can overwrite its length. Rows for messages
have the parts of the header as arguments: data, address, control data, and what is written back.
In a batch the number done follows, then the time left. Rows for `ioctl` have the buffer that the
request names, the request and perhaps a size. The row for a filter has its instructions and their
number. -/
def sockets : List Signature := [
  opening .socket (made .socket O_RDWR) (ifCloexec 1) [int, int, int],
  (lockingAlone .socketpair zero
    [int, int, int, outEvenOnError 8]).onFds (.fills 3 2 (made .socket O_RDWR) (ifCloexec 1)),
  locking .bind zero [socketFd, inSized 2, int],
  locking .listen zero [socketFd, int],
  opening .accept (made .socket O_RDWR) no [fd file, null],
  opening .accept (made .socket O_RDWR) no [fd file, outSizedBy 2, socklen],
  opening .accept4 (made .socket O_RDWR) (ifCloexec 3) [fd file, null, long, int],
  opening .accept4 (made .socket O_RDWR) (ifCloexec 3) [fd file, outSizedBy 2, socklen, int],
  locking .connect zero [fd file, inSized 2, int],
  locking .shutdown zero [socketFd, int],
  locking .getsockname (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .getpeername (prompt zero) [socketFd, outSizedBy 2, socklen],
  locking .ioctl zero [fd file, const SIOCATMARK, outStruct 4],
  locking .ioctl zero [fd file, const SIOCOUTQNSD, outStruct 4],
  locking .ioctl zero [fd file, const SIOCGSTAMP, outTime (10 ^ 6)],
  locking .ioctl zero [fd file, const SIOCGSTAMPNS, outTime (10 ^ 9)],
  locking .ioctl zero [fd file, const SIOCSARP, inStruct 68],
  locking .ioctl zero [fd file, const SIOCDARP, inStruct 68],
  locking .ioctl zero [fd file, const SIOCGARP, inout (fixed 68)],
  locking .ioctl zero [fd file, const SIOCGIWNAME, inout (fixed 32)],
  locking .ioctl zero [fd file, const SIOCGIFCONF, outSizedBy 3, socklen],
  locking .ioctl zero [fd file, const SIOCETHTOOL, inout (items 4 1), inout (fixed 40), long],
  (locking .sendto wide
    [socketFd, inCounted 2, long, sendFlags, inSized 5, int]).raising
    [sigpipeUnlessQuiet],
  locking .recvfrom wide [socketFd, outReceived 2, long, recvFlags, null],
  locking .recvfrom wide [socketFd, outReceived 2, long, recvFlags, outSizedBy 5, socklen],
  locking .recvfrom wide [socketFd, outPartialSized 2, long, recvTruncFlags, null],
  locking .recvfrom wide [socketFd, outPartialSized 2, long, recvTruncFlags, outSizedBy 5, socklen],
  (locking .sendmsg wide
    [socketFd, inIovec 2, iovcnt 1, sendFlags, inSized 5, int, inSized 7, long]).raising
    [sigpipeUnlessQuiet],
  (locking .sendmmsg wide
    [int, inIovec 2, iovcnt 1, sendFlags, inSized 5, int, inSized 7, long, long]).raising
    [sigpipeUnlessQuiet],
  (locking .recvmsg wide
    [socketFd, outIovec 2, iovcnt 1, recvFlags, outSizedBy 5, optional socklen, outPartialSized 7,
     long, outStruct 8, outStruct 4]).onFds (.receives 6),
  (locking .recvmsg wide
    [socketFd, outIovecPartial 2, iovcnt 1, recvTruncFlags, outSizedBy 5, optional socklen,
     outPartialSized 7, long, outStruct 8, outStruct 4]).onFds (.receives 6),
  (locking .recvmmsg wide
    [int, outIovec 2, iovcnt 1, recvFlags, outSizedBy 5, optional socklen, outPartialSized 7, long,
     optional (outStruct 8), optional (outStruct 4), long, optional (inout (fixed 16))]).onFds
    (.receives 6),
  (locking .recvmmsg wide
    [int, outIovecPartial 2, iovcnt 1, flags (recvFlagBits + MSG_TRUNC), outSizedBy 5,
     optional socklen, outPartialSized 7, long, optional (outStruct 8), optional (outStruct 4),
     long, optional (inout (fixed 16))]).onFds (.receives 6),
  (lockingAlone .getsockopt zero
    [socketFd, const SOL_SOCKET, const SO_PEERPIDFD, outSizedBy 4, perhaps socklen]).onFds
    (.fills 3 1 (made .pidfd O_RDWR) yes),
  locking .setsockopt zero
    [socketFd, const SOL_SOCKET, const SO_PEERPIDFD, perhaps (inSized 4), int],
  locking .setsockopt zero
    [socketFd, const SOL_SOCKET, const SO_ATTACH_FILTER, perhaps (inArray (items 5 8)), const 16,
     long]]

def upTo (last : Nat) (except : List Nat) : List Param :=
  ((List.range (last + 1)).filter (!except.contains ·)).map const

/-- The options at each level whose value is plain bytes that go one way. -/
def socketOptions : List (Nat × List Param) := [
  (SOL_SOCKET, upTo SO_INQ
    [SO_ATTACH_FILTER, SO_ATTACH_REUSEPORT_CBPF, SO_PEERPIDFD, SO_DEVMEM_DONTNEED]),
  (SOL_IP, const SO_ORIGINAL_DST :: upTo IP_PROTOCOL [IP_MSFILTER, MCAST_MSFILTER]),
  (SOL_IPV6, upTo SO_ORIGINAL_DST [IPV6_FLOWLABEL_MGR, MCAST_MSFILTER, IP6T_SO_GET_INFO,
    IP6T_SO_GET_ENTRIES, IP6T_SO_GET_REVISION_MATCH, IP6T_SO_GET_REVISION_TARGET]),
  (SOL_TCP, upTo TCP_DELACK_MAX_US
    [TCP_REPAIR, TCP_REPAIR_OPTIONS, TCP_ZEROCOPY_RECEIVE, TCP_AO_INFO, TCP_AO_GET_KEYS]),
  (SOL_PACKET, upTo PACKET_VNET_HDR_SZ
    [PACKET_RX_RING, PACKET_HDRLEN, PACKET_TX_RING, PACKET_FANOUT_DATA]),
  (SOL_MPTCP, [const MPTCP_INFO]), (SOL_UDP, [int]), (SOL_UDPLITE, [int]), (SOL_RAW, [int]),
  (SOL_ICMPV6, [int]), (SOL_NETLINK, [int]), (AF_VSOCK, [int])]

def options : List Signature := socketOptions.flatMap fun x => x.2.flatMap fun option => [
  locking .setsockopt zero [socketFd, const x.1, option, perhaps (inSized 4), int],
  locking .getsockopt zero [socketFd, const x.1, option, outSizedBy 4, perhaps socklen]]

/-! ## Processes, communication between them and the system -/

/-- Timers that send signals. The model adds the size of the event as a fourth argument. -/
def timers : List Signature := [
  locking .alarm (infallible unsigned) [int],
  locking .setitimer (prompt zero) [int, optional (inStruct 32), optional (outTimes (10 ^ 6))],
  lockless .getitimer (prompt zero) [int, outTimes (10 ^ 6)],
  locking .timer_create (prompt zero) [int, optional (inSized 3), outEvenOnError 4, long],
  locking .timer_settime (prompt zero) [int, int, inStruct 32, optional (outTimes (10 ^ 9))],
  lockless .timer_gettime (prompt zero) [int, outTimes (10 ^ 9)],
  lockless .timer_getoverrun (prompt small) [int],
  locking .timer_delete (prompt zero) [int]]

/-- Without `WNOHANG`. -/
def hangs : Param := flagsBut WNOHANG.toNat

/-- Time and waiting. Clocks 0 to 7 always exist. The world is not shown signal masks. The first two
rows for `select` are the model's question how many descriptors Linux looks at. The model sets the
sixth argument itself. `Linux/Wait` says more of waits for children. -/
def waits : List Signature := [
  lockless .clock_gettime (infallible zero) [flags 7, outTime (10 ^ 9)],
  lockless .clock_gettime (noWait zero) [int, outTime (10 ^ 9)],
  lockless .clock_getres (infallible zero) [flags 7, optional (outChecked 16 timespec)],
  lockless .clock_getres (noWait zero) [int, optional (outChecked 16 timespec)],
  lockless .clock_settime (prompt zero) [int, inStruct 16],
  lockless .settimeofday (prompt zero) [optional (inStruct 16), optional (inStruct 8)],
  lockless .clock_adjtime (prompt small) [int, inout (fixed 208)],
  lockless .adjtimex (prompt small) [inout (fixed 208)],
  lockless .gettimeofday (infallible zero) [null, optional (outStruct 8)],
  lockless .gettimeofday (infallible zero) [outTime (10 ^ 6), optional (outStruct 8)],
  lockless .time (infallible wide) [optional (outStruct 8)],
  lockless .prctl wide [const PR_GET_TIMERSLACK],
  lockless .nanosleep (cutWith [ERESTART_RESTARTBLOCK] (failsWith [] zero))
    [sleepTime, outPartial 16],
  lockless .clock_nanosleep (cutWith [ERESTART_RESTARTBLOCK] (failsWith [] zero))
    [flags CLOCK_MONOTONIC, relative, sleepTime, outPartial 16],
  lockless .clock_nanosleep (cutWith [ERESTARTNOHAND] (failsWith [] zero))
    [flags CLOCK_MONOTONIC, int, sleepTime, outPartial 16],
  lockless .clock_nanosleep
    (cutWith [ERESTART_RESTARTBLOCK] (failsWith [EPERM, ESRCH, EINVAL, EOPNOTSUPP] zero))
    [int, relative, sleepTime, outPartial 16],
  lockless .clock_nanosleep
    (cutWith [ERESTARTNOHAND] (failsWith [EPERM, ESRCH, EINVAL, EOPNOTSUPP] zero))
    [int, int, sleepTime, outPartial 16],
  lockless .poll (cutWith [ERESTART_RESTARTBLOCK] (failsWith [ENOMEM, EINVAL] small))
    [pollfds 1, int, int],
  lockless .ppoll (cutWith [ERESTARTNOHAND] (failsWith [ENOMEM, EINVAL] small))
    [pollfds 1, int, optional (inout (fixed 16)), null],
  lockless .ppoll (cutWith [ERESTARTNOHAND, EINTR] (failsWith [ENOMEM, EINVAL] small))
    [pollfds 1, int, inStruct 16, const 2],
  lockless .select (noWait small)
    [maxCount, null, null, null, optional (inout (fixed 16)), const 1],
  lockless .select (noWait small) [maxCount, null, null, null, inStruct 16, const 3],
  (lockless .select (cutWith [ERESTARTNOHAND, EINTR] small)
    [int, fdSet 0, fdSet 0, fdSet 0, inStruct 16, const 2]).onFds .uses,
  (lockless .select (cutWith [ERESTARTNOHAND] small)
    [int, fdSet 0, fdSet 0, fdSet 0, optional (inout (fixed 16))]).onFds .uses,
  (lockless .pselect6 (cutWith [ERESTARTNOHAND] small)
    [int, fdSet 0, fdSet 0, fdSet 0, optional (inout (fixed 16)), null]).onFds .uses,
  (lockless .pselect6 (cutWith [ERESTARTNOHAND, EINTR] small)
    [int, fdSet 0, fdSet 0, fdSet 0, inStruct 16, const 2]).onFds .uses,
  (lockless .pidfd_open small
    [int, flags PIDFD_NONBLOCK]).onFds (.returns none (made .pidfd O_RDWR) yes),
  lockingAlone .wait4 small [int, outPartial 4, hangs, outPartial 144],
  lockingAlone .wait4 (noWait small) [int, outPartial 4, int, outPartial 144],
  lockingAlone .waitid zero [int, int, outPartial 28, hangs, outPartial 144],
  lockingAlone .waitid (noWait zero) [int, int, outPartial 28, int, outPartial 144]]

/-- Sending signals. Rows that queue one hold for the codes that `sigqueue` lets through. -/
def signals : List Signature := prompts [
  { locking .kill zero [int, int] with locks := .unlessProbe, raises := [sent] },
  { locking .tkill zero [int, int] with locks := .ifSent },
  { locking .tgkill zero [int, int, int] with locks := .ifSent },
  { locking .rt_sigqueueinfo zero [int, int, inStruct 48] with locks := .ifSent },
  { locking .rt_tgsigqueueinfo zero [int, int, int, inStruct 48] with locks := .ifSent },
  { locking .pidfd_send_signal zero
    [flags (2 ^ 31 - 1), int, null,
     flags (PIDFD_SIGNAL_THREAD_GROUP + PIDFD_SIGNAL_PROCESS_GROUP)] with
    locks := .unlessProbe, raises := [sent] },
  { locking .pidfd_send_signal zero
    [flags (2 ^ 31 - 1), int, inStruct 48,
     flags (PIDFD_SIGNAL_THREAD_GROUP + PIDFD_SIGNAL_PROCESS_GROUP)] with
    locks := .ifSent }]

/-- Who the process is and what it may do. The row for `capset` holds for known versions. The model
unpacks the header of a filter, and adds the size of the buffer of `lsm_get_self_attr` as a fifth
argument. -/
def identity : List Signature := prompts [
  lockless .getppid (infallible (passing processNumber)) [],
  lockless .getpgrp (infallible (passing processNumber)) [],
  lockless .getpgid (passing processNumber) [int],
  lockless .getsid (passing processNumber) [int],
  lockless .setpgid zero [int, int],
  lockless .setsid small [],
  lockless .vhangup zero [],
  lockless .getuid (infallible unsigned) [],
  lockless .getgid (infallible unsigned) [],
  lockless .geteuid (infallible unsigned) [],
  lockless .getegid (infallible unsigned) [],
  lockless .getresuid (infallible zero) [outEvenOnError 4, outEvenOnError 4, outStruct 4],
  lockless .getresgid (infallible zero) [outEvenOnError 4, outEvenOnError 4, outStruct 4],
  lockless .getgroups (passing (range 0 NGROUPS_MAX)) [int, outOrCount 0 4],
  lockless .setgroups zero [int, inArray (items 0 4)],
  lockless .setuid zero [int],
  lockless .setgid zero [int],
  lockless .setreuid zero [int, int],
  lockless .setregid zero [int, int],
  lockless .setresuid zero [int, int, int],
  lockless .setresgid zero [int, int, int],
  lockless .setfsuid (infallible unsigned) [int],
  lockless .setfsgid (infallible unsigned) [int],
  lockless .capget zero [inout (fixed 8), optional (inout (fixed 24))],
  lockless .capset zero [inStruct 8, inStruct 24],
  (lockless .landlock_create_ruleset small
    [inSized 1, long, const 0]).onFds (.returns none other yes),
  lockless .landlock_create_ruleset small [inSized 1, long, int],
  lockless .landlock_add_rule zero
    [lateFd file, const LANDLOCK_RULE_PATH_BENEATH, inStruct 12, int],
  lockless .landlock_add_rule zero [lateFd file, const LANDLOCK_RULE_NET_PORT, inStruct 16, int],
  lockless .landlock_restrict_self zero [int, flags 7],
  lockless .personality (infallible unsigned) [const 0xFFFFFFFF],
  lockless .personality (infallible unsigned)
    [flags (PER_LINUX32 + UNAME26 + ADDR_NO_RANDOMIZE + ADDR_COMPAT_LAYOUT)],
  lockless .seccomp zero [const SECCOMP_SET_MODE_STRICT, const 1],
  lockless .seccomp zero [const SECCOMP_SET_MODE_STRICT, const 0, null],
  lockless .seccomp zero [const SECCOMP_SET_MODE_FILTER, int, null],
  lockless .seccomp small [const SECCOMP_SET_MODE_FILTER,
    flags (SECCOMP_FILTER_FLAG_TSYNC + SECCOMP_FILTER_FLAG_LOG + SECCOMP_FILTER_FLAG_SPEC_ALLOW
      + SECCOMP_FILTER_FLAG_TSYNC_ESRCH), inArray (items 3 8), long],
  lockless .seccomp zero [const SECCOMP_GET_ACTION_AVAIL, int, inStruct 4],
  lockless .seccomp zero [const SECCOMP_GET_NOTIF_SIZES, int, outStruct 6],
  lockless .lsm_get_self_attr small
    [int, optional (inout (items 4 1)), socklen, flags LSM_FLAG_SINGLE, long],
  lockless .lsm_list_modules small [outSizedBy 1, socklen, int],
  lockless .kcmp small [int, int, const KCMP_FILE, int, int],
  lockless .kcmp small [int, int, const KCMP_VM]]

/-- Leaving, joining and asking about namespaces. -/
def namespaces : List Signature := [
  lockless .unshare zero [long],
  lockless .setns (noWait small) [fd file, const 0, const 1],
  locking .setns zero [int, int],
  opening .ioctl other yes [fd file, const NS_GET_USERNS],
  opening .ioctl other yes [fd file, const NS_GET_PARENT],
  locking .ioctl small [fd file, const NS_GET_NSTYPE],
  locking .ioctl zero [fd file, const NS_GET_OWNER_UID, outStruct 4],
  locking .ioctl zero [fd file, const NS_GET_MNTNS_ID, outStruct 8],
  locking .ioctl zero [fd file, const NS_GET_ID, outStruct 8],
  opening .ioctl other yes [fd file, const SIOCGSKNS],
  opening .ioctl other yes [fd file, const PIDFD_GET_CGROUP_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_IPC_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_MNT_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_NET_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_PID_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_PID_FOR_CHILDREN_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_TIME_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_TIME_FOR_CHILDREN_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_USER_NAMESPACE, long],
  opening .ioctl other yes [fd file, const PIDFD_GET_UTS_NAMESPACE, long]]

/-- One row per command. That for `PR_SET_MM` holds for options below `PR_SET_MM_AUXV`, which
`prctl` demands. -/
def prctls : List Signature := prompts [
  lockless .prctl zero [const PR_SET_PDEATHSIG, long],
  lockless .prctl zero [const PR_GET_PDEATHSIG, outStruct 4],
  lockless .prctl small [const PR_GET_DUMPABLE],
  lockless .prctl zero [const PR_SET_DUMPABLE, long],
  lockless .prctl small [const PR_GET_KEEPCAPS],
  lockless .prctl zero [const PR_SET_KEEPCAPS, long],
  lockless .prctl zero [const PR_GET_TIMING],
  lockless .prctl zero [const PR_SET_TIMING, long],
  lockless .prctl zero [const PR_SET_NAME, taskName],
  lockless .prctl zero [const PR_GET_NAME, outStrings 1 16],
  lockless .prctl small [const PR_GET_SECCOMP],
  lockless .prctl small [const PR_CAPBSET_READ, long],
  lockless .prctl zero [const PR_CAPBSET_DROP, long],
  lockless .prctl zero [const PR_GET_TSC, outStruct 4],
  lockless .prctl small [const PR_GET_SECUREBITS],
  lockless .prctl zero [const PR_SET_SECUREBITS, long],
  lockless .prctl zero [const PR_SET_TIMERSLACK, long],
  lockless .prctl zero [const PR_MCE_KILL, long, long, long, long],
  lockless .prctl small [const PR_MCE_KILL_GET, long, long, long, long],
  lockless .prctl zero [const PR_TASK_PERF_EVENTS_DISABLE],
  lockless .prctl zero [const PR_TASK_PERF_EVENTS_ENABLE],
  lockless .prctl zero [const PR_SET_MM, int, long, long, long],
  lockless .prctl zero [const PR_SET_CHILD_SUBREAPER, long],
  lockless .prctl zero [const PR_GET_CHILD_SUBREAPER, outStruct 4],
  lockless .prctl zero [const PR_SET_NO_NEW_PRIVS, long, long, long, long],
  lockless .prctl small [const PR_GET_NO_NEW_PRIVS, long, long, long, long],
  lockless .prctl zero [const PR_SET_THP_DISABLE, long, long, long, long],
  lockless .prctl small [const PR_GET_THP_DISABLE, long, long, long, long],
  lockless .prctl small [const PR_CAP_AMBIENT, long, long, long, long],
  lockless .prctl small [const PR_GET_SPECULATION_CTRL, long, long, long, long],
  lockless .prctl zero [const PR_SET_SPECULATION_CTRL, flags 1, long, long, long],
  lockless .prctl zero [const PR_SET_IO_FLUSHER, long, long, long, long],
  lockless .prctl small [const PR_GET_IO_FLUSHER, long, long, long, long],
  lockless .prctl zero [const PR_SCHED_CORE, const PR_SCHED_CORE_GET, long, long, outStruct 8],
  lockless .prctl small [const PR_GET_MDWE, long, long, long, long],
  lockless .prctl zero [const PR_SET_MDWE, long, long, long, long],
  lockless .prctl small [const PR_GET_MEMORY_MERGE, long, long, long, long],
  lockless .prctl small [const PR_GET_AUXV, outPartialSized 2, long, long, long],
  lockless .prctl zero [const PR_SET_VMA, long, long, long, optional cString],
  lockless .prctl zero [const PR_SET_PTRACER, long]]

/-- Priorities and processors. The model adds the size of the attributes, and the place where Linux
may write another size. -/
def scheduling : List Signature := prompts [
  lockless .getpriority small [int, int],
  lockless .setpriority zero [int, int, int],
  lockless .ioprio_get small [int, int],
  lockless .ioprio_set zero [int, int, int],
  lockless .sched_setparam zero [int, inStruct 4],
  lockless .sched_getparam zero [int, outStruct 4],
  lockless .sched_setscheduler zero [int, int, inStruct 4],
  lockless .sched_getscheduler small [int],
  lockless .sched_setattr zero [int, inSized 3, int, long, outPartial 4],
  lockless .sched_getattr zero [int, outPartialSized 2, int, int],
  lockless .sched_rr_get_interval zero [int, outChecked 16 timespec],
  lockless .sched_get_priority_max small [int],
  lockless .sched_get_priority_min small [int],
  lockless .sched_setaffinity zero [int, int, inSized 1],
  lockless .sched_getaffinity (passing (both (range 1 LONG_MAX) (multipleOf 8)))
    [int, int, outCounted 1 1],
  lockless .getcpu (infallible zero) [optional (outStruct 4), optional (outStruct 4)]]

/-- System V shared memory, NUMA policy and protection keys. -/
def memory : List Signature := prompts [
  locking .shmget small [int, long, flags (S_IRWXUGO + IPC_CREAT + IPC_EXCL + SHM_NORESERVE)],
  locking .shmctl zero [int, const IPC_RMID],
  locking .shmctl zero [int, const IPC_SET, inStruct 112],
  locking .shmctl zero [int, const IPC_STAT, outStruct 112],
  locking .shmctl small [int, const SHM_STAT, outStruct 112],
  locking .shmctl small [int, const SHM_STAT_ANY, outStruct 112],
  locking .shmctl small [int, const IPC_INFO, outStruct 72],
  locking .shmctl small [int, const SHM_INFO, outStruct 48],
  locking .shmctl zero [int, const SHM_LOCK],
  locking .shmctl zero [int, const SHM_UNLOCK],
  lockless .get_mempolicy zero
    [optional (outEvenOnError 4), perhaps (inout (nodes 2)), long, long, long],
  lockless .set_mempolicy zero [int, optional (inArray (nodes 2)), long],
  lockless .pkey_alloc small [long, long]]

/-- System V semaphores and message queues. The model adds the text that follows the type of a
message, or the size of all values of a set, as a last argument. The first row for `GETALL` asks
for the number of values, also for `SETALL`. -/
def systemV : List Signature := prompts [
  lockingAlone .semget small [int, int, int],
  lockingAlone .semop (cutWith [EINTR] zero) [int, inArray (items 2 6), int],
  lockingAlone .semtimedop (cutWith [EINTR] zero)
    [int, inArray (items 2 6), int, optional (inStruct 16)],
  lockingAlone .semctl zero [int, int, const IPC_RMID],
  lockingAlone .semctl zero [int, int, const IPC_SET, inStruct 104],
  lockingAlone .semctl zero [int, int, const IPC_STAT, outStruct 104],
  lockingAlone .semctl small [int, int, const SEM_STAT, outStruct 104],
  lockingAlone .semctl small [int, int, const SEM_STAT_ANY, outStruct 104],
  lockingAlone .semctl small [int, int, const IPC_INFO, outStruct 40],
  lockingAlone .semctl small [int, int, const SEM_INFO, outStruct 40],
  lockingAlone .semctl small [int, int, const GETPID],
  lockingAlone .semctl small [int, int, const GETVAL],
  lockingAlone .semctl small [int, int, const GETNCNT],
  lockingAlone .semctl small [int, int, const GETZCNT],
  lockingAlone .semctl zero [int, int, const SETVAL, int],
  lockless .semctl (noWait small) [int, int, const GETALL, null, null],
  lockingAlone .semctl zero [int, int, const GETALL, outPartialSized 4, long],
  lockingAlone .semctl zero [int, int, const SETALL, inSized 4, long],
  lockingAlone .msgget small [int, int],
  lockingAlone .msgsnd (cutWith [ERESTARTNOHAND] zero) [int, inStruct 8, long, int, inSized 2],
  lockingAlone .msgrcv (cutWith [ERESTARTNOHAND] wide)
    [int, outStruct 8, long, long, flags (IPC_NOWAIT + MSG_NOERROR + MSG_EXCEPT), outCounted 2 1],
  lockingAlone .msgctl zero [int, const IPC_RMID],
  lockingAlone .msgctl zero [int, const IPC_SET, inStruct 120],
  lockingAlone .msgctl zero [int, const IPC_STAT, outStruct 120],
  lockingAlone .msgctl small [int, const MSG_STAT, outStruct 120],
  lockingAlone .msgctl small [int, const MSG_STAT_ANY, outStruct 120],
  lockingAlone .msgctl small [int, const IPC_INFO, outStruct 32],
  lockingAlone .msgctl small [int, const MSG_INFO, outStruct 32]]

/-- POSIX message queues. The model adds the size of the event, and the bytes to send for it. -/
def messageQueues : List Signature := [
  (lockingAlone .mq_open small
    [cString, int, int, optional (inStruct 64)]).onFds (.returns none other yes),
  lockingAlone .mq_unlink zero [cString],
  lockingAlone .mq_timedsend (cutWith [ERESTARTSYS] zero)
    [lateFd file, inSized 2, long, int, optional (inStruct 16)],
  lockingAlone .mq_timedreceive (cutWith [ERESTARTSYS] wide)
    [lateFd file, outCounted 2 1, long, optional (outStruct 4), optional (inStruct 16)],
  lockingAlone .mq_notify (cutWith [ERESTARTSYS] zero)
    [lateFd file, optional (inSized 2), long, optional (inStruct 32)],
  lockingAlone .mq_getsetattr (prompt zero)
    [lateFd file, optional (inStruct 64), optional (outStruct 64)]]

/-- The system, use of resources, reading the 16 resource limits, and setting two of them. -/
def usage : List Signature := prompts [
  lockless .getrusage zero [int, outUsage],
  lockless .times (infallible wide) [optional (outStruct 32)],
  lockless .uname (infallible zero) [outStrings 6 65],
  lockless .sethostname zero [inSized 1, int],
  lockless .setdomainname zero [inSized 1, int],
  lockless .sysinfo (infallible zero) [outStruct 112],
  lockless .syslog small [const SYSLOG_ACTION_READ_ALL, outCounted 2 1, int],
  lockless .syslog wide [const SYSLOG_ACTION_SIZE_BUFFER],
  (lockless .getrlimit (infallible zero) [const RLIMIT_NOFILE, outStruct 16]).onFds (.getsLimit 1),
  lockless .getrlimit (infallible zero) [flags 15, outStruct 16],
  lockless .getrlimit zero [int, outStruct 16],
  (lockless .prlimit64 (infallible zero)
    [const 0, const RLIMIT_NOFILE, null, optional (outStruct 16)]).onFds (.getsLimit 3),
  lockless .prlimit64 (infallible zero) [const 0, flags 15, null, optional (outStruct 16)],
  lockless .prlimit64 zero [int, int, null, optional (outStruct 16)],
  lockless .prlimit64 zero [const 0, const RLIMIT_STACK, inStruct 16, optional (inout (fixed 16))],
  lockless .setrlimit zero [const RLIMIT_STACK, inStruct 16],
  (lockless .prlimit64 zero
    [const 0, const RLIMIT_NOFILE, inStruct 16, optional (outStruct 16)]).onFds .setsLimit,
  lockless .prlimit64 zero [int, const RLIMIT_NOFILE, inStruct 16, optional (outStruct 16)],
  (lockless .setrlimit zero [const RLIMIT_NOFILE, inStruct 16]).onFds .setsLimit]

/-- Setting the limits that `State` does not keep. -/
def limits : List Signature :=
  let kept := [RLIMIT_STACK, RLIMIT_NOFILE]
  ((List.range RLIM_NLIMITS).filter (!kept.contains ·)).flatMap fun resource => [
    lockless .prlimit64 (prompt zero) [int, const resource, inStruct 16, optional (outStruct 16)],
    lockless .setrlimit (prompt zero) [const resource, inStruct 16]]

/-- Keys and key rings. A large key is kept in a file. -/
def keys : List Signature := [
  (lockless .add_key small [cString, optional cString, inSized 3, long, int]).raising [sigxfsz],
  lockless .request_key small [cString, cString, optional cString, int],
  lockless .keyctl small [const KEYCTL_GET_KEYRING_ID, int, int],
  lockless .keyctl small [const KEYCTL_JOIN_SESSION_KEYRING, optional cString],
  (lockless .keyctl zero [const KEYCTL_UPDATE, int, inSized 3, long]).raising [sigxfsz],
  lockless .keyctl zero [const KEYCTL_REVOKE, int],
  lockless .keyctl zero [const KEYCTL_CHOWN, int, int, int],
  lockless .keyctl zero [const KEYCTL_SETPERM, int, int],
  lockless .keyctl small [const KEYCTL_DESCRIBE, int, outPartialSized 3, int],
  lockless .keyctl zero [const KEYCTL_CLEAR, int],
  lockless .keyctl zero [const KEYCTL_LINK, int, int],
  lockless .keyctl zero [const KEYCTL_UNLINK, int, int],
  lockless .keyctl small [const KEYCTL_SEARCH, int, cString, cString, int],
  lockless .keyctl small [const KEYCTL_READ, int, outPartialSized 3, long],
  lockless .keyctl zero [const KEYCTL_SET_TIMEOUT, int, int],
  lockless .keyctl zero [const KEYCTL_INVALIDATE, int],
  lockless .keyctl small [const KEYCTL_GET_PERSISTENT, int, int]]

end Rows
open Rows

/-- Every row: the calls that the model passes to the world. -/
def Signature.external : List Signature :=
  transfers ++ descriptors ++ storage ++ fileLocks ++ fcntls ++ terminalIoctls ++ fileIoctls
    ++ deviceIoctls ++ interfaces ++ queries ++ quotas ++ changes ++ events ++ timers ++ sockets
    ++ waits ++ signals ++ identity ++ namespaces ++ mounts ++ prctls ++ scheduling ++ memory
    ++ systemV ++ messageQueues ++ usage ++ limits ++ keys ++ options

/-- The first row that covers a call with these arguments. -/
def Signature.find (number : Sysno) (words : List U64) : Option Signature :=
  external.find? (·.accepts number words)

end X86.User.Linux
