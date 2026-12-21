uname -srm
grep -E 'processor|model name' /proc/cpuinfo
grep -m1 ^flags /proc/cpuinfo | fold -s
ls -l /dev/kvm
(for i in 0 1 2 3; do seq $i 300 | taskset -c $i sort -r | sha256sum >sum$i & done; wait)
cat sum?
grep -E 'CPU|ttyS0|LOC|RES|CAL' /proc/interrupts
poweroff -f
