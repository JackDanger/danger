Enter 'help' for a list of built-in commands.

~ # uname -srm
Linux 7.0.0 x86_64
~ # grep -E 'processor|model name' /proc/cpuinfo
processor	: 0
model name	: Lean model of Sapphire Rapids
processor	: 1
model name	: Lean model of Sapphire Rapids
processor	: 2
model name	: Lean model of Sapphire Rapids
processor	: 3
model name	: Lean model of Sapphire Rapids
~ # grep -m1 ^flags /proc/cpuinfo | fold -s
flags		: fpu de pse tsc msr pae cx8 apic sep pge cmov pat pse36 
clflush mmx fxsr sse sse2 syscall nx pdpe1gb rdtscp lm constant_tsc nopl 
xtopology nonstop_tsc cpuid tsc_known_freq pni pclmulqdq vmx ssse3 fma cx16 
pcid sse4_1 sse4_2 x2apic movbe popcnt tsc_deadline_timer aes xsave avx f16c 
rdrand lahf_lm abm tpr_shadow flexpriority ept vpid ept_ad fsgsbase bmi1 avx2 
smep bmi2 invpcid avx512f avx512dq rdseed adx smap avx512ifma clflushopt clwb 
avx512cd sha_ni avx512bw avx512vl xsaveopt xsavec xgetbv1 xsaves avx_vnni 
avx512_bf16 arat vnmi avx512vbmi umip pku avx512_vbmi2 gfni vaes vpclmulqdq 
avx512_vnni avx512_bitalg avx512_vpopcntdq rdpid movdiri movdir64b serialize 
ibt avx512_fp16
~ # ls -l /dev/kvm
crw-------    1 0        0          10, 232 Jan  1 01:01 /dev/kvm
~ # (for i in 0 1 2 3; do seq $i 300 | taskset -c $i sort -r | sha256sum >sum$i & done; wait)
~ # cat sum?
6e55eecc814b7b9e2efcff39e3a4355da9ee2bfe5ee9c17878edc2e510918bad  -
5a8a470c353b0dd1a8cc896cab1201052f212a096aea73d70c4aa9e9774ac98b  -
7d14c99c5fecb609077475754b7a4fc8469df6d00934db746a5ac0a7d0dfaf98  -
bf02c86769e6940e70aa5551ec6497df42309c9d518b339d492390fb2dd3d0be  -
~ # grep -E 'CPU|ttyS0|LOC|RES|CAL' /proc/interrupts
           CPU0       CPU1       CPU2       CPU3       
  4: N          0          0          0   XT-PIC      ttyS0
LOC: N  N  N  N   Local timer interrupts
RES: N  N  N  N   Rescheduling interrupts
CAL: N  N  N  N   Function call interrupts
~ # poweroff -f
kvm: exiting hardware virtualization
reboot: Power off not available: System halted instead
exit status 0
