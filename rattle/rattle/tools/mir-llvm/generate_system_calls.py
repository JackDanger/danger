import re, sys
calls_rt, x86_h, arm_h, out = sys.argv[1:5]
def numbers(path):
    table = {}
    for line in open(path):
        m = re.match(r'#define __NR_(\w+)\s+(\d+)\s*$', line)
        if m: table[int(m.group(2))] = m.group(1)
    return table
x86 = numbers(x86_h)
arm = {name: number for number, name in numbers(arm_h).items()}
rows = re.findall(r'\("(\w+)",\s*(\d+),\s*(\d+)\)', open(calls_rt).read())
lines = ["pub struct SystemCall {", "    pub name: &'static str,", "    pub x86_64: u32,", "    pub aarch64: Option<u32>,", "    pub narrow: u32,", "}", "", "pub const SYSTEM_CALLS: &[SystemCall] = &["]
for name, number, narrow in rows:
    a = int(number) if int(number) >= 424 else arm.get(x86[int(number)])
    lines.append(f'    SystemCall {{ name: "{name}", x86_64: {number}, aarch64: {"Some(%d)" % a if a is not None else "None"}, narrow: {narrow} }},')
lines.append("];")
open(out, "w").write("\n".join(lines) + "\n")
print(len(rows), "calls,", sum(1 for n,num,_ in rows if int(num) < 424 and x86[int(num)] not in arm), "missing on aarch64")
