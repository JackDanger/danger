// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The host's first process. It boots /vmlinux in a KVM virtual machine with one processor and a
// serial port, copies what the guest prints, and halts the host when the guest resets.
#include <asm/bootparam.h>
#include <asm/ioctls.h>
#include <linux/kvm.h>
#include <linux/serial_reg.h>

enum { MB = 1 << 20, MEMORY = 20 * MB, PARAMS = 0x7000, COMMAND = 0x8000, TABLES = 0x9000 };
enum { INITRD = MEMORY - 4 * MB, SERIAL = 0x3F8, SERIAL_IRQ = 4 };

static char memory[MEMORY] __attribute__((aligned(2 * MB)));
static int vm;

static long check(long result, const char *what) {
  if (result < 0) perror(what), exit(1);
  return result;
}
#define KVM(fd, request, argument) check(ioctl(fd, request, argument), #request)

static long load(int fd, long offset, void *to, long size) {
  lseek(fd, offset, SEEK_SET);
  return check(read(fd, to, size), "read");
}

static long load_kernel(void) {
  int fd = check(open("/vmlinux", O_RDONLY), "/vmlinux");
  Elf64_Ehdr file;
  Elf64_Phdr part;
  load(fd, 0, &file, sizeof file);
  for (int i = 0; i < file.e_phnum; i++) {
    load(fd, file.e_phoff + i * sizeof part, &part, sizeof part);
    if (part.p_type == PT_LOAD) load(fd, part.p_offset, memory + part.p_paddr, part.p_filesz);
  }
  return file.e_entry;
}

// What a boot loader tells Linux, and a page table that maps the first gigabyte to itself.
static void describe(void) {
  struct boot_params *p = (void *)(memory + PARAMS);
  p->hdr.version = 0x20F;
  p->hdr.type_of_loader = 0xFF;
  p->hdr.cmd_line_ptr = COMMAND;
  p->hdr.ramdisk_image = INITRD;
  p->hdr.ramdisk_size = load(open("/initrd", O_RDONLY), 0, memory + INITRD, MEMORY - INITRD);
  p->e820_table[0] = (struct boot_e820_entry){0, 0x9F000, 1};
  p->e820_table[1] = (struct boot_e820_entry){MB, MEMORY - MB, 1};
  p->e820_entries = 2;
  strcpy(memory + COMMAND, "console=ttyS0 loglevel=6 nosmp retain_initrd reboot=t panic=-1");
  memcpy(memory, "_MP_\0\0\0\0\1\4\x9B\5", 12);  // MultiProcessor Specification, default 5
  *(long *)(memory + TABLES) = TABLES + 0x1003;
  *(long *)(memory + TABLES + 0x1000) = 0x83;
}

static int processor(int kvm, long entry) {
  int cpu = KVM(vm, KVM_CREATE_VCPU, 0);
  struct { struct kvm_cpuid2 head; struct kvm_cpuid_entry2 rows[99]; } cpuid = {{99}};
  KVM(kvm, KVM_GET_SUPPORTED_CPUID, &cpuid);
  KVM(cpu, KVM_SET_CPUID2, &cpuid);
  struct kvm_sregs s;
  KVM(cpu, KVM_GET_SREGS, &s);
  s.cs = (struct kvm_segment){.selector = 16, .type = 11, .present = 1, .s = 1, .l = 1};
  s.ss = s.ds = s.es = (struct kvm_segment){.selector = 24, .type = 3, .present = 1, .s = 1};
  s.cr0 = 0x80000011, s.cr3 = TABLES, s.cr4 = 0x20, s.efer = 0x500;  // 64-bit mode
  s.apic_base |= 0x400;  // x2APIC mode
  KVM(cpu, KVM_SET_SREGS, &s);
  KVM(cpu, KVM_SET_REGS, &((struct kvm_regs){.rip = entry, .rsi = PARAMS, .rflags = 2}));
  return cpu;
}

// A 16550 that sends at once, so it interrupts whenever the guest lets it.
static void serial(int reg, unsigned char *data, int out) {
  static unsigned char regs[8];
  static char line[256] = "guest| ";
  static int used = 7;
  int ready = regs[UART_IER] & UART_IER_THRI;
  if (reg < 2 && regs[UART_LCR] & UART_LCR_DLAB) return;
  if (!out) {
    *data = reg == UART_LSR ? UART_LSR_TEMT | UART_LSR_THRE
          : reg == UART_IIR ? UART_IIR_FIFO_ENABLED | (ready ? UART_IIR_THRI : UART_IIR_NO_INT)
          : regs[reg];
  } else if (reg != UART_TX) {
    regs[reg] = *data;
    struct kvm_irq_level irq = {{SERIAL_IRQ}, regs[UART_IER] & UART_IER_THRI};
    if (irq.level != ready) KVM(vm, KVM_IRQ_LINE, &irq);
  } else if (*data != '\r') {
    line[used++] = *data;
    if (*data == '\n' || used == sizeof line) write(1, line, used), used = 7;
  }
}

int main(void) {
  struct utsname host;
  uname(&host);
  printf("host| %s %s starts a virtual machine\n", host.sysname, host.release);
  long entry = load_kernel();
  describe();
  int kvm = check(open("/dev/kvm", O_RDWR), "/dev/kvm");
  vm = KVM(kvm, KVM_CREATE_VM, 0);
  KVM(vm, KVM_CREATE_IRQCHIP, 0);
  struct kvm_userspace_memory_region ram = {.memory_size = MEMORY, .userspace_addr = (long)memory};
  KVM(vm, KVM_SET_USER_MEMORY_REGION, &ram);
  int cpu = processor(kvm, entry), size = KVM(kvm, KVM_GET_VCPU_MMAP_SIZE, 0);
  struct kvm_run *run = mmap(0, size, PROT_READ | PROT_WRITE, MAP_SHARED, cpu, 0);
  // Other devices are absent and read as ones.
  while (KVM(cpu, KVM_RUN, 0), run->exit_reason != KVM_EXIT_SHUTDOWN) {
    unsigned char *data = (void *)run + run->io.data_offset;
    int out = run->io.direction == KVM_EXIT_IO_OUT;
    if (run->exit_reason == KVM_EXIT_MMIO) memset(run->mmio.data, 0xFF, 8);
    else if (run->exit_reason != KVM_EXIT_IO) break;
    else if (run->io.port / 8 == SERIAL / 8) serial(run->io.port % 8, data, out);
    else if (!out) memset(data, 0xFF, run->io.size);
  }
  if (run->exit_reason == KVM_EXIT_SHUTDOWN) puts("host| the guest has reset");
  else printf("host| KVM stopped with exit reason %d\n", run->exit_reason);
  ioctl(1, TCSBRK, 1);  // wait for the output
  if (getpid() == 1) reboot(LINUX_REBOOT_CMD_HALT);
}
