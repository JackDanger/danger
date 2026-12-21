# Linux boots

    ./run.sh          # boots, types the commands in ./session and checks the output
    ./run.sh shell    # boots to an interactive shell; poweroff -f or Ctrl-] ends it
    ./run.sh ubuntu   # the same session on Ubuntu's own kernel

Linux 7.0 boots on four processors of the model, from the reset address through real mode, paging, starting the other processors, timers and interrupts to a BusyBox shell. The session prints the processors and interrupt counts and runs four pipelines side by side. The check also passed on a model that let the kernel write to read-only pages.

The prompt comes after 28 million instructions and 5 minutes, and the session ends after 52 million and 9 minutes. Further arguments go to `x86-run --boot`: `./run.sh --interpreter` takes about two hours, and `./run.sh shell --amd` boots on Zen 4. The expected output is Intel's.

With `ubuntu`, the kernel is the `vmlinuz` that Ubuntu 26.04 ships. It takes 2.3 billion instructions and over 4 hours, and prints nothing for nearly the first half, while it unpacks itself. It has no `/dev/kvm`, since no modules are loaded. `./run.sh ubuntu shell` gives a shell.

`build.sh` compiles the unmodified kernel natively with the small `kernel.config` (no ACPI, PCI or mitigations), in about a minute.

Not on the model: the build, and the devices. `../../x86-run/docs/BOOT.md` says what is proved.
