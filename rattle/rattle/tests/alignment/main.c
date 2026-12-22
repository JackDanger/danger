// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#include <stdlib.h>

size_t check_alignment(size_t widest);

int main(int count, char **arguments) {
    return count == 2 ? check_alignment(strtoull(arguments[1], NULL, 10)) : 1;
}
