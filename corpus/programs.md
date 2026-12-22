# Single-file programs on rustc, Rattle O3 and LLVM

`scripts/programs.sh` writes this page; do not edit it by hand. Each program is built with
`rustc -O` (edition 2021), Rattle O3 and the LLVM back end (`scripts/rattle-build.sh --release`, unproved
builds with the fork's trusted compiler), run with no input, and compared with the rustc build's
standard output and exit status.

**99 of 126 programs (78.6%) build and run identically on all three.**
rustc builds 108; Rattle O3 matches it on 100, LLVM on 99.

| Program | rustc exit | Rattle O3 | LLVM | First error |
|---|---|---|---|---|
| bench-alias_kernel | 0 | same | same |  |
| bench-collatz | 0 | same | same |  |
| bench-collatz_wrapping | 0 | same | same |  |
| bench-generic_dispatch | 0 | same | same |  |
| bench-mpmc_handwritten | 0 | same | same |  |
| bench-sieve_matmul | 0 | same | same |  |
| bench-word_frequency | 0 | same | same |  |
| mir-llvm-any_type_id | 0 | same | same |  |
| mir-llvm-arguments | 0 | same | same |  |
| mir-llvm-atomic_bool_nand | 0 | same | same |  |
| mir-llvm-black_box_wide | 0 | same | same |  |
| mir-llvm-collections | 0 | same | same |  |
| mir-llvm-floats | 0 | differs | differs |  |
| mir-llvm-library_edges | 0 | same | same |  |
| mir-llvm-many_threads | 0 | same | same |  |
| mir-llvm-mpmc | 0 | same | same |  |
| mir-llvm-nan_bits | 0 | same | same |  |
| mir-llvm-number_edges | 0 | same | same |  |
| mir-llvm-option_bool_array | 0 | same | same |  |
| mir-llvm-overflow | 0 | same | same |  |
| mir-llvm-overflow_relations | 101 | differs | differs |  |
| mir-llvm-saturating_abs | 0 | same | same |  |
| mir-llvm-seq_cst_local_fence | 0 | differs | differs |  |
| mir-llvm-shapes | 0 | same | same |  |
| mir-llvm-stack_main | 134 | differs | differs |  |
| mir-llvm-stack_thread | 134 | differs | differs |  |
| mir-llvm-store_buffering | 0 | same | same |  |
| mir-llvm-threads | 0 | same | same |  |
| mir-llvm-unwind_catch | build | build | build | rustc: error: cannot find attribute `panic` in this scope |
| mir-llvm-wide_shift_and_sum | 0 | differs | differs |  |
| test-dialect-accepted-associated_lengths | 0 | same | same |  |
| test-dialect-accepted-borrowed_calls | 0 | same | same |  |
| test-dialect-accepted-compared_arrays | 0 | same | same |  |
| test-dialect-accepted-idle_parts | 0 | same | same |  |
| test-dialect-accepted-initializer_projections | 0 | same | same |  |
| test-dialect-accepted-invariant_recursion | 0 | same | same |  |
| test-dialect-accepted-older_patterns | build | differs | differs | rustc: error: `$each:pat` is followed by `\|`, which is not allowed for `pat` fragments |
| test-dialect-accepted-shared_recursion | 134 | differs | differs |  |
| test-dialect-accepted-slice_callbacks | 0 | same | same |  |
| test-dialect-accepted-static_supertraits | 0 | same | same |  |
| test-dialect-accepted-tuple_keys | 0 | same | same |  |
| test-dialect-accepted-unused_contents | 0 | same | same |  |
| test-dialect-async_blocks | build | differs | differs | rustc: error: expected identifier, found keyword `self` |
| test-dialect-awaited | 0 | same | same |  |
| test-dialect-bounds-of_methods | 0 | same | same |  |
| test-dialect-boxed_number | 0 | same | same |  |
| test-dialect-boxes-indexed | 0 | same | same |  |
| test-dialect-by_less | 0 | same | same |  |
| test-dialect-chained_arguments | 0 | same | same |  |
| test-dialect-cloned_closures | 0 | same | same |  |
| test-dialect-compared_pointers | 0 | same | same |  |
| test-dialect-compound_assignments | 0 | same | same |  |
| test-dialect-downcasts | 0 | same | same |  |
| test-dialect-dyn_aliases | 0 | same | same |  |
| test-dialect-dyn_ids | 0 | same | same |  |
| test-dialect-earliest | build | differs | differs | rustc: error[E0433]: cannot find `lang` in `std` |
| test-dialect-erased_attributes | 0 | same | same |  |
| test-dialect-executor | 0 | same | same |  |
| test-dialect-expected_closures | 0 | same | same |  |
| test-dialect-handlers | 0 | same | same |  |
| test-dialect-implicit_bounds | 0 | same | same |  |
| test-dialect-inferred_operands | 0 | same | same |  |
| test-dialect-inner_drops | 0 | same | same |  |
| test-dialect-joins | 0 | same | same |  |
| test-dialect-kept_across_loops | 0 | same | same |  |
| test-dialect-kept_handles | 0 | same | same |  |
| test-dialect-key_ranges | 0 | same | same |  |
| test-dialect-labeled_tails | 0 | same | same |  |
| test-dialect-last_semicolon | 0 | same | same |  |
| test-dialect-lasting_cells | 0 | same | same |  |
| test-dialect-late_casts | 0 | same | same |  |
| test-dialect-late_temporaries | build | build | build | rustc: error: expected item, found `..` |
| test-dialect-lent_results | 0 | same | same |  |
| test-dialect-lent_text | 0 | same | same |  |
| test-dialect-loose_library | build | differs | differs | rustc: error[E0277]: the trait bound `({integer}, {integer}, {integer}, {integer}, {integer}, {integer}, {integer}, {integer},  |
| test-dialect-macro_signs | 0 | same | same |  |
| test-dialect-nested_readers | build | differs | differs | rustc: error[E0700]: hidden type for `impl Iterator<Item = u32>` captures lifetime that does not appear in bounds |
| test-dialect-objects | 0 | same | same |  |
| test-dialect-objects-calls | 0 | same | same |  |
| test-dialect-objects-writers | 0 | same | same |  |
| test-dialect-opened_boxes | 0 | same | same |  |
| test-dialect-own_bounds | 0 | same | same |  |
| test-dialect-own_queries | build | differs | differs | rustc: error[E0433]: cannot find `lang` in `std` |
| test-dialect-own_supertraits | 0 | same | same |  |
| test-dialect-pinned_captures | 0 | same | same |  |
| test-dialect-polls | build | differs | differs | rustc: error: expected identifier, found keyword `self` |
| test-dialect-printing_closures | 0 | same | same |  |
| test-dialect-promised_items | 0 | same | same |  |
| test-dialect-queries | 0 | same | same |  |
| test-dialect-renaming | 0 | same | same |  |
| test-dialect-same_room | 0 | same | same |  |
| test-dialect-shadowed_impls | 0 | same | same |  |
| test-dialect-shown_pins | 0 | same | same |  |
| test-dialect-skipped | build | differs | differs | rustc: error[E0433]: cannot find module or crate `formatter` in this scope |
| test-dialect-sorted_by_table | 0 | same | same |  |
| test-dialect-statement_calls | 0 | same | same |  |
| test-dialect-tree_model | 101 | differs | differs |  |
| test-dialect-type_names | 0 | same | same |  |
| test-dialect-upcasts | 0 | same | differs |  |
| test-dialect-upcasts-in_numbers | 0 | same | same |  |
| test-dialect-upcasts-lengths | 0 | same | same |  |
| test-dialect-upcasts-narrowed | 0 | same | same |  |
| test-dialect-views | 0 | same | same |  |
| test-dialect-visible_in | 0 | same | same |  |
| test-language-constants-kept_pointers_proved | 0 | same | same |  |
| test-language-forms-rare | 0 | same | same |  |
| test-language-futures-closures | 0 | same | same |  |
| test-language-futures-lent | 0 | same | same |  |
| test-language-futures-many_awaits | build | differs | differs | rustc: error: future cannot be sent between threads safely |
| test-language-futures-pinned_temporaries | 0 | same | same |  |
| test-language-futures-suspends | 0 | same | same |  |
| test-language-futures-unmoved | 0 | same | same |  |
| test-language-held_impls-handed | build | differs | differs | rustc: error[E0038]: the trait `Job` is not dyn compatible |
| test-language-hidden-stores | build | differs | differs | rustc: error[E0038]: the trait `Store` is not dyn compatible |
| test-language-lexical-preamble | 0 | same | same |  |
| test-language-macros-binder_docs | build | differs | differs | rustc: error[E0658]: `macro_rules!` derives are unstable |
| test-language-macros-braced_header | build | differs | differs | rustc: error[E0658]: `macro_rules!` derives are unstable |
| test-language-macros-corners | 0 | same | same |  |
| test-language-macros-derived_docs | build | differs | differs | rustc: error[E0658]: `macro_rules!` derives are unstable |
| test-language-macros-docs | 0 | same | same |  |
| test-language-macros-keyword_variables | build | differs | differs | rustc: error[E0658]: `macro_rules!` derives are unstable |
| test-language-macros-statements | 0 | same | same |  |
| test-language-pins-methods | 0 | same | same |  |
| test-language-pins-set | 0 | same | same |  |
| test-language-pins-upcasts | 0 | same | same |  |
| test-programs-mutex | build | differs | differs | rustc: error[E0433]: cannot find `lang` in `std` |
