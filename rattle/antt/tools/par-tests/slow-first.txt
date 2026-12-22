# The slowest test programs, slowest first: par_tests.py starts these first, in this order.
# The list only orders the work. A program that takes over a third of the whole run and is missing here costs time and
# nothing else, and the tool names it at the end of its run. A name that no program has any more does nothing.
antt:library_session_oracle
antt-elab:antt_elab (unit tests) --ignored
antt-elab:antt_elab (unit tests)
antt:cli_process_memory
antt:walks_oracle
antt:incremental_oracle
antt:schedule_oracle
antt:parallel_oracle
antt-elab:beneath
antt:printed_types_read_back
antt-elab:memory_of_a_chain_of_waits
antt:one_session_oracle
antt:artifact_identity_oracle
antt:surface_steps_oracle
antt:deep_recursion
antt:fixture_gate
