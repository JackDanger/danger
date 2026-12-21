# Long tests that are marked #[ignore], so that './devloop.sh --landing', 'cargo test' and 'bazel test' leave them out.
# The run without --landing runs them all (par_tests.py run --ignored): on trunk after landings, and every night.
# devloop.sh fails when the tests with this list's #[ignore] reason and the names below differ in number.
# Under a line '[PROGRAM]' stand whole names of tests, one a line. A name that the program does not list as ignored fails both runs.
# To run one: cargo test -p antt-elab --lib -- --ignored --exact NAME
#
# Of antt-elab's 3,460 unit tests, 35 took a minute or more each with the program alone on an empty machine of 64
# processors. Together they took 55 % of the seconds of all its tests, and the program took 336 s, as
# long as its longest test. Most of them stand below.
# Most walk every fixture and library text, or try every edit of a text. The others are long on purpose: a step or
# stack limit, a very wide type, a timing.
# The two that stay in a landing's gate check that what antt prints reads back as the same thing.

[antt-elab:antt_elab (unit tests)]
tests::edits::every_edit_with_a_ticket_for_each_place
tests::tickets::the_accepted_texts_check_alike_at_one_ticket
tests::tickets::the_accepted_texts_check_alike_with_written_bodies_under_tickets
tests::tickets::the_accepted_texts_check_alike_at_one_range
tests::tickets::after_an_edit_the_records_come_back_at_the_new_tickets
tests::tickets::the_accepted_texts_check_alike_at_tickets
tests::ide::live_names_agree_with_a_fresh_replay_everywhere
tests::edits::every_third_edit_with_one_ticket_for_each_group
tests::edits::every_third_edit_at_ranges_of_a_hosts_text
tests::edits::every_third_edit_with_written_bodies_under_tickets
tests::term_names::the_walk_of_a_file_and_the_scope_checker_agree
tests::modules::no_group_of_any_fixture_or_library_module_is_malformed_and_each_takes_a_key
tests::fillings::the_names_noted_are_those_of_the_binders_in_scope
tests::lower::a_refusal_that_was_being_worded_when_a_limit_came_keeps_its_kind_its_place_and_its_declaration
fillings::tree::tests::every_item_of_the_accept_fixtures_and_of_lib_is_written_as_the_kernel_hashes_it
tests::lower::once_a_boundary_refusal_is_said_it_is_said_at_every_larger_limit
tests::edits::a_record_that_is_used_though_what_it_read_has_changed_is_seen
tests::lower::a_step_limit_refusal_inside_the_mode_switchs_comparison_shows_the_two_types
tests::elab::nested_binders_are_linear
tests::shown_calls::the_plain_reading_of_a_refusal_is_the_refusal_with_no_call_shown
tests::derived::a_limit_met_while_deciding_what_a_field_depends_on_names_the_two_fields
tests::computed_goals::a_part_that_the_bytes_end_within_carries_a_mark
tests::build::every_group_of_the_fixtures_and_the_library_is_rebuilt_the_same
tests::prose::a_message_states_a_name_as_terms_write_it
tests::filled::a_twentieth_of_the_edits_with_a_ticket_for_each_place
tests::filled::a_twentieth_of_the_edits_with_tables_taken_only_where_cited
