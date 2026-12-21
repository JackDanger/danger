# The compiler's phases, with their crates.

# A loop's helpers work for whoever shared it. Both are given its `Indices`.
zone pool::task::share
offer pool::task::share 2
zone pool::task::start_helpers
offer pool::task::start_helpers 1
task pool::task::drain
join pool::task::drain 0

phase pool::workers::impl-Workers::start as start workers
phase pool::workers::impl-Workers::grow as start workers
phase rattle::build::build_listed as schedule
phase pool::workers::take_jobs as schedule

# A session is known by its address, and labeled with its crate's name.
zone rattle::build::jobs::new_session
label driver::session::impl-Session::with_tests 2
offer rattle::build::jobs::new_session result
join driver::modules::impl-Session::load 0
join rattle::build::jobs::import 0
join rattle::build::jobs::export 0
join driver::bodies::impl-Session::bodies_in_program 0
join driver::outputs::impl-Session::object 0
join driver::session::Session::impl-Drop::drop 0

# The front end.
phase rattle::build::jobs::open as open
phase rattle::build::jobs::load_built as load interfaces
phase rattle::build::jobs::read as read built crates
phase cli::steps::read_*interfaces as load interfaces
phase driver::modules::impl-Session::load as parse
phase rattle::build::jobs::import as import
phase rattle::build::jobs::export as interface
phase driver::outputs::impl-Session::current_interface as interface
phase driver::outputs::impl-Session::codegen_interface as codegen interface
phase driver::scope::impl-Session::resolve as resolve
phase driver::bodies::impl-Session::bodies as bodies
phase driver::bodies::impl-Session::bodies_in_program as bodies
phase driver::outputs::impl-Session::object as baseline code
phase driver::session::Session::impl-Drop::drop as free a session

# Queries.
phase engine::engine::build as queries
zone driver::query::impl-Queries-*::run as query
zone driver::front::lower_group
zone driver::back::layout
zone driver::back::header
zone driver::back::code
zone driver::scope::resolve_round

# A dev build.
phase rattle::bodies::read_reached as read exports
phase objects::specialize_program as shelves
phase objects::compile_shelves as specialize
phase objects::impl-Build-a::complete as complete
zone specializer::session::schedule::queue::impl-Queue-T::next

# O3.
phase backend::build as backend
phase backend::passes::prune as prune MIR
phase static_loads::program::fold_* as fold static loads
phase backend::optimize::run as optimize
phase mir_optimizer::waves::run as optimize in waves
phase lanes::pieces::drafts as generate code
phase lanes::pieces::finish as finish code
phase codegen::linked::executable_beside as link

# Linking.
phase cli::steps::link_inputs as link
phase cli::stored::load_reached as read objects
phase link_prune::prune as prune objects
phase cli::disk::write_executable as write
