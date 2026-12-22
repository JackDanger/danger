declare void @g()
declare i32 @rattle_personality(...)
declare void @rattle_user_abort() noreturn nounwind
define internal void @inner() uwtable personality ptr @rattle_personality {
  invoke void @g() to label %ok unwind label %pad
ok:
  ret void
pad:
  %x = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  call void @rattle_user_abort()
  unreachable
}
define i1 @outer() uwtable personality ptr @rattle_personality {
  invoke void @inner() to label %ok unwind label %pad
ok:
  ret i1 false
pad:
  %x = landingpad { ptr, i32 } catch ptr null
  ret i1 true
}
