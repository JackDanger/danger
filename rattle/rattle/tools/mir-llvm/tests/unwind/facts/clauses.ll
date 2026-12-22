declare void @g()
declare void @h()
declare i32 @rattle_personality(...)
declare void @rattle_user_abort() noreturn nounwind
define i1 @catches() uwtable personality ptr @rattle_personality {
  invoke void @g() to label %ok unwind label %pad
ok:
  call void @h()
  ret i1 false
pad:
  %x = landingpad { ptr, i32 } catch ptr null
  ret i1 true
}
define void @barrier() uwtable personality ptr @rattle_personality {
  invoke void @g() to label %ok unwind label %pad
ok:
  ret void
pad:
  %x = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  call void @rattle_user_abort()
  unreachable
}
define void @cleans() uwtable personality ptr @rattle_personality {
  invoke void @g() to label %ok unwind label %pad
ok:
  ret void
pad:
  %x = landingpad { ptr, i32 } cleanup
  call void @h()
  resume { ptr, i32 } %x
}
