declare void @g()
declare i32 @rattle_personality(...)
define void @f() uwtable personality ptr @rattle_personality {
  call void @g()
  ret void
}
