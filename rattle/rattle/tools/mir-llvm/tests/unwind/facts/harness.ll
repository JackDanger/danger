declare void @rattle_raise() noreturn
declare void @rattle_caught(ptr) nounwind
declare void @rattle_take_caught(ptr) nounwind
declare void @rattle_user_abort() noreturn nounwind
declare void @record(i64) nounwind
declare void @keep(ptr) nounwind
declare i1 @rattle_unwinding() nounwind
declare i32 @rattle_personality(...)

define void @thrower(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %bottom = icmp eq i64 %depth, 0
  br i1 %bottom, label %raise, label %deeper
raise:
  call void @rattle_raise()
  unreachable
deeper:
  %next = sub i64 %depth, 1
  call void @thrower(i64 %next)
  call void @record(i64 0)
  ret void
}

define i64 @catch_one(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @thrower(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}

define void @cleans(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  invoke void @thrower(i64 %depth) to label %normal unwind label %pad
normal:
  ret void
pad:
  %landed = landingpad { ptr, i32 } cleanup
  call void @record(i64 1)
  resume { ptr, i32 } %landed
}

define i64 @catch_after_cleanup(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @cleans(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}

define void @big_frame(i64 %depth) noinline uwtable "probe-stack"="inline-asm" personality ptr @rattle_personality {
  %frame = alloca [163840 x i8], align 16
  call void @keep(ptr %frame)
  call void @thrower(i64 %depth)
  call void @keep(ptr %frame)
  ret void
}

define i64 @catch_through_big_frame(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @big_frame(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}

define void @barrier(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  invoke void @cleans(i64 %depth) to label %normal unwind label %pad
normal:
  ret void
pad:
  %landed = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  call void @rattle_user_abort()
  unreachable
}

define i64 @catch_above_barrier(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @barrier(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}

define void @raises_in_cleanup(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  invoke void @thrower(i64 %depth) to label %normal unwind label %pad
normal:
  ret void
pad:
  %landed = landingpad { ptr, i32 } cleanup
  call void @record(i64 1)
  invoke void @thrower(i64 0) to label %after unwind label %stuck
after:
  resume { ptr, i32 } %landed
stuck:
  %again = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  call void @rattle_user_abort()
  unreachable
}

define i64 @catch_around_raise_in_cleanup(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @raises_in_cleanup(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}

define void @catches_in_cleanup(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  invoke void @thrower(i64 %depth) to label %normal unwind label %pad
normal:
  ret void
pad:
  %landed = landingpad { ptr, i32 } cleanup
  %inner = invoke i64 @catch_one(i64 2) to label %after unwind label %stuck
after:
  %still = call i1 @rattle_unwinding()
  %seen = zext i1 %still to i64
  %code = add i64 %seen, 3
  call void @record(i64 %code)
  %innerCode = add i64 %inner, 5
  call void @record(i64 %innerCode)
  resume { ptr, i32 } %landed
stuck:
  %again = landingpad { ptr, i32 } filter [0 x ptr] zeroinitializer
  call void @rattle_user_abort()
  unreachable
}

define i64 @catch_around_nested(i64 %depth) noinline uwtable personality ptr @rattle_personality {
  %payload = alloca [216 x i8], align 8
  invoke void @catches_in_cleanup(i64 %depth) to label %normal unwind label %pad
normal:
  ret i64 0
pad:
  %landed = landingpad { ptr, i32 } catch ptr null
  %exception = extractvalue { ptr, i32 } %landed, 0
  call void @rattle_caught(ptr %exception)
  call void @rattle_take_caught(ptr %payload)
  ret i64 1
}
