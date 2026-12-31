#pragma once
#include <stddef.h>

// danger plan --emit-runtime, ABI v1. One serialized coordinator per handle.
extern "C" {
struct DangerPlan;
DangerPlan * danger_plan_open(const char * value);
// Running 0, successful end 1, cancelled 2, failed or null -1.
int danger_plan_status(const DangerPlan *);
const char * danger_plan_last_error(const DangerPlan *);
// Register once before next(). Copy each line during the non-reentrant callback.
typedef void (*DangerPlanSink)(void * context, const char * line);
int danger_plan_trace(DangerPlan *, const char * sid, DangerPlanSink sink, void * context);
// Stop dispatch. Borrowed snapshot: space-separated request:N, install:N, held:N.
const char * danger_plan_cancel(DangerPlan *);
// Dispatch a request ("id resource partition inputs"), "install id", "wait", "end", or
// nullptr on error. Copy this borrowed string before the next handle call.
const char * danger_plan_next(DangerPlan *);
// Alternative to next(): enter locked. submit may unlock but must relock before
// returning 0 (accepted) or nonzero (fatal). event is borrowed until it returns.
// effects_only=1 defers held listings; installs are always sent with held=0.
typedef int (*DangerPlanSubmit)(void * context, const char * event, int held);
int danger_plan_dispatch(DangerPlan *, int effects_only, DangerPlanSubmit submit, void * context);
// Submit one completion after draining to "wait". Nonzero is fatal.
int danger_plan_done(DangerPlan *, size_t id, const char * reply);
// After finishing an issued install, release its partition and refill.
int danger_plan_release(DangerPlan *, size_t id);
void danger_plan_close(DangerPlan *);
}
