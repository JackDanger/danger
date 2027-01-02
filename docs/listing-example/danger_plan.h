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
typedef int (*DangerPlanFallibleSink)(void * context, const char * line);
int danger_plan_trace(DangerPlan *, const char * sid, DangerPlanSink sink, void * context);
// Like danger_plan_trace, but a nonzero return marks the handle failed without reentering
// or invoking the sink again; danger_plan_cancel still returns all outstanding work.
int danger_plan_trace_fallible(DangerPlan *, const char * sid, DangerPlanFallibleSink sink, void * context);
// Stop dispatch. Borrowed snapshot: space-separated request:N, install:N, held:N.
const char * danger_plan_cancel(DangerPlan *);
// Like danger_plan_cancel, tagging work still buffered in danger_plan_dispatch as
// queued:request:N or queued:install:N.
const char * danger_plan_cancel_queued(DangerPlan *);
// Dispatch a request ("id resource partition inputs"), "install id", "wait", "end", or
// nullptr on error. Copy this borrowed string before the next handle call.
const char * danger_plan_next(DangerPlan *);
// Alternative to next(): serialize all handle access with one host lock. submit
// enters locked and may unlock but must relock before returning 0 (accepted)
// or nonzero (fatal). Until then, only dispatch, done, release, cancel, status,
// run_inline and last_error may reenter this handle, inline or on another thread holding
// the lock. event stays valid through nested calls until submit returns.
// Never reenter from a trace sink. Close only after all calls and workers exit.
// effects_only=1 defers held listings; installs are always sent with held=0.
typedef int (*DangerPlanSubmit)(void * context, const char * event, int held);
int danger_plan_dispatch(DangerPlan *, int effects_only, DangerPlanSubmit submit, void * context);
// Query under the host lock before submission. Run on the caller after unlocking
// (1) only for an active held listing from a one-partition root; otherwise 0.
int danger_plan_run_inline(const DangerPlan *, size_t id);
// Submit one completion after draining to "wait". Nonzero is fatal.
int danger_plan_done(DangerPlan *, size_t id, const char * reply);
// After finishing an issued install, release its partition and refill.
int danger_plan_release(DangerPlan *, size_t id);
// With `share lane`: lanes now held by other handles and users, set before next() or
// dispatch(), and the lanes this handle holds (-1 for null).
int danger_plan_share(DangerPlan *, unsigned long long others);
long long danger_plan_held(const DangerPlan *);
void danger_plan_close(DangerPlan *);
// How many requests of `resource` this handle has started: what a cost claim's work[resource]
// counts. The first cost claim a count broke ("CLAIM.work[R]: COUNT > BOUND"), or nullptr; a
// runtime built with debug assertions panics there instead, naming it.
unsigned long long danger_plan_count(const DangerPlan *, const char * resource);
const char * danger_plan_over(const DangerPlan *);
// The first `ensures` this statement returned without ("ensures NAME: a statement of VALUE
// returned, and no statement of OTHER began and ended inside it"), or nullptr, and how many returns
// of every statement and user broke one; a runtime built with debug assertions panics there instead.
const char * danger_plan_broken(const DangerPlan *);
unsigned long long danger_plan_broken_count(void);
// A run of a user of the shared lanes, for the `ensures` that name it: begin gives the tick that
// end takes. end returns 0 when the run kept what it owes, 1 when it broke one, -1 for a bad name.
unsigned long long danger_plan_user_begin(const char * user);
int danger_plan_user_end(const char * user, unsigned long long began);
}
