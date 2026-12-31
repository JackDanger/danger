#pragma once
#include <stddef.h>

// danger plan --emit-runtime, ABI v1. One serialized coordinator per handle.
extern "C" {
struct DangerPlan;
DangerPlan * danger_plan_open(const char * value);
// Dispatch a request ("id resource partition inputs"), "wait", "end", or
// nullptr on error. Copy this borrowed string before the next handle call.
const char * danger_plan_next(DangerPlan *);
// Submit one completion after draining next() to "wait". Nonzero is fatal.
int danger_plan_done(DangerPlan *, size_t id, const char * reply);
void danger_plan_close(DangerPlan *);
}
