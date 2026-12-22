package main

import (
	"fmt"
	"go/token"
)

// Kind identifies the category of a concurrency violation.
type ViolationKind string

const (
	ViolationDeadlock           ViolationKind = "deadlock"
	ViolationGoroutineLeak      ViolationKind = "goroutine_leak"
	ViolationClosedChannel      ViolationKind = "closed_channel"
	ViolationLockOrderInversion ViolationKind = "lock_order_inversion"
	ViolationDataRace           ViolationKind = "data_race"
	ViolationInvariant          ViolationKind = "invariant"
	ViolationPanic              ViolationKind = "panic"
)

// Loc is a source code location.
type Loc struct {
	File string `json:"file"`
	Line int    `json:"line"`
}

func (l Loc) String() string {
	if l.File == "" {
		return fmt.Sprintf(":%d", l.Line)
	}
	return fmt.Sprintf("%s:%d", l.File, l.Line)
}

// OpKind enumerates instructions in the concurrency control-flow IR.
type OpKind int

const (
	OpNop OpKind = iota
	OpEvalAssign    // local or shared write: Dst = Expr (or Temp)
	OpLoadShared    // read shared var into local temp (separate interleaving point!)
	OpStoreShared   // write expr into shared var (separate interleaving point!)
	OpBranch        // if !Cond jump Target
	OpJump          // unconditional jump Target
	OpReturn        // finish current goroutine/frame
	OpSpawn         // launch a goroutine running FuncName with Args and Captures
	OpMakeChan      // allocate a channel (CapExpr) into Dst
	OpChanSend      // Chan <- ValExpr
	OpChanRecv      // Dst, OkDst <- Chan
	OpChanClose     // close(Chan)
	OpSelect        // multi-way channel select
	OpMutexLock     // Lock(Mutex)
	OpMutexUnlock   // Unlock(Mutex)
	OpRWMutexRLock  // RLock(Mutex)
	OpRWMutexRUnlock // RUnlock(Mutex)
	OpWGAdd         // wg.Add(DeltaExpr)
	OpWGDone        // wg.Done()
	OpWGWait        // wg.Wait()
	OpAtomicLoad    // Dst = atomic.Load(Var)
	OpAtomicStore   // atomic.Store(Var, ValExpr)
	OpAtomicAdd     // Dst = atomic.Add(Var, ValExpr)
	OpAtomicSwap    // Dst = atomic.Swap(Var, ValExpr)
	OpAtomicCAS     // Dst = atomic.CAS(Var, OldExpr, NewExpr)
	OpAssert        // inline //danger:invariant <expr>
	OpPanic         // explicit panic(...)
	OpUnsupportedCall // stop this entry if execution reaches an unexpanded call
)

// SelectCase represents one case inside a Go select statement.
type SelectCase struct {
	Kind      string // "send", "recv", "default"
	ChanExpr  Expr
	ValExpr   Expr   // for send
	RecvDst   string // for recv
	RecvOkDst string // optional ok var for recv
	Target    int    // jump target if this case is selected
	Loc       Loc
	Source    string
}

// Inst is one step in a lowered Go function or goroutine closure.
type Inst struct {
	Kind     OpKind
	Loc      Loc
	Source   string
	Dst      string
	OkDst    string
	Var      string // shared variable, mutex, wg, or channel var name
	FuncName string // for OpSpawn
	Args     []Expr // for OpSpawn
	Captures map[string]string // child shared name -> parent shared/ref name
	Expr     Expr   // primary expression
	Expr2    Expr   // secondary expression (e.g. CAS new value)
	Target   int    // jump target PC
	Cases    []SelectCase
	Message  string // assertion/panic message
	IsAtomic bool   // true if Var is atomic
}

// ExprKind enumerates pure expressions evaluated inside a goroutine step.
type ExprKind int

const (
	ExprConst ExprKind = iota
	ExprVar
	ExprUnary
	ExprBinary
	ExprChanRef
	ExprMutexRef
	ExprWGRef
)

// Expr is a side-effect-free expression evaluated against a goroutine's locals
// and (for invariants) shared state.
type Expr struct {
	Kind  ExprKind
	Int   int64
	Bool  bool
	IsBool bool
	Str   string
	Name  string
	Op    string
	Left  *Expr
	Right *Expr
}

func ConstInt(v int64) Expr   { return Expr{Kind: ExprConst, Int: v} }
func ConstBool(v bool) Expr   { return Expr{Kind: ExprConst, Bool: v, IsBool: true} }
func VarExpr(name string) Expr { return Expr{Kind: ExprVar, Name: name} }

// FuncModel is a lowered Go function or goroutine body.
type FuncModel struct {
	Name       string
	Params     []string
	Insts      []Inst
	Loc        Loc
	IsEntry    bool
	HasConcur  bool // spawns goroutines or uses channels/mutexes/waitgroups/atomics
	Invariants []InvariantSpec
}

// InvariantSpec is a user-declared //danger:invariant <expr>.
type InvariantSpec struct {
	Raw  string
	Expr Expr
	Loc  Loc
}

// SharedDecl describes a package-level or heap-captured shared variable.
type SharedDecl struct {
	Name      string
	InitInt   int64
	InitBool  bool
	IsBool    bool
	IsAtomic  bool
	IsMutex   bool
	IsRWMutex bool
	IsWG      bool
	IsChan    bool
	ChanCap   int
	Loc       Loc
}

// ProgramModel holds all extracted functions, shared state, and invariants for a package or file.
type ProgramModel struct {
	Package    string
	Dir        string
	Fset       *token.FileSet
	Funcs      map[string]*FuncModel
	Shared     map[string]*SharedDecl
	Invariants []InvariantSpec
	Entries    []string
}

// TraceStep is one concrete execution step in a counterexample trace.
type TraceStep struct {
	Step      int    `json:"step"`
	Goroutine int    `json:"goroutine"`
	Func      string `json:"func"`
	File      string `json:"file"`
	Line      int    `json:"line"`
	Action    string `json:"action"`
}

// Finding represents one concurrency violation found during exploration.
type Finding struct {
	Kind        ViolationKind `json:"kind"`
	Entry       string        `json:"entry"`
	Message     string        `json:"message"`
	File        string        `json:"file"`
	Line        int           `json:"line"`
	OtherFile   string        `json:"other_file,omitempty"`
	OtherLine   int           `json:"other_line,omitempty"`
	States      int           `json:"states"`
	Trace       []TraceStep   `json:"trace"`
}

// EntryReport is the result of model-checking a single entry function.
type EntryReport struct {
	Entry      string   `json:"entry"`
	File       string   `json:"file"`
	Line       int      `json:"line"`
	Outcome    string   `json:"outcome"` // "pass", "fail", "incomplete"
	States     int      `json:"states"`
	Finding    *Finding `json:"finding,omitempty"`
	Reason     string   `json:"reason,omitempty"`
}

// CheckReport is the top-level JSON report emitted by danger-go-check --json.
type CheckReport struct {
	Version   int           `json:"version"`
	Command   string        `json:"command"`
	Kind      string        `json:"kind"`
	Input     string        `json:"input"`
	Explorer  string        `json:"explorer"`
	Outcome   string        `json:"outcome"` // "pass", "fail", "incomplete", "error"
	Verdict   *string       `json:"verdict"`
	States    int           `json:"states"`
	ExitCode  int           `json:"exit_code"`
	Entries   []EntryReport `json:"entries"`
	Error     *string       `json:"error,omitempty"`
}
