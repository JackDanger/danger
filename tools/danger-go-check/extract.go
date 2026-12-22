package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
)

type structFieldInfo struct {
	Name      string
	TypeName  string
	IsMutex   bool
	IsRWMutex bool
	IsWG      bool
	IsAtomic  bool
	IsChan    bool
	IsBool    bool
}

type structDef struct {
	Name   string
	Fields map[string]*structFieldInfo
}

type extractor struct {
	fset        *token.FileSet
	baseDir     string
	prog        *ProgramModel
	consts      map[string]int64
	boolConsts  map[string]bool
	structs     map[string]*structDef
	funcDecls   map[string]*ast.FuncDecl            // "Name" -> decl
	methodDecls map[string]map[string]*ast.FuncDecl // "StructType" -> "MethodName" -> decl
	closureSeq  int
	tempSeq     int
	active      map[*ast.FuncDecl]bool
	expanded    int
	expandErr   error
	comments    []*ast.CommentGroup
}

func extractTarget(target string) ([]*ProgramModel, error) {
	abs, err := filepath.Abs(target)
	if err != nil {
		return nil, err
	}
	info, err := os.Stat(abs)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() {
		m, err := extractSingleFile(abs)
		if err != nil {
			return nil, err
		}
		return []*ProgramModel{m}, nil
	}
	// Walk subdirectories for Go packages, skipping hidden dirs, vendor, target, testdata.
	pkgDirs := make(map[string][]string)
	err = filepath.WalkDir(abs, func(path string, d os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return nil
		}
		if d.IsDir() {
			name := d.Name()
			if path != abs && (strings.HasPrefix(name, ".") || name == "vendor" || name == "target" || name == "testdata" || name == "node_modules") {
				return filepath.SkipDir
			}
			return nil
		}
		name := d.Name()
		if !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") || strings.HasSuffix(name, "_dg.go") {
			return nil
		}
		dir := filepath.Dir(path)
		pkgDirs[dir] = append(pkgDirs[dir], path)
		return nil
	})
	if err != nil {
		return nil, err
	}
	var dirs []string
	for d := range pkgDirs {
		dirs = append(dirs, d)
	}
	sort.Strings(dirs)
	var models []*ProgramModel
	for _, d := range dirs {
		sort.Strings(pkgDirs[d])
		m, err := extractFiles(d, abs, pkgDirs[d])
		if err != nil {
			return nil, err
		}
		if m != nil {
			models = append(models, m)
		}
	}
	return models, nil
}

func extractSingleFile(path string) (*ProgramModel, error) {
	return extractFiles(filepath.Dir(path), filepath.Dir(path), []string{path})
}

func extractFiles(pkgDir, baseDir string, files []string) (*ProgramModel, error) {
	fset := token.NewFileSet()
	var parsed []*ast.File
	pkgName := ""
	for _, f := range files {
		af, err := parser.ParseFile(fset, f, nil, parser.ParseComments)
		if err != nil {
			return nil, fmt.Errorf("parse %s: %w", f, err)
		}
		if pkgName == "" {
			pkgName = af.Name.Name
		}
		parsed = append(parsed, af)
	}
	if len(parsed) == 0 {
		return nil, nil
	}
	ex := &extractor{
		fset:    fset,
		baseDir: baseDir,
		prog: &ProgramModel{
			Package: pkgName,
			Dir:     pkgDir,
			Fset:    fset,
			Funcs:   make(map[string]*FuncModel),
			Shared:  make(map[string]*SharedDecl),
		},
		active:      make(map[*ast.FuncDecl]bool),
		consts:      make(map[string]int64),
		boolConsts:  make(map[string]bool),
		structs:     make(map[string]*structDef),
		funcDecls:   make(map[string]*ast.FuncDecl),
		methodDecls: make(map[string]map[string]*ast.FuncDecl),
	}

	// Pass 1: Collect consts, structs, package vars, top-level comments, and function/method declarations.
	for _, af := range parsed {
		ex.comments = append(ex.comments, af.Comments...)
		for _, decl := range af.Decls {
			switch d := decl.(type) {
			case *ast.GenDecl:
				ex.collectGenDecl(d)
			case *ast.FuncDecl:
				if d.Body == nil {
					continue
				}
				if d.Recv == nil || len(d.Recv.List) == 0 {
					ex.funcDecls[d.Name.Name] = d
				} else {
					recvType := baseTypeName(d.Recv.List[0].Type)
					if recvType != "" {
						if ex.methodDecls[recvType] == nil {
							ex.methodDecls[recvType] = make(map[string]*ast.FuncDecl)
						}
						ex.methodDecls[recvType][d.Name.Name] = d
					}
				}
			}
		}
	}

	// Collect top-level //danger:invariant comments (those outside any function body).
	for _, af := range parsed {
		for _, cg := range af.Comments {
			if ex.insideAnyFunc(cg.Pos(), af) {
				continue
			}
			for _, c := range cg.List {
				if raw, ok := parseInvariantComment(c.Text); ok {
					invExpr, err := ex.parseInvariantExpr(raw)
					if err == nil {
						ex.prog.Invariants = append(ex.prog.Invariants, InvariantSpec{
							Raw:  raw,
							Expr: invExpr,
							Loc:  ex.locOf(c.Pos()),
						})
					}
				}
			}
		}
	}

	// Pass 2: Lower top-level functions (sorted for determinism).
	var funcNames []string
	for name := range ex.funcDecls {
		funcNames = append(funcNames, name)
	}
	sort.Strings(funcNames)
	for _, name := range funcNames {
		fd := ex.funcDecls[name]
		fm := ex.lowerFunc(name, fd, nil, nil, ex.locOf(fd.Pos()))
		if ex.expandErr != nil {
			return nil, ex.expandErr
		}
		ex.prog.Funcs[name] = fm
	}

	// Pass 2b: Lower struct methods as "Type.Method" so `--entry Type.Method` works.
	var structNames []string
	for stName := range ex.methodDecls {
		structNames = append(structNames, stName)
	}
	sort.Strings(structNames)
	for _, stName := range structNames {
		methods := ex.methodDecls[stName]
		var mnames []string
		for mn := range methods {
			mnames = append(mnames, mn)
		}
		sort.Strings(mnames)
		for _, mn := range mnames {
			md := methods[mn]
			fullName := stName + "." + mn
			capturedShared := make(map[string]string)
			capturedTypes := make(map[string]string)
			if md.Recv != nil && len(md.Recv.List) > 0 && len(md.Recv.List[0].Names) > 0 {
				rn := md.Recv.List[0].Names[0].Name
				if rn != "" && rn != "_" {
					key := fullName + "::" + rn
					capturedShared[rn] = key
					capturedTypes[rn] = stName
					capturedTypes[key] = stName
				}
			}
			fm := ex.lowerFunc(fullName, md, capturedShared, capturedTypes, ex.locOf(md.Pos()))
			if ex.expandErr != nil {
				return nil, ex.expandErr
			}
			ex.prog.Funcs[fullName] = fm
		}
	}

	// Determine entry points.
	calledByMain := make(map[string]bool)
	if mainDecl, ok := ex.funcDecls["main"]; ok {
		ast.Inspect(mainDecl.Body, func(n ast.Node) bool {
			if call, ok := n.(*ast.CallExpr); ok {
				if id, ok := call.Fun.(*ast.Ident); ok {
					calledByMain[id.Name] = true
				}
			}
			return true
		})
	}
	for _, name := range funcNames {
		fm := ex.prog.Funcs[name]
		if name == "main" {
			fm.IsEntry = true
			ex.prog.Entries = append(ex.prog.Entries, name)
			continue
		}
		if fm.HasConcur && !calledByMain[name] && !isLifecycleConstructor(name, ex.funcDecls[name]) {
			// Auto-select self-contained concurrent functions (including library functions
			// like `evaluate.Run` that spawn goroutines and synchronize before returning).
			if spawnsGoroutine(ex.funcDecls[name].Body) || len(fm.Params) == 0 {
				fm.IsEntry = true
				ex.prog.Entries = append(ex.prog.Entries, name)
			}
		}
	}
	return ex.prog, nil
}

func isLifecycleConstructor(name string, fd *ast.FuncDecl) bool {
	for _, pfx := range []string{"init", "new", "New", "start", "Start", "spawn", "Spawn", "launch", "Launch"} {
		if strings.HasPrefix(name, pfx) {
			return true
		}
	}
	// If the function returns a pointer or channel handle (likely a running service), skip auto-entry.
	if fd != nil && fd.Type != nil && fd.Type.Results != nil {
		for _, res := range fd.Type.Results.List {
			switch res.Type.(type) {
			case *ast.StarExpr, *ast.ChanType, *ast.FuncType:
				return true
			}
		}
	}
	return false
}

func spawnsGoroutine(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if _, ok := n.(*ast.GoStmt); ok {
			found = true
			return false
		}
		return !found
	})
	return found
}

func (ex *extractor) insideAnyFunc(pos token.Pos, af *ast.File) bool {
	for _, decl := range af.Decls {
		if fd, ok := decl.(*ast.FuncDecl); ok && fd.Body != nil {
			if pos >= fd.Body.Pos() && pos <= fd.Body.End() {
				return true
			}
		}
	}
	return false
}

func parseInvariantComment(text string) (string, bool) {
	t := strings.TrimSpace(text)
	t = strings.TrimPrefix(t, "//")
	t = strings.TrimSpace(t)
	if strings.HasPrefix(t, "danger:invariant ") {
		return strings.TrimSpace(strings.TrimPrefix(t, "danger:invariant ")), true
	}
	if strings.HasPrefix(t, "danger:invariant:") {
		return strings.TrimSpace(strings.TrimPrefix(t, "danger:invariant:")), true
	}
	return "", false
}

func (ex *extractor) parseInvariantExpr(raw string) (Expr, error) {
	node, err := parser.ParseExpr(raw)
	if err != nil {
		return Expr{}, err
	}
	return ex.pureExpr(node, nil), nil
}

func (ex *extractor) locOf(pos token.Pos) Loc {
	if !pos.IsValid() {
		return Loc{}
	}
	p := ex.fset.Position(pos)
	file := p.Filename
	if rel, err := filepath.Rel(ex.baseDir, file); err == nil && !strings.HasPrefix(rel, "..") {
		file = rel
	} else {
		file = filepath.Base(file)
	}
	return Loc{File: file, Line: p.Line}
}

func (ex *extractor) collectGenDecl(gd *ast.GenDecl) {
	switch gd.Tok {
	case token.CONST:
		var iotaVal int64
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, name := range vs.Names {
				if i < len(vs.Values) {
					if v, ok := ex.evalConstInt(vs.Values[i]); ok {
						ex.consts[name.Name] = v
					} else if b, ok := ex.evalConstBool(vs.Values[i]); ok {
						ex.boolConsts[name.Name] = b
					}
				} else {
					ex.consts[name.Name] = iotaVal
				}
				iotaVal++
			}
		}
	case token.TYPE:
		for _, spec := range gd.Specs {
			ts, ok := spec.(*ast.TypeSpec)
			if !ok {
				continue
			}
			st, ok := ts.Type.(*ast.StructType)
			if !ok {
				continue
			}
			sd := &structDef{
				Name:   ts.Name.Name,
				Fields: make(map[string]*structFieldInfo),
			}
			if st.Fields != nil {
				for _, f := range st.Fields.List {
					info := classifyFieldType(f.Type)
					if len(f.Names) == 0 {
						// Embedded field (e.g. sync.Mutex)
						tn := baseTypeName(f.Type)
						if tn != "" {
							cp := *info
							cp.Name = tn
							sd.Fields[tn] = &cp
						}
					}
					for _, fn := range f.Names {
						cp := *info
						cp.Name = fn.Name
						sd.Fields[fn.Name] = &cp
					}
				}
			}
			ex.structs[ts.Name.Name] = sd
		}
	case token.VAR:
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			for i, name := range vs.Names {
				decl := &SharedDecl{
					Name: name.Name,
					Loc:  ex.locOf(name.Pos()),
				}
				if vs.Type != nil {
					fi := classifyFieldType(vs.Type)
					decl.IsMutex = fi.IsMutex
					decl.IsRWMutex = fi.IsRWMutex
					decl.IsWG = fi.IsWG
					decl.IsAtomic = fi.IsAtomic
					decl.IsChan = fi.IsChan
					decl.IsBool = fi.IsBool
				}
				if i < len(vs.Values) {
					val := vs.Values[i]
					if v, ok := ex.evalConstInt(val); ok {
						decl.InitInt = v
					} else if b, ok := ex.evalConstBool(val); ok {
						decl.InitBool = b
						decl.IsBool = true
					} else if capVal, ok := ex.matchMakeChan(val); ok {
						decl.IsChan = true
						decl.ChanCap = capVal
					}
				}
				ex.prog.Shared[name.Name] = decl
			}
		}
	}
}

func classifyFieldType(t ast.Expr) *structFieldInfo {
	info := &structFieldInfo{}
	switch tt := t.(type) {
	case *ast.StarExpr:
		return classifyFieldType(tt.X)
	case *ast.IndexExpr:
		return classifyFieldType(tt.X)
	case *ast.IndexListExpr:
		return classifyFieldType(tt.X)
	case *ast.ChanType:
		info.IsChan = true
		info.TypeName = "chan"
	case *ast.Ident:
		info.TypeName = tt.Name
		if tt.Name == "bool" {
			info.IsBool = true
		}
	case *ast.SelectorExpr:
		if pkg, ok := tt.X.(*ast.Ident); ok {
			full := pkg.Name + "." + tt.Sel.Name
			info.TypeName = full
			switch full {
			case "sync.Mutex":
				info.IsMutex = true
			case "sync.RWMutex":
				info.IsRWMutex = true
			case "sync.WaitGroup":
				info.IsWG = true
			case "atomic.Int32", "atomic.Int64", "atomic.Uint32", "atomic.Uint64", "atomic.Bool":
				info.IsAtomic = true
				if tt.Sel.Name == "Bool" {
					info.IsBool = true
				}
			}
		}
	}
	return info
}

func baseTypeName(t ast.Expr) string {
	switch tt := t.(type) {
	case *ast.StarExpr:
		return baseTypeName(tt.X)
	case *ast.IndexExpr:
		return baseTypeName(tt.X)
	case *ast.IndexListExpr:
		return baseTypeName(tt.X)
	case *ast.Ident:
		return tt.Name
	case *ast.SelectorExpr:
		return tt.Sel.Name
	}
	return ""
}

func (ex *extractor) evalConstInt(e ast.Expr) (int64, bool) {
	switch n := e.(type) {
	case *ast.BasicLit:
		if n.Kind == token.INT {
			v, err := strconv.ParseInt(strings.ReplaceAll(n.Value, "_", ""), 0, 64)
			return v, err == nil
		}
	case *ast.Ident:
		v, ok := ex.consts[n.Name]
		return v, ok
	case *ast.UnaryExpr:
		v, ok := ex.evalConstInt(n.X)
		if !ok {
			return 0, false
		}
		if n.Op == token.SUB {
			return -v, true
		}
		if n.Op == token.ADD {
			return v, true
		}
	case *ast.BinaryExpr:
		l, ok1 := ex.evalConstInt(n.X)
		r, ok2 := ex.evalConstInt(n.Y)
		if !ok1 || !ok2 {
			return 0, false
		}
		switch n.Op {
		case token.ADD:
			return l + r, true
		case token.SUB:
			return l - r, true
		case token.MUL:
			return l * r, true
		case token.QUO:
			if r != 0 {
				return l / r, true
			}
		}
	case *ast.ParenExpr:
		return ex.evalConstInt(n.X)
	}
	return 0, false
}

func (ex *extractor) evalConstBool(e ast.Expr) (bool, bool) {
	if id, ok := e.(*ast.Ident); ok {
		if id.Name == "true" {
			return true, true
		}
		if id.Name == "false" {
			return false, true
		}
		if v, exists := ex.boolConsts[id.Name]; exists {
			return v, true
		}
	}
	return false, false
}

func (ex *extractor) matchMakeChanExpr(e ast.Expr) (ast.Expr, bool) {
	call, ok := e.(*ast.CallExpr)
	if !ok {
		return nil, false
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok || id.Name != "make" || len(call.Args) == 0 {
		return nil, false
	}
	if _, ok := call.Args[0].(*ast.ChanType); !ok {
		return nil, false
	}
	if len(call.Args) >= 2 {
		return call.Args[1], true
	}
	return nil, true
}

func (ex *extractor) matchMakeChan(e ast.Expr) (int, bool) {
	capExpr, ok := ex.matchMakeChanExpr(e)
	if !ok {
		return 0, false
	}
	if capExpr != nil {
		if v, ok := ex.evalConstInt(capExpr); ok {
			return int(v), true
		}
	}
	return 0, true
}

// funcBuilder lowers one Go function or goroutine body into a flat Inst slice.
type funcBuilder struct {
	ex           *extractor
	fn           *FuncModel
	sharedVars   map[string]string // local name -> shared store key
	structVars   map[string]string // local var name -> struct type name
	chanVars     map[string]bool   // local var is a channel
	mutexVars    map[string]bool   // local var is a mutex
	rwMutexVars  map[string]bool   // local var is an rwmutex
	wgVars       map[string]bool   // local var is a WaitGroup
	atomicVars   map[string]bool   // local var is an atomic
	sliceParams  map[string]int64  // parameter name -> synthesized model length (e.g. 2 for slices, 0 for variadic)
	localVars    map[string]bool
	defers       []ast.Stmt
	loopStack    []loopTargets
	emittedInvs  map[token.Pos]bool
	recvAlias    string            // when inlining a method: receiver ident -> prefix
	recvTarget   string
	retDst       string            // when inlining a call: local dst for return value
	inlining     bool
	inlineBreaks []int             // jump instructions to patch to end of inlined function
}

type loopTargets struct {
	breakJumps    []int
	continueJumps []int
}

func (ex *extractor) lowerFunc(
	name string,
	fd *ast.FuncDecl,
	capturedShared map[string]string,
	capturedTypes map[string]string,
	callSite Loc,
) *FuncModel {
	fm := &FuncModel{
		Name: name,
		Loc:  ex.locOf(fd.Pos()),
	}
	fb := &funcBuilder{
		ex:          ex,
		fn:          fm,
		sharedVars:  make(map[string]string),
		structVars:  make(map[string]string),
		chanVars:    make(map[string]bool),
		mutexVars:   make(map[string]bool),
		rwMutexVars: make(map[string]bool),
		wgVars:      make(map[string]bool),
		atomicVars:  make(map[string]bool),
		sliceParams: make(map[string]int64),
		localVars:   make(map[string]bool),
		emittedInvs: make(map[token.Pos]bool),
	}
	// Pre-populate package-level shared vars.
	for sname, sdecl := range ex.prog.Shared {
		fb.sharedVars[sname] = sname
		if sdecl.IsMutex {
			fb.mutexVars[sname] = true
		}
		if sdecl.IsRWMutex {
			fb.rwMutexVars[sname] = true
		}
		if sdecl.IsWG {
			fb.wgVars[sname] = true
		}
		if sdecl.IsAtomic {
			fb.atomicVars[sname] = true
		}
		if sdecl.IsChan {
			fb.chanVars[sname] = true
		}
	}
	for k, v := range capturedShared {
		fb.sharedVars[k] = v
		if sd, ok := ex.prog.Shared[v]; ok {
			if sd.IsChan {
				fb.chanVars[k] = true
			}
			if sd.IsMutex {
				fb.mutexVars[k] = true
			}
			if sd.IsRWMutex {
				fb.rwMutexVars[k] = true
			}
			if sd.IsWG {
				fb.wgVars[k] = true
			}
			if sd.IsAtomic {
				fb.atomicVars[k] = true
			}
		}
	}
	for k, v := range capturedTypes {
		fb.structVars[k] = v
	}
	if fd.Type != nil && fd.Type.Params != nil {
		for _, p := range fd.Type.Params.List {
			fi := classifyFieldType(p.Type)
			_, isSlice := p.Type.(*ast.ArrayType)
			_, isVariadic := p.Type.(*ast.Ellipsis)
			for _, pn := range p.Names {
				fm.Params = append(fm.Params, pn.Name)
				fb.localVars[pn.Name] = true
				fb.registerType(pn.Name, fi)
				if isSlice {
					fb.sliceParams[pn.Name] = 2
				} else if isVariadic {
					fb.sliceParams[pn.Name] = 0
				}
			}
		}
	}

	// Pre-scan for variables captured by nested `go func(...)` closures so we promote them to shared!
	captured := findClosureCaptures(fd.Body, fb.localVars)
	for v := range captured {
		if _, already := fb.sharedVars[v]; !already {
			key := name + "::" + v
			fb.sharedVars[v] = key
			if _, exists := ex.prog.Shared[key]; !exists {
				ex.prog.Shared[key] = &SharedDecl{
					Name: key,
					Loc:  fm.Loc,
				}
			}
		}
	}

	fb.lowerBody(fd, callSite, ex.locOf(fd.Body.Rbrace))
	fb.emit(Inst{
		Kind:   OpReturn,
		Loc:    ex.locOf(fd.Body.Rbrace),
		Source: "return",
	})
	return fm
}

// findClosureCaptures identifies outer local variables referenced inside any `go func` literal.
func findClosureCaptures(body *ast.BlockStmt, params map[string]bool) map[string]bool {
	captured := make(map[string]bool)
	declaredOuter := make(map[string]bool)
	for p := range params {
		declaredOuter[p] = true
	}
	var walkOuter func(n ast.Node)
	walkOuter = func(n ast.Node) {
		if n == nil {
			return
		}
		switch s := n.(type) {
		case *ast.AssignStmt:
			if s.Tok == token.DEFINE {
				for _, lhs := range s.Lhs {
					if id, ok := lhs.(*ast.Ident); ok && id.Name != "_" {
						declaredOuter[id.Name] = true
					}
				}
			}
		case *ast.DeclStmt:
			if gd, ok := s.Decl.(*ast.GenDecl); ok && gd.Tok == token.VAR {
				for _, spec := range gd.Specs {
					if vs, ok := spec.(*ast.ValueSpec); ok {
						for _, nm := range vs.Names {
							declaredOuter[nm.Name] = true
						}
					}
				}
			}
		case *ast.RangeStmt:
			if s.Tok == token.DEFINE {
				if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
					declaredOuter[id.Name] = true
				}
				if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
					declaredOuter[id.Name] = true
				}
			}
		case *ast.GoStmt:
			if fl, ok := s.Call.Fun.(*ast.FuncLit); ok {
				closureParams := make(map[string]bool)
				if fl.Type.Params != nil {
					for _, p := range fl.Type.Params.List {
						for _, pn := range p.Names {
							closureParams[pn.Name] = true
						}
					}
				}
				closureLocals := make(map[string]bool)
				ast.Inspect(fl.Body, func(cn ast.Node) bool {
					if as, ok := cn.(*ast.AssignStmt); ok && as.Tok == token.DEFINE {
						for _, lhs := range as.Lhs {
							if id, ok := lhs.(*ast.Ident); ok {
								closureLocals[id.Name] = true
							}
						}
					}
					if id, ok := cn.(*ast.Ident); ok {
						if declaredOuter[id.Name] && !closureParams[id.Name] && !closureLocals[id.Name] {
							captured[id.Name] = true
						}
					}
					return true
				})
				return
			}
		}
		ast.Inspect(n, func(child ast.Node) bool {
			if child == n {
				return true
			}
			if _, ok := child.(*ast.GoStmt); ok {
				walkOuter(child)
				return false
			}
			if as, ok := child.(*ast.AssignStmt); ok && as.Tok == token.DEFINE {
				for _, lhs := range as.Lhs {
					if id, ok := lhs.(*ast.Ident); ok && id.Name != "_" {
						declaredOuter[id.Name] = true
					}
				}
			}
			if rs, ok := child.(*ast.RangeStmt); ok && rs.Tok == token.DEFINE {
				if id, ok := rs.Key.(*ast.Ident); ok && id.Name != "_" {
					declaredOuter[id.Name] = true
				}
				if id, ok := rs.Value.(*ast.Ident); ok && id.Name != "_" {
					declaredOuter[id.Name] = true
				}
			}
			if ds, ok := child.(*ast.DeclStmt); ok {
				walkOuter(ds)
				return false
			}
			return true
		})
	}
	walkOuter(body)
	return captured
}

func (fb *funcBuilder) registerType(name string, fi *structFieldInfo) {
	if fi.IsMutex {
		fb.mutexVars[name] = true
	}
	if fi.IsRWMutex {
		fb.rwMutexVars[name] = true
	}
	if fi.IsWG {
		fb.wgVars[name] = true
	}
	if fi.IsAtomic {
		fb.atomicVars[name] = true
		if sk, ok := fb.sharedVars[name]; ok {
			if sd, ok := fb.ex.prog.Shared[sk]; ok {
				sd.IsAtomic = true
			}
		}
	}
	if fi.IsChan {
		fb.chanVars[name] = true
	}
	if _, ok := fb.ex.structs[fi.TypeName]; ok {
		fb.structVars[name] = fi.TypeName
	}
}

func (fb *funcBuilder) newTemp() string {
	fb.ex.tempSeq++
	return fmt.Sprintf("__t%d", fb.ex.tempSeq)
}

func (fb *funcBuilder) emit(inst Inst) int {
	idx := len(fb.fn.Insts)
	fb.fn.Insts = append(fb.fn.Insts, inst)
	return idx
}

func (fb *funcBuilder) checkInlineInvariants(from, to token.Pos) {
	for _, cg := range fb.ex.comments {
		for _, c := range cg.List {
			if c.Pos() >= from && c.Pos() <= to && !fb.emittedInvs[c.Pos()] {
				if raw, ok := parseInvariantComment(c.Text); ok {
					fb.emittedInvs[c.Pos()] = true
					if expr, err := fb.ex.parseInvariantExpr(raw); err == nil {
						// Rewrite variable names in inline invariant to match shared keys.
						rewritten := fb.rewriteSharedExpr(expr)
						fb.emit(Inst{
							Kind:    OpAssert,
							Loc:     fb.ex.locOf(c.Pos()),
							Source:  "//danger:invariant " + raw,
							Expr:    rewritten,
							Message: raw,
						})
					}
				}
			}
		}
	}
}

func (fb *funcBuilder) rewriteSharedExpr(e Expr) Expr {
	switch e.Kind {
	case ExprVar:
		if sk, ok := fb.sharedVars[e.Name]; ok {
			return Expr{Kind: ExprVar, Name: sk}
		}
		return e
	case ExprUnary:
		l := fb.rewriteSharedExpr(*e.Left)
		return Expr{Kind: ExprUnary, Op: e.Op, Left: &l}
	case ExprBinary:
		l := fb.rewriteSharedExpr(*e.Left)
		r := fb.rewriteSharedExpr(*e.Right)
		return Expr{Kind: ExprBinary, Op: e.Op, Left: &l, Right: &r}
	}
	return e
}

func (fb *funcBuilder) lowerBlock(blk *ast.BlockStmt) {
	if blk == nil {
		return
	}
	prevPos := blk.Lbrace
	for _, stmt := range blk.List {
		fb.checkInlineInvariants(prevPos, stmt.Pos())
		fb.lowerStmt(stmt)
		prevPos = stmt.End()
	}
	fb.checkInlineInvariants(prevPos, blk.Rbrace)
}

func (fb *funcBuilder) emitDefers(loc Loc) {
	if len(fb.defers) == 0 {
		return
	}
	savedDefers := fb.defers
	savedInlining := fb.inlining
	savedBreaks := fb.inlineBreaks
	savedRetDst := fb.retDst
	fb.defers = nil
	for i := len(savedDefers) - 1; i >= 0; i-- {
		if blk, ok := savedDefers[i].(*ast.BlockStmt); ok {
			// A `return` inside `defer func() { ... }()` exits only the deferred closure,
			// not the enclosing function, and must never re-enter outer defers.
			fb.inlining = true
			fb.inlineBreaks = nil
			fb.retDst = ""
			fb.lowerBlock(blk)
			fb.emitDefers(loc)
			endPC := len(fb.fn.Insts)
			for _, jmpIdx := range fb.inlineBreaks {
				fb.fn.Insts[jmpIdx].Target = endPC
			}
		} else {
			fb.lowerStmt(savedDefers[i])
		}
	}
	fb.defers = savedDefers
	fb.inlining = savedInlining
	fb.inlineBreaks = savedBreaks
	fb.retDst = savedRetDst
}

// resolveSharedKey checks if an AST expression refers to a shared variable or struct field.
func (fb *funcBuilder) resolveSharedKey(e ast.Expr) (string, bool) {
	switch n := e.(type) {
	case *ast.Ident:
		if n.Name == fb.recvAlias && fb.recvTarget != "" {
			return fb.recvTarget, true
		}
		if key, ok := fb.sharedVars[n.Name]; ok {
			return key, true
		}
	case *ast.SelectorExpr:
		baseName := ""
		if id, ok := n.X.(*ast.Ident); ok {
			if id.Name == fb.recvAlias && fb.recvTarget != "" {
				baseName = fb.recvTarget
			} else if key, ok := fb.sharedVars[id.Name]; ok {
				baseName = key
			} else {
				baseName = id.Name
			}
		}
		if baseName != "" {
			fieldKey := baseName + "." + n.Sel.Name
			if _, exists := fb.ex.prog.Shared[fieldKey]; !exists {
				// Auto-register struct field as shared if the base is a known struct or shared.
				if _, isStruct := fb.structVars[baseName]; isStruct || strings.Contains(baseName, "::") || fb.sharedVars[baseName] != "" {
					decl := &SharedDecl{Name: fieldKey, Loc: fb.ex.locOf(n.Pos())}
					if stName, ok := fb.structVars[baseName]; ok {
						if sd, ok := fb.ex.structs[stName]; ok {
							if fi, ok := sd.Fields[n.Sel.Name]; ok {
								decl.IsMutex = fi.IsMutex
								decl.IsRWMutex = fi.IsRWMutex
								decl.IsWG = fi.IsWG
								decl.IsAtomic = fi.IsAtomic
								decl.IsChan = fi.IsChan
								decl.IsBool = fi.IsBool
							}
						}
					}
					fb.ex.prog.Shared[fieldKey] = decl
					return fieldKey, true
				}
			} else {
				return fieldKey, true
			}
		}
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			return fb.resolveSharedKey(n.X)
		}
	}
	return "", false
}

func (fb *funcBuilder) isAtomicKey(key string) bool {
	if sd, ok := fb.ex.prog.Shared[key]; ok && sd.IsAtomic {
		return true
	}
	return fb.atomicVars[key]
}

// lowerExpr evaluates an expression, emitting OpLoadShared for any shared reads so
// concurrent interleavings between reads and writes are faithfully explored!
func (fb *funcBuilder) lowerExpr(e ast.Expr, loc Loc) Expr {
	if e == nil {
		return ConstInt(0)
	}
	switch n := e.(type) {
	case *ast.BasicLit:
		switch n.Kind {
		case token.INT:
			v, _ := strconv.ParseInt(strings.ReplaceAll(n.Value, "_", ""), 0, 64)
			return ConstInt(v)
		case token.STRING:
			s, _ := strconv.Unquote(n.Value)
			return Expr{Kind: ExprConst, Str: s}
		}
		return ConstInt(0)
	case *ast.Ident:
		if n.Name == "true" {
			return ConstBool(true)
		}
		if n.Name == "false" {
			return ConstBool(false)
		}
		if n.Name == "nil" {
			return ConstInt(0)
		}
		if v, ok := fb.ex.consts[n.Name]; ok {
			return ConstInt(v)
		}
		if b, ok := fb.ex.boolConsts[n.Name]; ok {
			return ConstBool(b)
		}
		if key, ok := fb.resolveSharedKey(n); ok {
			sd := fb.ex.prog.Shared[key]
			if sd != nil && (sd.IsChan || sd.IsMutex || sd.IsRWMutex || sd.IsWG) {
				return VarExpr(key)
			}
			tmp := fb.newTemp()
			fb.emit(Inst{
				Kind:     OpLoadShared,
				Loc:      loc,
				Source:   fmt.Sprintf("read %s", n.Name),
				Dst:      tmp,
				Var:      key,
				IsAtomic: fb.isAtomicKey(key),
			})
			return VarExpr(tmp)
		}
		return VarExpr(n.Name)
	case *ast.ParenExpr:
		return fb.lowerExpr(n.X, loc)
	case *ast.UnaryExpr:
		if n.Op == token.ARROW {
			// Channel receive expression: <-ch
			chExpr := fb.lowerChanRef(n.X)
			tmp := fb.newTemp()
			fb.fn.HasConcur = true
			fb.emit(Inst{
				Kind:   OpChanRecv,
				Loc:    loc,
				Source: fmt.Sprintf("<-%s", exprText(n.X)),
				Dst:    tmp,
				Var:    chExpr,
			})
			return VarExpr(tmp)
		}
		if n.Op == token.AND {
			return fb.lowerExpr(n.X, loc)
		}
		sub := fb.lowerExpr(n.X, loc)
		return Expr{Kind: ExprUnary, Op: n.Op.String(), Left: &sub}
	case *ast.BinaryExpr:
		l := fb.lowerExpr(n.X, loc)
		r := fb.lowerExpr(n.Y, loc)
		return Expr{Kind: ExprBinary, Op: n.Op.String(), Left: &l, Right: &r}
	case *ast.SelectorExpr:
		if key, ok := fb.resolveSharedKey(n); ok {
			sd := fb.ex.prog.Shared[key]
			if sd != nil && (sd.IsChan || sd.IsMutex || sd.IsRWMutex || sd.IsWG) {
				return VarExpr(key)
			}
			tmp := fb.newTemp()
			fb.emit(Inst{
				Kind:     OpLoadShared,
				Loc:      loc,
				Source:   fmt.Sprintf("read %s", exprText(n)),
				Dst:      tmp,
				Var:      key,
				IsAtomic: fb.isAtomicKey(key),
			})
			return VarExpr(tmp)
		}
		return ConstInt(0)
	case *ast.CallExpr:
		if res, handled := fb.lowerCallExpr(n, loc); handled {
			return res
		}
		return ConstInt(0)
	case *ast.CompositeLit:
		return ConstInt(0)
	}
	return ConstInt(0)
}

func (fb *funcBuilder) lowerChanRef(e ast.Expr) string {
	if key, ok := fb.resolveSharedKey(e); ok {
		return key
	}
	if id, ok := e.(*ast.Ident); ok {
		return id.Name
	}
	if sel, ok := e.(*ast.SelectorExpr); ok {
		if id, ok := sel.X.(*ast.Ident); ok {
			base := id.Name
			if base == fb.recvAlias && fb.recvTarget != "" {
				base = fb.recvTarget
			} else if k, ok := fb.sharedVars[base]; ok {
				base = k
			}
			return base + "." + sel.Sel.Name
		}
	}
	return exprText(e)
}

func (fb *funcBuilder) lowerSyncRef(e ast.Expr) string {
	return fb.lowerChanRef(e)
}

func (fb *funcBuilder) lowerCallExpr(call *ast.CallExpr, loc Loc) (Expr, bool) {
	// 1. make(chan T, cap) — supports both constant and dynamic capacity expressions!
	if capExpr, ok := fb.ex.matchMakeChanExpr(call); ok {
		tmp := fb.newTemp()
		fb.fn.HasConcur = true
		capValExpr := ConstInt(0)
		if capExpr != nil {
			capValExpr = fb.lowerExpr(capExpr, loc)
		}
		fb.emit(Inst{
			Kind:   OpMakeChan,
			Loc:    loc,
			Source: fmt.Sprintf("make(chan, %s)", exprText(capExpr)),
			Dst:    tmp,
			Expr:   capValExpr,
		})
		return VarExpr(tmp), true
	}

	// 2. Builtin close(ch), panic(msg), len(...)
	if id, ok := call.Fun.(*ast.Ident); ok {
		switch id.Name {
		case "len":
			if len(call.Args) == 1 {
				if argID, ok := call.Args[0].(*ast.Ident); ok {
					if sz, exists := fb.sliceParams[argID.Name]; exists {
						return ConstInt(sz), true
					}
				}
				return ConstInt(0), true
			}
		case "close":
			if len(call.Args) == 1 {
				ch := fb.lowerChanRef(call.Args[0])
				fb.fn.HasConcur = true
				fb.emit(Inst{
					Kind:   OpChanClose,
					Loc:    loc,
					Source: fmt.Sprintf("close(%s)", exprText(call.Args[0])),
					Var:    ch,
				})
				return ConstInt(0), true
			}
		case "panic":
			msg := "panic"
			if len(call.Args) > 0 {
				msg = exprText(call.Args[0])
			}
			fb.emit(Inst{
				Kind:    OpPanic,
				Loc:     loc,
				Source:  fmt.Sprintf("panic(%s)", msg),
				Message: msg,
			})
			return ConstInt(0), true
		case "int", "int64", "uint64", "int32", "uint32", "uint":
			if len(call.Args) == 1 {
				return fb.lowerExpr(call.Args[0], loc), true
			}
		}
		// Top-level helper function inlining
		if fd, exists := fb.ex.funcDecls[id.Name]; exists {
			return fb.inlineFunctionCall(fd, "", "", call.Args, loc), true
		}
	}

	// 3. Selector calls: mu.Lock(), wg.Add(), atomic.*, struct methods, etc.
	if sel, ok := call.Fun.(*ast.SelectorExpr); ok {
		method := sel.Sel.Name
		// Package-level atomic.* functions: atomic.AddInt64(&x, 1), etc.
		if pkg, ok := sel.X.(*ast.Ident); ok && pkg.Name == "atomic" {
			return fb.lowerAtomicPkgCall(method, call.Args, loc)
		}
		target := fb.lowerSyncRef(sel.X)
		// Check struct method inlining first if target is a known struct instance!
		if stType := fb.resolveStructType(sel.X); stType != "" {
			if methods, ok := fb.ex.methodDecls[stType]; ok {
				if md, ok := methods[method]; ok {
					recvAlias := ""
					if md.Recv != nil && len(md.Recv.List) > 0 && len(md.Recv.List[0].Names) > 0 {
						recvAlias = md.Recv.List[0].Names[0].Name
					}
					return fb.inlineFunctionCall(md, recvAlias, target, call.Args, loc), true
				}
			}
		}
		// Standard sync / sync/atomic methods:
		switch method {
		case "Lock":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpMutexLock, Loc: loc, Source: fmt.Sprintf("%s.Lock()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "Unlock":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpMutexUnlock, Loc: loc, Source: fmt.Sprintf("%s.Unlock()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "RLock":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpRWMutexRLock, Loc: loc, Source: fmt.Sprintf("%s.RLock()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "RUnlock":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpRWMutexRUnlock, Loc: loc, Source: fmt.Sprintf("%s.RUnlock()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "Add":
			// Distinguish wg.Add(n) vs atomic.Int64.Add(n)
			if fb.isAtomicSyncRef(sel.X, target) {
				val := ConstInt(1)
				if len(call.Args) > 0 {
					val = fb.lowerExpr(call.Args[0], loc)
				}
				tmp := fb.newTemp()
				fb.fn.HasConcur = true
				fb.markAtomic(target)
				fb.emit(Inst{Kind: OpAtomicAdd, Loc: loc, Source: fmt.Sprintf("%s.Add(...)", exprText(sel.X)), Dst: tmp, Var: target, Expr: val, IsAtomic: true})
				return VarExpr(tmp), true
			}
			delta := ConstInt(1)
			if len(call.Args) > 0 {
				delta = fb.lowerExpr(call.Args[0], loc)
			}
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpWGAdd, Loc: loc, Source: fmt.Sprintf("%s.Add(...)", exprText(sel.X)), Var: target, Expr: delta})
			return ConstInt(0), true
		case "Done":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpWGDone, Loc: loc, Source: fmt.Sprintf("%s.Done()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "Wait":
			fb.fn.HasConcur = true
			fb.emit(Inst{Kind: OpWGWait, Loc: loc, Source: fmt.Sprintf("%s.Wait()", exprText(sel.X)), Var: target})
			return ConstInt(0), true
		case "Load":
			tmp := fb.newTemp()
			fb.fn.HasConcur = true
			fb.markAtomic(target)
			fb.emit(Inst{Kind: OpAtomicLoad, Loc: loc, Source: fmt.Sprintf("%s.Load()", exprText(sel.X)), Dst: tmp, Var: target, IsAtomic: true})
			return VarExpr(tmp), true
		case "Store":
			val := ConstInt(0)
			if len(call.Args) > 0 {
				val = fb.lowerExpr(call.Args[0], loc)
			}
			fb.fn.HasConcur = true
			fb.markAtomic(target)
			fb.emit(Inst{Kind: OpAtomicStore, Loc: loc, Source: fmt.Sprintf("%s.Store(...)", exprText(sel.X)), Var: target, Expr: val, IsAtomic: true})
			return ConstInt(0), true
		case "Swap":
			val := ConstInt(0)
			if len(call.Args) > 0 {
				val = fb.lowerExpr(call.Args[0], loc)
			}
			tmp := fb.newTemp()
			fb.fn.HasConcur = true
			fb.markAtomic(target)
			fb.emit(Inst{Kind: OpAtomicSwap, Loc: loc, Source: fmt.Sprintf("%s.Swap(...)", exprText(sel.X)), Dst: tmp, Var: target, Expr: val, IsAtomic: true})
			return VarExpr(tmp), true
		case "CompareAndSwap":
			oldE := ConstInt(0)
			newE := ConstInt(0)
			if len(call.Args) >= 2 {
				oldE = fb.lowerExpr(call.Args[0], loc)
				newE = fb.lowerExpr(call.Args[1], loc)
			}
			tmp := fb.newTemp()
			fb.fn.HasConcur = true
			fb.markAtomic(target)
			fb.emit(Inst{Kind: OpAtomicCAS, Loc: loc, Source: fmt.Sprintf("%s.CompareAndSwap(...)", exprText(sel.X)), Dst: tmp, Var: target, Expr: oldE, Expr2: newE, IsAtomic: true})
			return VarExpr(tmp), true
		}
	}
	return ConstInt(0), false
}

func (fb *funcBuilder) isAtomicSyncRef(e ast.Expr, key string) bool {
	if fb.isAtomicKey(key) {
		return true
	}
	if id, ok := e.(*ast.Ident); ok && fb.atomicVars[id.Name] {
		return true
	}
	return false
}

func (fb *funcBuilder) markAtomic(key string) {
	fb.atomicVars[key] = true
	if sd, ok := fb.ex.prog.Shared[key]; ok {
		sd.IsAtomic = true
	} else {
		fb.ex.prog.Shared[key] = &SharedDecl{Name: key, IsAtomic: true}
	}
}

func (fb *funcBuilder) lowerAtomicPkgCall(fn string, args []ast.Expr, loc Loc) (Expr, bool) {
	if len(args) == 0 {
		return ConstInt(0), false
	}
	target := fb.lowerSyncRef(args[0])
	fb.markAtomic(target)
	fb.fn.HasConcur = true
	switch {
	case strings.HasPrefix(fn, "Load"):
		tmp := fb.newTemp()
		fb.emit(Inst{Kind: OpAtomicLoad, Loc: loc, Source: fmt.Sprintf("atomic.%s(%s)", fn, exprText(args[0])), Dst: tmp, Var: target, IsAtomic: true})
		return VarExpr(tmp), true
	case strings.HasPrefix(fn, "Store") && len(args) >= 2:
		val := fb.lowerExpr(args[1], loc)
		fb.emit(Inst{Kind: OpAtomicStore, Loc: loc, Source: fmt.Sprintf("atomic.%s(%s, ...)", fn, exprText(args[0])), Var: target, Expr: val, IsAtomic: true})
		return ConstInt(0), true
	case strings.HasPrefix(fn, "Add") && len(args) >= 2:
		val := fb.lowerExpr(args[1], loc)
		tmp := fb.newTemp()
		fb.emit(Inst{Kind: OpAtomicAdd, Loc: loc, Source: fmt.Sprintf("atomic.%s(%s, ...)", fn, exprText(args[0])), Dst: tmp, Var: target, Expr: val, IsAtomic: true})
		return VarExpr(tmp), true
	case strings.HasPrefix(fn, "Swap") && len(args) >= 2:
		val := fb.lowerExpr(args[1], loc)
		tmp := fb.newTemp()
		fb.emit(Inst{Kind: OpAtomicSwap, Loc: loc, Source: fmt.Sprintf("atomic.%s(%s, ...)", fn, exprText(args[0])), Dst: tmp, Var: target, Expr: val, IsAtomic: true})
		return VarExpr(tmp), true
	case strings.HasPrefix(fn, "CompareAndSwap") && len(args) >= 3:
		oldE := fb.lowerExpr(args[1], loc)
		newE := fb.lowerExpr(args[2], loc)
		tmp := fb.newTemp()
		fb.emit(Inst{Kind: OpAtomicCAS, Loc: loc, Source: fmt.Sprintf("atomic.%s(%s, ...)", fn, exprText(args[0])), Dst: tmp, Var: target, Expr: oldE, Expr2: newE, IsAtomic: true})
		return VarExpr(tmp), true
	}
	return ConstInt(0), false
}

func (fb *funcBuilder) resolveStructType(e ast.Expr) string {
	switch n := e.(type) {
	case *ast.Ident:
		if n.Name == fb.recvAlias && fb.recvTarget != "" {
			if st, ok := fb.structVars[fb.recvTarget]; ok {
				return st
			}
		}
		if st, ok := fb.structVars[n.Name]; ok {
			return st
		}
		if key, ok := fb.sharedVars[n.Name]; ok {
			if st, ok := fb.structVars[key]; ok {
				return st
			}
		}
	case *ast.UnaryExpr:
		if n.Op == token.AND {
			return fb.resolveStructType(n.X)
		}
	case *ast.CompositeLit:
		return baseTypeName(n.Type)
	}
	return ""
}

// Expand known functions and methods until a declaration repeats on the
// current path. Mark that exact call site, so recursion in an untaken branch
// or an unrelated function does not stop a different entry.
func (fb *funcBuilder) lowerBody(fd *ast.FuncDecl, loc, end Loc) {
	ex := fb.ex
	if ex.expandErr != nil {
		return
	}
	if ex.active[fd] {
		fb.emit(Inst{
			Kind:    OpUnsupportedCall,
			Loc:     loc,
			Message: "recursive call to " + fd.Name.Name + " is unsupported",
		})
		return
	}
	// Acyclic graphs can still expand exponentially. Bound the extractor's
	// stack and duplicated source per package, independently of state counts.
	if len(ex.active) > 0 {
		const maxDepth, maxBytes = 512, 8 << 20
		size := int(fd.Body.End() - fd.Body.Pos())
		if len(ex.active) >= maxDepth {
			ex.expandErr = fmt.Errorf("%s: Go call expansion budget exhausted at %s (%d active bodies)", loc, fd.Name.Name, maxDepth)
			return
		}
		if size > maxBytes-ex.expanded {
			ex.expandErr = fmt.Errorf("%s: Go call expansion budget exhausted at %s (limit %d bytes)", loc, fd.Name.Name, maxBytes)
			return
		}
		ex.expanded += size
	}
	ex.active[fd] = true
	defer delete(ex.active, fd)
	fb.lowerBlock(fd.Body)
	fb.emitDefers(end)
}

func (fb *funcBuilder) inlineFunctionCall(fd *ast.FuncDecl, recvAlias, recvTarget string, args []ast.Expr, loc Loc) Expr {
	retTmp := fb.newTemp()
	// Save builder state that belongs to the outer function.
	savedDefers := fb.defers
	savedRecvAlias := fb.recvAlias
	savedRecvTarget := fb.recvTarget
	savedRetDst := fb.retDst
	savedInlining := fb.inlining
	savedBreaks := fb.inlineBreaks

	fb.defers = nil
	fb.recvAlias = recvAlias
	fb.recvTarget = recvTarget
	fb.retDst = retTmp
	fb.inlining = true
	fb.inlineBreaks = nil

	// Bind formal parameters.
	argIdx := 0
	if fd.Type != nil && fd.Type.Params != nil {
		for _, p := range fd.Type.Params.List {
			for _, pn := range p.Names {
				if argIdx < len(args) {
					val := fb.lowerExpr(args[argIdx], loc)
					fb.emit(Inst{
						Kind:   OpEvalAssign,
						Loc:    loc,
						Source: fmt.Sprintf("%s = arg", pn.Name),
						Dst:    pn.Name,
						Expr:   val,
					})
					if k, ok := fb.resolveSharedKey(args[argIdx]); ok {
						fb.sharedVars[pn.Name] = k
					}
					if st := fb.resolveStructType(args[argIdx]); st != "" {
						fb.structVars[pn.Name] = st
					}
				}
				argIdx++
			}
		}
	}

	fb.lowerBody(fd, loc, loc)
	endPC := len(fb.fn.Insts)
	for _, jmpIdx := range fb.inlineBreaks {
		fb.fn.Insts[jmpIdx].Target = endPC
	}

	fb.defers = savedDefers
	fb.recvAlias = savedRecvAlias
	fb.recvTarget = savedRecvTarget
	fb.retDst = savedRetDst
	fb.inlining = savedInlining
	fb.inlineBreaks = savedBreaks
	return VarExpr(retTmp)
}

func (fb *funcBuilder) lowerStmt(stmt ast.Stmt) {
	if stmt == nil {
		return
	}
	loc := fb.ex.locOf(stmt.Pos())
	switch s := stmt.(type) {
	case *ast.BlockStmt:
		fb.lowerBlock(s)

	case *ast.DeclStmt:
		gd, ok := s.Decl.(*ast.GenDecl)
		if !ok || gd.Tok != token.VAR {
			return
		}
		for _, spec := range gd.Specs {
			vs, ok := spec.(*ast.ValueSpec)
			if !ok {
				continue
			}
			var fi *structFieldInfo
			if vs.Type != nil {
				fi = classifyFieldType(vs.Type)
			}
			for i, nm := range vs.Names {
				if nm.Name == "_" {
					continue
				}
				fb.localVars[nm.Name] = true
				if fi != nil {
					fb.registerType(nm.Name, fi)
					fb.initStructFieldsIfNeeded(nm.Name, fi.TypeName, nil, loc)
				}
				if i < len(vs.Values) {
					fb.lowerAssignOne(nm, vs.Values[i], token.DEFINE, loc)
				} else if key, ok := fb.sharedVars[nm.Name]; ok {
					sd := fb.ex.prog.Shared[key]
					if fi != nil && sd != nil {
						sd.IsMutex = fi.IsMutex
						sd.IsRWMutex = fi.IsRWMutex
						sd.IsWG = fi.IsWG
						sd.IsAtomic = fi.IsAtomic
						sd.IsChan = fi.IsChan
						sd.IsBool = fi.IsBool
					}
					if sd != nil && !sd.IsMutex && !sd.IsRWMutex && !sd.IsWG && !sd.IsChan {
						fb.emit(Inst{
							Kind:     OpStoreShared,
							Loc:      loc,
							Source:   fmt.Sprintf("var %s = 0", nm.Name),
							Var:      key,
							Expr:     ConstInt(0),
							IsAtomic: sd.IsAtomic,
						})
					}
				} else if fi == nil || (!fi.IsMutex && !fi.IsRWMutex && !fi.IsWG && !fi.IsChan) {
					fb.emit(Inst{
						Kind:   OpEvalAssign,
						Loc:    loc,
						Source: fmt.Sprintf("var %s = 0", nm.Name),
						Dst:    nm.Name,
						Expr:   ConstInt(0),
					})
				}
			}
		}

	case *ast.AssignStmt:
		// Special case: v, ok := <-ch
		if len(s.Lhs) == 2 && len(s.Rhs) == 1 {
			if u, ok := s.Rhs[0].(*ast.UnaryExpr); ok && u.Op == token.ARROW {
				ch := fb.lowerChanRef(u.X)
				dst := "_"
				okDst := "_"
				if id, ok := s.Lhs[0].(*ast.Ident); ok {
					dst = id.Name
					fb.localVars[dst] = true
				}
				if id, ok := s.Lhs[1].(*ast.Ident); ok {
					okDst = id.Name
					fb.localVars[okDst] = true
				}
				fb.fn.HasConcur = true
				fb.emit(Inst{
					Kind:   OpChanRecv,
					Loc:    loc,
					Source: fmt.Sprintf("%s, %s := <-%s", dst, okDst, exprText(u.X)),
					Dst:    dst,
					OkDst:  okDst,
					Var:    ch,
				})
				return
			}
		}
		for i := 0; i < len(s.Lhs) && i < len(s.Rhs); i++ {
			fb.lowerAssignOne(s.Lhs[i], s.Rhs[i], s.Tok, loc)
		}

	case *ast.IncDecStmt:
		op := "+"
		if s.Tok == token.DEC {
			op = "-"
		}
		// Crucial for concurrency checking: `x++` on a shared variable MUST be lowered as
		// separate LoadShared + arithmetic + StoreShared so lost updates & data races are caught!
		cur := fb.lowerExpr(s.X, loc)
		one := ConstInt(1)
		next := Expr{Kind: ExprBinary, Op: op, Left: &cur, Right: &one}
		if key, ok := fb.resolveSharedKey(s.X); ok {
			fb.emit(Inst{
				Kind:     OpStoreShared,
				Loc:      loc,
				Source:   fmt.Sprintf("%s%s", exprText(s.X), s.Tok.String()),
				Var:      key,
				Expr:     next,
				IsAtomic: fb.isAtomicKey(key),
			})
		} else if id, ok := s.X.(*ast.Ident); ok {
			fb.emit(Inst{
				Kind:   OpEvalAssign,
				Loc:    loc,
				Source: fmt.Sprintf("%s%s", id.Name, s.Tok.String()),
				Dst:    id.Name,
				Expr:   next,
			})
		}

	case *ast.SendStmt:
		ch := fb.lowerChanRef(s.Chan)
		val := fb.lowerExpr(s.Value, loc)
		fb.fn.HasConcur = true
		fb.emit(Inst{
			Kind:   OpChanSend,
			Loc:    loc,
			Source: fmt.Sprintf("%s <- %s", exprText(s.Chan), exprText(s.Value)),
			Var:    ch,
			Expr:   val,
		})

	case *ast.ExprStmt:
		fb.lowerExpr(s.X, loc)

	case *ast.DeferStmt:
		if fl, ok := s.Call.Fun.(*ast.FuncLit); ok {
			fb.defers = append(fb.defers, fl.Body)
		} else {
			fb.defers = append(fb.defers, &ast.ExprStmt{X: s.Call})
		}

	case *ast.GoStmt:
		fb.fn.HasConcur = true
		fb.lowerGoStmt(s, loc)

	case *ast.IfStmt:
		if s.Init != nil {
			fb.lowerStmt(s.Init)
		}
		cond := fb.lowerExpr(s.Cond, loc)
		brIdx := fb.emit(Inst{
			Kind:   OpBranch,
			Loc:    loc,
			Source: fmt.Sprintf("if %s", exprText(s.Cond)),
			Expr:   cond,
		})
		fb.lowerBlock(s.Body)
		if s.Else != nil {
			jmpEnd := fb.emit(Inst{Kind: OpJump, Loc: loc, Source: "end if"})
			fb.fn.Insts[brIdx].Target = len(fb.fn.Insts)
			fb.lowerStmt(s.Else)
			fb.fn.Insts[jmpEnd].Target = len(fb.fn.Insts)
		} else {
			fb.fn.Insts[brIdx].Target = len(fb.fn.Insts)
		}

	case *ast.ForStmt:
		if s.Init != nil {
			fb.lowerStmt(s.Init)
		}
		loopStart := len(fb.fn.Insts)
		brIdx := -1
		if s.Cond != nil {
			cond := fb.lowerExpr(s.Cond, loc)
			brIdx = fb.emit(Inst{
				Kind:   OpBranch,
				Loc:    loc,
				Source: fmt.Sprintf("for %s", exprText(s.Cond)),
				Expr:   cond,
			})
		}
		fb.loopStack = append(fb.loopStack, loopTargets{})
		fb.lowerBlock(s.Body)
		postPC := len(fb.fn.Insts)
		if s.Post != nil {
			fb.lowerStmt(s.Post)
		}
		fb.emit(Inst{Kind: OpJump, Loc: loc, Source: "loop back", Target: loopStart})
		loopEnd := len(fb.fn.Insts)
		if brIdx >= 0 {
			fb.fn.Insts[brIdx].Target = loopEnd
		}
		lt := fb.loopStack[len(fb.loopStack)-1]
		fb.loopStack = fb.loopStack[:len(fb.loopStack)-1]
		for _, bi := range lt.breakJumps {
			fb.fn.Insts[bi].Target = loopEnd
		}
		for _, ci := range lt.continueJumps {
			fb.fn.Insts[ci].Target = postPC
		}

	case *ast.RangeStmt:
		fb.lowerRangeStmt(s, loc)

	case *ast.SelectStmt:
		fb.fn.HasConcur = true
		fb.lowerSelectStmt(s, loc)

	case *ast.BranchStmt:
		if len(fb.loopStack) == 0 {
			return
		}
		idx := fb.emit(Inst{Kind: OpJump, Loc: loc, Source: s.Tok.String()})
		top := &fb.loopStack[len(fb.loopStack)-1]
		if s.Tok == token.BREAK {
			top.breakJumps = append(top.breakJumps, idx)
		} else if s.Tok == token.CONTINUE {
			top.continueJumps = append(top.continueJumps, idx)
		}

	case *ast.ReturnStmt:
		if fb.inlining {
			if len(s.Results) > 0 && fb.retDst != "" {
				val := fb.lowerExpr(s.Results[0], loc)
				fb.emit(Inst{Kind: OpEvalAssign, Loc: loc, Source: "return value", Dst: fb.retDst, Expr: val})
			}
			fb.emitDefers(loc)
			jmp := fb.emit(Inst{Kind: OpJump, Loc: loc, Source: "return (inlined)"})
			fb.inlineBreaks = append(fb.inlineBreaks, jmp)
		} else {
			for _, r := range s.Results {
				fb.lowerExpr(r, loc)
			}
			fb.emitDefers(loc)
			fb.emit(Inst{Kind: OpReturn, Loc: loc, Source: "return"})
		}
	}
}

func (fb *funcBuilder) initStructFieldsIfNeeded(varName, structType string, lit *ast.CompositeLit, loc Loc) {
	sd, ok := fb.ex.structs[structType]
	if !ok {
		return
	}
	fb.structVars[varName] = structType
	baseKey := varName
	if sk, ok := fb.sharedVars[varName]; ok {
		baseKey = sk
	} else {
		baseKey = fb.fn.Name + "::" + varName
		fb.sharedVars[varName] = baseKey
	}
	fb.structVars[baseKey] = structType

	// Collect literal field initializers if any.
	litVals := make(map[string]ast.Expr)
	if lit != nil {
		for _, elt := range lit.Elts {
			if kv, ok := elt.(*ast.KeyValueExpr); ok {
				if k, ok := kv.Key.(*ast.Ident); ok {
					litVals[k.Name] = kv.Value
				}
			}
		}
	}

	var fnames []string
	for fn := range sd.Fields {
		fnames = append(fnames, fn)
	}
	sort.Strings(fnames)
	for _, fn := range fnames {
		fi := sd.Fields[fn]
		fkey := baseKey + "." + fn
		decl := &SharedDecl{
			Name:      fkey,
			IsMutex:   fi.IsMutex,
			IsRWMutex: fi.IsRWMutex,
			IsWG:      fi.IsWG,
			IsAtomic:  fi.IsAtomic,
			IsChan:    fi.IsChan,
			IsBool:    fi.IsBool,
			Loc:       loc,
		}
		fb.ex.prog.Shared[fkey] = decl
		if valExpr, has := litVals[fn]; has {
			if capVal, isChan := fb.ex.matchMakeChan(valExpr); isChan {
				decl.IsChan = true
				decl.ChanCap = capVal
				fb.emit(Inst{
					Kind:   OpMakeChan,
					Loc:    loc,
					Source: fmt.Sprintf("%s.%s = make(chan, %d)", varName, fn, capVal),
					Dst:    fkey,
					Expr:   ConstInt(int64(capVal)),
				})
			} else {
				v := fb.lowerExpr(valExpr, loc)
				fb.emit(Inst{
					Kind:     OpStoreShared,
					Loc:      loc,
					Source:   fmt.Sprintf("%s.%s = ...", varName, fn),
					Var:      fkey,
					Expr:     v,
					IsAtomic: fi.IsAtomic,
				})
			}
		}
	}
}

func (fb *funcBuilder) lowerAssignOne(lhs, rhs ast.Expr, tok token.Token, loc Loc) {
	if id, ok := lhs.(*ast.Ident); ok && id.Name == "_" {
		fb.lowerExpr(rhs, loc)
		return
	}
	// Check for struct composite literal: c := &Counter{...} or c := Counter{...}
	if id, ok := lhs.(*ast.Ident); ok {
		fb.localVars[id.Name] = true
		var lit *ast.CompositeLit
		if u, ok := rhs.(*ast.UnaryExpr); ok && u.Op == token.AND {
			lit, _ = u.X.(*ast.CompositeLit)
		} else {
			lit, _ = rhs.(*ast.CompositeLit)
		}
		if lit != nil {
			if tn := baseTypeName(lit.Type); tn != "" {
				if _, isStruct := fb.ex.structs[tn]; isStruct {
					fb.initStructFieldsIfNeeded(id.Name, tn, lit, loc)
					return
				}
			}
		}
		// Check for make(chan T, cap) assigned directly to a var (constant or dynamic cap)
		if capExpr, ok := fb.ex.matchMakeChanExpr(rhs); ok {
			fb.chanVars[id.Name] = true
			dst := id.Name
			if key, ok := fb.sharedVars[id.Name]; ok {
				dst = key
			} else {
				dst = fb.fn.Name + "::" + id.Name
				fb.sharedVars[id.Name] = dst
			}
			capConst := 0
			capValExpr := ConstInt(0)
			if capExpr != nil {
				if v, ok := fb.ex.evalConstInt(capExpr); ok {
					capConst = int(v)
				}
				capValExpr = fb.lowerExpr(capExpr, loc)
			}
			if sd, ok := fb.ex.prog.Shared[dst]; ok {
				sd.IsChan = true
				sd.ChanCap = capConst
			} else {
				fb.ex.prog.Shared[dst] = &SharedDecl{
					Name:    dst,
					IsChan:  true,
					ChanCap: capConst,
					Loc:     loc,
				}
			}
			fb.fn.HasConcur = true
			srcCap := "0"
			if capExpr != nil {
				srcCap = exprText(capExpr)
			}
			fb.emit(Inst{
				Kind:   OpMakeChan,
				Loc:    loc,
				Source: fmt.Sprintf("%s := make(chan, %s)", id.Name, srcCap),
				Dst:    dst,
				Expr:   capValExpr,
			})
			return
		}
	}

	// Handle `self.ch = make(chan T, cap)` for struct fields / shared channel targets.
	if capExpr, ok := fb.ex.matchMakeChanExpr(rhs); ok {
		if key, ok := fb.resolveSharedKey(lhs); ok {
			capConst := 0
			capValExpr := ConstInt(0)
			if capExpr != nil {
				if v, ok := fb.ex.evalConstInt(capExpr); ok {
					capConst = int(v)
				}
				capValExpr = fb.lowerExpr(capExpr, loc)
			}
			if sd, ok := fb.ex.prog.Shared[key]; ok {
				sd.IsChan = true
				sd.ChanCap = capConst
			} else {
				fb.ex.prog.Shared[key] = &SharedDecl{
					Name:    key,
					IsChan:  true,
					ChanCap: capConst,
					Loc:     loc,
				}
			}
			fb.chanVars[key] = true
			fb.fn.HasConcur = true
			srcCap := "0"
			if capExpr != nil {
				srcCap = exprText(capExpr)
			}
			fb.emit(Inst{
				Kind:   OpMakeChan,
				Loc:    loc,
				Source: fmt.Sprintf("%s = make(chan, %s)", exprText(lhs), srcCap),
				Dst:    key,
				Expr:   capValExpr,
			})
			return
		}
	}

	// Compound assignments: +=, -=, *=, /=
	var rhsExpr Expr
	if tok != token.ASSIGN && tok != token.DEFINE {
		cur := fb.lowerExpr(lhs, loc)
		r := fb.lowerExpr(rhs, loc)
		op := strings.TrimSuffix(tok.String(), "=")
		rhsExpr = Expr{Kind: ExprBinary, Op: op, Left: &cur, Right: &r}
	} else {
		rhsExpr = fb.lowerExpr(rhs, loc)
	}

	if key, ok := fb.resolveSharedKey(lhs); ok {
		fb.emit(Inst{
			Kind:     OpStoreShared,
			Loc:      loc,
			Source:   fmt.Sprintf("%s %s %s", exprText(lhs), tok.String(), exprText(rhs)),
			Var:      key,
			Expr:     rhsExpr,
			IsAtomic: fb.isAtomicKey(key),
		})
	} else if id, ok := lhs.(*ast.Ident); ok {
		fb.emit(Inst{
			Kind:   OpEvalAssign,
			Loc:    loc,
			Source: fmt.Sprintf("%s %s %s", id.Name, tok.String(), exprText(rhs)),
			Dst:    id.Name,
			Expr:   rhsExpr,
		})
	}
}

func (fb *funcBuilder) lowerRangeStmt(s *ast.RangeStmt, loc Loc) {
	// Case 1: for v := range ch (channel range loop!)
	isChan := false
	chRef := fb.lowerChanRef(s.X)
	if fb.chanVars[chRef] {
		isChan = true
	} else if id, ok := s.X.(*ast.Ident); ok && fb.chanVars[id.Name] {
		isChan = true
	} else if sd, ok := fb.ex.prog.Shared[chRef]; ok && sd.IsChan {
		isChan = true
	}

	if isChan {
		fb.fn.HasConcur = true
		dst := "_"
		if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
			dst = id.Name
			fb.localVars[dst] = true
		}
		okTmp := fb.newTemp()
		loopStart := len(fb.fn.Insts)
		fb.emit(Inst{
			Kind:   OpChanRecv,
			Loc:    loc,
			Source: fmt.Sprintf("for %s := range %s", dst, exprText(s.X)),
			Dst:    dst,
			OkDst:  okTmp,
			Var:    chRef,
		})
		brIdx := fb.emit(Inst{
			Kind:   OpBranch,
			Loc:    loc,
			Source: "range channel open",
			Expr:   VarExpr(okTmp),
		})
		fb.loopStack = append(fb.loopStack, loopTargets{})
		fb.lowerBlock(s.Body)
		fb.emit(Inst{Kind: OpJump, Loc: loc, Source: "range next", Target: loopStart})
		loopEnd := len(fb.fn.Insts)
		fb.fn.Insts[brIdx].Target = loopEnd
		lt := fb.loopStack[len(fb.loopStack)-1]
		fb.loopStack = fb.loopStack[:len(fb.loopStack)-1]
		for _, bi := range lt.breakJumps {
			fb.fn.Insts[bi].Target = loopEnd
		}
		for _, ci := range lt.continueJumps {
			fb.fn.Insts[ci].Target = loopStart
		}
		return
	}

	// Case 2: for i := range N (integer range, Go 1.22+) or slice param / literal.
	bound := fb.lowerExpr(s.X, loc)
	if cl, ok := s.X.(*ast.CompositeLit); ok {
		bound = ConstInt(int64(len(cl.Elts)))
	} else if argID, ok := s.X.(*ast.Ident); ok {
		if sz, exists := fb.sliceParams[argID.Name]; exists {
			bound = ConstInt(sz)
		}
	}
	idxVar := fb.newTemp()
	if id, ok := s.Key.(*ast.Ident); ok && id.Name != "_" {
		idxVar = id.Name
		fb.localVars[idxVar] = true
	}
	fb.emit(Inst{Kind: OpEvalAssign, Loc: loc, Source: fmt.Sprintf("%s := 0", idxVar), Dst: idxVar, Expr: ConstInt(0)})
	loopStart := len(fb.fn.Insts)
	lhs := VarExpr(idxVar)
	cond := Expr{Kind: ExprBinary, Op: "<", Left: &lhs, Right: &bound}
	brIdx := fb.emit(Inst{Kind: OpBranch, Loc: loc, Source: fmt.Sprintf("for %s < ...", idxVar), Expr: cond})
	if id, ok := s.Value.(*ast.Ident); ok && id.Name != "_" {
		fb.localVars[id.Name] = true
		fb.emit(Inst{Kind: OpEvalAssign, Loc: loc, Source: fmt.Sprintf("%s = elem", id.Name), Dst: id.Name, Expr: VarExpr(idxVar)})
	}
	fb.loopStack = append(fb.loopStack, loopTargets{})
	fb.lowerBlock(s.Body)
	postPC := len(fb.fn.Insts)
	one := ConstInt(1)
	iv := VarExpr(idxVar)
	fb.emit(Inst{Kind: OpEvalAssign, Loc: loc, Source: fmt.Sprintf("%s++", idxVar), Dst: idxVar, Expr: Expr{Kind: ExprBinary, Op: "+", Left: &iv, Right: &one}})
	fb.emit(Inst{Kind: OpJump, Loc: loc, Source: "loop back", Target: loopStart})
	loopEnd := len(fb.fn.Insts)
	fb.fn.Insts[brIdx].Target = loopEnd
	lt := fb.loopStack[len(fb.loopStack)-1]
	fb.loopStack = fb.loopStack[:len(fb.loopStack)-1]
	for _, bi := range lt.breakJumps {
		fb.fn.Insts[bi].Target = loopEnd
	}
	for _, ci := range lt.continueJumps {
		fb.fn.Insts[ci].Target = postPC
	}
}

func (fb *funcBuilder) lowerSelectStmt(s *ast.SelectStmt, loc Loc) {
	selIdx := fb.emit(Inst{
		Kind:   OpSelect,
		Loc:    loc,
		Source: "select",
	})
	var cases []SelectCase
	var endJumps []int
	for _, stmt := range s.Body.List {
		cc, ok := stmt.(*ast.CommClause)
		if !ok {
			continue
		}
		caseLoc := fb.ex.locOf(cc.Pos())
		caseStart := len(fb.fn.Insts)
		var sc SelectCase
		sc.Target = caseStart
		sc.Loc = caseLoc
		if cc.Comm == nil {
			sc.Kind = "default"
			sc.Source = "default"
		} else {
			switch comm := cc.Comm.(type) {
			case *ast.SendStmt:
				sc.Kind = "send"
				sc.ChanExpr = VarExpr(fb.lowerChanRef(comm.Chan))
				sc.ValExpr = fb.lowerExpr(comm.Value, caseLoc)
				sc.Source = fmt.Sprintf("case %s <- %s", exprText(comm.Chan), exprText(comm.Value))
			case *ast.ExprStmt:
				if u, ok := comm.X.(*ast.UnaryExpr); ok && u.Op == token.ARROW {
					sc.Kind = "recv"
					sc.ChanExpr = VarExpr(fb.lowerChanRef(u.X))
					sc.RecvDst = "_"
					sc.Source = fmt.Sprintf("case <-%s", exprText(u.X))
				}
			case *ast.AssignStmt:
				if len(comm.Rhs) == 1 {
					if u, ok := comm.Rhs[0].(*ast.UnaryExpr); ok && u.Op == token.ARROW {
						sc.Kind = "recv"
						sc.ChanExpr = VarExpr(fb.lowerChanRef(u.X))
						sc.RecvDst = "_"
						if id, ok := comm.Lhs[0].(*ast.Ident); ok {
							sc.RecvDst = id.Name
							fb.localVars[id.Name] = true
						}
						if len(comm.Lhs) > 1 {
							if id, ok := comm.Lhs[1].(*ast.Ident); ok {
								sc.RecvOkDst = id.Name
								fb.localVars[id.Name] = true
							}
						}
						sc.Source = fmt.Sprintf("case %s := <-%s", sc.RecvDst, exprText(u.X))
					}
				}
			}
		}
		cases = append(cases, sc)
		for _, bs := range cc.Body {
			fb.lowerStmt(bs)
		}
		endJumps = append(endJumps, fb.emit(Inst{Kind: OpJump, Loc: caseLoc, Source: "end select"}))
	}
	endPC := len(fb.fn.Insts)
	fb.fn.Insts[selIdx].Cases = cases
	for _, j := range endJumps {
		fb.fn.Insts[j].Target = endPC
	}
}

func (fb *funcBuilder) lowerGoStmt(gs *ast.GoStmt, loc Loc) {
	call := gs.Call
	var argExprs []Expr
	for _, a := range call.Args {
		argExprs = append(argExprs, fb.lowerExpr(a, loc))
	}
	switch fn := call.Fun.(type) {
	case *ast.FuncLit:
		fb.ex.closureSeq++
		cname := fmt.Sprintf("%s$go%d", fb.fn.Name, fb.ex.closureSeq)
		fd := &ast.FuncDecl{
			Name: ast.NewIdent(cname),
			Type: fn.Type,
			Body: fn.Body,
		}
		// Pass all outer sharedVars & structVars into the closure!
		capturedShared := make(map[string]string)
		for k, v := range fb.sharedVars {
			capturedShared[k] = v
		}
		capturedTypes := make(map[string]string)
		for k, v := range fb.structVars {
			capturedTypes[k] = v
		}
		// Also pass any outer chan/mutex/wg/atomic local vars by promoting them to shared keys.
		for ch := range fb.chanVars {
			if _, ok := capturedShared[ch]; !ok {
				capturedShared[ch] = ch
			}
		}
		for mu := range fb.mutexVars {
			if _, ok := capturedShared[mu]; !ok {
				capturedShared[mu] = mu
			}
		}
		for rw := range fb.rwMutexVars {
			if _, ok := capturedShared[rw]; !ok {
				capturedShared[rw] = rw
			}
		}
		for wg := range fb.wgVars {
			if _, ok := capturedShared[wg]; !ok {
				capturedShared[wg] = wg
			}
		}
		for at := range fb.atomicVars {
			if _, ok := capturedShared[at]; !ok {
				capturedShared[at] = at
			}
		}
		fm := fb.ex.lowerFunc(cname, fd, capturedShared, capturedTypes, loc)
		fb.ex.prog.Funcs[cname] = fm
		fb.emit(Inst{
			Kind:     OpSpawn,
			Loc:      loc,
			Source:   fmt.Sprintf("go func(...) [%s]", cname),
			FuncName: cname,
			Args:     argExprs,
		})
	case *ast.Ident:
		// go worker(args...)
		// Bind channel/sync args passed by reference into a specialized wrapper if needed.
		fb.ex.closureSeq++
		cname := fmt.Sprintf("%s$go_%s%d", fb.fn.Name, fn.Name, fb.ex.closureSeq)
		if targetDecl, ok := fb.ex.funcDecls[fn.Name]; ok {
			capturedShared := make(map[string]string)
			capturedTypes := make(map[string]string)
			if targetDecl.Type != nil && targetDecl.Type.Params != nil {
				idx := 0
				for _, p := range targetDecl.Type.Params.List {
					for _, pn := range p.Names {
						if idx < len(call.Args) {
							if key, ok := fb.resolveSharedKey(call.Args[idx]); ok {
								capturedShared[pn.Name] = key
							} else if aid, ok := call.Args[idx].(*ast.Ident); ok && (fb.chanVars[aid.Name] || fb.mutexVars[aid.Name] || fb.wgVars[aid.Name] || fb.atomicVars[aid.Name]) {
								capturedShared[pn.Name] = aid.Name
							} else if u, ok := call.Args[idx].(*ast.UnaryExpr); ok && u.Op == token.AND {
								if aid, ok := u.X.(*ast.Ident); ok && (fb.chanVars[aid.Name] || fb.mutexVars[aid.Name] || fb.wgVars[aid.Name] || fb.atomicVars[aid.Name]) {
									capturedShared[pn.Name] = aid.Name
								}
							}
							if st := fb.resolveStructType(call.Args[idx]); st != "" {
								capturedTypes[pn.Name] = st
							}
						}
						idx++
					}
				}
			}

			fm := fb.ex.lowerFunc(cname, targetDecl, capturedShared, capturedTypes, loc)
			fb.ex.prog.Funcs[cname] = fm
			fb.emit(Inst{
				Kind:     OpSpawn,
				Loc:      loc,
				Source:   fmt.Sprintf("go %s(...)", fn.Name),
				FuncName: cname,
				Args:     argExprs,
			})
		} else {
			fb.emit(Inst{
				Kind:     OpSpawn,
				Loc:      loc,
				Source:   fmt.Sprintf("go %s(...)", fn.Name),
				FuncName: fn.Name,
				Args:     argExprs,
			})
		}
	case *ast.SelectorExpr:
		// go p.worker(...)
		if stType := fb.resolveStructType(fn.X); stType != "" {
			if methods, ok := fb.ex.methodDecls[stType]; ok {
				if md, ok := methods[fn.Sel.Name]; ok {
					fb.ex.closureSeq++
					cname := fmt.Sprintf("%s$go_%s_%s%d", fb.fn.Name, stType, fn.Sel.Name, fb.ex.closureSeq)
					target := fb.lowerSyncRef(fn.X)
					capturedShared := map[string]string{}
					capturedTypes := map[string]string{target: stType}
					if md.Recv != nil && len(md.Recv.List) > 0 && len(md.Recv.List[0].Names) > 0 {
						rn := md.Recv.List[0].Names[0].Name
						capturedShared[rn] = target
						capturedTypes[rn] = stType
					}
					if md.Type != nil && md.Type.Params != nil {
						idx := 0
						for _, p := range md.Type.Params.List {
							for _, pn := range p.Names {
								if idx < len(call.Args) {
									if key, ok := fb.resolveSharedKey(call.Args[idx]); ok {
										capturedShared[pn.Name] = key
									} else if aid, ok := call.Args[idx].(*ast.Ident); ok && (fb.chanVars[aid.Name] || fb.mutexVars[aid.Name] || fb.wgVars[aid.Name] || fb.atomicVars[aid.Name]) {
										capturedShared[pn.Name] = aid.Name
									} else if u, ok := call.Args[idx].(*ast.UnaryExpr); ok && u.Op == token.AND {
										if aid, ok := u.X.(*ast.Ident); ok && (fb.chanVars[aid.Name] || fb.mutexVars[aid.Name] || fb.wgVars[aid.Name] || fb.atomicVars[aid.Name]) {
											capturedShared[pn.Name] = aid.Name
										}
									}
									if st := fb.resolveStructType(call.Args[idx]); st != "" {
										capturedTypes[pn.Name] = st
									}
								}
								idx++
							}
						}
					}

					fm := fb.ex.lowerFunc(cname, md, capturedShared, capturedTypes, loc)
					fb.ex.prog.Funcs[cname] = fm
					fb.emit(Inst{
						Kind:     OpSpawn,
						Loc:      loc,
						Source:   fmt.Sprintf("go %s.%s(...)", exprText(fn.X), fn.Sel.Name),
						FuncName: cname,
						Args:     argExprs,
					})
				}
			}
		}
	}
}

func (ex *extractor) pureExpr(e ast.Expr, fb *funcBuilder) Expr {
	switch n := e.(type) {
	case *ast.BasicLit:
		if n.Kind == token.INT {
			v, _ := strconv.ParseInt(strings.ReplaceAll(n.Value, "_", ""), 0, 64)
			return ConstInt(v)
		}
	case *ast.Ident:
		if n.Name == "true" {
			return ConstBool(true)
		}
		if n.Name == "false" {
			return ConstBool(false)
		}
		if v, ok := ex.consts[n.Name]; ok {
			return ConstInt(v)
		}
		return VarExpr(n.Name)
	case *ast.ParenExpr:
		return ex.pureExpr(n.X, fb)
	case *ast.UnaryExpr:
		sub := ex.pureExpr(n.X, fb)
		return Expr{Kind: ExprUnary, Op: n.Op.String(), Left: &sub}
	case *ast.BinaryExpr:
		l := ex.pureExpr(n.X, fb)
		r := ex.pureExpr(n.Y, fb)
		return Expr{Kind: ExprBinary, Op: n.Op.String(), Left: &l, Right: &r}
	case *ast.SelectorExpr:
		return VarExpr(exprText(n))
	}
	return ConstInt(0)
}

func exprText(e ast.Expr) string {
	switch n := e.(type) {
	case *ast.Ident:
		return n.Name
	case *ast.BasicLit:
		return n.Value
	case *ast.SelectorExpr:
		return exprText(n.X) + "." + n.Sel.Name
	case *ast.UnaryExpr:
		return n.Op.String() + exprText(n.X)
	case *ast.BinaryExpr:
		return exprText(n.X) + " " + n.Op.String() + " " + exprText(n.Y)
	case *ast.ParenExpr:
		return "(" + exprText(n.X) + ")"
	case *ast.CallExpr:
		return exprText(n.Fun) + "(...)"
	}
	return "_"
}
