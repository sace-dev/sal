/-!
# Phase 1.1.1 batch checker: linear `must` obligation traces

`must <op> ...` with ops `create:<id>`, `use:<id>`, `take:<id>`, `consume:<id>`, `drop_rval`.
Ids name obligations, not source bindings: each id is created at most once and must be finished
(moved out with `take`, or `consume`d) exactly once. Mirrors `sal-core`'s `check_var`
(`checker/exprs.rs:211-228`): a moved value cannot be touched, and a live `must` value cannot be
copied or read-borrowed (`use`: `peek(t)` or an `edit` borrow; field reads such as `t.id` are
legal since SAL 1.1.3, so the harness never emits them) without `take` or `return`.

Faults for touching an id: unknown `unknownId`, moved `useAfterMove`, consumed `doubleConsume`,
live-but-copied (`use`) `linearCopy`. Re-creating a live id (an unconsumed shadow,
`checker/stmts.rs:62`), `drop_rval`, or a live id at the end faults `unconsumedMust`; re-creating
a finished id faults `duplicateMust`.
-/

namespace SAL.Oracle.Batch

inductive MustState where
  | live | moved | consumed
  deriving DecidableEq, Repr

abbrev MustEnv := List (String × MustState)

def MustEnv.lookup (env : MustEnv) (id : String) : Option MustState :=
  (env.find? (·.1 == id)).map (·.2)

def MustEnv.set (env : MustEnv) (id : String) (s : MustState) : MustEnv :=
  (id, s) :: env.filter (·.1 != id)

inductive MustOp where
  | create (id : String)
  | use (id : String)
  | take (id : String)
  | consume (id : String)
  | dropRval
  deriving DecidableEq, Repr

/-- Fault for touching an id in a given state without finishing it. -/
def touchFault : Option MustState → String
  | none => "unknownId"
  | some .moved => "useAfterMove"
  | some .consumed => "doubleConsume"
  | some .live => "linearCopy"

/-- Finish a live id into state `s`; any other state faults via `touchFault`. -/
def finishAs (env : MustEnv) (id : String) (s : MustState) : Except String MustEnv :=
  if env.lookup id = some .live then .ok (env.set id s) else .error (touchFault (env.lookup id))

def mustStep (env : MustEnv) : MustOp → Except String MustEnv
  | .create id =>
      match env.lookup id with
      | none => .ok (env.set id .live)
      | some .live => .error "unconsumedMust"
      | some _ => .error "duplicateMust"
  | .use id => .error (touchFault (env.lookup id))
  | .take id => finishAs env id .moved
  | .consume id => finishAs env id .consumed
  | .dropRval => .error "unconsumedMust"

def mustFinish (env : MustEnv) : Except String Unit :=
  if env.any (·.2 == .live) then .error "unconsumedMust" else .ok ()

def mustTrace (ops : List MustOp) : Except String Unit := do
  mustFinish (← ops.foldlM mustStep [])

private def parseMustOp (token : String) : Except String MustOp :=
  match token.splitOn ":" with
  | ["drop_rval"] => .ok .dropRval
  | [kind, id] =>
      if id.isEmpty then .error "invalidQuery" else
      match kind with
      | "create" => .ok (.create id)
      | "use" => .ok (.use id)
      | "take" => .ok (.take id)
      | "consume" => .ok (.consume id)
      | _ => .error "invalidQuery"
  | _ => .error "invalidQuery"

def mustQuery (tokens : List String) : Except String String := do
  if tokens.isEmpty then throw "invalidQuery"
  mustTrace (← tokens.mapM parseMustOp)
  pure "1"

theorem MustEnv.lookup_set (env : MustEnv) (id : String) (s : MustState) :
    (env.set id s).lookup id = some s := by
  simp [MustEnv.set, MustEnv.lookup]

theorem mustStep_dropRval (env : MustEnv) : mustStep env .dropRval = .error "unconsumedMust" :=
  rfl

/-- `use` never succeeds: a live `must` value cannot be copied or read. -/
theorem mustStep_use (env : MustEnv) (id : String) :
    mustStep env (.use id) = .error (touchFault (env.lookup id)) := rfl

theorem mustStep_use_live {env : MustEnv} {id : String} (h : env.lookup id = some .live) :
    mustStep env (.use id) = .error "linearCopy" := by
  simp [mustStep, h, touchFault]

theorem mustStep_create_existing {env : MustEnv} {id : String} {s : MustState}
    (h : env.lookup id = some s) : ∃ e, mustStep env (.create id) = .error e := by
  cases s <;> simp [mustStep, h]

/-- After a `consume`, any further `consume` of the same id is a double consume. -/
theorem must_consume_twice {env env' : MustEnv} {id : String}
    (h : mustStep env (.consume id) = .ok env') :
    mustStep env' (.consume id) = .error "doubleConsume" := by
  simp only [mustStep, finishAs] at h
  split at h
  · cases h
    simp [mustStep, finishAs, MustEnv.lookup_set, touchFault]
  · cases h

end SAL.Oracle.Batch
