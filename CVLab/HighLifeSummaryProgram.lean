import CVLab.HighLifeSeparatorSummary

namespace CVLab.HighLifeRowBlocks.Clause

theorem renamed_models (clauses : List (Clause Name)) (bindName : Name → Other)
    (values : Other → Bool) :
    (clauses.map (rename bindName)).all (eval values) = clauses.all (eval (values ∘ bindName)) := by
  rw [List.all_map]
  congr 1
  funext c
  exact eval_rename bindName values c

/-- Each child exposes its named slots in the same bag. Aliases are
    permitted, and independent slots can be sent to different names. -/
structure Assembly (left right out : Nat) where
  size : Nat
  leftSlot : Fin left → Fin size
  rightSlot : Fin right → Fin size
  keep : Fin out → Fin size
  localClauses : List (Clause (Fin size))

def Assembly.constraints (a : Assembly l r k) (left : Summary l) (right : Summary r) :
    List (Clause (Fin a.size)) :=
  a.localClauses ++ left.asClauses.map (rename a.leftSlot) ++ right.asClauses.map (rename a.rightSlot)

def Assembly.join (a : Assembly l r k) (left : Summary l) (right : Summary r) : Summary k :=
  summarize (a.constraints left right) a.keep

theorem Assembly.constraints_exact (a : Assembly l r k) (left : Summary l) (right : Summary r)
    (bag : Fin a.size → Bool) :
    (a.constraints left right).all (eval bag) = true ↔
      a.localClauses.all (eval bag) = true ∧ left.Accepts (bag ∘ a.leftSlot) ∧ right.Accepts (bag ∘ a.rightSlot) := by
  simp only [Assembly.constraints,List.all_append,Bool.and_eq_true_iff,renamed_models,
    Summary.asClauses_exact,and_assoc]

theorem Assembly.join_exact (a : Assembly l r k) (left : Summary l) (right : Summary r)
    (values : Fin k → Bool) :
    (a.join left right).Accepts values ↔
      ∃ bag : Fin a.size → Bool, a.localClauses.all (eval bag) = true ∧
        left.Accepts (bag ∘ a.leftSlot) ∧ right.Accepts (bag ∘ a.rightSlot) ∧
        ∀ i, bag (a.keep i) = values i := by
  simp only [Assembly.join,summarize_models,constraints_exact,and_assoc]

/-- A network can contain distinct private name spaces. Only the specified
    slots are exposed when two networks meet. -/
inductive Network : Nat → Type
  | leaf (clauses : List (Clause (Fin n))) (expose : Fin k → Fin n) : Network k
  | join (assembly : Assembly l r k) (left : Network l) (right : Network r) : Network k

def Network.models : (network : Network k) → (Fin k → Bool) → Prop
  | .leaf clauses expose, values =>
    ∃ allNames, clauses.all (eval allNames) = true ∧ ∀ i, allNames (expose i) = values i
  | .join a left right, values =>
    ∃ bag : Fin a.size → Bool, a.localClauses.all (eval bag) = true ∧
      left.models (bag ∘ a.leftSlot) ∧ right.models (bag ∘ a.rightSlot) ∧
      ∀ i, bag (a.keep i) = values i

def Network.compile : Network k → Summary k
  | .leaf clauses expose => summarize clauses expose
  | .join a left right => a.join left.compile right.compile

theorem Network.compile_exact (network : Network k) (values : Fin k → Bool) :
    network.compile.Accepts values ↔ network.models values := by
  induction network with
  | leaf clauses expose => exact summarize_models clauses expose values
  | join a left right leftExact rightExact =>
    simp [Network.compile,Network.models,a.join_exact,leftExact,rightExact]

/-- An edit retains the already compiled summaries of all siblings. -/
inductive SummaryPath (hole : Nat) : Nat → Type
  | here : SummaryPath hole hole
  | left : Assembly l r k → SummaryPath hole l → Summary r → SummaryPath hole k
  | right : Assembly l r k → Summary l → SummaryPath hole r → SummaryPath hole k

def SummaryPath.plug (path : SummaryPath h k) (replacement : Summary h) : Summary k :=
  match path with
  | .here => replacement
  | .left a path sibling => a.join (path.plug replacement) sibling
  | .right a sibling path => a.join sibling (path.plug replacement)

def SummaryPath.reads (path : SummaryPath h k) : Nat :=
  match path with
  | .here => 0
  | .left _ path _ | .right _ _ path => path.reads + 1

def SummaryPath.compose (outer : SummaryPath h k) (inner : SummaryPath j h) : SummaryPath j k :=
  match outer with
  | .here => inner
  | .left a path sibling => .left a (path.compose inner) sibling
  | .right a sibling path => .right a sibling (path.compose inner)

theorem SummaryPath.plug_compose (outer : SummaryPath h k) (inner : SummaryPath j h)
    (replacement : Summary j) :
    (outer.compose inner).plug replacement = outer.plug (inner.plug replacement) := by
  induction outer with
  | here => rfl
  | left a path sibling ih => simp [compose,plug,ih]
  | right a sibling path ih => simp [compose,plug,ih]

theorem SummaryPath.plug_congr (path : SummaryPath h k) (before after : Summary h)
    (same : ∀ v, before.Accepts v ↔ after.Accepts v) (v : Fin k → Bool) :
    (path.plug before).Accepts v ↔ (path.plug after).Accepts v := by
  induction path with
  | here => exact same v
  | left a path sibling ih => simp [plug,a.join_exact,ih]
  | right a sibling path ih => simp [plug,a.join_exact,ih]

/-- A replacement path records both mathematical siblings and their verified
    summaries. In the re-evaluation entry point only the summaries are read. -/
inductive Located : Nat → Nat → Type where
  | here : Located h h
  | left : Assembly l r k → Located h l → Network r → Located h k
  | right : Assembly l r k → Network l → Located h r → Located h k

def Located.replace (whereAt : Located h k) (new : Network h) : Network k :=
  match whereAt with
  | .here => new
  | .left a whereAt sibling => .join a (whereAt.replace new) sibling
  | .right a sibling whereAt => .join a sibling (whereAt.replace new)

def Located.cache (whereAt : Located h k) : SummaryPath h k :=
  match whereAt with
  | .here => .here
  | .left a whereAt sibling => .left a whereAt.cache sibling.compile
  | .right a sibling whereAt => .right a sibling.compile whereAt.cache

theorem Located.replace_exact (whereAt : Located h k) (new : Network h) :
    whereAt.cache.plug new.compile = (whereAt.replace new).compile := by
  induction whereAt with
  | here => rfl
  | left a path sibling ih => simp [Located.cache,Located.replace,SummaryPath.plug,Network.compile,ih]
  | right a sibling path ih => simp [Located.cache,Located.replace,SummaryPath.plug,Network.compile,ih]

theorem Located.replace_models (whereAt : Located h k) (new : Network h) (v : Fin k → Bool) :
    (whereAt.cache.plug new.compile).Accepts v ↔ (whereAt.replace new).models v := by
  rw [whereAt.replace_exact new,Network.compile_exact]

end CVLab.HighLifeRowBlocks.Clause
