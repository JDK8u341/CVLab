import CVLab.TypedRelationTrace

namespace CVLab

/-- Every pairwise local constraint is unchanged by coding the two interface
    values. Surjectivity lets a code solution choose one concrete value per slot. -/
structure RelationalQuotient {State Code Label : Type}
    (raw : Label → State → State → Prop) (coded : Label → Code → Code → Prop) where
  encode : State → Code
  onto : ∀ c, ∃ s, encode s = c
  edge : ∀ label a b, raw label a b ↔ coded label (encode a) (encode b)

namespace RelationalQuotient

variable {State Code Label : Type} {raw : Label → State → State → Prop} {coded : Label → Code → Code → Prop}
variable (coding : RelationalQuotient raw coded)

noncomputable def decode (c : Code) : State := Classical.choose (coding.onto c)

@[simp] theorem encode_decode (c : Code) : coding.encode (coding.decode c) = c :=
  Classical.choose_spec (coding.onto c)

theorem trace_encode {word : List Label} {a b : State}
    (path : relationTrace raw word a b) : relationTrace coded word (coding.encode a) (coding.encode b) := by
  induction word generalizing a with
  | nil => exact congrArg coding.encode path
  | cons l rest ih =>
    obtain ⟨middle,first,tail⟩ := path
    exact ⟨coding.encode middle,(coding.edge l _ _).mp first,ih tail⟩

/-- Nonempty traces can lift prescribed concrete endpoints independently.
    For the empty trace the endpoints are the same concrete slot. -/
theorem trace_lift {word : List Label} {a b : State}
    (compatible : word = [] → a = b)
    (path : relationTrace coded word (coding.encode a) (coding.encode b)) :
    relationTrace raw word a b := by
  induction word generalizing a with
  | nil => exact compatible rfl
  | cons l rest ih =>
    obtain ⟨middle,first,tail⟩ := path
    by_cases closed : rest = []
    · subst rest
      change middle = coding.encode b at tail
      exact ⟨b,(coding.edge l a b).mpr (tail ▸ first),rfl⟩
    · let middleRow := coding.decode middle
      have ready : coding.encode middleRow = middle := coding.encode_decode middle
      have head : raw l a middleRow := by
        apply (coding.edge l a middleRow).mpr
        rwa [ready]
      have restPath : relationTrace coded rest (coding.encode middleRow) (coding.encode b) := by rwa [ready]
      exact ⟨middleRow,head,ih (fun conflict => (closed conflict).elim) restPath⟩

theorem trace_iff_nonempty {word : List Label} {a b : State} (hasEdge : word ≠ []) :
    relationTrace raw word a b ↔ relationTrace coded word (coding.encode a) (coding.encode b) :=
  ⟨coding.trace_encode,coding.trace_lift (fun conflict => (hasEdge conflict).elim)⟩

include coding in
theorem trace_exists_iff (word : List Label) :
    (∃ a b, relationTrace raw word a b) ↔ ∃ a b, relationTrace coded word a b := by
  constructor
  · rintro ⟨a,b,path⟩
    exact ⟨coding.encode a,coding.encode b,coding.trace_encode path⟩
  · rintro ⟨a,b,path⟩
    by_cases empty : word = []
    · subst word
      exact ⟨coding.decode a,coding.decode a,rfl⟩
    · refine ⟨coding.decode a,coding.decode b,(coding.trace_iff_nonempty empty).mpr ?_⟩
      simpa only [encode_decode] using path

/-- For any constraint diagram, quotienting preserves existence of a common
    assignment. A pin fixes the concrete value at its vertex, even when many
    constraints meet there. -/
theorem assignments_iff {Vertex : Type} (pinned : Vertex → Option State)
    (connects : Label → Vertex → Vertex → Prop) :
    (∃ values : Vertex → State,
      (∀ v s, pinned v = some s → values v = s) ∧
      ∀ l u v, connects l u v → raw l (values u) (values v)) ↔
    (∃ values : Vertex → Code,
      (∀ v s, pinned v = some s → values v = coding.encode s) ∧
      ∀ l u v, connects l u v → coded l (values u) (values v)) := by
  constructor
  · rintro ⟨values,anchors,valid⟩
    exact ⟨coding.encode ∘ values,fun v s fixed => congrArg coding.encode (anchors v s fixed),
      fun l u v connected => (coding.edge l _ _).mp (valid l u v connected)⟩
  · rintro ⟨values,anchors,valid⟩
    let chosen (v : Vertex) := (pinned v).getD (coding.decode (values v))
    have reads (v : Vertex) : coding.encode (chosen v) = values v := by
      cases pinnedRow : pinned v with
      | none => simp [chosen,pinnedRow]
      | some row => simpa only [chosen,pinnedRow,Option.getD_some] using (anchors v row pinnedRow).symm
    refine ⟨chosen,fun v s fixed => by simp [chosen,fixed],fun l u v connected => ?_⟩
    apply (coding.edge l _ _).mpr
    rw [reads u,reads v]
    exact valid l u v connected

end RelationalQuotient

end CVLab
