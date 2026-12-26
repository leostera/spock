/-!
# Typed TLA: Stuttering Trace Refinement and Frontier Simulation

Formalizes partial runtime observations with optional action labels, stuttering
trace conformance, and nondeterministic frontier simulation.

Proves:
- **Theorem 5.1 (`frontier_sound_and_complete`):** a trace conforms to `M` iff its
  final frontier `F_n` is nonempty.
- **Corollary (`frontier_empty_monotone`):** once a frontier becomes empty at prefix
  `obs`, all extensions remain empty, so the least empty index is the exact first
  observation admitting no valid stuttering continuation.
- **Corollary (`unenabled_label_cannot_step`):** an observation carrying an action label
  `some ℓ` that is not enabled from any state in `F` empties the frontier,
  even when the observation would match a stutter without its label.
-/

namespace TypedTLA

/-- An action-labeled transition system over state space `S` and action labels `L`.
`nextLabel none` is the full next-state relation `R`; `nextLabel (some ℓ)` restricts
`R` to transitions labeled by action `ℓ`. -/
structure LabeledSystem (S L : Type) where
  init : S → Prop
  nextLabel : Option L → S → S → Prop
  /-- A labeled edge belongs to the underlying transition relation (paper, §9). -/
  label_subset : ∀ ℓ s t, nextLabel (some ℓ) s t → nextLabel none s t

/-- A runtime observation: partial state predicate `matchesState` (all spec states
agreeing with observed fields, automatically intersecting `TypeOK` since `S = ⟦τ_S⟧`)
plus an optional logged action label. -/
structure Observation (S L : Type) where
  matchesState : S → Prop
  label : Option L

/-- Allowed single-step transition for an observation:
- Unlabeled observations (`none`) permit either a spec transition or a stutter (`s' = s`).
- Labeled observations (`some ℓ`) require a real `ℓ`-transition (no stuttering on a labeled line,
  matching `spock trace` / RFD0008). -/
def stepAllowed {S L : Type} (M : LabeledSystem S L) : Option L → S → S → Prop
  | none, s, s' => M.nextLabel none s s' ∨ s' = s
  | some ℓ, s, s' => M.nextLabel (some ℓ) s s'

/-- A concrete finite state sequence `s₀, ..., s_n` witnesses conformance to observations
`e₀, ..., e_n` under `stepAllowed`. -/
inductive WitnessPath {S L : Type} (M : LabeledSystem S L) :
    List (Observation S L) → S → Prop where
  | init {e₀ : Observation S L} {s₀ : S} :
      M.init s₀ → e₀.matchesState s₀ →
      WitnessPath M [e₀] s₀
  | step {obs : List (Observation S L)} {e : Observation S L} {s s' : S} :
      WitnessPath M obs s →
      e.matchesState s' →
      stepAllowed M e.label s s' →
      WitnessPath M (obs ++ [e]) s'

/-- A nonempty observed trace `τ_obs` conforms to `M` iff some witness state sequence matches it. -/
def Conforms {S L : Type} (M : LabeledSystem S L) (obs : List (Observation S L)) : Prop :=
  ∃ s, WitnessPath M obs s

/-- Nondeterministic frontier simulation (Definition 5.2):
computes the set `F_k ⊆ S` of all specification states reachable after observing `obs`. -/
def frontierStep {S L : Type} (M : LabeledSystem S L) (F : S → Prop) (e : Observation S L) :
    S → Prop :=
  fun s' => e.matchesState s' ∧ ∃ s, F s ∧ stepAllowed M e.label s s'

def frontierFrom {S L : Type} (M : LabeledSystem S L) :
    (S → Prop) → List (Observation S L) → S → Prop
  | F, [] => F
  | F, e :: rest => frontierFrom M (frontierStep M F e) rest

def frontier {S L : Type} (M : LabeledSystem S L) : List (Observation S L) → S → Prop
  | [] => fun _ => False
  | e₀ :: rest => frontierFrom M (fun s => M.init s ∧ e₀.matchesState s) rest

private theorem frontierFrom_append {S L : Type} (M : LabeledSystem S L)
    (F : S → Prop) (xs ys : List (Observation S L)) :
    frontierFrom M F (xs ++ ys) = frontierFrom M (frontierFrom M F xs) ys := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => simp [frontierFrom, ih]

private theorem frontier_snoc {S L : Type} (M : LabeledSystem S L)
    (obs : List (Observation S L)) (hne : obs ≠ []) (e : Observation S L) :
    frontier M (obs ++ [e]) = frontierStep M (frontier M obs) e := by
  cases obs with
  | nil => exact False.elim (hne rfl)
  | cons e₀ rest =>
    simp only [List.cons_append, frontier, frontierFrom_append, frontierFrom]

private theorem list_split_last {α : Type} : ∀ (l : List α), l ≠ [] → ∃ pre x, l = pre ++ [x]
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: rest, _ =>
    match list_split_last (b :: rest) (List.cons_ne_nil b rest) with
    | ⟨pre, x, heq⟩ => ⟨a :: pre, x, by simp [heq]⟩

private theorem list_snoc_ind {α : Type} {P : List α → Prop}
    (hnil : P []) (hsnoc : ∀ xs x, P xs → P (xs ++ [x])) (xs : List α) : P xs := by
  suffices ∀ n (l : List α), l.length = n → P l from this xs.length xs rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l with
    | nil => exact hnil
    | cons _ _ => simp at hl
  | succ k ih =>
    intro l hl
    have hne : l ≠ [] := by intro h; subst h; simp at hl
    rcases list_split_last l hne with ⟨pre, x, rfl⟩
    have hlen : pre.length = k := by simp at hl; omega
    exact hsnoc pre x (ih pre hlen)

private theorem witness_nonempty {S L : Type} {M : LabeledSystem S L}
    {obs : List (Observation S L)} {s : S} (hw : WitnessPath M obs s) : obs ≠ [] := by
  cases hw with
  | init _ _ => simp
  | step _ _ _ => simp

/-- Stronger inductive invariant of Theorem 5.1:
`s ∈ F_k ↔ ∃ s₀, ..., s_k` matching `(e₀, ..., e_k)` with `s_k = s`. -/
theorem frontier_mem_iff_witness {S L : Type} (M : LabeledSystem S L)
    (obs : List (Observation S L)) (s : S) :
    frontier M obs s ↔ WitnessPath M obs s := by
  induction obs using list_snoc_ind generalizing s with
  | hnil =>
    constructor
    · intro h; exact False.elim h
    · intro hw; exact False.elim (witness_nonempty hw rfl)
  | hsnoc prefixObs e ih =>
    cases prefixObs with
    | nil =>
      simp only [List.nil_append, frontier, frontierFrom]
      constructor
      · intro ⟨hi, hm⟩; exact .init hi hm
      · intro hw
        generalize hL : [e] = l at hw
        cases hw with
        | init hi hm =>
          injection hL with heq
          subst heq
          exact ⟨hi, hm⟩
        | step hwPrev _ _ =>
          have hne := witness_nonempty hwPrev
          have hlen := congrArg List.length hL
          simp at hlen
          exact False.elim (hne hlen)
    | cons e₀ rest =>
      have hne : e₀ :: rest ≠ [] := List.cons_ne_nil e₀ rest
      rw [frontier_snoc M (e₀ :: rest) hne e]
      simp only [frontierStep]
      constructor
      · intro ⟨hm, sPrev, hF, hstep⟩
        exact .step ((ih sPrev).1 hF) hm hstep
      · intro hw
        generalize hL : (e₀ :: rest) ++ [e] = l at hw
        cases hw with
        | init _ _ =>
          have hlen := congrArg List.length hL
          simp at hlen
        | @step obs' e' sPrev _ hwPrev hm hstep =>
          have hsing : [e] = [e'] := List.append_inj_right' hL rfl
          have hpair : e = e' := by injection hsing
          have hpre : e₀ :: rest = obs' := List.append_inj_left' hL rfl
          subst hpair
          subst hpre
          exact ⟨hm, sPrev, (ih sPrev).2 hwPrev, hstep⟩

/-- **Theorem 5.1 (Soundness and Completeness of Frontier Conformance):**
`F_n ≠ ∅` if and only if the observed trace `obs` conforms to `M`. -/
theorem frontier_sound_and_complete {S L : Type} (M : LabeledSystem S L)
    (obs : List (Observation S L)) :
    (∃ s, frontier M obs s) ↔ Conforms M obs := by
  unfold Conforms
  exact ⟨fun ⟨s, hs⟩ => ⟨s, (frontier_mem_iff_witness M obs s).1 hs⟩,
         fun ⟨s, hw⟩ => ⟨s, (frontier_mem_iff_witness M obs s).2 hw⟩⟩

/-- **Monotonicity of Frontier Emptiness:**
Once the frontier is empty on a prefix `obs`, no extension `obs ++ suffix` can recover it. -/
theorem frontier_empty_monotone {S L : Type} (M : LabeledSystem S L)
    (obs suffix : List (Observation S L)) (hne : obs ≠ [])
    (hemp : ∀ s, ¬ frontier M obs s) :
    ∀ s, ¬ frontier M (obs ++ suffix) s := by
  induction suffix using list_snoc_ind with
  | hnil => simpa using hemp
  | hsnoc pref e ih =>
    have hne' : obs ++ pref ≠ [] := by
      intro h; cases obs <;> simp at hne h
    rw [← List.append_assoc, frontier_snoc M (obs ++ pref) hne' e]
    intro s ⟨_, sPrev, hF, _⟩
    exact ih sPrev hF

/-- **Unenabled Action Label Discipline:**
If observation `e` logs action label `some ℓ` that is not enabled from any state in `F`,
then the frontier immediately becomes empty (no stuttering on a labeled line). -/
theorem unenabled_label_cannot_step {S L : Type} (M : LabeledSystem S L)
    (F : S → Prop) (e : Observation S L) (ℓ : L)
    (hLabel : e.label = some ℓ)
    (hDisabled : ∀ s s', F s → ¬ M.nextLabel (some ℓ) s s') :
    ∀ s', ¬ frontierStep M F e s' := by
  intro s' ⟨_, s, hF, hstep⟩
  rw [hLabel] at hstep
  exact hDisabled s s' hF hstep

/-- Forgetting action labels preserves each concrete endpoint. This needs the
paper's inclusion R_ℓ ⊆ R, which the frontier recurrence alone does not imply. -/
theorem frontier_forget_labels {S L : Type} (M : LabeledSystem S L)
    (obs : List (Observation S L)) (s : S) (h : frontier M obs s) :
    frontier M (obs.map fun e => { e with label := none }) s := by
  apply (frontier_mem_iff_witness M _ _).mpr
  have hw := (frontier_mem_iff_witness M obs s).mp h
  clear h
  induction hw with
  | init hi hm => exact .init hi hm
  | @step obs e x y _ hm hs ih =>
    rw [List.map_append, List.map_singleton]
    refine .step ih hm ?_
    change M.nextLabel none x y ∨ y = x
    cases he : e.label with
    | none => rw [he] at hs; exact hs
    | some l => rw [he] at hs; exact Or.inl (M.label_subset l x y hs)

/-- On a real state-changing step the labeled prefix is possible. Repeating
that disabled label then fails, even though erasing it would allow a stutter. -/
theorem trace_strict_label_witness :
    let M : LabeledSystem Bool Unit :=
      { init := fun b => b = false
        nextLabel := fun _ x y => x = false ∧ y = true
        label_subset := fun _ _ _ h => h }
    let start : Observation Bool Unit := ⟨fun x => x = false, none⟩
    let tick : Observation Bool Unit := ⟨fun x => x = true, some ()⟩
    frontier M [start, tick] true ∧
      ¬ Conforms M [start, tick, tick] ∧
      Conforms M [start, tick, { tick with label := none }] := by
  intro M start tick
  have h : WitnessPath M [start, tick] true :=
    .step (.init rfl rfl) rfl ⟨rfl, rfl⟩
  refine ⟨(frontier_mem_iff_witness M _ _).mpr h, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    have bad := (frontier_mem_iff_witness M _ _).mpr hs
    simp [frontier, frontierFrom, frontierStep, stepAllowed, M, start, tick] at bad
  · exact ⟨true, .step h rfl (Or.inr rfl)⟩

end TypedTLA
