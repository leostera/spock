import TypedTLA.Eval

/-!
# Typed TLA: Mechanized Soundness of Lazy Set Consumer, Emptiness, Count, and Membership Lowerings

Proves directly over `TypedTLA.eval` and `TypedTLA.Order` the exact semantic
equivalence (and error-preservation sharpness boundaries) of the zero-opcode
lazy set lowerings in `crates/spock_engine/src/compile.rs`:

1. **Lazy `min` / `max`** over filtered comprehensions and integer ranges,
   including empty-set error preservation, early-exit identity `min`, and
   O(1) `A ≤ (lo..=hi)` reduction via `min`/`max`
   (`lazyMin_comp_eq`, `lazyMax_comp_eq`, `lazyMin_id_earlyExit_eq`,
    `lazyMin_range_eq`, `lazyMax_range_eq`, `subset_range_iff_min_max`).
2. **Unified `is_empty` and disjointness**: `(A & B).is_empty()`,
   `(A - B).is_empty() ↔ A ⊆ B`, short-circuiting `SetOf.is_empty()` under
   total filter & body, plus the concrete sharpness counterexample proving
   short-circuiting is unsound under a fallible filter
   (`eval_inter_isEmpty_eq`, `eval_diff_isEmpty_iff_subset`,
    `eval_comp_isEmpty_shortCircuit_eq`,
    `comp_isEmpty_shortCircuit_unsound_counterexample`).
3. **Identity filtered `SetOf.len()` counting** over finite duplicate-free
   canonical sets without set materialization, preserving exact filter errors
   (`countFiltered_eq_comp_card`, `eval_comp_id_card_eq`).
4. **Membership streaming** for `elements()`, `union_all()`, filtered identity
   `SetOf`, set algebra (`|`, `&`, `-`), `m.keys()`, and Cartesian products
   (`mem_elements_iff`, `mem_unionAll_iff`, `eval_mem_comp_id_eq`,
    `eval_mem_setUnion_eq`, `eval_mem_setInter_eq`, `eval_mem_setDiff_eq`,
    `eval_mem_mapDom_iff_lookup`, `mem_cartesian_pair_iff`,
    `mem_cartesian_inl_iff`).
5. **Order-preserving `each_bind` streaming** for filtered identity `SetOf`,
   `A - B`, and symmetric smaller-set `A & B`, proving exact canonical list
   equality (preserving BFS successor order)
   (`canonSet_filter_eq_of_strict`, `each_bind_comp_id_canonical`,
    `each_bind_diff_canonical`, `each_bind_inter_canonical`,
    `each_bind_inter_symm`).
-/

namespace TypedTLA

/-! ### Canonical strict-list helpers -/

/-- A strictly increasing list is already canonical (`canonSet xs = xs`). -/
theorem canonSet_eq_self_of_strict {xs : List Val} (h : xs.Pairwise Val.lt) :
    canonSet xs = xs := by
  have hcanon := canonSet_strict xs
  have hmem : ∀ v, v ∈ canonSet xs ↔ v ∈ xs := fun _ => mem_canonSet
  suffices ∀ {as bs : List Val}, as.Pairwise Val.lt → bs.Pairwise Val.lt →
      (∀ v, v ∈ as ↔ v ∈ bs) → as = bs from
    this hcanon h hmem
  intro as
  induction as with
  | nil =>
    intro bs _ _ hm
    cases bs with
    | nil => rfl
    | cons b _ => exact False.elim (List.not_mem_nil ((hm b).2 List.mem_cons_self))
  | cons a as ih =>
    intro bs ha hb hm
    cases bs with
    | nil => exact False.elim (List.not_mem_nil ((hm a).1 List.mem_cons_self))
    | cons b bs =>
      obtain ⟨hat, has⟩ := List.pairwise_cons.1 ha
      obtain ⟨hbt, hbs⟩ := List.pairwise_cons.1 hb
      have hab : b = a := by
        rcases List.mem_cons.1 ((hm a).1 List.mem_cons_self) with he | h1
        · exact he.symm
        rcases List.mem_cons.1 ((hm b).2 List.mem_cons_self) with he | h2
        · exact he
        exact False.elim (Val.lt_asymm (hat b h2) (hbt a h1))
      rcases hab with rfl
      apply congrArg (List.cons b)
      apply ih has hbs
      intro z
      by_cases hz : z = b
      · rcases hz with rfl
        exact iff_of_false (fun h => Val.lt_irrefl z (hat z h))
          (fun h => Val.lt_irrefl z (hbt z h))
      · simpa only [List.mem_cons, hz, false_or] using hm z

/-- Filtering a strictly increasing list preserves strict ordering. -/
theorem pairwise_lt_filter {xs : List Val} (p : Val → Bool) (h : xs.Pairwise Val.lt) :
    (xs.filter p).Pairwise Val.lt := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨hxt, hxs⟩ := List.pairwise_cons.1 h
    simp only [List.filter_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih hxs
    · simp only [↓reduceIte]
      refine List.pairwise_cons.2 ⟨?_, ih hxs⟩
      intro y hy
      exact hxt y (List.mem_filter.1 hy).1

/-- Filtering a canonical strictly increasing list produces an already canonical list
    in exact canonical order (zero re-sorting or deduplication). -/
theorem canonSet_filter_eq_of_strict {xs : List Val} (p : Val → Bool)
    (h : xs.Pairwise Val.lt) :
    canonSet (xs.filter p) = xs.filter p :=
  canonSet_eq_self_of_strict (pairwise_lt_filter p h)

theorem canonSet_nil_iff {xs : List Val} : canonSet xs = [] ↔ xs = [] := by
  constructor
  · intro h
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hmem : x ∈ canonSet (x :: xs) := mem_canonSet.2 List.mem_cons_self
      rw [h] at hmem
      cases hmem
  · rintro rfl
    rfl

private theorem val_lt_int_iff (a b : Int) : Val.lt (.int a) (.int b) ↔ a < b := by
  simp only [Val.lt, Val.cmp, compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : a = b <;> simp [h1, h2]

private theorem evalCompList_mem_aux {fPred fBody : Val → EvalRes} {xs ys : List Val}
    (h : evalCompList fPred fBody xs = some ys) :
    ∀ y ∈ ys, ∃ x ∈ xs, fBody x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [evalCompList, Option.some.injEq] at h
    subst h
    intro _ hy
    cases hy
  | cons x xs ih =>
    simp only [evalCompList] at h
    cases hp : fPred x with
    | err => rw [hp] at h; cases h
    | ok pv =>
      rw [hp] at h
      cases pv with
      | bool b =>
        cases b with
        | false =>
          intro y hy
          obtain ⟨z, hz, hbz⟩ := ih h y hy
          exact ⟨z, List.mem_cons_of_mem x hz, hbz⟩
        | true =>
          cases hb : fBody x with
          | err => rw [hb] at h; cases h
          | ok w =>
            rw [hb] at h
            cases hc : evalCompList fPred fBody xs with
            | none => rw [hc] at h; cases h
            | some rest =>
              rw [hc] at h
              injection h with hy_eq
              subst hy_eq
              intro y hy
              rcases List.mem_cons.1 hy with rfl | htl
              · exact ⟨x, List.mem_cons_self, hb⟩
              · obtain ⟨z, hz, hbz⟩ := ih hc y htl
                exact ⟨z, List.mem_cons_of_mem x hz, hbz⟩
      | _ => cases h

/-! ### Part 1: Lazy `min` / `max` over comprehensions and ranges -/

/-- Last element of a list, if nonempty. -/
def listLast? {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: y :: ys => listLast? (y :: ys)

/-- Canonical set minimum (`Heap::min`): first element of `canonSet xs`, or `.err` if empty. -/
def setMin (xs : List Val) : EvalRes :=
  match canonSet xs with
  | [] => .err
  | x :: _ => .ok x

/-- Canonical set maximum (`Heap::max`): last element of `canonSet xs`, or `.err` if empty. -/
def setMax (xs : List Val) : EvalRes :=
  match listLast? (canonSet xs) with
  | none => .err
  | some x => .ok x

private theorem head_is_min_of_strict {x : Val} {xs : List Val}
    (h : (x :: xs).Pairwise Val.lt) :
    ∀ y ∈ x :: xs, ¬ Val.lt y x := by
  obtain ⟨hxt, _⟩ := List.pairwise_cons.1 h
  intro y hy
  rcases List.mem_cons.1 hy with rfl | hmem
  · exact Val.lt_irrefl _
  · exact Val.lt_asymm (hxt y hmem)

private theorem last?_mem {α : Type} {xs : List α} {v : α} (h : listLast? xs = some v) :
    v ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [listLast?, Option.some.injEq] at h
      cases h
      exact List.mem_cons_self
    | cons b bs =>
      simp only [listLast?] at h
      exact List.mem_cons_of_mem a (ih h)

private theorem last?_nonempty {α : Type} (x : α) (xs : List α) :
    ∃ last, listLast? (x :: xs) = some last := by
  induction xs generalizing x with
  | nil => exact ⟨x, rfl⟩
  | cons y ys ih => simpa [listLast?] using ih y

private theorem last?_is_max_of_strict {xs : List Val} {m : Val}
    (h : xs.Pairwise Val.lt) (hl : listLast? xs = some m) :
    ∀ y ∈ xs, ¬ Val.lt m y := by
  induction xs with
  | nil => cases hl
  | cons a rest ih =>
    obtain ⟨hat, hrest⟩ := List.pairwise_cons.1 h
    cases rest with
    | nil =>
      simp only [listLast?, Option.some.injEq] at hl
      cases hl
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hnil
      · exact Val.lt_irrefl _
      · cases hnil
    | cons b bs =>
      simp only [listLast?] at hl
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hmem
      · exact Val.lt_asymm (hat m (last?_mem hl))
      · exact ih hrest hl y hmem

private theorem setMin_unique {xs : List Val} {m : Val}
    (hmem : m ∈ xs) (hle : ∀ y ∈ xs, ¬ Val.lt y m) :
    setMin xs = .ok m := by
  unfold setMin
  have hstrict := canonSet_strict xs
  cases hc : canonSet xs with
  | nil =>
    have hm' : m ∈ canonSet xs := mem_canonSet.2 hmem
    rw [hc] at hm'
    cases hm'
  | cons hd tl =>
    rw [hc] at hstrict
    have hhd_mem : hd ∈ xs := mem_canonSet.1 (by rw [hc]; exact List.mem_cons_self)
    have hm_in : m ∈ hd :: tl := by rw [← hc]; exact mem_canonSet.2 hmem
    have h1 := hle hd hhd_mem
    have h2 := head_is_min_of_strict hstrict m hm_in
    rcases Val.lt_trichotomy hd m with hlt | rfl | hgt
    · exact False.elim (h1 hlt)
    · rfl
    · exact False.elim (h2 hgt)

private theorem setMax_unique {xs : List Val} {m : Val}
    (hmem : m ∈ xs) (hge : ∀ y ∈ xs, ¬ Val.lt m y) :
    setMax xs = .ok m := by
  unfold setMax
  have hstrict := canonSet_strict xs
  cases hl : listLast? (canonSet xs) with
  | none =>
    have hnil : canonSet xs = [] := by
      cases hc : canonSet xs with
      | nil => rfl
      | cons a rest =>
        rw [hc] at hl
        obtain ⟨last, hlast⟩ := last?_nonempty a rest
        rw [hlast] at hl
        cases hl
    have hm' : m ∈ canonSet xs := mem_canonSet.2 hmem
    rw [hnil] at hm'
    cases hm'
  | some last =>
    have hlast_mem : last ∈ xs := mem_canonSet.1 (last?_mem hl)
    have hm_in : m ∈ canonSet xs := mem_canonSet.2 hmem
    have h1 := hge last hlast_mem
    have h2 := last?_is_max_of_strict hstrict hl m hm_in
    rcases Val.lt_trichotomy last m with hlt | rfl | hgt
    · exact False.elim (h2 hlt)
    · rfl
    · exact False.elim (h1 hgt)

/-- Single-pass accumulator update matching `emit_extremum_update`. -/
def updateExtremum : Bool → Option Val → Val → Option Val
  | _, none, cand => some cand
  | false, some b, cand => if decide (Val.lt cand b) then some cand else some b
  | true, some b, cand => if decide (Val.lt b cand) then some cand else some b

/-- Single-pass streaming fold for `{ body(x) for x in xs if pred(x) }.min()/max()`,
    matching `Compiler::try_extremum` without building any intermediate set. -/
def lazyExtremumLoop (isMax : Bool) (fPred fBody : Val → EvalRes)
    (acc : Option Val) : List Val → Option (Option Val)
  | [] => some acc
  | x :: xs =>
      match fPred x with
      | .ok (.bool true) =>
          match fBody x with
          | .ok v => lazyExtremumLoop isMax fPred fBody (updateExtremum isMax acc v) xs
          | .err => none
      | .ok (.bool false) => lazyExtremumLoop isMax fPred fBody acc xs
      | _ => none

def lazyExtremumComp (isMax : Bool) (fPred fBody : Val → EvalRes) (xs : List Val) : EvalRes :=
  match lazyExtremumLoop isMax fPred fBody none xs with
  | some (some v) => .ok v
  | _ => .err

/-- Pure list fold equivalent of `lazyExtremumLoop` once `evalCompList` succeeds. -/
def foldExtremum (isMax : Bool) (acc : Option Val) : List Val → Option Val
  | [] => acc
  | v :: vs => foldExtremum isMax (updateExtremum isMax acc v) vs

private theorem lazyExtremumLoop_eq_fold (isMax : Bool) (fPred fBody : Val → EvalRes) :
    ∀ (xs : List Val) (acc : Option Val),
      lazyExtremumLoop isMax fPred fBody acc xs =
        (evalCompList fPred fBody xs).map (foldExtremum isMax acc)
  | [], acc => rfl
  | x :: xs, acc => by
    simp only [lazyExtremumLoop, evalCompList]
    cases hp : fPred x with
    | err => rfl
    | ok pv =>
      cases pv with
      | bool b =>
        cases b with
        | false => exact lazyExtremumLoop_eq_fold isMax fPred fBody xs acc
        | true =>
          cases hb : fBody x with
          | err => rfl
          | ok v =>
            dsimp only
            rw [lazyExtremumLoop_eq_fold isMax fPred fBody xs (updateExtremum isMax acc v)]
            cases evalCompList fPred fBody xs <;> rfl
      | _ => rfl

private theorem foldExtremum_min_spec :
    ∀ (ys : List Val) (acc : Option Val),
      match foldExtremum false acc ys with
      | none => acc = none ∧ ys = []
      | some m =>
          (m ∈ ys ∨ acc = some m) ∧
          (∀ y ∈ ys, ¬ Val.lt y m) ∧
          (∀ a, acc = some a → ¬ Val.lt a m)
  | [], none => ⟨rfl, rfl⟩
  | [], some a => ⟨Or.inr rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => by cases h; exact Val.lt_irrefl a⟩
  | v :: vs, acc => by
    simp only [foldExtremum]
    have ih := foldExtremum_min_spec vs (updateExtremum false acc v)
    cases hf : foldExtremum false (updateExtremum false acc v) vs with
    | none =>
      rw [hf] at ih
      rcases ih with ⟨hacc, _⟩
      cases acc with
      | none => simp [updateExtremum] at hacc
      | some a =>
        simp only [updateExtremum] at hacc
        split at hacc <;> cases hacc
    | some m =>
      rw [hf] at ih
      rcases ih with ⟨hmem, hvs, hup⟩
      have hv_not_lt : ¬ Val.lt v m := by
        cases acc with
        | none => exact hup v rfl
        | some a =>
          simp only [updateExtremum] at hup
          by_cases hlt : Val.lt v a
          · simp only [hlt, decide_true, ↓reduceIte] at hup
            exact hup v rfl
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hup
            intro hvm
            have ham := hup a rfl
            rcases Val.lt_trichotomy a v with hav | rfl | hva
            · exact ham (Val.lt_trans hav hvm)
            · exact ham hvm
            · exact hlt hva
      have ha_not_lt : ∀ a, acc = some a → ¬ Val.lt a m := by
        intro a ha
        subst ha
        simp only [updateExtremum] at hup
        by_cases hlt : Val.lt v a
        · simp only [hlt, decide_true, ↓reduceIte] at hup
          intro ham
          exact hup v rfl (Val.lt_trans hlt ham)
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hup
          exact hup a rfl
      refine ⟨?_, ?_, ha_not_lt⟩
      · rcases hmem with hmv | hacc'
        · exact Or.inl (List.mem_cons_of_mem v hmv)
        · cases acc with
          | none =>
            simp only [updateExtremum, Option.some.injEq] at hacc'
            subst hacc'
            exact Or.inl List.mem_cons_self
          | some a =>
            simp only [updateExtremum] at hacc'
            split at hacc'
            · injection hacc' with hvm; subst hvm; exact Or.inl List.mem_cons_self
            · injection hacc' with ham; subst ham; exact Or.inr rfl
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | htl
        · exact hv_not_lt
        · exact hvs y htl

private theorem foldExtremum_max_spec :
    ∀ (ys : List Val) (acc : Option Val),
      match foldExtremum true acc ys with
      | none => acc = none ∧ ys = []
      | some m =>
          (m ∈ ys ∨ acc = some m) ∧
          (∀ y ∈ ys, ¬ Val.lt m y) ∧
          (∀ a, acc = some a → ¬ Val.lt m a)
  | [], none => ⟨rfl, rfl⟩
  | [], some a => ⟨Or.inr rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => by cases h; exact Val.lt_irrefl a⟩
  | v :: vs, acc => by
    simp only [foldExtremum]
    have ih := foldExtremum_max_spec vs (updateExtremum true acc v)
    cases hf : foldExtremum true (updateExtremum true acc v) vs with
    | none =>
      rw [hf] at ih
      rcases ih with ⟨hacc, _⟩
      cases acc with
      | none => simp [updateExtremum] at hacc
      | some a =>
        simp only [updateExtremum] at hacc
        split at hacc <;> cases hacc
    | some m =>
      rw [hf] at ih
      rcases ih with ⟨hmem, hvs, hup⟩
      have hv_not_gt : ¬ Val.lt m v := by
        cases acc with
        | none => exact hup v rfl
        | some a =>
          simp only [updateExtremum] at hup
          by_cases hlt : Val.lt a v
          · simp only [hlt, decide_true, ↓reduceIte] at hup
            exact hup v rfl
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hup
            intro hmv
            have hma := hup a rfl
            rcases Val.lt_trichotomy v a with hva | rfl | hav
            · exact hma (Val.lt_trans hmv hva)
            · exact hma hmv
            · exact hlt hav
      have ha_not_gt : ∀ a, acc = some a → ¬ Val.lt m a := by
        intro a ha
        subst ha
        simp only [updateExtremum] at hup
        by_cases hlt : Val.lt a v
        · simp only [hlt, decide_true, ↓reduceIte] at hup
          intro hma
          exact hup v rfl (Val.lt_trans hma hlt)
        · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hup
          exact hup a rfl
      refine ⟨?_, ?_, ha_not_gt⟩
      · rcases hmem with hmv | hacc'
        · exact Or.inl (List.mem_cons_of_mem v hmv)
        · cases acc with
          | none =>
            simp only [updateExtremum, Option.some.injEq] at hacc'
            subst hacc'
            exact Or.inl List.mem_cons_self
          | some a =>
            simp only [updateExtremum] at hacc'
            split at hacc'
            · injection hacc' with hvm; subst hvm; exact Or.inl List.mem_cons_self
            · injection hacc' with ham; subst ham; exact Or.inr rfl
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | htl
        · exact hv_not_gt
        · exact hvs y htl

/-- **Soundness of lazy `SetOf.min()`:** single-pass streaming `lazyExtremumComp false`
    produces the exact same result (and empty/filter/body errors) as materializing the
    comprehension and taking `setMin`. -/
theorem lazyMin_comp_eq (fPred fBody : Val → EvalRes) (xs : List Val) :
    lazyExtremumComp false fPred fBody xs =
      match evalCompList fPred fBody xs with
      | some ys => setMin ys
      | none => .err := by
  unfold lazyExtremumComp
  rw [lazyExtremumLoop_eq_fold]
  cases hc : evalCompList fPred fBody xs with
  | none => rfl
  | some ys =>
    simp only [Option.map_some]
    have hspec := foldExtremum_min_spec ys none
    cases hf : foldExtremum false none ys with
    | none =>
      rw [hf] at hspec
      rcases hspec with ⟨_, rfl⟩
      rfl
    | some m =>
      rw [hf] at hspec
      rcases hspec with ⟨hmem | hnone, hle, _⟩
      · exact (setMin_unique hmem hle).symm
      · cases hnone

/-- **Soundness of lazy `SetOf.max()`:** single-pass streaming `lazyExtremumComp true`
    produces the exact same result (and empty/filter/body errors) as materializing the
    comprehension and taking `setMax`. -/
theorem lazyMax_comp_eq (fPred fBody : Val → EvalRes) (xs : List Val) :
    lazyExtremumComp true fPred fBody xs =
      match evalCompList fPred fBody xs with
      | some ys => setMax ys
      | none => .err := by
  unfold lazyExtremumComp
  rw [lazyExtremumLoop_eq_fold]
  cases hc : evalCompList fPred fBody xs with
  | none => rfl
  | some ys =>
    simp only [Option.map_some]
    have hspec := foldExtremum_max_spec ys none
    cases hf : foldExtremum true none ys with
    | none =>
      rw [hf] at hspec
      rcases hspec with ⟨_, rfl⟩
      rfl
    | some m =>
      rw [hf] at hspec
      rcases hspec with ⟨hmem | hnone, hge, _⟩
      · exact (setMax_unique hmem hge).symm
      · cases hnone

/-- Early-exit scan for `{ x for x in xs if P(x) }.min()` over a canonically ordered set
    with an infallible filter (e.g., `specs/btree.spock:child_node_for`). -/
def earlyMinId (p : Val → Bool) : List Val → EvalRes
  | [] => .err
  | x :: xs => if p x then .ok x else earlyMinId p xs

private theorem evalCompList_total_id (p : Val → Bool) (xs : List Val) :
    evalCompList (fun v => .ok (.bool (p v))) (fun v => .ok v) xs = some (xs.filter p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalCompList, List.filter_cons]
    cases p x <;> simp [ih]

/-- **Soundness of early-exit identity `SetOf.min()`:** when `xs` is strictly increasing
    and the filter `p` is total, stopping at the first passing element matches `setMin`
    of the materialized comprehension (including `.err` when empty). -/
theorem lazyMin_id_earlyExit_eq (p : Val → Bool) {xs : List Val} (h : xs.Pairwise Val.lt) :
    earlyMinId p xs =
      match evalCompList (fun v => .ok (.bool (p v))) (fun v => .ok v) xs with
      | some ys => setMin ys
      | none => .err := by
  rw [evalCompList_total_id]
  simp only [setMin]
  rw [canonSet_filter_eq_of_strict p h]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, hxs⟩ := List.pairwise_cons.1 h
    simp only [earlyMinId, List.filter_cons]
    cases p x with
    | true => rfl
    | false => exact ih hxs

/-- **Soundness of O(1) `(lo..=hi).min()`:** equals `.err` if `hi < lo`, else `.ok (.int lo)`. -/
theorem lazyMin_range_eq (lo hi : Int) :
    setMin (makeRangeSet lo hi) = if hi < lo then .err else .ok (.int lo) := by
  by_cases h : hi < lo
  · simp [makeRangeSet, h, setMin, canonSet, sortVals, dedupSorted]
  · simp only [h, ↓reduceIte]
    apply setMin_unique
    · simp only [makeRangeSet, h, ↓reduceIte, mem_canonSet, List.mem_map, List.mem_range]
      refine ⟨0, ?_, by simp⟩
      omega
    · intro y hy
      simp only [makeRangeSet, h, ↓reduceIte, mem_canonSet, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, _, rfl⟩
      rw [val_lt_int_iff]
      omega

/-- **Soundness of O(1) `(lo..=hi).max()`:** equals `.err` if `hi < lo`, else `.ok (.int hi)`. -/
theorem lazyMax_range_eq (lo hi : Int) :
    setMax (makeRangeSet lo hi) = if hi < lo then .err else .ok (.int hi) := by
  by_cases h : hi < lo
  · simp [makeRangeSet, h, setMax, canonSet, sortVals, dedupSorted, listLast?]
  · simp only [h, ↓reduceIte]
    apply setMax_unique
    · simp only [makeRangeSet, h, ↓reduceIte, mem_canonSet, List.mem_map, List.mem_range]
      refine ⟨(hi - lo).toNat, ?_, ?_⟩
      · omega
      · congr 1; omega
    · intro y hy
      simp only [makeRangeSet, h, ↓reduceIte, mem_canonSet, List.mem_map, List.mem_range] at hy
      rcases hy with ⟨i, hi_lt, rfl⟩
      rw [val_lt_int_iff]
      omega

/-- **Soundness of O(1) `A ≤ (lo..=hi)` via `min`/`max`:** a nonempty set of integers `xs`
    is a subset of `lo..=hi` iff `lo ≤ min(xs)` and `max(xs) ≤ hi`. -/
theorem subset_range_iff_min_max {xs : List Val} (hne : xs ≠ [])
    (hints : ∀ v ∈ xs, ∃ n : Int, v = .int n) (lo hi : Int) :
    (∀ v ∈ xs, v ∈ makeRangeSet lo hi) ↔
      ∃ a b : Int, setMin xs = .ok (.int a) ∧ setMax xs = .ok (.int b) ∧ lo ≤ a ∧ b ≤ hi := by
  have hcanon_ne : canonSet xs ≠ [] := fun h => hne (canonSet_nil_iff.1 h)
  have hstrict := canonSet_strict xs
  cases hc : canonSet xs with
  | nil => exact False.elim (hcanon_ne hc)
  | cons hd tl =>
    rw [hc] at hstrict
    have hhd_mem : hd ∈ xs := mem_canonSet.1 (by rw [hc]; exact List.mem_cons_self)
    obtain ⟨a, ha⟩ := hints hd hhd_mem
    have hmin_eq : setMin xs = .ok (.int a) := by simp [setMin, hc, ha]
    obtain ⟨last, hlast⟩ := last?_nonempty hd tl
    have hlast_mem : last ∈ xs := mem_canonSet.1 (by rw [hc]; exact last?_mem hlast)
    obtain ⟨b, hb⟩ := hints last hlast_mem
    have hmax_eq : setMax xs = .ok (.int b) := by simp [setMax, hc, hlast, hb]
    have hmem_range_iff : ∀ n : Int, Val.int n ∈ makeRangeSet lo hi ↔ lo ≤ n ∧ n ≤ hi := by
      intro n
      by_cases hlt : hi < lo
      · simp only [makeRangeSet, hlt, ↓reduceIte, List.not_mem_nil, false_iff]
        omega
      · simp only [makeRangeSet, hlt, ↓reduceIte, mem_canonSet, List.mem_map, List.mem_range]
        constructor
        · rintro ⟨i, hi_lt, hval⟩
          injection hval with hn
          omega
        · rintro ⟨h1, h2⟩
          refine ⟨(n - lo).toNat, ?_, ?_⟩
          · omega
          · congr 1; omega
    constructor
    · intro hsub
      have ha_r := (hmem_range_iff a).1 (ha ▸ hsub hd hhd_mem)
      have hb_r := (hmem_range_iff b).1 (hb ▸ hsub last hlast_mem)
      exact ⟨a, b, hmin_eq, hmax_eq, ha_r.1, hb_r.2⟩
    · rintro ⟨a', b', hmin', hmax', hlo, hhi⟩
      rw [hmin_eq] at hmin'; injection hmin' with h1; injection h1 with h1; subst h1
      rw [hmax_eq] at hmax'; injection hmax' with h2; injection h2 with h2; subst h2
      intro v hv
      obtain ⟨n, rfl⟩ := hints v hv
      have hv_in : Val.int n ∈ hd :: tl := by rw [← hc]; exact mem_canonSet.2 hv
      have hge_a : ¬ Val.lt (.int n) (.int a) := by
        rw [← ha]; exact head_is_min_of_strict hstrict (.int n) hv_in
      have hle_b : ¬ Val.lt (.int b) (.int n) := by
        rw [← hb]; exact last?_is_max_of_strict hstrict hlast (.int n) hv_in
      rw [val_lt_int_iff] at hge_a hle_b
      exact (hmem_range_iff n).2 ⟨by omega, by omega⟩

/-! ### Part 2: Unified `is_empty`, disjointness, and fallible-filter counterexample -/

/-- Emptiness observation on a `TypedTLA.eval` outcome (`s.is_empty()` / `s == {}`). -/
def evalIsEmpty : EvalRes → EvalRes
  | .ok (.set xs) => .ok (.bool xs.isEmpty)
  | _ => .err

/-- Finite subset test `xs ⊆ ys`. -/
def subsetList (xs ys : List Val) : Bool :=
  xs.all fun x => decide (x ∈ ys)

/-- **Soundness of lazy disjointness `(A & B).is_empty()`:** directly over `TypedTLA.eval`,
    `(A & B).is_empty()` holds iff no element of `A` lies in `B` (and symmetrically for `B`
    in `A`, justifying smaller-set iteration). -/
theorem eval_inter_isEmpty_eq (ρ : ValEnv) (eA eB : Expr) {xs ys : List Val}
    (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys)) :
    evalIsEmpty (eval ρ (.setInter eA eB)) =
      .ok (.bool (xs.all fun x => decide (x ∉ ys))) := by
  simp only [eval, hA, hB, evalIsEmpty]
  congr 2
  cases h : (canonSet (xs.filter fun x => decide (x ∈ ys))).isEmpty with
  | true =>
    have hnil : canonSet (xs.filter fun x => decide (x ∈ ys)) = [] := by
      cases hc : canonSet (xs.filter fun x => decide (x ∈ ys)) with
      | nil => rfl
      | cons _ _ => rw [hc] at h; cases h
    have hfnil := canonSet_nil_iff.1 hnil
    symm
    rw [List.all_eq_true]
    intro x hx
    simp only [decide_eq_true_eq]
    intro hxy
    have hmem : x ∈ xs.filter (fun x => decide (x ∈ ys)) :=
      List.mem_filter.2 ⟨hx, decide_eq_true hxy⟩
    rw [hfnil] at hmem
    cases hmem
  | false =>
    symm
    cases hall : (xs.all fun x => decide (x ∉ ys)) with
    | false => rfl
    | true =>
      rw [List.all_eq_true] at hall
      have hfnil : xs.filter (fun x => decide (x ∈ ys)) = [] := by
        cases hf : xs.filter (fun x => decide (x ∈ ys)) with
        | nil => rfl
        | cons z _ =>
          have hz := List.mem_filter.1 (by rw [hf]; exact List.mem_cons_self)
          have hnot := of_decide_eq_true (hall z hz.1)
          exact False.elim (hnot (of_decide_eq_true hz.2))
      rw [hfnil] at h
      simp [canonSet, sortVals, dedupSorted] at h

/-- **Soundness of `(A - B).is_empty() ↔ A ⊆ B`:** directly over `TypedTLA.eval`. -/
theorem eval_diff_isEmpty_iff_subset (ρ : ValEnv) (eA eB : Expr) {xs ys : List Val}
    (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys)) :
    evalIsEmpty (eval ρ (.setDiff eA eB)) = .ok (.bool (subsetList xs ys)) := by
  simp only [eval, hA, hB, evalIsEmpty, subsetList]
  congr 2
  cases h : (canonSet (xs.filter fun x => decide (x ∉ ys))).isEmpty with
  | true =>
    have hnil : canonSet (xs.filter fun x => decide (x ∉ ys)) = [] := by
      cases hc : canonSet (xs.filter fun x => decide (x ∉ ys)) with
      | nil => rfl
      | cons _ _ => rw [hc] at h; cases h
    have hfnil := canonSet_nil_iff.1 hnil
    symm
    rw [List.all_eq_true]
    intro x hx
    simp only [decide_eq_true_eq]
    by_cases hxy : x ∈ ys
    · exact hxy
    · have hmem : x ∈ xs.filter (fun x => decide (x ∉ ys)) :=
        List.mem_filter.2 ⟨hx, decide_eq_true hxy⟩
      rw [hfnil] at hmem
      cases hmem
  | false =>
    symm
    cases hall : (xs.all fun x => decide (x ∈ ys)) with
    | false => rfl
    | true =>
      rw [List.all_eq_true] at hall
      have hfnil : xs.filter (fun x => decide (x ∉ ys)) = [] := by
        cases hf : xs.filter (fun x => decide (x ∉ ys)) with
        | nil => rfl
        | cons z _ =>
          have hz := List.mem_filter.1 (by rw [hf]; exact List.mem_cons_self)
          have hmem := of_decide_eq_true (hall z hz.1)
          exact False.elim (of_decide_eq_true hz.2 hmem)
      rw [hfnil] at h
      simp [canonSet, sortVals, dedupSorted] at h

private theorem evalCompList_total_some {fPred fBody : Val → EvalRes} :
    ∀ (zs : List Val),
      (∀ v ∈ zs, ∃ b : Bool, fPred v = .ok (.bool b)) →
      (∀ v ∈ zs, ∃ w : Val, fBody v = .ok w) →
      ∃ rest, evalCompList fPred fBody zs = some rest
  | [], _, _ => ⟨[], rfl⟩
  | u :: us, hp, hb => by
    obtain ⟨bu, hbu⟩ := hp u List.mem_cons_self
    obtain ⟨wu, hwu⟩ := hb u List.mem_cons_self
    obtain ⟨rest, hrest⟩ := evalCompList_total_some us
      (fun v hv => hp v (List.mem_cons_of_mem u hv))
      (fun v hv => hb v (List.mem_cons_of_mem u hv))
    simp only [evalCompList, hbu]
    cases bu with
    | false => exact ⟨rest, hrest⟩
    | true => exact ⟨wu :: rest, by simp [hwu, hrest]⟩

/-- **Soundness of short-circuiting `SetOf.is_empty()` under total filter & body:**
    directly over `TypedTLA.eval`, testing emptiness of `{ body | x ∈ dom, pred }`
    reduces to `¬ (∃ x ∈ dom, pred)` without evaluating `body` or building the set. -/
theorem eval_comp_isEmpty_shortCircuit_eq (ρ : ValEnv) (x : Var) (dom pred body : Expr)
    {xs : List Val} (hDom : eval ρ dom = .ok (.set xs))
    (hPred : ∀ v ∈ xs, ∃ b : Bool, eval (ρ.extend x v) pred = .ok (.bool b))
    (hBody : ∀ v ∈ xs, ∃ w : Val, eval (ρ.extend x v) body = .ok w) :
    evalIsEmpty (eval ρ (.comp x dom pred body)) =
      match evalExistsList (fun v => eval (ρ.extend x v) pred) xs with
      | .ok (.bool b) => .ok (.bool (!b))
      | _ => .err := by
  simp only [eval, hDom]
  suffices ∀ (zs : List Val),
      (∀ v ∈ zs, ∃ b : Bool, eval (ρ.extend x v) pred = .ok (.bool b)) →
      (∀ v ∈ zs, ∃ w : Val, eval (ρ.extend x v) body = .ok w) →
      evalIsEmpty (match evalCompList (fun v => eval (ρ.extend x v) pred)
                                      (fun v => eval (ρ.extend x v) body) zs with
                   | some ys => .ok (.set (canonSet ys))
                   | none => .err) =
      (match evalExistsList (fun v => eval (ρ.extend x v) pred) zs with
       | .ok (.bool b) => .ok (.bool (!b))
       | _ => .err) from this xs hPred hBody
  intro zs
  induction zs with
  | nil =>
    intro _ _
    simp [evalCompList, evalExistsList, evalIsEmpty, canonSet, sortVals, dedupSorted]
  | cons z zs ih =>
    intro hp hb
    obtain ⟨b, hbp⟩ := hp z List.mem_cons_self
    obtain ⟨w, hwb⟩ := hb z List.mem_cons_self
    have hp' := fun v hv => hp v (List.mem_cons_of_mem z hv)
    have hb' := fun v hv => hb v (List.mem_cons_of_mem z hv)
    simp only [evalCompList, evalExistsList, hbp]
    cases b with
    | false => exact ih hp' hb'
    | true =>
      simp only [hwb]
      obtain ⟨rest, hrest⟩ := evalCompList_total_some zs hp' hb'
      simp only [hrest, evalIsEmpty]
      have hne : canonSet (w :: rest) ≠ [] := by
        intro hnil
        have := canonSet_nil_iff.1 hnil
        cases this
      cases hc : canonSet (w :: rest) with
      | nil => exact False.elim (hne hc)
      | cons _ _ => rfl

/-- **Sharpness counterexample (`SetOf.is_empty()` short-circuiting under a fallible filter):**
    On `S = {1, 0}` and `pred = (x == 1 || 10 / x == 1)`, eager `SetOf.is_empty()` fails
    with `.err` because `x = 0` divides by zero, whereas short-circuiting on the first
    passing witness `x = 1` would spuriously return `.ok (.bool false)`. -/
theorem comp_isEmpty_shortCircuit_unsound_counterexample :
    let dom := Expr.var "S"
    let ρ : ValEnv := fun s => if s = "S" then some (.set [.int 1, .int 0]) else none
    let pred := Expr.or (.eq (.var "x") (.intLit 1))
                        (.eq (.div (.intLit 10) (.var "x")) (.intLit 1))
    let eager : EvalRes := evalIsEmpty (eval ρ (.comp "x" dom pred (.var "x")))
    let shortCircuit : EvalRes :=
      match evalExistsList (fun v => eval (ρ.extend "x" v) pred) [.int 1, .int 0] with
      | .ok (.bool b) => .ok (.bool (!b))
      | _ => .err
    eager = EvalRes.err ∧ shortCircuit = EvalRes.ok (Val.bool false) := by
  decide

/-! ### Part 3: Identity filtered `SetOf.len()` counting without materialization -/

/-- Streaming counter for `{ x for x in xs if P(x) }.len()` (`Compiler::try_setof_len`):
    evaluates `fPred` on every element of `xs` in order, propagating errors identically. -/
def countFiltered (fPred : Val → EvalRes) : List Val → Option Nat
  | [] => some 0
  | x :: xs =>
      match fPred x with
      | .ok (.bool true) => (countFiltered fPred xs).map (· + 1)
      | .ok (.bool false) => countFiltered fPred xs
      | _ => none

private theorem evalCompList_id_strict {fPred : Val → EvalRes} {xs ys : List Val}
    (hstrict : xs.Pairwise Val.lt)
    (hcomp : evalCompList fPred (fun v => .ok v) xs = some ys) :
    ys.Pairwise Val.lt := by
  induction xs generalizing ys with
  | nil =>
    simp only [evalCompList, Option.some.injEq] at hcomp
    subst hcomp
    exact .nil
  | cons x xs ih =>
    obtain ⟨hxt, hxs⟩ := List.pairwise_cons.1 hstrict
    simp only [evalCompList] at hcomp
    cases hp : fPred x with
    | err => rw [hp] at hcomp; cases hcomp
    | ok pv =>
      rw [hp] at hcomp
      cases pv with
      | bool b =>
        cases b with
        | false => exact ih hxs hcomp
        | true =>
          cases hc : evalCompList fPred (fun v => .ok v) xs with
          | none => rw [hc] at hcomp; cases hcomp
          | some rest =>
            rw [hc] at hcomp
            injection hcomp with hy
            subst hy
            refine List.pairwise_cons.2 ⟨?_, ih hxs hc⟩
            intro y hy
            obtain ⟨z, hz, hzeq⟩ := evalCompList_mem_aux hc y hy
            injection hzeq with hzy
            subst hzy
            exact hxt z hz
      | _ => cases hcomp

/-- **Soundness of identity filtered `SetOf.len()` counting:** over any strictly ordered
    (duplicate-free) canonical set `xs`, streaming `countFiltered` produces the exact same
    cardinality (and exact same error propagation) as materializing `{ x for x in xs if P(x) }`
    and taking its length. -/
theorem countFiltered_eq_comp_card (fPred : Val → EvalRes) {xs : List Val}
    (hstrict : xs.Pairwise Val.lt) :
    countFiltered fPred xs =
      (evalCompList fPred (fun v => .ok v) xs).map (fun ys => (canonSet ys).length) := by
  suffices hlen : countFiltered fPred xs =
      (evalCompList fPred (fun v => .ok v) xs).map List.length by
    rw [hlen]
    cases hc : evalCompList fPred (fun v => .ok v) xs with
    | none => rfl
    | some ys =>
      simp only [Option.map_some, Option.some.injEq]
      rw [canonSet_eq_self_of_strict (evalCompList_id_strict hstrict hc)]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨_, hxs⟩ := List.pairwise_cons.1 hstrict
    simp only [countFiltered, evalCompList]
    cases hp : fPred x with
    | err => rfl
    | ok pv =>
      cases pv with
      | bool b =>
        cases b with
        | false => exact ih hxs
        | true =>
          rw [ih hxs]
          cases evalCompList fPred (fun v => .ok v) xs <;> rfl
      | _ => rfl

/-- End-to-end corollary over `TypedTLA.eval`: counting `{ x for x in dom if pred }.len()`
    against a canonical domain set equals `countFiltered`. -/
theorem eval_comp_id_card_eq (ρ : ValEnv) (x : Var) (dom pred : Expr) {xs : List Val}
    (hDom : eval ρ dom = .ok (.set xs)) (hstrict : xs.Pairwise Val.lt) :
    (match eval ρ (.comp x dom pred (.var x)) with
     | .ok (.set ys) => some ys.length
     | _ => none) =
    countFiltered (fun v => eval (ρ.extend x v) pred) xs := by
  simp only [eval, hDom, ValEnv.extend, ↓reduceIte]
  rw [countFiltered_eq_comp_card _ hstrict]
  cases evalCompList (fun v => eval (ρ.extend x v) pred) (fun v => .ok v) xs <;> rfl

/-! ### Part 4: Membership streaming (`elements`, `union_all`, `SetOf`, algebra, `keys`, products) -/

/-- **Soundness of streaming `x in seq.elements()`:** membership in `canonSet xs` equals
    linear membership in `xs` directly. -/
theorem mem_elements_iff (v : Val) (xs : List Val) :
    v ∈ canonSet xs ↔ v ∈ xs :=
  mem_canonSet

/-- **Soundness of streaming `x in S.union_all()`:** membership in the canonical union of
    sets equals existential membership across the outer list. -/
theorem mem_unionAll_iff (v : Val) (xss : List (List Val)) :
    v ∈ canonSet xss.flatten ↔ ∃ s ∈ xss, v ∈ s := by
  rw [mem_canonSet, List.mem_flatten]

/-- **Soundness of O(1) `x in { y for y in D if P(y) }` under a total filter:**
    directly over `TypedTLA.eval`, equals `(x in D) && P(x)`. -/
theorem eval_mem_comp_id_eq (ρ : ValEnv) (x : Var) (e dom pred : Expr)
    {v : Val} {xs : List Val}
    (he : eval ρ e = .ok v) (hDom : eval ρ dom = .ok (.set xs))
    (hPred : ∀ u ∈ xs, ∃ b : Bool, eval (ρ.extend x u) pred = .ok (.bool b)) :
    eval ρ (.mem e (.comp x dom pred (.var x))) =
      if v ∈ xs then eval (ρ.extend x v) pred else .ok (.bool false) := by
  have hcomp : ∃ ys,
      evalCompList (fun u => eval (ρ.extend x u) pred) (fun u => .ok u) xs = some ys ∧
      ∀ w, w ∈ ys ↔ w ∈ xs ∧ eval (ρ.extend x w) pred = .ok (.bool true) := by
    clear he hDom
    induction xs with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons u us ih =>
      obtain ⟨bu, hbu⟩ := hPred u List.mem_cons_self
      obtain ⟨rest, hrest, hmem⟩ := ih (fun z hz => hPred z (List.mem_cons_of_mem u hz))
      simp only [evalCompList, hbu]
      cases bu with
      | false =>
        refine ⟨rest, hrest, fun w => ?_⟩
        rw [hmem]
        constructor
        · rintro ⟨hwu, hwt⟩; exact ⟨List.mem_cons_of_mem u hwu, hwt⟩
        · rintro ⟨hwu, hwt⟩
          rcases List.mem_cons.1 hwu with rfl | htl
          · rw [hbu] at hwt; cases hwt
          · exact ⟨htl, hwt⟩
      | true =>
        refine ⟨u :: rest, by simp [hrest], fun w => ?_⟩
        simp only [List.mem_cons, hmem]
        constructor
        · rintro (rfl | ⟨hwu, hwt⟩)
          · exact ⟨Or.inl rfl, hbu⟩
          · exact ⟨Or.inr hwu, hwt⟩
        · rintro ⟨rfl | htl, hwt⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨htl, hwt⟩
  obtain ⟨ys, hys, hys_mem⟩ := hcomp
  simp only [eval, he, hDom, ValEnv.extend, ↓reduceIte, hys]
  by_cases hv : v ∈ xs
  · simp only [hv, ↓reduceIte]
    obtain ⟨b, hb⟩ := hPred v hv
    rw [hb]
    congr 2
    cases b with
    | true =>
      rw [decide_eq_true_eq, mem_canonSet, hys_mem]
      exact ⟨hv, hb⟩
    | false =>
      rw [decide_eq_false_iff_not, mem_canonSet, hys_mem]
      rintro ⟨_, htrue⟩
      rw [hb] at htrue
      cases htrue
  · simp only [hv, ↓reduceIte]
    congr 2
    rw [decide_eq_false_iff_not, mem_canonSet, hys_mem]
    rintro ⟨hvin, _⟩
    exact hv hvin

/-- **Soundness of lazy set-algebra membership (`x in A | B`, `A & B`, `A - B`):**
    directly over `TypedTLA.eval`. -/
theorem eval_mem_setUnion_eq (ρ : ValEnv) (e eA eB : Expr) {v : Val} {xs ys : List Val}
    (he : eval ρ e = .ok v) (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys)) :
    eval ρ (.mem e (.setUnion eA eB)) = .ok (.bool (decide (v ∈ xs) || decide (v ∈ ys))) := by
  simp only [eval, he, hA, hB]
  congr 2
  by_cases h1 : v ∈ xs <;> by_cases h2 : v ∈ ys <;>
    simp [mem_canonSet, List.mem_append, h1, h2]

theorem eval_mem_setInter_eq (ρ : ValEnv) (e eA eB : Expr) {v : Val} {xs ys : List Val}
    (he : eval ρ e = .ok v) (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys)) :
    eval ρ (.mem e (.setInter eA eB)) = .ok (.bool (decide (v ∈ xs) && decide (v ∈ ys))) := by
  simp only [eval, he, hA, hB]
  congr 2
  by_cases h1 : v ∈ xs <;> by_cases h2 : v ∈ ys <;>
    simp [mem_canonSet, List.mem_filter, h1, h2]

theorem eval_mem_setDiff_eq (ρ : ValEnv) (e eA eB : Expr) {v : Val} {xs ys : List Val}
    (he : eval ρ e = .ok v) (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys)) :
    eval ρ (.mem e (.setDiff eA eB)) = .ok (.bool (decide (v ∈ xs) && !decide (v ∈ ys))) := by
  simp only [eval, he, hA, hB]
  congr 2
  by_cases h1 : v ∈ xs <;> by_cases h2 : v ∈ ys <;>
    simp [mem_canonSet, List.mem_filter, h1, h2]

private theorem mem_mapDomain_iff_lookup_isSome (es : List (Val × Val)) (k : Val) :
    k ∈ mapDomain es ↔ (mapLookup es k).isSome = true := by
  induction es with
  | nil => simp [mapDomain, mapLookup]
  | cons p ps ih =>
    rcases p with ⟨pk, pv⟩
    simp only [mapDomain, List.map_cons, List.mem_cons, mapLookup]
    by_cases hpk : pk = k
    · subst hpk; simp
    · have hne : k ≠ pk := fun h => hpk h.symm
      simp only [hpk, ↓reduceIte, hne, false_or]
      exact ih

/-- **Soundness of `k in m.keys() ↔ m.contains_key(k)`:** directly over `TypedTLA.eval`. -/
theorem eval_mem_mapDom_iff_lookup (ρ : ValEnv) (em ek : Expr)
    {es : List (Val × Val)} {k : Val}
    (hM : eval ρ em = .ok (.map es)) (hK : eval ρ ek = .ok k) :
    eval ρ (.mem ek (.mapDom em)) = .ok (.bool (mapLookup es k).isSome) := by
  simp only [eval, hM, hK]
  congr 2
  by_cases h : (mapLookup es k).isSome = true
  · have hmem : k ∈ canonSet (mapDomain es) :=
      mem_canonSet.2 ((mem_mapDomain_iff_lookup_isSome es k).2 h)
    simp [hmem, h]
  · have hnot : k ∉ canonSet (mapDomain es) := fun hm =>
      h ((mem_mapDomain_iff_lookup_isSome es k).1 (mem_canonSet.1 hm))
    have hf : (mapLookup es k).isSome = false := by
      cases hc : (mapLookup es k).isSome <;> simp_all
    simp [hnot, hf]

/-- **Soundness of Cartesian pair/struct membership (`x in { (a, b) for a in D₁, b in D₂ if P }`):**
    uniquely projects `x = (a, b)` into O(k) component membership + filter checks. -/
theorem mem_cartesian_pair_iff (D₁ : List Val) (D₂ : Val → List Val) (P : Val → Val → Bool)
    (v : Val) :
    v ∈ canonSet (D₁.flatMap fun a => ((D₂ a).filter fun b => P a b).map fun b => Val.pair a b) ↔
      ∃ a b, v = Val.pair a b ∧ a ∈ D₁ ∧ b ∈ D₂ a ∧ P a b = true := by
  simp only [mem_canonSet, List.mem_flatMap, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, hp⟩, rfl⟩
    exact ⟨a, b, rfl, ha, hb, hp⟩
  · rintro ⟨a, b, rfl, ha, hb, hp⟩
    exact ⟨a, ha, b, ⟨hb, hp⟩, rfl⟩

/-- **Soundness of tagged constructor membership (`x in { Ctor(a) for a in D if P }`):**
    checks tag + payload membership + filter without materializing the set. -/
theorem mem_cartesian_inl_iff (D : List Val) (P : Val → Bool) (v : Val) :
    v ∈ canonSet ((D.filter P).map Val.inl) ↔
      ∃ a, v = Val.inl a ∧ a ∈ D ∧ P a = true := by
  simp only [mem_canonSet, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨a, rfl, ha, hp⟩
  · rintro ⟨a, rfl, ha, hp⟩
    exact ⟨a, ⟨ha, hp⟩, rfl⟩

/-! ### Part 5: Order-preserving `each_bind` streaming (exact canonical list equality) -/

/-- **Order-preserving `each_bind` for filtered identity `SetOf`:** directly over `TypedTLA.eval`,
    when `dom` evaluates to a canonical list `xs` and `pred` is total, iterating `xs` while
    skipping elements where `pred` is false yields the exact same ordered list as materializing
    `{ x for x in dom if pred }`. -/
theorem each_bind_comp_id_canonical (ρ : ValEnv) (x : Var) (dom pred : Expr)
    {xs : List Val} (p : Val → Bool)
    (hDom : eval ρ dom = .ok (.set xs))
    (hstrict : xs.Pairwise Val.lt)
    (hPred : ∀ v ∈ xs, eval (ρ.extend x v) pred = .ok (.bool (p v))) :
    eval ρ (.comp x dom pred (.var x)) = .ok (.set (xs.filter p)) := by
  have hcomp : evalCompList (fun v => eval (ρ.extend x v) pred)
      (fun v => .ok v) xs = some (xs.filter p) := by
    clear hDom hstrict
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      have hz := hPred z List.mem_cons_self
      have hzs := ih (fun v hv => hPred v (List.mem_cons_of_mem z hv))
      simp only [evalCompList, hz, List.filter_cons]
      cases p z <;> simp [hzs]
  simp only [eval, hDom, ValEnv.extend, ↓reduceIte, hcomp]
  rw [canonSet_filter_eq_of_strict p hstrict]

/-- **Order-preserving `each_bind` for general `A - B`:** directly over `TypedTLA.eval`,
    iterating canonical `xs` while skipping elements in `ys` yields the exact canonical list
    of `A - B` with zero allocation. -/
theorem each_bind_diff_canonical (ρ : ValEnv) (eA eB : Expr) {xs ys : List Val}
    (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys))
    (hstrict : xs.Pairwise Val.lt) :
    eval ρ (.setDiff eA eB) = .ok (.set (xs.filter fun x => decide (x ∉ ys))) := by
  simp only [eval, hA, hB]
  rw [canonSet_filter_eq_of_strict _ hstrict]

/-- **Order-preserving `each_bind` for `A & B`:** directly over `TypedTLA.eval`,
    iterating canonical `xs` while keeping elements in `ys` yields the exact canonical list
    of `A & B` with zero allocation. -/
theorem each_bind_inter_canonical (ρ : ValEnv) (eA eB : Expr) {xs ys : List Val}
    (hA : eval ρ eA = .ok (.set xs)) (hB : eval ρ eB = .ok (.set ys))
    (hstrict : xs.Pairwise Val.lt) :
    eval ρ (.setInter eA eB) = .ok (.set (xs.filter fun x => decide (x ∈ ys))) := by
  simp only [eval, hA, hB]
  rw [canonSet_filter_eq_of_strict _ hstrict]

/-- **Canonical-order symmetry for smaller-set `each_bind` on `A & B`:** when both `xs` and
    `ys` are canonical strictly sorted sets, iterating `xs` filtered by `∈ ys` and iterating
    `ys` filtered by `∈ xs` produce the **exact same list** (so swapping to iterate the
    smaller set preserves BFS successor order identically). -/
theorem each_bind_inter_symm {xs ys : List Val}
    (hx : xs.Pairwise Val.lt) (hy : ys.Pairwise Val.lt) :
    (xs.filter fun x => decide (x ∈ ys)) = (ys.filter fun y => decide (y ∈ xs)) := by
  rw [← canonSet_filter_eq_of_strict _ hx, ← canonSet_filter_eq_of_strict _ hy]
  apply canonSet_eq_iff.2
  intro v
  simp only [List.mem_filter, decide_eq_true_eq]
  exact And.comm

end TypedTLA
