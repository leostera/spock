import TypedTLA.POR

/-!
# Breadth-first search with sleep sets

Adapted from Josh Vera's joshvera/spock commit 25a7cee399c84b092cf210e54a245d079817ee37.
This model expands deterministic action instances in frontier order. It studies
an alternative to ample sets. Relating the model to a parallel implementation
would also require proving that workers agree on first arrivals and masks.
-/

namespace TypedTLA

/-- A system of deterministic action instances, in the order `next` runs them. -/
structure SleepSystem (S A : Type) where
  step : A → S → Option S
  ok : S → Bool
  arms : List A
  canSleep : A → Bool
  indep : A → A → Bool

/-- A state found: its mark (its parent's place, and its index among the parent's successors),
and the instances asleep there. -/
structure Found (S A : Type) where
  state : S
  mark : Option (Nat × Nat)
  asleep : A → Bool

/-- What expanding a state has done so far: the states found, how many successors the state has,
sleepers counted, and the instances that ran and emitted. -/
structure Expansion (S A : Type) where
  found : List (Found S A)
  count : Nat
  enabled : A → Bool

section Sleep
variable {S A : Type} [DecidableEq S] [DecidableEq A]

/-- Whether the seen set holds `t`. -/
def hasState (L : List (Found S A)) (t : S) : Bool := L.any fun f => decide (f.state = t)

/-- Runs instance `c` at `e`, the state at `place`. A sleeper is only counted. A new state's mask is
`(asleep | enabled before c) & canSleep & !dep[c]`, less whatever `keep` drops. -/
def sleepArm (sys : SleepSystem S A) (keep : Nat → A → Bool) (place : Nat) (e : Found S A)
    (x : Expansion S A) (c : A) : Expansion S A :=
  if e.asleep c then { x with count := x.count + 1 }
  else match sys.step c e.state with
    | none => x
    | some t =>
      { found :=
          if sys.ok t && !hasState x.found t then
            x.found ++ [⟨t, some (place, x.count), fun a =>
              (e.asleep a || x.enabled a) && sys.canSleep a && sys.indep c a &&
                keep x.found.length a⟩]
          else x.found
        count := x.count + 1
        enabled := fun a => x.enabled a || decide (a = c) }

/-- Expands the state at `place`, running the instances in order. -/
def sleepExpand (sys : SleepSystem S A) (keep : Nat → A → Bool) (place : Nat) (e : Found S A)
    (L : List (Found S A)) : Expansion S A :=
  sys.arms.foldl (sleepArm sys keep place e) ⟨L, 0, fun _ => false⟩

/-- A breadth-first search after expanding `n` states, with how many it generated. The states found
are the frontiers one after another, so a place gives the level and the place in it. -/
def sleepBfs (sys : SleepSystem S A) (keep : Nat → A → Bool) (init : List S) :
    Nat → List (Found S A) × Nat
  | 0 => (init.map fun s => ⟨s, none, fun _ => false⟩, init.length)
  | n + 1 =>
    let r := sleepBfs sys keep init n
    match r.1[n]? with
    | none => r
    | some e =>
      let x := sleepExpand sys keep n e r.1
      (x.found, r.2 + x.count)

/-- The search without sleep sets: it keeps no sleeper. -/
def plainBfs (sys : SleepSystem S A) (init : List S) : Nat → List (Found S A) × Nat :=
  sleepBfs sys (fun _ _ => false) init

/-- What a search answers with: its states in order, each with its mark. -/
def marks (L : List (Found S A)) : List (S × Option (Nat × Nat)) :=
  L.map fun f => (f.state, f.mark)

/-- What sleeping needs, only within a region `R` that holds every reachable state, such as the
product of the value bounds: an instance that sleeps can't leave the model, and independent
instances commute. -/
structure SleepSound (sys : SleepSystem S A) (R : S → Prop) : Prop where
  closed : ∀ a s t, R s → sys.step a s = some t → R t
  keeps_ok : ∀ a s t, sys.canSleep a = true → R s → sys.ok s = true →
    sys.step a s = some t → sys.ok t = true
  diamond : ∀ c a s t u, sys.indep c a = true → R s →
    sys.step c s = some t → sys.step a s = some u →
    ∃ w, sys.step a t = some w ∧ sys.step c u = some w

/-- Each sleeper's successor is also found by some instance `c` from an earlier place than `j`. -/
def Covered (sys : SleepSystem S A) (L : List (Found S A)) (j : Nat) (e : Found S A) : Prop :=
  ∀ a, e.asleep a = true → sys.canSleep a = true ∧ ∃ w, sys.step a e.state = some w ∧
    ∃ k u c, k < j ∧ L[k]? = some u ∧ c ∈ sys.arms ∧ sys.step c u.state = some w

def AllCovered (sys : SleepSystem S A) (R : S → Prop) (L : List (Found S A)) : Prop :=
  ∀ j e, L[j]? = some e → R e.state ∧ sys.ok e.state = true ∧ Covered sys L j e

def ClosedBelow (sys : SleepSystem S A) (L : List (Found S A)) (n : Nat) : Prop :=
  ∀ k u, k < n → L[k]? = some u → ∀ c, c ∈ sys.arms → ∀ t, sys.step c u.state = some t →
    sys.ok t = true → hasState L t = true

omit [DecidableEq A] in
theorem hasState_marks {L L' : List (Found S A)} (h : marks L = marks L') (t : S) :
    hasState L t = hasState L' t := by
  have key : ∀ M : List (Found S A), hasState M t = (marks M).any fun p => decide (p.1 = t) := by
    intro M; simp [hasState, marks, List.any_map, Function.comp_def]
  rw [key, key, h]

omit [DecidableEq A] in
theorem hasState_append {L : List (Found S A)} {t : S} (x : Found S A)
    (h : hasState L t = true) : hasState (L ++ [x]) t = true := by
  simp [hasState, List.any_append] at h ⊢; exact Or.inl h

omit [DecidableEq S] [DecidableEq A] in
theorem getElem?_append_some {L : List (Found S A)} {k : Nat} {u : Found S A} (x : Found S A)
    (h : L[k]? = some u) : (L ++ [x])[k]? = some u := by
  have hk : k < L.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hk]; exact h

omit [DecidableEq S] [DecidableEq A] in
theorem Covered.append {sys : SleepSystem S A} {L : List (Found S A)} {j : Nat} {e : Found S A}
    (h : Covered sys L j e) (x : Found S A) : Covered sys (L ++ [x]) j e := by
  intro a ha
  obtain ⟨hc, w, hw, k, u, c, hk, hu, hm, hs⟩ := h a ha
  exact ⟨hc, w, hw, k, u, c, hk, getElem?_append_some x hu, hm, hs⟩

/-- What holds while the state at place `n` is expanded, after the instances in `done`. -/
structure Expanding (sys : SleepSystem S A) (R : S → Prop) (n : Nat) (e : Found S A)
    (done : List A) (x y : Expansion S A) : Prop where
  same : marks x.found = marks y.found
  count : x.count = y.count
  covered : AllCovered sys R x.found
  closed : ClosedBelow sys x.found n
  here : x.found[n]? = some e
  ran : ∀ a, a ∈ done → ∀ t, sys.step a e.state = some t → sys.ok t = true →
    hasState x.found t = true
  enabled : ∀ a, x.enabled a = true → a ∈ done ∧ ∃ t, sys.step a e.state = some t

omit [DecidableEq A] in
/-- **A sleeper is covered.** If `a` sleeps at the state being expanded, it is enabled there and
its successor is in the model and already found. -/
theorem sleep_covered {sys : SleepSystem S A} {R : S → Prop} (hs : SleepSound sys R) {n : Nat}
    {L : List (Found S A)} {e : Found S A} (hcov : AllCovered sys R L)
    (hcl : ClosedBelow sys L n) (he : L[n]? = some e) {a : A} (ha : e.asleep a = true) :
    ∃ w, sys.step a e.state = some w ∧ sys.ok w = true ∧ hasState L w = true := by
  obtain ⟨hR, hok, hc⟩ := hcov n e he
  obtain ⟨hcan, w, hw, k, u, c, hk, hu, hm, hst⟩ := hc a ha
  have hokw := hs.keeps_ok a _ w hcan hR hok hw
  exact ⟨w, hw, hokw, hcl k u hk hu c hm w hst hokw⟩

theorem expanding_step {sys : SleepSystem S A} {R : S → Prop} (hs : SleepSound sys R)
    (keep : Nat → A → Bool) {n : Nat} {e e' : Found S A} {done : List A} {x y : Expansion S A}
    (hst : e'.state = e.state) (hno : ∀ a, e'.asleep a = false)
    (h : Expanding sys R n e done x y) {c : A} (hc : c ∈ sys.arms) :
    Expanding sys R n e (done ++ [c]) (sleepArm sys keep n e x c)
      (sleepArm sys (fun _ _ => false) n e' y c) := by
  obtain ⟨hsame, hcount, hcov, hcl, hhere, hran, hen⟩ := h
  have hhas := hasState_marks hsame
  obtain ⟨hR, hok, _⟩ := hcov n e hhere
  by_cases hsl : e.asleep c = true
  · -- `c` sleeps: the plain search finds a state it has already.
    obtain ⟨w, hw, hokw, hinw⟩ := sleep_covered hs hcov hcl hhere hsl
    have hy : hasState y.found w = true := by rw [← hhas]; exact hinw
    have ex : sleepArm sys keep n e x c = { x with count := x.count + 1 } := by
      simp [sleepArm, hsl]
    have ey : (sleepArm sys (fun _ _ => false) n e' y c).found = y.found ∧
        (sleepArm sys (fun _ _ => false) n e' y c).count = y.count + 1 := by
      simp [sleepArm, hno, hst, hw, hy]
    rw [ex]
    refine ⟨by rw [ey.1]; exact hsame, by rw [ey.2]; simp [hcount], hcov, hcl, hhere, ?_, ?_⟩
    · intro a ha t ht hokt
      rcases List.mem_append.mp ha with ha | ha
      · exact hran a ha t ht hokt
      · have : a = c := by simpa using ha
        subst this
        rw [hw] at ht; cases ht; exact hinw
    · intro a ha
      obtain ⟨hd, ht⟩ := hen a ha
      exact ⟨List.mem_append.mpr (Or.inl hd), ht⟩
  · have hsl' : e.asleep c = false := by simpa using hsl
    cases hstep : sys.step c e.state with
    | none =>
      have ex : sleepArm sys keep n e x c = x := by simp [sleepArm, hsl', hstep]
      have ey : sleepArm sys (fun _ _ => false) n e' y c = y := by
        simp [sleepArm, hno, hst, hstep]
      rw [ex, ey]
      refine ⟨hsame, hcount, hcov, hcl, hhere, ?_, ?_⟩
      · intro a ha t ht hokt
        rcases List.mem_append.mp ha with ha | ha
        · exact hran a ha t ht hokt
        · have : a = c := by simpa using ha
          subst this; rw [hstep] at ht; cases ht
      · intro a ha
        obtain ⟨hd, ht⟩ := hen a ha
        exact ⟨List.mem_append.mpr (Or.inl hd), ht⟩
    | some t =>
      have enabled' : ∀ a, (x.enabled a || decide (a = c)) = true →
          a ∈ done ++ [c] ∧ ∃ t, sys.step a e.state = some t := by
        intro a ha
        rcases Bool.or_eq_true _ _ |>.mp ha with ha | ha
        · obtain ⟨hd, ht⟩ := hen a ha
          exact ⟨List.mem_append.mpr (Or.inl hd), ht⟩
        · have : a = c := by simpa using ha
          subst this; exact ⟨by simp, t, hstep⟩
      by_cases hnew : (sys.ok t && !hasState x.found t) = true
      · -- A new state, whose sleepers are covered from this one.
        have hnew' : (sys.ok t && !hasState y.found t) = true := by rw [← hhas]; exact hnew
        obtain ⟨hokt, _⟩ := Bool.and_eq_true _ _ |>.mp hnew
        let f : Found S A := ⟨t, some (n, x.count), fun a =>
          (e.asleep a || x.enabled a) && sys.canSleep a && sys.indep c a && keep x.found.length a⟩
        have ex : sleepArm sys keep n e x c =
            ⟨x.found ++ [f], x.count + 1, fun a => x.enabled a || decide (a = c)⟩ := by
          simp only [sleepArm, hsl', hstep, hnew, f]; rfl
        have ey : marks (sleepArm sys (fun _ _ => false) n e' y c).found =
              marks y.found ++ [(t, some (n, y.count))] ∧
            (sleepArm sys (fun _ _ => false) n e' y c).count = y.count + 1 := by
          simp only [sleepArm, hno, hst, hstep, hnew']
          simp [marks]
        have hf : hasState (x.found ++ [f]) t = true := by simp [hasState, f]
        have hcovf : Covered sys (x.found ++ [f]) x.found.length f := by
          intro a ha
          simp only [f, Bool.and_eq_true] at ha
          obtain ⟨⟨⟨hor, hcan⟩, hind⟩, _⟩ := ha
          -- `a` is enabled here too, and its successor `u` came before `t`.
          have hu : ∃ u, sys.step a e.state = some u ∧ hasState x.found u = true := by
            rcases Bool.or_eq_true _ _ |>.mp hor with hz | hz
            · obtain ⟨w, hw, _, hin⟩ := sleep_covered hs hcov hcl hhere hz
              exact ⟨w, hw, hin⟩
            · obtain ⟨hd, u, hu⟩ := hen a hz
              exact ⟨u, hu, hran a hd u hu (hs.keeps_ok a _ u hcan hR hok hu)⟩
          obtain ⟨u, hu, hin⟩ := hu
          obtain ⟨w, hw, hcw⟩ := hs.diamond c a _ t u hind hR hstep hu
          have hg : ∃ g ∈ x.found, g.state = u := by simpa [hasState] using hin
          obtain ⟨g, hg, hgu⟩ := hg
          obtain ⟨k, hk, hkg⟩ := List.getElem_of_mem hg
          refine ⟨hcan, w, hw, k, g, c, hk, ?_, hc, by rw [hgu]; exact hcw⟩
          exact getElem?_append_some f (List.getElem?_eq_some_iff.mpr ⟨hk, hkg⟩)
        rw [ex]
        refine ⟨?_, by rw [ey.2]; simp [hcount], ?_, ?_, getElem?_append_some f hhere, ?_, enabled'⟩
        · rw [ey.1, ← hsame, ← hcount]; simp [marks, f]
        · intro j g hg
          by_cases hj : j < x.found.length
          · rw [List.getElem?_append_left hj] at hg
            obtain ⟨a, b, c⟩ := hcov j g hg
            exact ⟨a, b, c.append f⟩
          · have hlt := (List.getElem?_eq_some_iff.mp hg).1
            have hje : j = x.found.length := by simp at hlt; omega
            subst hje
            have : f = g := by simpa using hg
            subst this
            exact ⟨hs.closed c _ t hR hstep, hokt, hcovf⟩
        · intro k u hk hu a ha w hw hokw
          have hlt : k < x.found.length :=
            Nat.lt_trans hk (List.getElem?_eq_some_iff.mp hhere).1
          rw [List.getElem?_append_left hlt] at hu
          exact hasState_append f (hcl k u hk hu a ha w hw hokw)
        · intro a ha w hw hokw
          rcases List.mem_append.mp ha with ha | ha
          · exact hasState_append f (hran a ha w hw hokw)
          · have : a = c := by simpa using ha
            subst this; rw [hstep] at hw; cases hw; exact hf
      · have hnew₀ : (sys.ok t && !hasState x.found t) = false := by simpa using hnew
        have hnew' : (sys.ok t && !hasState y.found t) = false := by rw [← hhas]; exact hnew₀
        have ex : sleepArm sys keep n e x c =
            ⟨x.found, x.count + 1, fun a => x.enabled a || decide (a = c)⟩ := by
          simp only [sleepArm, hsl', hstep, hnew₀]; rfl
        have ey : (sleepArm sys (fun _ _ => false) n e' y c).found = y.found ∧
            (sleepArm sys (fun _ _ => false) n e' y c).count = y.count + 1 := by
          simp only [sleepArm, hno, hst, hstep, hnew']; exact ⟨rfl, rfl⟩
        rw [ex]
        refine ⟨by rw [ey.1]; exact hsame, by rw [ey.2]; simp [hcount], hcov, hcl, hhere, ?_,
          enabled'⟩
        intro a ha w hw hokw
        rcases List.mem_append.mp ha with ha | ha
        · exact hran a ha w hw hokw
        · have : a = c := by simpa using ha
          subst this
          rw [hstep] at hw; cases hw
          simpa [hokw] using hnew₀

theorem expanding_fold {sys : SleepSystem S A} {R : S → Prop} (hs : SleepSound sys R)
    (keep : Nat → A → Bool) {n : Nat} {e e' : Found S A}
    (hst : e'.state = e.state) (hno : ∀ a, e'.asleep a = false) (rest : List A) :
    ∀ (done : List A) (x y : Expansion S A), (∀ c ∈ rest, c ∈ sys.arms) →
      Expanding sys R n e done x y →
      Expanding sys R n e (done ++ rest) (rest.foldl (sleepArm sys keep n e) x)
        (rest.foldl (sleepArm sys (fun _ _ => false) n e') y) := by
  induction rest with
  | nil => intro done x y _ h; simpa using h
  | cons c rest ih =>
    intro done x y hmem h
    have h' := expanding_step hs keep hst hno h (hmem c (by simp))
    have := ih (done ++ [c]) _ _ (fun a ha => hmem a (by simp [ha])) h'
    simpa using this

theorem sleepArm_plain_asleep (sys : SleepSystem S A) (n : Nat) (e : Found S A)
    (x : Expansion S A) (c : A) (h : ∀ f ∈ x.found, ∀ a, f.asleep a = false) :
    ∀ f ∈ (sleepArm sys (fun _ _ => false) n e x c).found, ∀ a, f.asleep a = false := by
  unfold sleepArm
  split
  · exact h
  · split
    · exact h
    · dsimp only
      split
      · intro f hf a
        rcases List.mem_append.mp hf with hf | hf
        · exact h f hf a
        · simp only [List.mem_singleton] at hf
          subst hf; simp
      · exact h

theorem plain_asleep (sys : SleepSystem S A) (init : List S) (n : Nat) :
    ∀ f ∈ (plainBfs sys init n).1, ∀ a, f.asleep a = false := by
  unfold plainBfs
  induction n with
  | zero => intro f hf a; simp [sleepBfs] at hf; obtain ⟨s, _, rfl⟩ := hf; rfl
  | succ n ih =>
    simp only [sleepBfs]
    split
    · exact ih
    · rename_i e _
      have fold : ∀ (rest : List A) (x : Expansion S A),
          (∀ f ∈ x.found, ∀ a, f.asleep a = false) →
          ∀ f ∈ (rest.foldl (sleepArm sys (fun _ _ => false) n e) x).found,
            ∀ a, f.asleep a = false := by
        intro rest
        induction rest with
        | nil => intro x h; exact h
        | cons c rest ihr => intro x h; exact ihr _ (sleepArm_plain_asleep sys n e x c h)
      exact fold sys.arms _ ih

/-- **BFS sleep sets are exact (`sleep_bfs_exact`):** after any number of expansions, the search with
sleep sets has found the same states, in the same order, with the same marks, and generated as
many. The `keep` function can discard arbitrary sleepers from the first arrival's mask. -/
theorem sleep_bfs_exact {sys : SleepSystem S A} {R : S → Prop} (hs : SleepSound sys R)
    (keep : Nat → A → Bool) (init : List S) (hinit : ∀ s ∈ init, R s ∧ sys.ok s = true)
    (n : Nat) :
    marks (sleepBfs sys keep init n).1 = marks (plainBfs sys init n).1 ∧
      (sleepBfs sys keep init n).2 = (plainBfs sys init n).2 := by
  have main : marks (sleepBfs sys keep init n).1 = marks (plainBfs sys init n).1 ∧
      (sleepBfs sys keep init n).2 = (plainBfs sys init n).2 ∧
      AllCovered sys R (sleepBfs sys keep init n).1 ∧
      ClosedBelow sys (sleepBfs sys keep init n).1 n := by
    induction n with
    | zero =>
      refine ⟨rfl, rfl, ?_, fun k u hk => absurd hk (Nat.not_lt_zero k)⟩
      intro j e he
      have hm := List.mem_of_getElem? he
      simp only [sleepBfs, List.mem_map] at hm
      obtain ⟨s, hs', rfl⟩ := hm
      exact ⟨(hinit s hs').1, (hinit s hs').2, fun a ha => by simp at ha⟩
    | succ n ih =>
      obtain ⟨hsame, hgen, hcov, hcl⟩ := ih
      have hplain := plain_asleep sys init n
      have hget : ((sleepBfs sys keep init n).1[n]?).map (fun f => (f.state, f.mark)) =
          ((plainBfs sys init n).1[n]?).map (fun f => (f.state, f.mark)) := by
        have := congrArg (fun l => l[n]?) hsame
        simpa [marks] using this
      unfold plainBfs at *
      cases hx : (sleepBfs sys keep init n).1[n]? with
      | none =>
        rw [hx] at hget
        have hy : (sleepBfs sys (fun _ _ => false) init n).1[n]? = none := by
          cases h : (sleepBfs sys (fun _ _ => false) init n).1[n]? with
          | none => rfl
          | some f => rw [h] at hget; simp at hget
        simp only [sleepBfs, hx, hy]
        refine ⟨hsame, hgen, hcov, ?_⟩
        intro k u hk hu
        have hlt := (List.getElem?_eq_some_iff.mp hu).1
        have := List.getElem?_eq_none_iff.mp hx
        exact hcl k u (by omega) hu
      | some e =>
        rw [hx] at hget
        cases hy : (sleepBfs sys (fun _ _ => false) init n).1[n]? with
        | none => rw [hy] at hget; simp at hget
        | some e' =>
          rw [hy] at hget
          have hst : e'.state = e.state := by simp at hget; exact hget.1.symm
          have start : Expanding sys R n e []
              ⟨(sleepBfs sys keep init n).1, 0, fun _ => false⟩
              ⟨(sleepBfs sys (fun _ _ => false) init n).1, 0, fun _ => false⟩ :=
            ⟨hsame, rfl, hcov, hcl, hx, fun a ha => by simp at ha, fun a ha => by simp at ha⟩
          have fin := expanding_fold hs keep hst (hplain e' (List.mem_of_getElem? hy))
            sys.arms [] _ _ (fun _ h => h) start
          simp only [List.nil_append] at fin
          simp only [sleepBfs, hx, hy, sleepExpand]
          refine ⟨fin.same, by rw [hgen, fin.count], fin.covered, ?_⟩
          intro k u hk hu c hc t ht hokt
          by_cases hkn : k = n
          · subst hkn
            rw [fin.here] at hu; cases hu
            exact fin.ran c hc t ht hokt
          · exact fin.closed k u (by omega) hu c hc t ht hokt
  exact ⟨main.1, main.2.1⟩

end Sleep

/-- `Indep`, for deterministic instances, is the diamond `SleepSound` asks for. -/
theorem indep_diamond {S A : Type} {step : A → S → Option S} {c a : A}
    (h : Indep (fun x s t => step x s = some t) c a) {s t u : S}
    (hc : step c s = some t) (ha : step a s = some u) :
    ∃ w, step a t = some w ∧ step c u = some w := by
  obtain ⟨w, hw⟩ := (h.en_ab s t hc).mp ⟨u, ha⟩
  obtain ⟨v, hv, hvw⟩ := h.comm_ab s t w hc hw
  have : u = v := Option.some.inj (ha.symm.trans hv)
  subst this
  exact ⟨w, hw, hvw⟩

/-- Footprints that are disjoint, with a constraint that reads nothing a sleeper writes, make
sleeping sound. -/
theorem disjoint_footprints_sleep_sound {F V A : Type} [DecidableEq (F → V)]
    (fm : FieldMaskSystem F V A) (sys : SleepSystem (F → V) A)
    (hstep : ∀ a s t, sys.step a s = some t ↔ fm.step a s t)
    (hind : ∀ c a, sys.indep c a = true → DisjointRW fm c a)
    (reads : F → Prop) (hok : ∀ s t, (∀ f, reads f → s f = t f) → sys.ok s = sys.ok t)
    (hcan : ∀ a, sys.canSleep a = true → ∀ f, reads f → ¬ fm.writes a f) :
    SleepSound sys (fun _ => True) where
  closed _ _ _ _ _ := trivial
  keeps_ok a s t ha _ hs hst := by
    rw [← hok s t fun f hf => (fm.frame a s t f ((hstep a s t).mp hst) (hcan a ha f hf)).symm]
    exact hs
  diamond c a s t u h _ hc ha := by
    have hi := disjoint_rw_implies_indep fm (hind c a h)
    have : (fun x s t => sys.step x s = some t) = fm.step := by
      funext x s t; exact propext (hstep x s t)
    rw [← this] at hi
    exact indep_diamond hi hc ha

/-! #### Sharpness

Two flags, each set by its own instance. The two commute, so the later one's successor from the
start puts the first to sleep. -/

/-- `false` sets the first flag, and `true` the second. -/
def twoFlags (ok : Bool × Bool → Bool) (canSleep : Bool → Bool) : SleepSystem (Bool × Bool) Bool where
  step a s := match a with
    | false => if s.1 then none else some (true, s.2)
    | true => if s.2 then none else some (s.1, true)
  ok := ok
  arms := [false, true]
  canSleep := canSleep
  indep c a := c != a

/-- Sleeping happens: after `(false, true)` is found, instance `false` sleeps there. -/
theorem sleep_nonvacuous :
    ((sleepBfs (twoFlags (fun _ => true) fun _ => true) (fun _ _ => true) [(false, false)] 1).1.map
      fun f => (f.state, f.asleep false)) =
      [((false, false), false), ((true, false), false), ((false, true), true)] := by
  decide

/-- **A constraint's writer must not sleep.** The constraint excludes `(true, false)`, so nothing
goes on from it. If `false`, which wrote the flag the constraint reads, sleeps at
`(false, true)`, the state `(true, true)` is lost. -/
theorem sleep_constraint_writer_unsound :
    let sys := twoFlags (fun s => !s.1 || s.2) fun _ => true
    hasState (plainBfs sys [(false, false)] 4).1 (true, true) = true ∧
      hasState (sleepBfs sys (fun _ _ => true) [(false, false)] 4).1 (true, true) = false := by
  decide

/-- The two independent flag setters satisfy all the hypotheses of the
equivalence theorem. One actual skip still counts the fifth generated state. -/
theorem sleep_two_flags_exact :
    let sys := twoFlags (fun _ => true) fun _ => true
    let run := sleepBfs sys (fun _ _ => true) [(false, false)] 4
    SleepSound sys (fun _ => True) ∧
      marks run.1 = marks (plainBfs sys [(false, false)] 4).1 ∧
      run.1.length = 4 ∧ run.2 = 5 := by
  intro sys run
  have hs : SleepSound sys (fun _ => True) := by
    refine ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ => rfl, ?_⟩
    rintro c a ⟨x, y⟩ t u hind _ hc ha
    cases c <;> cases a <;> cases x <;> cases y <;>
      simp [sys, twoFlags] at hind hc ha <;> subst t <;> subst u <;>
      exact ⟨(true, true), rfl, rfl⟩
  obtain ⟨hm, hg⟩ := sleep_bfs_exact hs (fun _ _ => true) [(false, false)]
    (fun _ _ => ⟨trivial, rfl⟩) 4
  exact ⟨hs, hm, rfl, hg.trans rfl⟩

end TypedTLA
