/-!
# Typed TLA: Compact Word-Arena Graph, CSR Adjacency, and Representative Canonicalization

Mechanizes the exactness of the memory-compact transition-system representation and
representative-based canonical label partitioning used by `spock_engine::graph` and
`spock_diff::canonical`:

1. **Flat Fixed-Width Word Arena + Collision-Checked Index + Lazy Decoding**:
   - `arenaSlice_append_left`, `arenaSlice_append_self`: flat row-major slicing invariants.
   - `compactLookup_eq_eagerLookup`: collision-checked lookup over any hash function `hash`
     (including adversarial constant-0 hashing) agrees with eager `List`/map lookup.
   - `compactInternList_equiv_eager`, `compactIntern_unkeyed_equiv_eager`: interning any
     sequence of encoded states assigns identical state IDs and lazily decodes identical
     states as eager `Vec<State>` + `HashMap<Key, Id>` storage (both unkeyed and keyed for
     explicit `symmetry` / `view`).
   - `compactArena_collision_safe_witness`: concrete constant-hash witness proving exact
     slice verification prevents false merges whereas hash-only lookup merges distinct states.

2. **Compressed Sparse Row (CSR) Adjacency**:
   - `csr_build_offsets_len`, `csr_build_edgeCount`, `csr_build_succs_eq`: incremental CSR
     construction faithfully reconstructs every node's successor list and total edge count.
   - `csr_padTo_succs_eq`: padding CSR offsets for truncated unexpanded frontier states
     preserves every expanded node's successors and yields `[]` for unexpanded tail nodes.

3. **Representative-Based Canonical Label Partitioning & Lazy HML Predicate Rendering**:
   - `repInternOne_equiv_eager`, `repProjectAB_labels_eq_eager`: A-then-B representative-based
     projection (storing only `(Side, state_id)` representatives and comparing decoded
     representatives on bucket hits) assigns identical label IDs as eager
     `HashMap<CanonicalState, u32>` under any hash function.
   - `repProjectAB_lazy_pred_eq_eager`: lazy predicate rendering from the stored
     representative matches the eager `label_predicates` table on every label ID.
   - `repProjectAB_partition_iff`: two states (same side or cross-side) share a label ID iff
     their canonical observable projections are equal.
   - `repProjectAB_collision_witness`: concrete constant-hash witness confirming cross-side
     matching and collision separation.
-/

namespace TypedTLA

/-! ### Helper List Lemmas -/

private theorem list_drop_append_of_le {α : Type} (xs ys : List α) (n : Nat)
    (h : n ≤ xs.length) :
    (xs ++ ys).drop n = xs.drop n ++ ys := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp
    | succ k => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.drop_succ_cons]
      exact ih k (by simp at h; omega)

private theorem list_take_append_of_le {α : Type} (xs ys : List α) (n : Nat)
    (h : n ≤ xs.length) :
    (xs ++ ys).take n = xs.take n := by
  induction xs generalizing n with
  | nil =>
    cases n with
    | zero => simp
    | succ k => simp at h
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ k =>
      simp only [List.cons_append, List.take_succ_cons, List.cons.injEq, true_and]
      exact ih k (by simp at h; omega)

private theorem list_drop_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).drop xs.length = ys := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp [ih]

private theorem list_getElem?_append_left {α : Type} (xs ys : List α) {i : Nat}
    (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left h]

private theorem list_getElem?_append_right {α : Type} (xs ys : List α) {i : Nat}
    (h : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  rw [List.getElem?_append_right h]

private theorem list_find?_eq_some_of_unique {α : Type} (l : List α) (p : α → Bool) (a : α)
    (hmem : a ∈ l) (hp : p a = true)
    (huniq : ∀ b ∈ l, p b = true → b = a) :
    l.find? p = some a := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.find?]
    cases hpx : p x with
    | true =>
      have hxa : x = a := huniq x (by simp) hpx
      subst hxa
      rfl
    | false =>
      have hmem' : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | htail
        · simp [hp] at hpx
        · exact htail
      exact ih hmem' (fun b hb hpb => huniq b (List.mem_cons_of_mem x hb) hpb)

private theorem list_find?_eq_none_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (hall : ∀ b ∈ l, p b = false) :
    l.find? p = none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.find?, hall x (by simp)]
    exact ih (fun b hb => hall b (List.mem_cons_of_mem x hb))

private theorem list_findIdx?_eq_some_iff_unique {α : Type} (l : List α) (p : α → Bool) (i : Nat)
    (huniq : ∀ (j₁ j₂ : Nat) (a₁ a₂ : α), l[j₁]? = some a₁ → l[j₂]? = some a₂ →
      p a₁ = true → p a₂ = true → j₁ = j₂) :
    l.findIdx? p = some i ↔ ∃ a, l[i]? = some a ∧ p a = true := by
  constructor
  · intro h
    have ⟨hlt, hsat, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    exact ⟨l[i], List.getElem?_eq_getElem hlt, hsat⟩
  · rintro ⟨a, hget, hpa⟩
    have ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hget
    apply List.findIdx?_eq_some_iff_getElem.mpr
    refine ⟨hlt, by rw [heq]; exact hpa, ?_⟩
    intro j hj
    cases hval : p l[j] with
    | false => simp
    | true =>
      have hjlt : j < l.length := Nat.lt_trans hj hlt
      have hji : j = i := huniq j i l[j] a (List.getElem?_eq_getElem hjlt) hget hval hpa
      omega

private theorem list_findIdx?_eq_none_of_all_false {α : Type} (l : List α) (p : α → Bool)
    (hall : ∀ (i : Nat) (a : α), l[i]? = some a → p a = false) :
    l.findIdx? p = none := by
  apply List.findIdx?_eq_none_iff.mpr
  intro a hmem
  rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
  have hfalse := hall i l[i] (List.getElem?_eq_getElem hi)
  simp [hfalse]

/-! ### Part 1: Flat Fixed-Width Word Arena + Collision-Checked Lookup + Lazy Decode -/

/-- Extracts the `idx`-th row of width `w` from a flat row-major word arena. -/
def arenaSlice {Word : Type} (arena : List Word) (w idx : Nat) : List Word :=
  (arena.drop (idx * w)).take w

/-- Appending a new state row preserves every previously stored row `idx < count`. -/
theorem arenaSlice_append_left {Word : Type} (arena st : List Word) (w count idx : Nat)
    (hlen : arena.length = count * w) (hidx : idx < count) :
    arenaSlice (arena ++ st) w idx = arenaSlice arena w idx := by
  unfold arenaSlice
  have hle1 : idx * w ≤ arena.length := by
    rw [hlen]
    exact Nat.mul_le_mul_right w (Nat.le_of_lt hidx)
  have hle2 : w ≤ (arena.drop (idx * w)).length := by
    rw [List.length_drop, hlen]
    have hsucc : (idx + 1) * w ≤ count * w := Nat.mul_le_mul_right w hidx
    rw [Nat.add_mul, Nat.one_mul] at hsucc
    omega
  rw [list_drop_append_of_le arena st (idx * w) hle1]
  rw [list_take_append_of_le (arena.drop (idx * w)) st w hle2]

/-- Appending a state row `st` of width `w` places `st` at index `count`. -/
theorem arenaSlice_append_self {Word : Type} (arena st : List Word) (w count : Nat)
    (hlen : arena.length = count * w) (hst : st.length = w) :
    arenaSlice (arena ++ st) w count = st := by
  unfold arenaSlice
  rw [← hlen, list_drop_append_exact, ← hst, List.take_length]

/-- Compact state-graph arena with collision-checked hash buckets over keys. -/
structure CompactArena (Word : Type) where
  stateArena : List Word
  keyArena : List Word
  count : Nat
  buckets : Nat → List Nat

/-- Empty compact arena. -/
def CompactArena.empty {Word : Type} : CompactArena Word :=
  { stateArena := [], keyArena := [], count := 0, buckets := fun _ => [] }

/-- Collision-checked lookup: probes bucket `hash key` and verifies full word-slice equality
    `arenaSlice keyArena kw idx = key` before returning `some idx`. -/
def compactLookup {Word : Type} [DecidableEq Word]
    (c : CompactArena Word) (kw : Nat) (hash : List Word → Nat) (key : List Word) :
    Option Nat :=
  (c.buckets (hash key)).find? (fun idx => decide (arenaSlice c.keyArena kw idx = key))

/-- Inserts a new state row `st` (and key row `key`) into the compact arena if absent. -/
def compactInternOne {Word : Type} [DecidableEq Word]
    (kw : Nat) (keyOf : List Word → List Word) (hash : List Word → Nat)
    (c : CompactArena Word) (st : List Word) : CompactArena Word × Nat :=
  let key := keyOf st
  match compactLookup c kw hash key with
  | some idx => (c, idx)
  | none =>
    let idx := c.count
    let b := hash key
    let buckets' := fun b' => if b' = b then c.buckets b' ++ [idx] else c.buckets b'
    ({ stateArena := c.stateArena ++ st
       keyArena := c.keyArena ++ key
       count := idx + 1
       buckets := buckets' }, idx)

/-- Lazy decoding of state `idx` directly from `CompactArena.stateArena`. -/
def compactDecode {Word State : Type} (decode : List Word → State)
    (c : CompactArena Word) (w idx : Nat) : Option State :=
  if idx < c.count then some (decode (arenaSlice c.stateArena w idx)) else none

/-- Reference eager state store (`Vec<State>` + `HashMap<Vec<Word>, u32>`). -/
structure EagerStore (Word State : Type) where
  states : List State
  keys : List (List Word)

def EagerStore.empty {Word State : Type} : EagerStore Word State :=
  { states := [], keys := [] }

def eagerLookup {Word State : Type} [DecidableEq Word]
    (e : EagerStore Word State) (key : List Word) : Option Nat :=
  e.keys.findIdx? (fun k => decide (k = key))

def eagerInternOne {Word State : Type} [DecidableEq Word]
    (decode : List Word → State) (keyOf : List Word → List Word)
    (e : EagerStore Word State) (st : List Word) : EagerStore Word State × Nat :=
  let key := keyOf st
  match eagerLookup e key with
  | some idx => (e, idx)
  | none =>
    let idx := e.states.length
    ({ states := e.states ++ [decode st], keys := e.keys ++ [key] }, idx)

/-- Coupling invariant between compact word-arena + bucket index and eager decoded store. -/
structure ArenaSync {Word State : Type}
    (decode : List Word → State) (hash : List Word → Nat) (w kw : Nat)
    (c : CompactArena Word) (e : EagerStore Word State) : Prop where
  count_eq : c.count = e.states.length
  keys_len : e.keys.length = c.count
  state_len : c.stateArena.length = c.count * w
  key_len : c.keyArena.length = c.count * kw
  decode_agree : ∀ idx : Nat, idx < c.count →
      e.states[idx]? = some (decode (arenaSlice c.stateArena w idx))
  key_agree : ∀ idx : Nat, idx < c.count →
      e.keys[idx]? = some (arenaSlice c.keyArena kw idx)
  keys_distinct : ∀ i j : Nat, i < c.count → j < c.count →
      arenaSlice c.keyArena kw i = arenaSlice c.keyArena kw j → i = j
  bucket_sound : ∀ b idx : Nat, idx ∈ c.buckets b →
      idx < c.count ∧ hash (arenaSlice c.keyArena kw idx) = b
  bucket_complete : ∀ idx : Nat, idx < c.count →
      idx ∈ c.buckets (hash (arenaSlice c.keyArena kw idx))

theorem arenaSync_empty {Word State : Type}
    (decode : List Word → State) (hash : List Word → Nat) (w kw : Nat) :
    ArenaSync decode hash w kw CompactArena.empty EagerStore.empty := by
  refine ⟨rfl, rfl, by simp [CompactArena.empty], by simp [CompactArena.empty], ?_, ?_, ?_, ?_, ?_⟩
  · intro idx h; simp [CompactArena.empty] at h
  · intro idx h; simp [CompactArena.empty] at h
  · intro i _ hi; simp [CompactArena.empty] at hi
  · intro b idx hm; simp [CompactArena.empty] at hm
  · intro idx h; simp [CompactArena.empty] at h

/-- **Collision-Checked Lookup Exactness (`compactLookup_eq_eagerLookup`):**
    Under `ArenaSync`, collision-checked lookup over ANY hash function `hash` (even a constant
    colliding hash) returns the exact same `Option Nat` as eager linear/map key lookup. -/
theorem compactLookup_eq_eagerLookup {Word State : Type} [DecidableEq Word]
    {decode : List Word → State} {hash : List Word → Nat} {w kw : Nat}
    {c : CompactArena Word} {e : EagerStore Word State}
    (hsync : ArenaSync decode hash w kw c e) (key : List Word) :
    compactLookup c kw hash key = eagerLookup e key := by
  unfold compactLookup eagerLookup
  by_cases hex : ∃ idx, idx < c.count ∧ arenaSlice c.keyArena kw idx = key
  · rcases hex with ⟨idx, hidx, hslice⟩
    have hmem : idx ∈ c.buckets (hash key) := by
      rw [← hslice]
      exact hsync.bucket_complete idx hidx
    have hcomp :
        (c.buckets (hash key)).find? (fun i => decide (arenaSlice c.keyArena kw i = key)) =
          some idx := by
      apply list_find?_eq_some_of_unique _ _ idx hmem (by simp [hslice])
      intro j hj hsat
      have ⟨hjlt, _⟩ := hsync.bucket_sound (hash key) j hj
      have hjslice : arenaSlice c.keyArena kw j = key := of_decide_eq_true hsat
      exact hsync.keys_distinct j idx hjlt hidx (hjslice.trans hslice.symm)
    have heager : e.keys.findIdx? (fun k => decide (k = key)) = some idx := by
      apply (list_findIdx?_eq_some_iff_unique e.keys (fun k => decide (k = key)) idx ?_).mpr
      · refine ⟨key, ?_, by simp⟩
        rw [hsync.key_agree idx hidx, hslice]
      · intro j₁ j₂ a₁ a₂ h1 h2 hs1 hs2
        have hlt1 : j₁ < c.count := by
          rw [← hsync.keys_len]
          exact (List.getElem?_eq_some_iff.mp h1).1
        have hlt2 : j₂ < c.count := by
          rw [← hsync.keys_len]
          exact (List.getElem?_eq_some_iff.mp h2).1
        rw [hsync.key_agree j₁ hlt1] at h1
        rw [hsync.key_agree j₂ hlt2] at h2
        cases h1
        cases h2
        have heq1 : arenaSlice c.keyArena kw j₁ = key := of_decide_eq_true hs1
        have heq2 : arenaSlice c.keyArena kw j₂ = key := of_decide_eq_true hs2
        exact hsync.keys_distinct j₁ j₂ hlt1 hlt2 (heq1.trans heq2.symm)
    rw [hcomp, heager]
  · have hcomp :
        (c.buckets (hash key)).find? (fun i => decide (arenaSlice c.keyArena kw i = key)) =
          none := by
      apply list_find?_eq_none_of_all_false
      intro j hj
      have ⟨hjlt, _⟩ := hsync.bucket_sound (hash key) j hj
      have hne : arenaSlice c.keyArena kw j ≠ key := fun heq => hex ⟨j, hjlt, heq⟩
      simp [hne]
    have heager : e.keys.findIdx? (fun k => decide (k = key)) = none := by
      apply list_findIdx?_eq_none_of_all_false
      intro j a hget
      have hjlt : j < c.count := by
        rw [← hsync.keys_len]
        exact (List.getElem?_eq_some_iff.mp hget).1
      rw [hsync.key_agree j hjlt] at hget
      cases hget
      have hne : arenaSlice c.keyArena kw j ≠ key := fun heq => hex ⟨j, hjlt, heq⟩
      simp [hne]
    rw [hcomp, heager]

/-- Single-step intern equivalence: compact flat-arena interning assigns the exact same ID
    as eager interning and preserves `ArenaSync`. -/
theorem compactInternOne_equiv_eager {Word State : Type} [DecidableEq Word]
    {decode : List Word → State} {keyOf : List Word → List Word} {hash : List Word → Nat}
    {w kw : Nat} {c : CompactArena Word} {e : EagerStore Word State}
    (hsync : ArenaSync decode hash w kw c e)
    (st : List Word) (hst : st.length = w) (hkey : (keyOf st).length = kw) :
    let (c', idC) := compactInternOne kw keyOf hash c st
    let (e', idE) := eagerInternOne decode keyOf e st
    idC = idE ∧ ArenaSync decode hash w kw c' e' := by
  dsimp only [compactInternOne, eagerInternOne]
  have hlook := compactLookup_eq_eagerLookup hsync (keyOf st)
  rw [hlook]
  cases hres : eagerLookup e (keyOf st) with
  | some idx =>
    dsimp only
    exact ⟨rfl, hsync⟩
  | none =>
    dsimp only
    have hnotmem : ∀ idx, idx < c.count → arenaSlice c.keyArena kw idx ≠ keyOf st := by
      intro idx hidx heq
      have hfound := compactLookup_eq_eagerLookup hsync (keyOf st)
      rw [hres] at hfound
      unfold compactLookup at hfound
      have hmem : idx ∈ c.buckets (hash (keyOf st)) := by
        rw [← heq]
        exact hsync.bucket_complete idx hidx
      have hfalse := List.find?_eq_none.mp hfound idx hmem
      simp [heq] at hfalse
    refine ⟨hsync.count_eq, ?_⟩
    refine
      { count_eq := by simp [hsync.count_eq]
        keys_len := by simp [hsync.keys_len]
        state_len := by
          simp only [List.length_append, hsync.state_len, hst, Nat.add_mul, Nat.one_mul]
        key_len := by
          simp only [List.length_append, hsync.key_len, hkey, Nat.add_mul, Nat.one_mul]
        decode_agree := ?_
        key_agree := ?_
        keys_distinct := ?_
        bucket_sound := ?_
        bucket_complete := ?_ }
    · intro idx hidx
      dsimp only at hidx
      by_cases hlt : idx < c.count
      · rw [arenaSlice_append_left c.stateArena st w c.count idx hsync.state_len hlt]
        rw [list_getElem?_append_left e.states [decode st] (by rw [← hsync.count_eq]; exact hlt)]
        exact hsync.decode_agree idx hlt
      · have heq : idx = c.count := by omega
        subst heq
        rw [arenaSlice_append_self c.stateArena st w c.count hsync.state_len hst]
        rw [list_getElem?_append_right e.states [decode st] (by rw [← hsync.count_eq]; exact Nat.le_refl _)]
        simp [hsync.count_eq]
    · intro idx hidx
      dsimp only at hidx
      by_cases hlt : idx < c.count
      · rw [arenaSlice_append_left c.keyArena (keyOf st) kw c.count idx hsync.key_len hlt]
        rw [list_getElem?_append_left e.keys [keyOf st] (by rw [hsync.keys_len]; exact hlt)]
        exact hsync.key_agree idx hlt
      · have heq : idx = c.count := by omega
        subst heq
        rw [arenaSlice_append_self c.keyArena (keyOf st) kw c.count hsync.key_len hkey]
        rw [list_getElem?_append_right e.keys [keyOf st] (by rw [hsync.keys_len]; exact Nat.le_refl _)]
        simp [hsync.keys_len]
    · intro i j hi hj hslice
      dsimp only at hi hj hslice
      by_cases hilt : i < c.count <;> by_cases hjlt : j < c.count
      · rw [arenaSlice_append_left _ _ _ _ _ hsync.key_len hilt,
            arenaSlice_append_left _ _ _ _ _ hsync.key_len hjlt] at hslice
        exact hsync.keys_distinct i j hilt hjlt hslice
      · have hjeq : j = c.count := by omega
        subst hjeq
        rw [arenaSlice_append_left _ _ _ _ _ hsync.key_len hilt,
            arenaSlice_append_self _ _ _ _ hsync.key_len hkey] at hslice
        exact absurd hslice (hnotmem i hilt)
      · have hieq : i = c.count := by omega
        subst hieq
        rw [arenaSlice_append_self _ _ _ _ hsync.key_len hkey,
            arenaSlice_append_left _ _ _ _ _ hsync.key_len hjlt] at hslice
        exact absurd hslice.symm (hnotmem j hjlt)
      · omega
    · intro b idx hm
      dsimp only at hm ⊢
      by_cases hb : b = hash (keyOf st)
      · subst hb
        simp only [ite_true, List.mem_append, List.mem_singleton] at hm
        rcases hm with hold | rfl
        · have ⟨hlt, hh⟩ := hsync.bucket_sound (hash (keyOf st)) idx hold
          refine ⟨by omega, ?_⟩
          rw [arenaSlice_append_left _ _ _ _ _ hsync.key_len hlt]
          exact hh
        · refine ⟨by omega, ?_⟩
          rw [arenaSlice_append_self _ _ _ _ hsync.key_len hkey]
      · simp only [hb, ite_false] at hm
        have ⟨hlt, hh⟩ := hsync.bucket_sound b idx hm
        refine ⟨by omega, ?_⟩
        rw [arenaSlice_append_left _ _ _ _ _ hsync.key_len hlt]
        exact hh
    · intro idx hidx
      dsimp only at hidx ⊢
      by_cases hlt : idx < c.count
      · rw [arenaSlice_append_left _ _ _ _ _ hsync.key_len hlt]
        have hmem := hsync.bucket_complete idx hlt
        by_cases hb : hash (arenaSlice c.keyArena kw idx) = hash (keyOf st)
        · rw [hb] at hmem
          simp [hb, hmem]
        · simp [hb, hmem]
      · have heq : idx = c.count := by omega
        subst heq
        rw [arenaSlice_append_self _ _ _ _ hsync.key_len hkey]
        simp

/-- Interns a list of encoded states into `CompactArena`, returning final arena and IDs. -/
def compactInternList {Word : Type} [DecidableEq Word]
    (kw : Nat) (keyOf : List Word → List Word) (hash : List Word → Nat)
    (c : CompactArena Word) : List (List Word) → CompactArena Word × List Nat
  | [] => (c, [])
  | st :: rest =>
    let (c₁, id) := compactInternOne kw keyOf hash c st
    let (c₂, ids) := compactInternList kw keyOf hash c₁ rest
    (c₂, id :: ids)

/-- Interns a list of encoded states into `EagerStore`, returning final store and IDs. -/
def eagerInternList {Word State : Type} [DecidableEq Word]
    (decode : List Word → State) (keyOf : List Word → List Word)
    (e : EagerStore Word State) : List (List Word) → EagerStore Word State × List Nat
  | [] => (e, [])
  | st :: rest =>
    let (e₁, id) := eagerInternOne decode keyOf e st
    let (e₂, ids) := eagerInternList decode keyOf e₁ rest
    (e₂, id :: ids)

private theorem compactInternList_equiv_aux {Word State : Type} [DecidableEq Word]
    (decode : List Word → State) (keyOf : List Word → List Word) (hash : List Word → Nat)
    (w kw : Nat) (inputs : List (List Word))
    (hw : ∀ st ∈ inputs, st.length = w)
    (hkw : ∀ st ∈ inputs, (keyOf st).length = kw)
    (c : CompactArena Word) (e : EagerStore Word State)
    (hsync : ArenaSync decode hash w kw c e) :
    let (c', idsC) := compactInternList kw keyOf hash c inputs
    let (e', idsE) := eagerInternList decode keyOf e inputs
    idsC = idsE ∧ ArenaSync decode hash w kw c' e' := by
  induction inputs generalizing c e with
  | nil => exact ⟨rfl, hsync⟩
  | cons st rest ih =>
    dsimp only [compactInternList, eagerInternList]
    have h1 := compactInternOne_equiv_eager hsync st
      (hw st (by simp)) (hkw st (by simp))
    dsimp only at h1
    rcases h1 with ⟨hid, hsync1⟩
    have h2 := ih
      (fun s hs => hw s (List.mem_cons_of_mem st hs))
      (fun s hs => hkw s (List.mem_cons_of_mem st hs))
      (compactInternOne kw keyOf hash c st).1
      (eagerInternOne decode keyOf e st).1
      hsync1
    dsimp only at h2
    rcases h2 with ⟨hids, hsync2⟩
    exact ⟨by rw [hid, hids], hsync2⟩

/-- **Flat Word-Arena + Lazy Decode Equivalence (`compactInternList_equiv_eager`):**
    Processing any sequence of fixed-width encoded states (with arbitrary key function `keyOf`
    for exact, symmetry, or view exploration, and arbitrary hash function `hash`) yields:
    1. Identical assigned state IDs (`idsC = idsE`),
    2. Identical distinct state count (`c'.count = e'.states.length`),
    3. Identical decoded state values for EVERY index (`compactDecode decode c' w idx = e'.states[idx]?`). -/
theorem compactInternList_equiv_eager {Word State : Type} [DecidableEq Word]
    (decode : List Word → State) (keyOf : List Word → List Word) (hash : List Word → Nat)
    (w kw : Nat) (inputs : List (List Word))
    (hw : ∀ st ∈ inputs, st.length = w)
    (hkw : ∀ st ∈ inputs, (keyOf st).length = kw) :
    let (c', idsC) := compactInternList kw keyOf hash CompactArena.empty inputs
    let (e', idsE) := eagerInternList decode keyOf EagerStore.empty inputs
    idsC = idsE ∧
    c'.count = e'.states.length ∧
    ∀ idx, compactDecode decode c' w idx = e'.states[idx]? := by
  have h := compactInternList_equiv_aux decode keyOf hash w kw inputs hw hkw
    CompactArena.empty EagerStore.empty (arenaSync_empty decode hash w kw)
  dsimp only at h ⊢
  rcases h with ⟨hids, hsync⟩
  refine ⟨hids, hsync.count_eq, ?_⟩
  intro idx
  unfold compactDecode
  by_cases hlt : idx < (compactInternList kw keyOf hash CompactArena.empty inputs).1.count
  · simp only [hlt, ite_true]
    exact (hsync.decode_agree idx hlt).symm
  · simp only [hlt, ite_false]
    have hge : (eagerInternList decode keyOf EagerStore.empty inputs).1.states.length ≤ idx := by
      rw [← hsync.count_eq]
      exact Nat.le_of_not_lt hlt
    exact (List.getElem?_eq_none hge).symm

/-- **Unkeyed Single-Arena Equivalence (`compactIntern_unkeyed_equiv_eager`):**
    When no symmetry or view is active (`keyOf = id`, `kw = w`), `keyArena = stateArena`
    (zero duplicate key storage) and every ID and lazily decoded state agrees with eager storage. -/
theorem compactIntern_unkeyed_equiv_eager {Word State : Type} [DecidableEq Word]
    (decode : List Word → State) (hash : List Word → Nat) (w : Nat)
    (inputs : List (List Word)) (hw : ∀ st ∈ inputs, st.length = w) :
    let (c', idsC) := compactInternList w id hash CompactArena.empty inputs
    let (e', idsE) := eagerInternList decode id EagerStore.empty inputs
    idsC = idsE ∧
    c'.stateArena = c'.keyArena ∧
    ∀ idx, compactDecode decode c' w idx = e'.states[idx]? := by
  have hmain := compactInternList_equiv_eager decode id hash w w inputs hw hw
  dsimp only at hmain ⊢
  rcases hmain with ⟨hids, _, hdec⟩
  refine ⟨hids, ?_, hdec⟩
  suffices hinv : ∀ (c : CompactArena Word) (xs : List (List Word)),
      c.stateArena = c.keyArena →
      (compactInternList w id hash c xs).1.stateArena =
        (compactInternList w id hash c xs).1.keyArena from
    hinv CompactArena.empty inputs rfl
  intro c xs
  induction xs generalizing c with
  | nil => intro h; exact h
  | cons x rest ih =>
    intro h
    dsimp only [compactInternList]
    apply ih
    dsimp only [compactInternOne, id]
    cases compactLookup c w hash x with
    | some _ => exact h
    | none => simp [h]

/-- Unsound hash-only lookup (drops word-slice equality verification): returns the first
    index in the bucket regardless of whether its words match `key`. -/
def hashOnlyLookup {Word : Type} (c : CompactArena Word) (hash : List Word → Nat)
    (key : List Word) : Option Nat :=
  (c.buckets (hash key)).head?

/-- **Adversarial Collision Witness (`compactArena_collision_safe_witness`):**
    Under a maximally colliding constant-0 hash (`fun _ => 0`), two distinct width-2 word
    states `[1, 2]` and `[3, 4]` receive distinct IDs `[0, 1]` and decode accurately in
    `compactInternList`, whereas `hashOnlyLookup` falsely collapses `[3, 4]` onto ID `0`. -/
theorem compactArena_collision_safe_witness :
    let constHash : List Nat → Nat := fun _ => 0
    let s1 : List Nat := [1, 2]
    let s2 : List Nat := [3, 4]
    let (c1, id1) := compactInternOne 2 id constHash CompactArena.empty s1
    let (c2, ids) := compactInternList 2 id constHash CompactArena.empty [s1, s2, s1, s2]
    ids = [0, 1, 0, 1] ∧
    compactDecode id c2 2 0 = some s1 ∧
    compactDecode id c2 2 1 = some s2 ∧
    id1 = 0 ∧
    hashOnlyLookup c1 constHash s2 = some 0 := by
  decide

/-! ### Part 2: Compressed Sparse Row (CSR) Adjacency Equivalence -/

/-- Compressed Sparse Row representation of outgoing transition lists. -/
structure CsrGraph where
  offsets : List Nat
  targets : List Nat
  deriving DecidableEq

/-- Empty CSR graph before any state row is appended (`offsets = [0], targets = []`). -/
def CsrGraph.empty : CsrGraph :=
  { offsets := [0], targets := [] }

/-- Appends one state's sorted deduplicated successor row to the CSR graph. -/
def CsrGraph.pushRow (g : CsrGraph) (row : List Nat) : CsrGraph :=
  { offsets := g.offsets ++ [g.targets.length + row.length]
    targets := g.targets ++ row }

/-- Builds a CSR graph from per-node successor lists `adj` in sequential order `0..adj.length`. -/
def CsrGraph.build (adj : List (List Nat)) : CsrGraph :=
  adj.foldl CsrGraph.pushRow CsrGraph.empty

/-- Pads `offsets` with `targets.length` up to `total + 1` entries for unexpanded frontier
    states after truncation (`succ_offsets.resize(state_count + 1, succ_targets.len())`). -/
def CsrGraph.padTo (g : CsrGraph) (total : Nat) : CsrGraph :=
  { offsets := g.offsets ++ List.replicate (total + 1 - g.offsets.length) g.targets.length
    targets := g.targets }

/-- Reads node `u`'s outgoing transitions from CSR `(offsets, targets)`. -/
def CsrGraph.succs (g : CsrGraph) (u : Nat) : List Nat :=
  match g.offsets[u]?, g.offsets[u + 1]? with
  | some lo, some hi => (g.targets.drop lo).take (hi - lo)
  | _, _ => []

/-- Well-formedness invariant connecting an incrementally built CSR graph to `adj`. -/
structure CsrWf (adj : List (List Nat)) (g : CsrGraph) : Prop where
  offsets_len : g.offsets.length = adj.length + 1
  last_offset : g.offsets[adj.length]? = some g.targets.length
  targets_len : g.targets.length = (adj.map List.length).sum
  offsets_le : ∀ u : Nat, u ≤ adj.length → ∃ lo, g.offsets[u]? = some lo ∧ lo ≤ g.targets.length
  succs_eq : ∀ u : Nat, (hu : u < adj.length) → g.succs u = adj[u]

private theorem csrWf_empty : CsrWf [] CsrGraph.empty := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro u hu
    simp only [List.length_nil] at hu
    have h0 : u = 0 := by omega
    subst h0
    exact ⟨0, rfl, Nat.le_refl 0⟩
  · intro u hu
    cases hu

private theorem csrWf_pushRow {adj : List (List Nat)} {g : CsrGraph}
    (hwf : CsrWf adj g) (row : List Nat) :
    CsrWf (adj ++ [row]) (g.pushRow row) := by
  refine
    { offsets_len := by simp [CsrGraph.pushRow, hwf.offsets_len]
      last_offset := ?_
      targets_len := by
        simp [CsrGraph.pushRow, hwf.targets_len, List.map_append, List.sum_append]
      offsets_le := ?_
      succs_eq := ?_ }
  · simp only [CsrGraph.pushRow, List.length_append, List.length_singleton]
    rw [list_getElem?_append_right g.offsets [g.targets.length + row.length]
      (by rw [hwf.offsets_len]; omega)]
    simp [hwf.offsets_len]
  · intro u hu
    simp only [List.length_append, List.length_singleton] at hu
    simp only [CsrGraph.pushRow, List.length_append]
    by_cases hle : u ≤ adj.length
    · rw [list_getElem?_append_left g.offsets _ (by rw [hwf.offsets_len]; omega)]
      rcases hwf.offsets_le u hle with ⟨lo, hget, hlo⟩
      exact ⟨lo, hget, by omega⟩
    · have heq : u = adj.length + 1 := by omega
      subst heq
      rw [list_getElem?_append_right g.offsets _ (by rw [hwf.offsets_len]; omega)]
      simp [hwf.offsets_len]
  · intro u hu
    simp only [List.length_append, List.length_singleton] at hu
    unfold CsrGraph.succs
    simp only [CsrGraph.pushRow]
    by_cases hlt : u < adj.length
    · rw [list_getElem?_append_left g.offsets _ (by rw [hwf.offsets_len]; omega)]
      rw [list_getElem?_append_left g.offsets _ (by rw [hwf.offsets_len]; omega)]
      rcases hwf.offsets_le u (Nat.le_of_lt hlt) with ⟨lo, hlo, hlole⟩
      rcases hwf.offsets_le (u + 1) hlt with ⟨hi, hhi, hhile⟩
      rw [hlo, hhi]
      dsimp only
      have hdrop := list_drop_append_of_le g.targets row lo hlole
      rw [hdrop]
      have htake_le : hi - lo ≤ (g.targets.drop lo).length := by
        rw [List.length_drop]; omega
      rw [list_take_append_of_le (g.targets.drop lo) row (hi - lo) htake_le]
      have hprev := hwf.succs_eq u hlt
      unfold CsrGraph.succs at hprev
      rw [hlo, hhi] at hprev
      dsimp only at hprev
      rw [hprev]
      rw [List.getElem_append_left hlt]
    · have heq : u = adj.length := by omega
      subst heq
      rw [list_getElem?_append_left g.offsets _ (by rw [hwf.offsets_len]; omega)]
      rw [list_getElem?_append_right g.offsets _ (by rw [hwf.offsets_len]; omega)]
      simp only [hwf.offsets_len, Nat.sub_self, List.getElem?_cons_zero]
      rw [hwf.last_offset]
      dsimp only
      simp only [Nat.add_sub_cancel_left]
      rw [list_drop_append_exact, List.take_length]
      rw [List.getElem_append_right (Nat.le_refl adj.length)]
      simp

private theorem csrWf_foldl {prefixRows suffixRows : List (List Nat)} {g : CsrGraph}
    (hwf : CsrWf prefixRows g) :
    CsrWf (prefixRows ++ suffixRows) (suffixRows.foldl CsrGraph.pushRow g) := by
  induction suffixRows generalizing prefixRows g with
  | nil => simpa using hwf
  | cons row rest ih =>
    simp only [List.foldl_cons]
    have hstep := csrWf_pushRow hwf row
    have hres := ih hstep
    simpa [List.append_assoc] using hres

private theorem csrWf_build (adj : List (List Nat)) : CsrWf adj (CsrGraph.build adj) := by
  simpa [CsrGraph.build] using (csrWf_foldl (prefixRows := []) (suffixRows := adj) csrWf_empty)

/-- **CSR Offsets Length (`csr_build_offsets_len`):**
    `offsets` has exactly `adj.length + 1` entries. -/
theorem csr_build_offsets_len (adj : List (List Nat)) :
    (CsrGraph.build adj).offsets.length = adj.length + 1 :=
  (csrWf_build adj).offsets_len

/-- **CSR Edge Count (`csr_build_edgeCount`):**
    `targets.length` equals the exact sum of all per-node out-degrees. -/
theorem csr_build_edgeCount (adj : List (List Nat)) :
    (CsrGraph.build adj).targets.length = (adj.map List.length).sum :=
  (csrWf_build adj).targets_len

/-- **CSR Successor Reconstruction (`csr_build_succs_eq`):**
    For every node `u < adj.length`, slicing `targets[offsets[u]..offsets[u+1]]` reconstructs
    `adj[u]` verbatim. -/
theorem csr_build_succs_eq (adj : List (List Nat)) (u : Nat) (hu : u < adj.length) :
    (CsrGraph.build adj).succs u = adj[u] :=
  (csrWf_build adj).succs_eq u hu

/-- **CSR Truncation Padding (`csr_padTo_succs_eq`):**
    Padding an incomplete CSR built from `adj.length` expanded states to `total ≥ adj.length`
    states preserves every expanded node's successors, returns `[]` for every unexpanded node
    `adj.length ≤ u < total`, and preserves exact `edgeCount`. -/
theorem csr_padTo_succs_eq (adj : List (List Nat)) (total : Nat) (htot : adj.length ≤ total) :
    let g := (CsrGraph.build adj).padTo total
    g.offsets.length = total + 1 ∧
    g.targets.length = (adj.map List.length).sum ∧
    (∀ u, (hu : u < adj.length) → g.succs u = adj[u]) ∧
    (∀ u, adj.length ≤ u → u < total → g.succs u = []) := by
  have hwf := csrWf_build adj
  let b := CsrGraph.build adj
  have hblen : b.offsets.length = adj.length + 1 := hwf.offsets_len
  change (b.padTo total).offsets.length = total + 1 ∧
    (b.padTo total).targets.length = (adj.map List.length).sum ∧
    (∀ u, (hu : u < adj.length) → (b.padTo total).succs u = adj[u]) ∧
    (∀ u, adj.length ≤ u → u < total → (b.padTo total).succs u = [])
  dsimp only [CsrGraph.padTo]
  refine ⟨by simp [hblen]; omega, hwf.targets_len, ?_, ?_⟩
  · intro u hu
    unfold CsrGraph.succs
    rw [list_getElem?_append_left b.offsets _ (by rw [hwf.offsets_len]; omega)]
    rw [list_getElem?_append_left b.offsets _ (by rw [hwf.offsets_len]; omega)]
    exact hwf.succs_eq u hu
  · intro u hge hlt
    unfold CsrGraph.succs
    have hlo :
        (b.offsets ++ List.replicate (total + 1 - b.offsets.length) b.targets.length)[u]? =
          some b.targets.length := by
      by_cases heq : u = adj.length
      · subst heq
        rw [list_getElem?_append_left b.offsets _ (by rw [hwf.offsets_len]; omega)]
        exact hwf.last_offset
      · rw [list_getElem?_append_right b.offsets _ (by rw [hwf.offsets_len]; omega)]
        rw [List.getElem?_replicate]
        have hltRep : u - b.offsets.length < total + 1 - b.offsets.length := by
          rw [hwf.offsets_len]; omega
        simp [hltRep]
    have hhi :
        (b.offsets ++ List.replicate (total + 1 - b.offsets.length) b.targets.length)[u + 1]? =
          some b.targets.length := by
      rw [list_getElem?_append_right b.offsets _ (by rw [hwf.offsets_len]; omega)]
      rw [List.getElem?_replicate]
      have hltRep : u + 1 - b.offsets.length < total + 1 - b.offsets.length := by
        rw [hwf.offsets_len]; omega
      simp [hltRep]
    rw [hlo, hhi]
    simp

/-! ### Part 3: Representative-Based Canonical Label Partitioning & Lazy Predicate Rendering -/

/-- Which side of a semantic diff owns a canonical label representative. -/
inductive DiffSide where
  | sideA
  | sideB
  deriving DecidableEq

/-- Compact `(Side, state_id)` representative pointer stored by `spock_diff::canonical`. -/
abbrev LabelRep := DiffSide × Nat

/-- Decodes a representative into its canonical observable state valuation on demand. -/
def evalRep {Canon : Type} (projA projB : Nat → Canon) : LabelRep → Canon
  | (.sideA, id) => projA id
  | (.sideB, id) => projB id

/-- Renders a representative into its Spock HML predicate string on demand. -/
def renderRep {Pred : Type} (fmtA fmtB : Nat → Pred) : LabelRep → Pred
  | (.sideA, id) => fmtA id
  | (.sideB, id) => fmtB id

/-- Representative-based canonical label table (stores ZERO `Canon` keys and ZERO `Pred`s). -/
structure RepTable where
  reps : List LabelRep
  buckets : Nat → List Nat

def RepTable.empty : RepTable :=
  { reps := [], buckets := fun _ => [] }

/-- Collision-checked representative lookup: hashes the current projected state `c`, probes
    `buckets (hash c)`, and compares `c` against the lazily decoded representative `evalRep`. -/
def repLookup {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat) (t : RepTable) (c : Canon) : Option Nat :=
  (t.buckets (hash c)).find? (fun lbl =>
    match t.reps[lbl]? with
    | some rep => decide (evalRep projA projB rep = c)
    | none => false)

/-- Interns one `(side, state_id)` observation using only representative comparison. -/
def repInternOne {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat)
    (t : RepTable) (item : LabelRep) : RepTable × Nat :=
  let c := evalRep projA projB item
  match repLookup projA projB hash t c with
  | some lbl => (t, lbl)
  | none =>
    let lbl := t.reps.length
    let b := hash c
    let buckets' := fun b' => if b' = b then t.buckets b' ++ [lbl] else t.buckets b'
    ({ reps := t.reps ++ [item], buckets := buckets' }, lbl)

/-- Lazy predicate renderer (`ProjectedLabels::render_predicate`). -/
def repRenderPredicate {Pred : Type} (fmtA fmtB : Nat → Pred)
    (t : RepTable) (lbl : Nat) : Option Pred :=
  (t.reps[lbl]?).map (renderRep fmtA fmtB)

/-- Reference eager canonical label table (materializes every `Canon` key and `Pred` string). -/
structure EagerCanonTable (Canon Pred : Type) where
  keys : List Canon
  preds : List Pred

def EagerCanonTable.empty {Canon Pred : Type} : EagerCanonTable Canon Pred :=
  { keys := [], preds := [] }

def eagerCanonLookup {Canon Pred : Type} [DecidableEq Canon]
    (e : EagerCanonTable Canon Pred) (c : Canon) : Option Nat :=
  e.keys.findIdx? (fun k => decide (k = c))

def eagerCanonInternOne {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred)
    (e : EagerCanonTable Canon Pred) (item : LabelRep) : EagerCanonTable Canon Pred × Nat :=
  let c := evalRep projA projB item
  match eagerCanonLookup e c with
  | some lbl => (e, lbl)
  | none =>
    let lbl := e.keys.length
    ({ keys := e.keys ++ [c], preds := e.preds ++ [renderRep fmtA fmtB item] }, lbl)

/-- Coupling invariant between representative-based projection and eager projection. -/
structure RepSync {Canon Pred : Type}
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (hash : Canon → Nat)
    (t : RepTable) (e : EagerCanonTable Canon Pred) : Prop where
  len_eq : t.reps.length = e.keys.length
  preds_len : e.preds.length = t.reps.length
  key_agree : ∀ (lbl : Nat) (rep : LabelRep), t.reps[lbl]? = some rep →
      e.keys[lbl]? = some (evalRep projA projB rep)
  pred_agree : ∀ (lbl : Nat) (rep : LabelRep), t.reps[lbl]? = some rep →
      e.preds[lbl]? = some (renderRep fmtA fmtB rep)
  reps_distinct : ∀ (i j : Nat) (ri rj : LabelRep),
      t.reps[i]? = some ri → t.reps[j]? = some rj →
      evalRep projA projB ri = evalRep projA projB rj → i = j
  bucket_sound : ∀ (b lbl : Nat), lbl ∈ t.buckets b →
      ∃ rep, t.reps[lbl]? = some rep ∧ hash (evalRep projA projB rep) = b
  bucket_complete : ∀ (lbl : Nat) (rep : LabelRep), t.reps[lbl]? = some rep →
      lbl ∈ t.buckets (hash (evalRep projA projB rep))

theorem repSync_empty {Canon Pred : Type}
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (hash : Canon → Nat) :
    RepSync projA projB fmtA fmtB hash RepTable.empty EagerCanonTable.empty := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ h; simp [RepTable.empty] at h
  · intro _ _ h; simp [RepTable.empty] at h
  · intro _ _ _ _ h; simp [RepTable.empty] at h
  · intro _ _ h; simp [RepTable.empty] at h
  · intro _ _ h; simp [RepTable.empty] at h

/-- Representative-based lookup agrees identically with eager `HashMap<Canon, u32>` lookup
    under ANY hash function `hash` (including adversarial constant-0 hashing). -/
theorem repLookup_eq_eagerCanonLookup {Canon Pred : Type} [DecidableEq Canon]
    {projA projB : Nat → Canon} {fmtA fmtB : Nat → Pred} {hash : Canon → Nat}
    {t : RepTable} {e : EagerCanonTable Canon Pred}
    (hsync : RepSync projA projB fmtA fmtB hash t e) (c : Canon) :
    repLookup projA projB hash t c = eagerCanonLookup e c := by
  unfold repLookup eagerCanonLookup
  by_cases hex : ∃ (lbl : Nat) (rep : LabelRep),
      t.reps[lbl]? = some rep ∧ evalRep projA projB rep = c
  · rcases hex with ⟨lbl, rep, hrep, heval⟩
    have hmem : lbl ∈ t.buckets (hash c) := by
      rw [← heval]
      exact hsync.bucket_complete lbl rep hrep
    have hrepFind :
        (t.buckets (hash c)).find? (fun l =>
          match t.reps[l]? with
          | some r => decide (evalRep projA projB r = c)
          | none => false) = some lbl := by
      apply list_find?_eq_some_of_unique _ _ lbl hmem (by simp [hrep, heval])
      intro l hl hsat
      rcases hsync.bucket_sound (hash c) l hl with ⟨rl, hrl, _⟩
      rw [hrl] at hsat
      have hlval : evalRep projA projB rl = c := of_decide_eq_true hsat
      exact hsync.reps_distinct l lbl rl rep hrl hrep (hlval.trans heval.symm)
    have heagerFind : e.keys.findIdx? (fun k => decide (k = c)) = some lbl := by
      apply (list_findIdx?_eq_some_iff_unique e.keys (fun k => decide (k = c)) lbl ?_).mpr
      · exact ⟨c, by rw [hsync.key_agree lbl rep hrep, heval], by simp⟩
      · intro j₁ j₂ a₁ a₂ h1 h2 hs1 hs2
        have hlt1 : j₁ < t.reps.length := by
          rw [hsync.len_eq]
          exact (List.getElem?_eq_some_iff.mp h1).1
        have hlt2 : j₂ < t.reps.length := by
          rw [hsync.len_eq]
          exact (List.getElem?_eq_some_iff.mp h2).1
        have hr1 : t.reps[j₁]? = some t.reps[j₁] := List.getElem?_eq_getElem hlt1
        have hr2 : t.reps[j₂]? = some t.reps[j₂] := List.getElem?_eq_getElem hlt2
        rw [hsync.key_agree j₁ _ hr1] at h1
        rw [hsync.key_agree j₂ _ hr2] at h2
        cases h1
        cases h2
        have heq1 : evalRep projA projB t.reps[j₁] = c := of_decide_eq_true hs1
        have heq2 : evalRep projA projB t.reps[j₂] = c := of_decide_eq_true hs2
        exact hsync.reps_distinct j₁ j₂ _ _ hr1 hr2 (heq1.trans heq2.symm)
    rw [hrepFind, heagerFind]
  · have hrepFind :
        (t.buckets (hash c)).find? (fun l =>
          match t.reps[l]? with
          | some r => decide (evalRep projA projB r = c)
          | none => false) = none := by
      apply list_find?_eq_none_of_all_false
      intro l hl
      rcases hsync.bucket_sound (hash c) l hl with ⟨rl, hrl, _⟩
      have hne : evalRep projA projB rl ≠ c := fun heq => hex ⟨l, rl, hrl, heq⟩
      simp [hrl, hne]
    have heagerFind : e.keys.findIdx? (fun k => decide (k = c)) = none := by
      apply list_findIdx?_eq_none_of_all_false
      intro j a hget
      have hlt : j < t.reps.length := by
        rw [hsync.len_eq]
        exact (List.getElem?_eq_some_iff.mp hget).1
      have hr : t.reps[j]? = some t.reps[j] := List.getElem?_eq_getElem hlt
      rw [hsync.key_agree j _ hr] at hget
      cases hget
      have hne : evalRep projA projB t.reps[j] ≠ c := fun heq => hex ⟨j, t.reps[j], hr, heq⟩
      simp [hne]
    rw [hrepFind, heagerFind]

/-- Single-step representative interning assigns the exact same label ID as eager interning
    and preserves `RepSync`. -/
theorem repInternOne_equiv_eager {Canon Pred : Type} [DecidableEq Canon]
    {projA projB : Nat → Canon} {fmtA fmtB : Nat → Pred} {hash : Canon → Nat}
    {t : RepTable} {e : EagerCanonTable Canon Pred}
    (hsync : RepSync projA projB fmtA fmtB hash t e) (item : LabelRep) :
    let (t', idR) := repInternOne projA projB hash t item
    let (e', idE) := eagerCanonInternOne projA projB fmtA fmtB e item
    idR = idE ∧ RepSync projA projB fmtA fmtB hash t' e' := by
  dsimp only [repInternOne, eagerCanonInternOne]
  have hlook := repLookup_eq_eagerCanonLookup hsync (evalRep projA projB item)
  rw [hlook]
  cases hres : eagerCanonLookup e (evalRep projA projB item) with
  | some lbl =>
    dsimp only
    exact ⟨rfl, hsync⟩
  | none =>
    dsimp only
    have hnotmem : ∀ (lbl : Nat) (rep : LabelRep), t.reps[lbl]? = some rep →
        evalRep projA projB rep ≠ evalRep projA projB item := by
      intro lbl rep hrep heq
      have hfound := repLookup_eq_eagerCanonLookup hsync (evalRep projA projB item)
      rw [hres] at hfound
      unfold repLookup at hfound
      have hmem : lbl ∈ t.buckets (hash (evalRep projA projB item)) := by
        rw [← heq]
        exact hsync.bucket_complete lbl rep hrep
      have hfalse := List.find?_eq_none.mp hfound lbl hmem
      simp [hrep, heq] at hfalse
    refine ⟨hsync.len_eq, ?_⟩
    refine
      { len_eq := by simp [hsync.len_eq]
        preds_len := by simp [hsync.preds_len]
        key_agree := ?_
        pred_agree := ?_
        reps_distinct := ?_
        bucket_sound := ?_
        bucket_complete := ?_ }
    · intro lbl rep hrep
      by_cases hlt : lbl < t.reps.length
      · rw [list_getElem?_append_left t.reps [item] hlt] at hrep
        rw [list_getElem?_append_left e.keys _ (by rw [← hsync.len_eq]; exact hlt)]
        exact hsync.key_agree lbl rep hrep
      · rw [list_getElem?_append_right t.reps [item] (Nat.le_of_not_lt hlt)] at hrep
        have heq : lbl = t.reps.length := by
          cases hsub : lbl - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hrep; simp at hrep
        subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hrep
        subst hrep
        rw [list_getElem?_append_right e.keys _ (by rw [← hsync.len_eq]; exact Nat.le_refl _)]
        simp [hsync.len_eq]
    · intro lbl rep hrep
      by_cases hlt : lbl < t.reps.length
      · rw [list_getElem?_append_left t.reps [item] hlt] at hrep
        rw [list_getElem?_append_left e.preds _ (by rw [hsync.preds_len]; exact hlt)]
        exact hsync.pred_agree lbl rep hrep
      · rw [list_getElem?_append_right t.reps [item] (Nat.le_of_not_lt hlt)] at hrep
        have heq : lbl = t.reps.length := by
          cases hsub : lbl - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hrep; simp at hrep
        subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hrep
        subst hrep
        rw [list_getElem?_append_right e.preds _ (by rw [hsync.preds_len]; exact Nat.le_refl _)]
        simp [hsync.preds_len]
    · intro i j ri rj hi hj heval
      by_cases hilt : i < t.reps.length <;> by_cases hjlt : j < t.reps.length
      · rw [list_getElem?_append_left _ _ hilt] at hi
        rw [list_getElem?_append_left _ _ hjlt] at hj
        exact hsync.reps_distinct i j ri rj hi hj heval
      · rw [list_getElem?_append_left _ _ hilt] at hi
        rw [list_getElem?_append_right _ _ (Nat.le_of_not_lt hjlt)] at hj
        have hjeq : j = t.reps.length := by
          cases hsub : j - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hj; simp at hj
        subst hjeq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        exact absurd heval (hnotmem i ri hi)
      · rw [list_getElem?_append_right _ _ (Nat.le_of_not_lt hilt)] at hi
        rw [list_getElem?_append_left _ _ hjlt] at hj
        have hieq : i = t.reps.length := by
          cases hsub : i - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hi; simp at hi
        subst hieq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact absurd heval.symm (hnotmem j rj hj)
      · rw [list_getElem?_append_right _ _ (Nat.le_of_not_lt hilt)] at hi
        rw [list_getElem?_append_right _ _ (Nat.le_of_not_lt hjlt)] at hj
        have hieq : i = t.reps.length := by
          cases hsub : i - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hi; simp at hi
        have hjeq : j = t.reps.length := by
          cases hsub : j - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hj; simp at hj
        exact hieq.trans hjeq.symm
    · intro b lbl hm
      by_cases hb : b = hash (evalRep projA projB item)
      · subst hb
        simp only [ite_true, List.mem_append, List.mem_singleton] at hm
        rcases hm with hold | rfl
        · rcases hsync.bucket_sound _ lbl hold with ⟨rep, hrep, hh⟩
          have hlt : lbl < t.reps.length := (List.getElem?_eq_some_iff.mp hrep).1
          exact ⟨rep, by rw [list_getElem?_append_left _ _ hlt]; exact hrep, hh⟩
        · exact ⟨item, by rw [list_getElem?_append_right _ _ (Nat.le_refl _)]; simp, rfl⟩
      · simp only [hb, ite_false] at hm
        rcases hsync.bucket_sound b lbl hm with ⟨rep, hrep, hh⟩
        have hlt : lbl < t.reps.length := (List.getElem?_eq_some_iff.mp hrep).1
        exact ⟨rep, by rw [list_getElem?_append_left _ _ hlt]; exact hrep, hh⟩
    · intro lbl rep hrep
      by_cases hlt : lbl < t.reps.length
      · rw [list_getElem?_append_left _ _ hlt] at hrep
        have hmem := hsync.bucket_complete lbl rep hrep
        by_cases hb : hash (evalRep projA projB rep) = hash (evalRep projA projB item)
        · rw [hb] at hmem
          simp [hb, hmem]
        · simp [hb, hmem]
      · rw [list_getElem?_append_right _ _ (Nat.le_of_not_lt hlt)] at hrep
        have heq : lbl = t.reps.length := by
          cases hsub : lbl - t.reps.length with
          | zero => omega
          | succ k => rw [hsub] at hrep; simp at hrep
        subst heq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hrep
        subst hrep
        simp

/-- Interns a sequence of `(Side, state_id)` items via representative-based lookup. -/
def repInternList {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat)
    (t : RepTable) : List LabelRep → RepTable × List Nat
  | [] => (t, [])
  | item :: rest =>
    let (t₁, lbl) := repInternOne projA projB hash t item
    let (t₂, lbls) := repInternList projA projB hash t₁ rest
    (t₂, lbl :: lbls)

/-- Interns a sequence of `(Side, state_id)` items via eager `HashMap<Canon, u32>`. -/
def eagerCanonInternList {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred)
    (e : EagerCanonTable Canon Pred) : List LabelRep → EagerCanonTable Canon Pred × List Nat
  | [] => (e, [])
  | item :: rest =>
    let (e₁, lbl) := eagerCanonInternOne projA projB fmtA fmtB e item
    let (e₂, lbls) := eagerCanonInternList projA projB fmtA fmtB e₁ rest
    (e₂, lbl :: lbls)

/-- A-then-B representative-based label projection (`spock_diff::canonical::project_labels`). -/
def repProjectAB {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat) (nA nB : Nat) :
    RepTable × List Nat × List Nat :=
  let aItems := (List.range nA).map (fun i => (DiffSide.sideA, i))
  let bItems := (List.range nB).map (fun i => (DiffSide.sideB, i))
  let (tA, aLabels) := repInternList projA projB hash RepTable.empty aItems
  let (tAB, bLabels) := repInternList projA projB hash tA bItems
  (tAB, aLabels, bLabels)

/-- Reference A-then-B eager canonical label projection. -/
def eagerProjectAB {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (nA nB : Nat) :
    EagerCanonTable Canon Pred × List Nat × List Nat :=
  let aItems := (List.range nA).map (fun i => (DiffSide.sideA, i))
  let bItems := (List.range nB).map (fun i => (DiffSide.sideB, i))
  let (eA, aLabels) := eagerCanonInternList projA projB fmtA fmtB EagerCanonTable.empty aItems
  let (eAB, bLabels) := eagerCanonInternList projA projB fmtA fmtB eA bItems
  (eAB, aLabels, bLabels)

private theorem repInternList_equiv_aux {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (hash : Canon → Nat)
    (items : List LabelRep) (t : RepTable) (e : EagerCanonTable Canon Pred)
    (hsync : RepSync projA projB fmtA fmtB hash t e) :
    let (t', lblsR) := repInternList projA projB hash t items
    let (e', lblsE) := eagerCanonInternList projA projB fmtA fmtB e items
    lblsR = lblsE ∧ RepSync projA projB fmtA fmtB hash t' e' := by
  induction items generalizing t e with
  | nil => exact ⟨rfl, hsync⟩
  | cons item rest ih =>
    dsimp only [repInternList, eagerCanonInternList]
    have h1 := repInternOne_equiv_eager hsync item
    dsimp only at h1
    rcases h1 with ⟨hlbl, hsync1⟩
    have h2 := ih _ _ hsync1
    dsimp only at h2
    rcases h2 with ⟨hlbls, hsync2⟩
    exact ⟨by rw [hlbl, hlbls], hsync2⟩

/-- **Representative-Based A-then-B Canonicalization Equivalence (`repProjectAB_labels_eq_eager`):**
    Under ANY hash function `hash` (including maximally colliding `fun _ => 0`), representative-
    based A-then-B projection produces the EXACT same `aLabels`, `bLabels`, and `labelCount`
    as eager `HashMap<CanonicalState, u32>` projection. -/
theorem repProjectAB_labels_eq_eager {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (hash : Canon → Nat) (nA nB : Nat) :
    let (tAB, aR, bR) := repProjectAB projA projB hash nA nB
    let (eAB, aE, bE) := eagerProjectAB projA projB fmtA fmtB nA nB
    aR = aE ∧ bR = bE ∧ tAB.reps.length = eAB.keys.length := by
  dsimp only [repProjectAB, eagerProjectAB]
  have hA := repInternList_equiv_aux projA projB fmtA fmtB hash
    ((List.range nA).map (fun i => (DiffSide.sideA, i)))
    RepTable.empty EagerCanonTable.empty (repSync_empty projA projB fmtA fmtB hash)
  dsimp only at hA
  rcases hA with ⟨haEq, hsyncA⟩
  have hB := repInternList_equiv_aux projA projB fmtA fmtB hash
    ((List.range nB).map (fun i => (DiffSide.sideB, i)))
    _ _ hsyncA
  dsimp only at hB
  rcases hB with ⟨hbEq, hsyncAB⟩
  exact ⟨haEq, hbEq, hsyncAB.len_eq⟩

/-- **Lazy HML Predicate Equivalence (`repProjectAB_lazy_pred_eq_eager`):**
    For EVERY label ID `lbl`, lazily formatting the stored representative `tAB.reps[lbl]`
    yields the exact same predicate string as the eager `label_predicates[lbl]` table. -/
theorem repProjectAB_lazy_pred_eq_eager {Canon Pred : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (fmtA fmtB : Nat → Pred) (hash : Canon → Nat) (nA nB : Nat) :
    let (tAB, _, _) := repProjectAB projA projB hash nA nB
    let (eAB, _, _) := eagerProjectAB projA projB fmtA fmtB nA nB
    ∀ lbl, repRenderPredicate fmtA fmtB tAB lbl = eAB.preds[lbl]? := by
  dsimp only [repProjectAB, eagerProjectAB]
  have hA := repInternList_equiv_aux projA projB fmtA fmtB hash
    ((List.range nA).map (fun i => (DiffSide.sideA, i)))
    RepTable.empty EagerCanonTable.empty (repSync_empty projA projB fmtA fmtB hash)
  dsimp only at hA
  have hB := repInternList_equiv_aux projA projB fmtA fmtB hash
    ((List.range nB).map (fun i => (DiffSide.sideB, i)))
    _ _ hA.2
  dsimp only at hB
  have hsyncAB := hB.2
  intro lbl
  unfold repRenderPredicate
  cases hrep : (repInternList projA projB hash
    (repInternList projA projB hash RepTable.empty
      ((List.range nA).map (fun i => (DiffSide.sideA, i)))).1
    ((List.range nB).map (fun i => (DiffSide.sideB, i)))).1.reps[lbl]? with
  | some rep =>
    simp only [Option.map_some]
    exact (hsyncAB.pred_agree lbl rep hrep).symm
  | none =>
    simp only [Option.map_none]
    have hge : (eagerCanonInternList projA projB fmtA fmtB
      (eagerCanonInternList projA projB fmtA fmtB EagerCanonTable.empty
        ((List.range nA).map (fun i => (DiffSide.sideA, i)))).1
      ((List.range nB).map (fun i => (DiffSide.sideB, i)))).1.preds.length ≤ lbl := by
      rw [hsyncAB.preds_len]
      exact List.getElem?_eq_none_iff.mp hrep
    exact (List.getElem?_eq_none hge).symm

/-- Monotonicity of `repInternOne`: existing representatives stay at the same indices, and
    the returned label maps back to an equal canonical value. -/
private theorem repInternOne_spec {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat)
    (t : RepTable) (item : LabelRep)
    (hsync : RepSync projA projB (fun _ => ()) (fun _ => ()) hash t
      { keys := t.reps.map (evalRep projA projB)
        preds := List.replicate t.reps.length () }) :
    let (t', lbl) := repInternOne projA projB hash t item
    (∃ rep, t'.reps[lbl]? = some rep ∧ evalRep projA projB rep = evalRep projA projB item) ∧
    (∀ (i : Nat) (r : LabelRep), t.reps[i]? = some r → t'.reps[i]? = some r) := by
  dsimp only [repInternOne]
  cases hlook : repLookup projA projB hash t (evalRep projA projB item) with
  | some lbl =>
    dsimp only
    unfold repLookup at hlook
    have hmem := List.mem_of_find?_eq_some hlook
    have hsat := List.find?_some hlook
    rcases hsync.bucket_sound _ lbl hmem with ⟨rep, hrep, _⟩
    rw [hrep] at hsat
    exact ⟨⟨rep, hrep, of_decide_eq_true hsat⟩, fun _ _ h => h⟩
  | none =>
    dsimp only
    refine ⟨⟨item, ?_, rfl⟩, ?_⟩
    · rw [list_getElem?_append_right t.reps [item] (Nat.le_refl _)]
      simp
    · intro i r hi
      have hlt : i < t.reps.length := (List.getElem?_eq_some_iff.mp hi).1
      rw [list_getElem?_append_left t.reps [item] hlt]
      exact hi

private theorem repSync_unit_table {Canon : Type}
    (projA projB : Nat → Canon) (hash : Canon → Nat)
    (t : RepTable) (e : EagerCanonTable Canon Unit)
    (hsync : RepSync projA projB (fun _ => ()) (fun _ => ()) hash t e) :
    e = { keys := t.reps.map (evalRep projA projB)
          preds := List.replicate t.reps.length () } := by
  cases e with
  | mk keys preds =>
    congr 1
    · apply List.ext_getElem?
      intro i
      by_cases hlt : i < t.reps.length
      · rw [List.getElem?_map, List.getElem?_eq_getElem hlt]
        exact hsync.key_agree i t.reps[i] (List.getElem?_eq_getElem hlt)
      · rw [List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
        rw [List.getElem?_eq_none (by rw [← hsync.len_eq]; exact Nat.le_of_not_lt hlt)]
        rfl
    · apply List.ext_getElem?
      intro i
      by_cases hlt : i < t.reps.length
      · rw [List.getElem?_replicate]
        simp only [hlt, ite_true]
        have h := hsync.pred_agree i t.reps[i] (List.getElem?_eq_getElem hlt)
        have hu : renderRep (fun _ => ()) (fun _ => ()) t.reps[i] = () := by
          cases t.reps[i] with
          | mk s n => cases s <;> rfl
        simpa [hu] using h
      · rw [List.getElem?_replicate]
        simp only [hlt, ite_false]
        exact List.getElem?_eq_none (by rw [hsync.preds_len]; exact Nat.le_of_not_lt hlt)

private theorem repInternList_labels_spec {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat)
    (items : List LabelRep) (t : RepTable) (e : EagerCanonTable Canon Unit)
    (hsync : RepSync projA projB (fun _ => ()) (fun _ => ()) hash t e) :
    let (t', lbls) := repInternList projA projB hash t items
    lbls.length = items.length ∧
    (∀ (i : Nat) (r : LabelRep), t.reps[i]? = some r → t'.reps[i]? = some r) ∧
    (∀ (k : Nat) (item : LabelRep) (lbl : Nat), items[k]? = some item → lbls[k]? = some lbl →
      ∃ rep, t'.reps[lbl]? = some rep ∧ evalRep projA projB rep = evalRep projA projB item) := by
  induction items generalizing t e with
  | nil =>
    refine ⟨rfl, fun _ _ h => h, ?_⟩
    intro k _ _ hi; simp at hi
  | cons item rest ih =>
    dsimp only [repInternList]
    have hsync_u := hsync
    rw [repSync_unit_table projA projB hash t e hsync] at hsync_u
    have h1spec := repInternOne_spec projA projB hash t item hsync_u
    have h1eq := repInternOne_equiv_eager hsync item
    dsimp only at h1spec h1eq
    have hrest := ih _ _ h1eq.2
    dsimp only at hrest
    rcases hrest with ⟨hlen, hmono, hspec⟩
    refine ⟨by simp [hlen], fun i r hi => hmono i r (h1spec.2 i r hi), ?_⟩
    intro k it lbl hit hlbl
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hit hlbl
      subst hit hlbl
      rcases h1spec.1 with ⟨rep, hrep, heval⟩
      exact ⟨rep, hmono _ rep hrep, heval⟩
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hit hlbl
      exact hspec k' it lbl hit hlbl

/-- **Canonical Partition Exactness (`repProjectAB_partition_iff`):**
    Two states `(s₁, i₁)` and `(s₂, i₂)` (either within the same side or across sides A and B)
    receive the exact same label ID from `repProjectAB` if and only if their canonical
    observable projections are equal. -/
theorem repProjectAB_partition_iff {Canon : Type} [DecidableEq Canon]
    (projA projB : Nat → Canon) (hash : Canon → Nat) (nA nB : Nat) :
    let (_, aLabels, bLabels) := repProjectAB projA projB hash nA nB
    let labelOf : DiffSide → Nat → Option Nat := fun s i =>
      match s with | .sideA => aLabels[i]? | .sideB => bLabels[i]?
    ∀ s₁ i₁ s₂ i₂,
      (match s₁ with | .sideA => i₁ < nA | .sideB => i₁ < nB) →
      (match s₂ with | .sideA => i₂ < nA | .sideB => i₂ < nB) →
      (labelOf s₁ i₁ = labelOf s₂ i₂ ↔
        evalRep projA projB (s₁, i₁) = evalRep projA projB (s₂, i₂)) := by
  dsimp only [repProjectAB]
  let aItems := (List.range nA).map (fun i => (DiffSide.sideA, i))
  let bItems := (List.range nB).map (fun i => (DiffSide.sideB, i))
  have hAeq := repInternList_equiv_aux projA projB (fun _ => ()) (fun _ => ()) hash
    aItems RepTable.empty EagerCanonTable.empty
    (repSync_empty projA projB (fun _ => ()) (fun _ => ()) hash)
  have hAspec := repInternList_labels_spec projA projB hash aItems
    RepTable.empty EagerCanonTable.empty
    (repSync_empty projA projB (fun _ => ()) (fun _ => ()) hash)
  have hBeq := repInternList_equiv_aux projA projB (fun _ => ()) (fun _ => ()) hash
    bItems _ _ hAeq.2
  have hBspec := repInternList_labels_spec projA projB hash bItems _ _ hAeq.2
  dsimp only at hAeq hAspec hBeq hBspec
  let tA := (repInternList projA projB hash RepTable.empty aItems).1
  let aLabels := (repInternList projA projB hash RepTable.empty aItems).2
  let tAB := (repInternList projA projB hash tA bItems).1
  let bLabels := (repInternList projA projB hash tA bItems).2
  have hsyncAB : RepSync projA projB (fun _ => ()) (fun _ => ()) hash tAB
      (eagerCanonInternList projA projB (fun _ => ()) (fun _ => ())
        (eagerCanonInternList projA projB (fun _ => ()) (fun _ => ())
          EagerCanonTable.empty aItems).1 bItems).1 := hBeq.2
  have hmap : ∀ s i, (match s with | .sideA => i < nA | .sideB => i < nB) →
      ∃ lbl rep,
        (match s with | .sideA => aLabels[i]? | .sideB => bLabels[i]?) = some lbl ∧
        tAB.reps[lbl]? = some rep ∧
        evalRep projA projB rep = evalRep projA projB (s, i) := by
    intro s i hi
    cases s with
    | sideA =>
      have hlenA : aLabels.length = nA := by
        have hlen := hAspec.1
        change aLabels.length = aItems.length at hlen
        simpa [aItems] using hlen
      have hget : aLabels[i]? = some aLabels[i] := List.getElem?_eq_getElem (by omega)
      have hitem : aItems[i]? = some (DiffSide.sideA, i) := by
        simp [aItems, List.getElem?_range hi]
      rcases hAspec.2.2 i (DiffSide.sideA, i) aLabels[i] hitem hget with ⟨rep, hrep, heval⟩
      exact ⟨aLabels[i], rep, hget, hBspec.2.1 _ rep hrep, heval⟩
    | sideB =>
      have hlenB : bLabels.length = nB := by
        have hlen := hBspec.1
        change bLabels.length = bItems.length at hlen
        simpa [bItems] using hlen
      have hget : bLabels[i]? = some bLabels[i] := List.getElem?_eq_getElem (by omega)
      have hitem : bItems[i]? = some (DiffSide.sideB, i) := by
        simp [bItems, List.getElem?_range hi]
      rcases hBspec.2.2 i (DiffSide.sideB, i) bLabels[i] hitem hget with ⟨rep, hrep, heval⟩
      exact ⟨bLabels[i], rep, hget, hrep, heval⟩
  intro s₁ i₁ s₂ i₂ h1 h2
  rcases hmap s₁ i₁ h1 with ⟨l₁, r₁, hl1, hr1, hev1⟩
  rcases hmap s₂ i₂ h2 with ⟨l₂, r₂, hl2, hr2, hev2⟩
  cases s₁ <;> cases s₂ <;> dsimp only at hl1 hl2 ⊢
  all_goals
    rw [hl1, hl2]
    simp only [Option.some.injEq]
    constructor
    · intro heq
      subst heq
      rw [hr1] at hr2
      cases hr2
      exact hev1.symm.trans hev2
    · intro heval
      exact hsyncAB.reps_distinct l₁ l₂ r₁ r₂ hr1 hr2 (hev1.trans (heval.trans hev2.symm))

/-- **Canonical Collision-Safety & Lazy-Rendering Witness (`repProjectAB_collision_witness`):**
    Under a maximally colliding constant-0 hash (`fun _ => 0`), side A with projections
    `[10, 20]` and side B with projections `[20, 30]` assign `[0, 1]` and `[1, 2]` (matching
    eager projection), keep colliding distinct values separate via representative comparison,
    and lazily render exact predicates for every label ID. -/
theorem repProjectAB_collision_witness :
    let projA : Nat → Nat := fun i => if i = 0 then 10 else 20
    let projB : Nat → Nat := fun i => if i = 0 then 20 else 30
    let fmtA : Nat → String := fun i => if i = 0 then "x == 10" else "x == 20"
    let fmtB : Nat → String := fun i => if i = 0 then "x == 20" else "x == 30"
    let constHash : Nat → Nat := fun _ => 0
    let (tAB, aR, bR) := repProjectAB projA projB constHash 2 2
    aR = [0, 1] ∧
    bR = [1, 2] ∧
    repRenderPredicate fmtA fmtB tAB 0 = some "x == 10" ∧
    repRenderPredicate fmtA fmtB tAB 1 = some "x == 20" ∧
    repRenderPredicate fmtA fmtB tAB 2 = some "x == 30" := by
  decide

end TypedTLA
