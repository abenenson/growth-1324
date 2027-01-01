module

public import Growth1324.Forest.Cuts.Path

@[expose] public section

/-!
# From partial traces to paths of prefix words

Use `mem_B` on raw tracks and `largest` to select a count profile.
Rows 1 through D have counts `pad s i`. The two exterior rows have zero counts.
Edge i runs from `P y i` to `P y (i+1)` with shuffle `W y i`.

`encode_valid` gives all the edge tests, endpoint data and ranks.
`encode_edges_injective` applies to the ordered triples themselves.
`decode_encode` recovers the tracks. `Valid.cut` separates a triple
from a componentwise concatenation, including at zero lengths.
-/
namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {D t i : Nat} {s : Profile D} {y : Path D}

/-- Number of occurrences of sign x satisfying a predicate on their row positions. -/
noncomputable def occurrences (w : Bits) (x : Bool) (p : Nat → Prop) : Nat := by
  classical
  exact ((List.range (w.count x)).filter fun k => decide (∃ i, Occ w x k i ∧ p i)).length

theorem occurrences_eq (w : Bits) (x : Bool) (p : Nat → Prop) (f : Mark → Bool)
    (spec : ∀ i a, w[i]? = some x → Label w x i a → (f a = true ↔ p i)) :
    ((marks x w).filter f).length = occurrences w x p := by
  classical
  rw [marks, List.filter_map, List.length_map, occurrences]
  apply congrArg List.length
  apply List.filter_congr
  intro k hk
  obtain ⟨i, hi⟩ := occ_exists (List.mem_range.mp hk)
  apply Bool.eq_iff_iff.mpr
  rw [Function.comp_apply, decide_eq_true_eq,
    spec i _ (occ_iff.mp hi).1 ((exists_label w x k).choose_spec i hi)]
  exact ⟨fun a => ⟨i, hi, a⟩, fun ⟨_, h, a⟩ => occ_unique h hi ▸ a⟩

theorem count_free (l : Marks) : l.count none = (l.filter Option.isNone).length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [ih]

theorem counts_exact (w : Bits) :
    counts w = ⟨occurrences w true (fun i => ∃ j, Pair w i j),
      occurrences w false (UnmatchedClose w), occurrences w true (UnmatchedOpen w)⟩ := by
  unfold counts clean
  rw [count_free, count_free]
  congr 1
  · apply occurrences_eq
    intro i a _ h
    cases a with
    | none => exact iff_of_false (by decide) h
    | some v =>
      obtain ⟨j,p,_⟩ := h
      exact iff_of_true rfl ⟨j,p⟩
  · apply occurrences_eq
    intro i a e h
    cases a with
    | none => exact iff_of_true rfl ⟨e,h⟩
    | some v =>
      obtain ⟨j,p,_⟩ := h
      exact iff_of_false (by simp) fun u => u.2 ⟨j,p⟩
  · apply occurrences_eq
    intro i a e h
    cases a with
    | none => exact iff_of_true rfl ⟨e,h⟩
    | some v =>
      obtain ⟨j,p,_⟩ := h
      exact iff_of_false (by simp) fun u => u.2 ⟨j,p⟩

def barCount (s : Profile D) (i : Nat) := (pad s i).o + (pad s (i+1)).c
def pLen (s : Profile D) (i : Nat) := 2*(pad s i).f + barCount s i
def wLen (s : Profile D) (i : Nat) := (pad s i).f + barCount s i + (pad s (i+1)).f

structure Vertex (s : Profile D) (y : Path D) (i : Nat) : Prop where
  nonnegative : Prefix (P y i)
  matched : ∀ j, ¬ UnmatchedClose (P y i) j
  profile : counts (P y i) = ⟨(pad s i).f, 0, barCount s i⟩
  length : (P y i).length = pLen s i
  opens : (P y i).count true = (pad s i).f + barCount s i
  closes : (P y i).count false = (pad s i).f

structure Valid (s : Profile D) (y : Path D) : Prop where
  start : P y 0 = List.replicate (pad s 1).c true
  finish : P y (D+1) = []
  vertex : ∀ i ≤ D+1, Vertex s y i
  test : ∀ i ≤ D, PartialTest (triple y i)
  length : ∀ i ≤ D, (W y i).length = wLen s i
  xs : ∀ i ≤ D, (W y i).count true = (pad s i).f + barCount s i
  ys : ∀ i ≤ D, (W y i).count false = (pad s (i+1)).f

theorem vertex_of_counts (h : counts (P y i) = ⟨(pad s i).f, 0, barCount s i⟩)
    (a : Prefix (P y i)) (b : ∀ j, ¬ UnmatchedClose (P y i) j) : Vertex s y i := by
  obtain ⟨o, c, l⟩ := count_spec (P y i)
  rw [h] at o c l
  exact ⟨a, b, h, by simpa [Counts.weight, pLen] using l, o, c⟩

theorem Encodes.vertex {T : Tracks D} (h : Encodes T y) (e : profile T = s)
    (hi : i ≤ D+1) : Vertex s y i := by
  by_cases a : i ≤ D
  · have g := h i a
    apply vertex_of_counts _ g.prefix.1 g.prefix.2
    simpa only [source, cell_counts e, barCount] using g.profile
  · rw [show i = D+1 by omega]
    apply vertex_of_counts
    · simp [barCount, pad, show ¬ D+1 < D by omega]
    · rw [P_end]
      exact prefix_of_plain (by simp)
    · rw [P_end]
      intro j u
      have := u.1
      simp at this

theorem Encodes.valid {T : Tracks D} (h : Encodes T y) (e : profile T = s) :
    Valid s y := by
  have v := fun i (hi : i ≤ D+1) => h.vertex e hi
  refine ⟨?_, P_end _, v, fun _ hi => h.test hi, ?_, ?_, ?_⟩
  · have a := v 0 (Nat.zero_le _)
    have l : (P y 0).length = (pad s 1).c := by
      rw [a.length, pLen, barCount]
      simp [pad]
    have z : (P y 0).count false = 0 := a.closes
    rw [← l]
    apply List.eq_replicate_of_mem
    intro x hx
    cases x
    · have := List.count_pos_iff.mpr hx
      omega
    · rfl
  · intro i hi
    simpa only [source, cell_counts e, wLen, barCount] using (h i hi).lengths.2
  · intro i hi
    exact (h.test hi).1.1.symm.trans (v i (by omega)).opens
  · intro i hi
    exact (h.test hi).1.2.symm.trans (v (i+1) (by omega)).closes

/-- Every trace in the fiber of total t and profile s encodes a valid path for s. -/
theorem encode_valid (T : ↥(fiber t s)) : Valid s (encode T) :=
  (encode_spec T).valid (mem_fiber.mp T.property).2

theorem Valid.agreement (h : Valid s y) (hi : i ≤ D) : Bundle.Agree (triple y i) :=
  (h.test i hi).1

theorem Valid.align (h : Valid s y) (hi : i ≤ D) {x : Bool} {j : Nat}
    (a : (W y i)[j]? = some x) : ∃! k, Aligned (triple y i) x j k :=
  (h.agreement hi).align a

def appendTriple (a b : Triple) : Triple :=
  ⟨a.first ++ b.first, a.second ++ b.second, a.shuffle ++ b.shuffle⟩

def cutTriple (s : Profile D) (i : Nat) (z : Triple) : Triple × Triple :=
  (⟨z.first.take (pLen s i), z.second.take (pLen s (i+1)), z.shuffle.take (wLen s i)⟩,
   ⟨z.first.drop (pLen s i), z.second.drop (pLen s (i+1)), z.shuffle.drop (wLen s i)⟩)

theorem Valid.cut (h : Valid s y) (hi : i ≤ D) (r : Triple) :
    cutTriple s i (appendTriple (triple y i) r) = (triple y i, r) := by
  cases r
  simp only [cutTriple, appendTriple, triple, ← (h.vertex i (by omega)).length,
    ← (h.vertex (i+1) (by omega)).length, ← h.length i hi, List.take_left, List.drop_left]

theorem encode_zero (T : ↥(fiber 0 s)) (hi : i ≤ D) :
    triple (encode T) i = ⟨[],[],[]⟩ := by
  have a := (mem_fiber.mp T.property).1
  rw [B_zero, Finset.mem_singleton] at a
  have e (j : Nat) : cell T.val j = [] := by rw [a]; cases j <;> simp [cell, raw]
  have l (j : Nat) (hj : j ≤ D) :
      P (encode T) j = [] ∧ W (encode T) j = [] := by
    simpa [source, e] using (encode_spec T j hj).lengths
  have b : P (encode T) (i+1) = [] := by
    by_cases g : i+1 ≤ D
    · exact (l _ g).1
    · rw [show i = D by omega, P_end]
  rw [triple, (l i hi).1, (l i hi).2, b]

end Growth1324.Forest.Cuts
