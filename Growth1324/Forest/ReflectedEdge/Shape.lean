module

public import Growth1324.Forest.ReflectedEdge.Reflection
public import Growth1324.Forest.Entropy

@[expose] public section

/-! A suffix of independently chosen edges. The first row includes the cell
at the lower endpoint, while the second still lacks that cell. -/
noncomputable section
namespace Growth1324.Forest.ReflectedEdge
open Trace Bundle Cuts Finset
variable {D t i : Nat} {s : Profile D} {a b c d : Triple}

abbrev Sample (t : Nat) (s : Profile D) := ↥(fiber t s)

def vertex (i : Nat) (x : Sample t s) := P (encode x) i
def edge (i : Nat) (x : Sample t s) := triple (encode x) i

theorem total_length (s : Profile D) :
    ∑ k ∈ range (D+1), pLen s k = weight s := by
  have c : ∑ k ∈ range (D+1), (pad s (k+1)).c = ∑ k ∈ range (D+1), (pad s k).c := by
    rw [sum_range_succ, sum_range_succ' (fun k => (pad s k).c)]
    simp [pad]
  have eq : ∑ k ∈ range (D+1), pLen s k = ∑ k ∈ range (D+1), (pad s k).weight := by
    simp only [pLen, barCount, Counts.weight, sum_add_distrib, c]
    omega
  rw [eq, sum_range_succ', Finset.sum_range]
  simp [weight, pad, Counts.weight, sum_add_distrib]

theorem vertex_balance (x : Sample t s) (hi : i ≤ D+1) :
    balance (vertex i x) = barCount s i := by
  have h := (encode_valid x).vertex _ hi
  rw [vertex, balance, h.opens, h.closes]
  omega

structure Shape (s : Profile D) (i : Nat) (z : Triple) : Prop where
  first : Prefix z.first
  second : Prefix z.second
  test : PartialTest z
  sep : Separated z
  len : z.first.length + ∑ k ∈ range i, pLen s k = weight s
  offset : z.second.length + pLen s i = z.first.length
  bal : balance z.first + ∑ k ∈ range i, (barCount s k : ℤ) =
    ∑ k ∈ range (D+1), (barCount s k : ℤ)
  gap : balance z.second + barCount s i = balance z.first

def emptyTriple : Triple := ⟨[], [], []⟩

theorem empty_shape (s : Profile D) : Shape s (D+1) emptyTriple := by
  have e : Prefix [] := by simp [Prefix, height, balance]
  have no (x : Bool) (r k : Nat) (h : Aligned emptyTriple x r k) : False := by
    have := (aligned_bounds h).1
    simp [emptyTriple] at this
  refine ⟨e, e, ⟨⟨rfl, rfl⟩, fun _ _ _ _ _ h => (no _ _ _ h).elim⟩,
    fun _ _ _ _ h => (no _ _ _ h).elim, ?_, ?_, ?_, ?_⟩
  · simp [emptyTriple, total_length]
  · simp [emptyTriple, pLen, barCount, pad, show ¬ D+1 < D by omega]
  · simp [emptyTriple, balance]
  · simp [emptyTriple, barCount, pad, show ¬ D+1 < D by omega]

theorem Shape.step (h : Shape s (i+1) a) (hi : i ≤ D) (x : Sample t s) :
    Shape s i (appendTriple a (edge i x)) := by
  have v := (encode_valid x).vertex i (by omega)
  have u := (encode_valid x).vertex (i+1) (by omega)
  have ok := (encode_valid x).test i hi
  have bi : balance (edge i x).first = barCount s i := vertex_balance x (by omega)
  have bj : balance (edge i x).second = barCount s (i+1) := vertex_balance x (by omega)
  have li : (edge i x).first.length = pLen s i := v.length
  have lj : (edge i x).second.length = pLen s (i+1) := u.length
  have len := h.len
  have bal := h.bal
  rw [sum_range_succ] at len bal
  have off := h.offset
  have gap := h.gap
  refine ⟨prefix_append h.first v.nonnegative, prefix_append h.second u.nonnegative,
    test_append h.test ok u.nonnegative, separated_append h.test.1 ok.1 h.sep v.nonnegative
      (by omega), ?_, ?_, ?_, ?_⟩
  · simp only [appendTriple, List.length_append, li]
    omega
  · simp only [appendTriple, List.length_append, li, lj]
    omega
  · simp only [appendTriple, balance_append, bi]
    omega
  · simp only [appendTriple, balance_append, bi, bj]
    omega

def initial (s : Profile D) := List.replicate (pad s 1).c true
def cap (s : Profile D) : Triple := ⟨[], initial s, []⟩

theorem vertex_zero (x : Sample t s) : vertex 0 x = initial s := (encode_valid x).start

structure Half (t : Nat) (n : ℤ) (z : Triple) : Prop where
  first : Prefix z.first
  second : Prefix z.second
  test : PartialTest z
  sep : Separated z
  leftLen : z.first.length = t
  rightLen : z.second.length = t
  leftBal : balance z.first = n
  rightBal : balance z.second = n

theorem Shape.finish (h : Shape s 0 a) (x : Sample t s) :
    Half t (∑ k ∈ range (D+1), (barCount s k : ℤ)) (appendTriple a (cap s)) := by
  have v := (encode_valid x).vertex 0 (by omega)
  have eq : (cap s).second = P (encode x) 0 := (encode_valid x).start.symm
  have p : Prefix (cap s).second := eq.symm ▸ v.nonnegative
  have bl : balance (cap s).second = barCount s 0 := by
    rw [eq]
    exact vertex_balance x (by omega)
  have ok : PartialTest (cap s) := by
    apply no_left
    · exact ⟨rfl, by rw [eq]; exact v.closes⟩
    · rfl
  have len := h.len
  have bal := h.bal
  simp only [range_zero, sum_empty, add_zero, fiber_weight x.property] at len bal
  refine ⟨by simpa [appendTriple, cap] using h.first, prefix_append h.second p,
    test_append h.test ok p, separated_append h.test.1 ok.1 h.sep
      (by simp [cap, Prefix, height, balance]) (by rw [bl, h.gap]), ?_, ?_, ?_, ?_⟩
  · simpa [appendTriple, cap] using len
  · simp only [appendTriple, List.length_append, eq, v.length, h.offset, len]
  · simpa [appendTriple, cap] using bal
  · simp only [appendTriple, balance_append, bl, h.gap, bal]

theorem Half.shuffle {n : ℤ} (h : Half t n a) : a.shuffle.length = t := by
  have l := h.leftLen
  have r := h.rightLen
  have u := h.leftBal
  have v := h.rightBal
  rw [binary_length] at l r
  unfold balance at u v
  rw [binary_length, ← h.test.1.1, ← h.test.1.2]
  omega

def LegalPair (t : Nat) (z : Triple) : Prop :=
  Complete z ∧ ¬ Crossing z ∧ z.first.count true = t ∧ z.second.count true = t

theorem legal_glue {n : ℤ} (ha : Half t n a) (hb : Half t n b) :
    LegalPair t (glue a b) := by
  have c : Complete (glue a b) :=
    ⟨agree_append ha.test.1 (agree_flip hb.test.1),
     balanced_glue ha.first hb.second (ha.leftBal.trans hb.rightBal.symm),
     balanced_glue ha.second hb.first (ha.rightBal.trans hb.leftBal.symm)⟩
  have cnt (w : Bits) (h : Balanced w) (l : w.length = t+t) : w.count true = t := by
    rw [binary_length, ← h.1] at l
    omega
  exact ⟨c, no_cross ha.test hb.test ha.sep hb.sep c,
    cnt _ c.2.1 (by simp [glue, appendTriple, flip, mirror_length, ha.leftLen, hb.rightLen]),
    cnt _ c.2.2 (by simp [glue, appendTriple, flip, mirror_length, ha.rightLen, hb.leftLen])⟩

theorem split_words {l r u v : Bits} (h : l.length = u.length) :
    l ++ r = u ++ v ↔ l = u ∧ r = v := by
  constructor
  · intro eq
    have ht := congrArg (List.take l.length) eq
    have hd := congrArg (List.drop l.length) eq
    simp only [List.take_left, List.drop_left] at ht hd
    rw [h, List.take_left] at ht
    rw [h, List.drop_left] at hd
    exact ⟨ht, hd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem split_triples (f : a.first.length = c.first.length) (g : a.second.length = c.second.length)
    (h : a.shuffle.length = c.shuffle.length) :
    appendTriple a b = appendTriple c d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    obtain ⟨u, v⟩ := (split_words f).mp (congrArg Triple.first e)
    obtain ⟨w, x⟩ := (split_words g).mp (congrArg Triple.second e)
    obtain ⟨y, z⟩ := (split_words h).mp (congrArg Triple.shuffle e)
    cases a; cases b; cases c; cases d
    simp_all only [and_self]
  · rintro ⟨rfl, rfl⟩
    rfl

theorem Shape.fixed (h : Shape s i a) (g : Shape s i b) :
    a.first.length = b.first.length ∧ a.second.length = b.second.length ∧
      a.shuffle.length = b.shuffle.length := by
  have u := h.len
  have v := g.len
  have x := h.offset
  have y := g.offset
  have r := h.bal
  have q := g.bal
  have o := h.gap
  have p := g.gap
  refine ⟨by omega, by omega, ?_⟩
  rw [binary_length, ← h.test.1.1, ← h.test.1.2, binary_length b.shuffle, ← g.test.1.1,
    ← g.test.1.2]
  unfold balance at r q o p
  have := binary_length a.first
  have := binary_length b.first
  have := binary_length a.second
  have := binary_length b.second
  omega

theorem glue_eq {n : ℤ} (h : Half t n a) (g : Half t n c) :
    glue a b = glue c d ↔ a = c ∧ b = d := by
  have inj : Function.Injective flip := by
    have m (z : Triple) : flip (flip z) = z := by simp [flip, mirror_mirror]
    exact Function.LeftInverse.injective (show Function.LeftInverse flip flip from m)
  rw [glue, glue, split_triples (h.leftLen.trans g.leftLen.symm)
    (h.rightLen.trans g.rightLen.symm) (h.shuffle.trans g.shuffle.symm), inj.eq_iff]

end Growth1324.Forest.ReflectedEdge
