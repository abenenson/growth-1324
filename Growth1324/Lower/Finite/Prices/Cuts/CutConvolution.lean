module

public import Growth1324.Lower.JoiningCell.Expansion.RootSplitting
public import Growth1324.Lower.Finite.Prices.Packing.PackedProducts
public import Growth1324.Lower.Finite.Prices.Cuts.CutTest

/-! # Convolution at a cut of the second profile

At gap v, the suffix on the right indexes an entire vector of increments.
The clipped left interval indexes an entire vector of totals in reverse order.
Both are independent of the rest of the second profile. Mask the two self terms
before reading the table so neither can create a circular dependency.
-/
@[expose] public section
namespace Domino.Checker.Direct.Convolution
open Finset

variable {B n : ℕ} {x y : Block} {t : Box} {p : ℕ → ℕ} {f : ℕ → Option Box}

private theorem loaded {tBlock : Block} (h : load B p f n = some tBlock) :
    ∃ a : ℕ → Box, (∀ i < n, f i = some (a i)) ∧
      tBlock.lo = ∑ i ∈ range n, (a i).lo * B ^ p i ∧
      tBlock.hi = ∑ i ∈ range n, (a i).hi * B ^ p i ∧
      tBlock.mass = ∑ i ∈ range n, (a i).hi := by
  induction n generalizing tBlock with
  | zero =>
    simp [load] at h
    subst tBlock
    exact ⟨fun _ ↦ ⟨0,0⟩, by simp⟩
  | succ n ih =>
    simp only [load, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨u,hu,v,hv,rfl⟩ := h
    obtain ⟨a,ha,hl,hh,hm⟩ := ih hu
    let d := fun i ↦ if i = n then v else a i
    have eq (g : ℕ → Box → ℕ) :
        ∑ i ∈ range (n+1), g i (d i) = (∑ i ∈ range n, g i (a i)) + g n v := by
      rw [sum_range_succ, show d n = v by simp [d]]
      exact congrArg (· + g n v) (sum_congr rfl fun i hi ↦ by
        rw [show d i = a i from ite_eq_right (mem_range.mp hi).ne])
    refine ⟨d, ?_, ?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
      · simpa [d] using hv
      simpa [d,h'.ne] using ha i h'
    · simp only [eq (fun i b ↦ b.lo * B ^ p i), eq (fun i b ↦ b.hi * B ^ p i),
        eq (fun _ b ↦ b.hi), hl, hh, hm, and_self]

private theorem middle {u v : ℕ → ℕ}
    (cap : (∑ i ∈ range n, u i) * (∑ i ∈ range n, v i) < B) :
    Packed.digit B n ((∑ i ∈ range n, u i * B ^ i) *
      (∑ j ∈ range n, v j * B ^ (n-j))) = ∑ i ∈ range n, u i * v i := by
  rw [Packed.digit_product _ _ _ (fun i ↦ i) _ (fun j ↦ n-j) _ cap]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_eq_single_of_mem i hi]
  · rw [ite_eq_left (by have := mem_range.mp hi; omega)]
  intro j hj ne
  have := mem_range.mp hj
  exact ite_eq_right (by omega)

/-- For vectors of valid enclosures the mass test rules out carries in both products. -/
theorem contract_sound {g : ℕ → Option Box} {r s : ℕ → ℝ}
    (hx : load B (fun i ↦ i) f n = some x)
    (hy : load B (fun j ↦ n-j) g n = some y)
    (hf : ∀ i < n, ∀ z, f i = some z → z.Holds (r i))
    (hg : ∀ i < n, ∀ z, g i = some z → z.Holds (s i))
    (ht : contract B n x y = some t) :
    t.Holds (∑ i ∈ range n, r i * s i) := by
  obtain ⟨a,ha,al,ah,am⟩ := loaded hx
  obtain ⟨b,hb,bl,bh,bm⟩ := loaded hy
  have qa (i : ℕ) (hi : i < n) := hf i hi _ (ha i hi)
  have qb (i : ℕ) (hi : i < n) := hg i hi _ (hb i hi)
  unfold contract at ht
  split at ht
  · rename_i cap
    rw [am,bm] at cap
    have low : (∑ i ∈ range n, (a i).lo) * (∑ i ∈ range n, (b i).lo) < B := by
      refine lt_of_le_of_lt (Nat.mul_le_mul (sum_le_sum ?_) (sum_le_sum ?_)) cap
      · intro i hi
        exact Nat.cast_le (α := ℝ) |>.mp
          ((qa i (mem_range.mp hi)).1.trans (qa i (mem_range.mp hi)).2)
      · intro i hi
        exact Nat.cast_le (α := ℝ) |>.mp
          ((qb i (mem_range.mp hi)).1.trans (qb i (mem_range.mp hi)).2)
    have h (i : ℕ) (hi : i ∈ range n) :=
      (qa i (mem_range.mp hi)).mul (qb i (mem_range.mp hi))
    cases ht
    simp only [Box.Holds,al,ah,bl,bh,middle low,middle cap,Nat.cast_sum]
    exact ⟨sum_le_sum fun i hi ↦ (h i hi).1, sum_le_sum fun i hi ↦ (h i hi).2⟩
  contradiction

variable {db : Cache} {w : Values} {h : Params} {r : ℝ} {a b : Code} {v : ℕ}

/-- For two interior cuts, equality of both keys suffices for reuse even between profiles. -/
theorem reuse {c : Code} {u : ℕ} (hv : 0 < v) (hv' : v < b.length)
    (hu : 0 < u) (hu' : u < c.length) (eq : keys b v = keys c u) :
    cut B db a (keys b v) (v == 0) (v == b.length) =
      cut B db a (keys c u) (u == 0) (u == c.length) := by
  rw [eq, beq_eq_false_iff_ne.mpr hv.ne', beq_eq_false_iff_ne.mpr hu.ne',
    beq_eq_false_iff_ne.mpr hv'.ne, beq_eq_false_iff_ne.mpr hu'.ne]

/-- One checked convolution encloses the inner sum in the root recurrence. -/
theorem cut_sound (safe : Safe w db) (law : Recurrence w h.g r)
    (hc : cut B db a (keys b v) (v == 0) (v == b.length) = some t) :
    t.Holds (∑ i ∈ range (a.length+1), w.product a b i v) := by
  let z := a.length - width a a.length
  let X (i : ℕ) := if v == 0 && i == a.length then (0:ℝ)
    else w.last (a.take i) (part b v b.length)
  let Y (i : ℕ) := if z == 0 && i == 0 && v == b.length then (0:ℝ)
    else w.total (part a (max i z) a.length) (part b (v-width b v) v)
  have eq (i : ℕ) : w.product a b i v = X i * Y i := by
    change (if (i == a.length && v == 0) || (z == 0 && i == 0 && v == b.length)
      then (0:ℝ) else _) = _
    simp only [X,Y,Bool.or_eq_true,Bool.and_eq_true]
    split_ifs <;> simp_all only [zero_mul,mul_zero,and_comm] <;> tauto
  simp only [eq]
  simp only [cut,keys,bind,Option.bind_eq_some_iff] at hc
  obtain ⟨l,hl,u,hu,ht⟩ := hc
  unfold increments at hl
  unfold totals at hu
  refine contract_sound hl hu (r := X) (s := Y) ?_ ?_ ht
  · intro i _ d he
    unfold X
    split at he
    · cases he
      simp_all only [Box.Holds,ite_true,Nat.cast_zero,le_refl,and_self]
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨e,hr,hd⟩ := Option.map_eq_some_iff.mp he
      rw [← hd]
      exact (safe.read_ok law hr).2
  · intro i _ d he
    unfold Y
    dsimp only [z]
    split at he
    · cases he
      simp_all only [Box.Holds,ite_true,Nat.cast_zero,le_refl,and_self]
    · rename_i no
      rw [ite_eq_right no]
      obtain ⟨e,hr,hd⟩ := Option.map_eq_some_iff.mp he
      rw [← hd]
      exact (safe.read_ok law hr).1

private theorem across_sound (safe : Safe w db) (law : Recurrence w h.g r)
    (hc : across B db a b n = some t) :
    t.Holds (∑ v ∈ range n, ∑ i ∈ range (a.length+1), w.product a b i v) := by
  induction n generalizing t with
  | zero =>
    simp [across] at hc
    subst t
    simp [Box.Holds]
  | succ n ih =>
    simp only [across,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at hc
    obtain ⟨l,hl,u,hu,rfl⟩ := hc
    rw [sum_range_succ]
    exact (ih hl).add (cut_sound safe law hu)

private theorem build_sound {e : Entry} (safe : Safe w db) (law : Recurrence w h.g r)
    (hr : h.Valid r) (ne : a ≠ []) (he : build B h db a b = some e) :
    e.Holds w a b := by
  simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨x,hx,t,ht,rfl⟩ := he
  have hp := (safe.read_ok law hx).1
  have hu := across_sound safe law ht
  rw [sum_comm] at hu
  have hd := hr.den (width a a.length == a.length)
  rw [Entry.Holds,law.accum a b ne,law.diff a b ne]
  suffices ∀ z : Box, z = (if width a a.length == a.length then
      t.add (x.total.mul h.root) else t) →
      (z.quot (h.den (width a a.length == a.length))).Holds (w.step h.g r a b) by
    exact ⟨hp.add (this _ rfl),this _ rfl⟩
  rintro _ rfl
  rw [Values.step_as_sum]
  refine Box.Holds.quot ?_ hd.1 hd.2
  split
  · exact hu.add (hp.mul hr.holds)
  exact hu

private theorem checked {band : Band} {e : Entry} (ok : verify B h db band = true)
    (he : (b,e) ∈ band.2) :
    build B h (below db (band.1.length+b.length)) band.1 b = some e := by
  have hi := List.all_eq_true.mp ok (b,e) he
  dsimp only at hi
  split at hi
  · contradiction
  · rename_i u hu
    simp only [Bool.and_eq_true,beq_iff_eq] at hi
    rw [hu]
    congr 1
    rcases u with ⟨⟨_,_⟩,⟨_,_⟩⟩
    rcases e with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp_all only [and_assoc]

/-- Given the recurrence and valid parameters, every successful read from a checked table is a real enclosure. -/
theorem table_sound {rs : List Band} (law : Recurrence w h.g r) (hr : h.Valid r)
    (ok : rs.all (verify B h (lookup h rs)) = true) : Safe w (lookup h rs) := by
  intro a b e he
  induction m : a.length + b.length using Nat.strong_induction_on generalizing a b e with
  | ind m ih =>
    by_cases ha : a = []
    · subst a
      simp [lookup,start] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [Entry.Holds,law.null,law.init]
      exact ⟨hr.holds,hr.holds⟩
    simp [lookup,ha,Option.bind_eq_some_iff] at he
    obtain ⟨p,row,hb,q,ht⟩ := he
    have ha' : p = a := by simpa using List.find?_some hb
    have hb' : q = b := by simpa using List.find?_some ht
    subst p q
    have hv := List.all_eq_true.mp ok (a,row) (List.mem_of_find?_eq_some hb)
    have step := checked hv (b := b) (e := e) (List.mem_of_find?_eq_some ht)
    apply build_sound _ law hr ha step
    intro x y u hx
    unfold below at hx
    split at hx
    · rename_i hlt
      exact ih _ (hlt.trans_eq m) hx rfl
    contradiction

end Domino.Checker.Direct.Convolution
