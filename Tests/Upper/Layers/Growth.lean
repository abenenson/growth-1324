import Growth1324.Upper.Layers.CommonAnchors
import Growth1324.Upper.Layers.LayerBound

open StanleyWilf Walk Charge RootBinding RootCut
open scoped Classical
noncomputable section
namespace WalkTests

def two := leaf.join leaf

theorem noFour {s : List Bool} (a : s.count false = 1) (f u : Forest) :
    ¬ SourceOrder.Four f.mirror.path u.mirror.path s := by
  rintro ⟨p,l,b,r,q,h,_⟩
  rw [h] at a
  simp at a
  omega

def early : Fiber two leaf := by
  exact ⟨⟨⟨two,leaf,[false,true,true],(GapOrder.byVertices _ _ _).mpr
    ⟨rfl,rfl,.inr rfl⟩,noFour rfl _ _⟩,rfl⟩,rfl⟩

def late : Fiber two leaf := by
  exact ⟨⟨⟨two,leaf,[true,false,true],(GapOrder.byVertices _ _ _).mpr
    ⟨rfl,rfl,.inr rfl⟩,noFour rfl _ _⟩,rfl⟩,rfl⟩

theorem repeated : 1 < Charge.multiplicity two leaf := by
  let _ := finiteFiber two leaf
  let _ : Fintype (Fiber two leaf) := Fintype.ofFinite _
  rw [Charge.multiplicity,Nat.card_eq_fintype_card]
  apply Fintype.one_lt_card_iff_nontrivial.mpr
  refine ⟨early,late,fun h => ?_⟩
  have e : [false,true,true] = [true,false,true] :=
    congrArg (fun a : Fiber two leaf => a.val.val.mask) h
  contradiction

theorem occurrences : [early.val.val] ∈ chains 1 1 two ∧ [late.val.val] ∈ chains 1 1 two ∧
    [early.val.val] ≠ [late.val.val] := by
  refine ⟨of_linked ⟨rfl,Nat.zero_lt_one,trivial⟩ le_rfl le_rfl,
    of_linked ⟨rfl,Nat.zero_lt_one,trivial⟩ le_rfl le_rfl,?_⟩
  intro h
  have e : [false,true,true] = [true,false,true] :=
    congrArg SourceOrder.Source.mask (List.cons.inj h).1
  contradiction

theorem backwards (s : Fiber leaf two) : s.val.val.mask = [false,false,true] := by
  obtain ⟨a,b⟩ := dimensions s
  change s.val.val.mask.count true = 1 at a
  change s.val.val.mask.count false = 2 at b
  rcases (GapOrder.byVertices _ _ _ |>.mp s.val.val.order).2.2 with e|e
  · simp [e] at a
  obtain ⟨p,h⟩ := List.getLast?_eq_some_iff.mp e
  rw [h] at a b ⊢
  simp at a b
  have c := List.replicate_count_eq_of_count_eq_length
    (show p.count false = p.length by rw [maskLength,a,zero_add])
  rw [b] at c
  rw [← c]
  rfl

theorem wrongDirection : Charge.multiplicity leaf two < Charge.multiplicity two leaf := by
  let _ := finiteFiber leaf two
  let _ : Fintype (Fiber leaf two) := Fintype.ofFinite _
  refine lt_of_le_of_lt ?_ repeated
  rw [Charge.multiplicity,Nat.card_eq_fintype_card]
  apply Fintype.card_le_one_iff_subsingleton.mpr
  exact ⟨fun s t => determined ((backwards s).trans (backwards t).symm)⟩

theorem wrongStart : [early.val.val] ∉ chains 1 1 leaf := by
  rw [chains,branch_mem,edge_mem]
  exact fun h => (show two ≠ leaf by decide) h.1.1

theorem cannotContinue (N m : ℕ) :
    [(emptyOutput leaf).val.val] ∉ chains N (m+1) leaf := by
  rw [chains,branch_mem,edge_mem]
  exact fun h => (lt_irrefl 0) h.1.2.1

theorem missingEmpty (z : ℝ) (N : ℕ) (f : Forest) :
    op z N (fun _ => 1) f <
      ∑ u ∈ insert Forest.nil (outputs N), (Charge.multiplicity f u : ℝ) *
        (z ^ vertices u * 1) := by
  rw [splitEmpty z N (fun _ => 1)]
  exact lt_add_of_pos_left _ zero_lt_one

theorem zeroCut (z : ℝ) (m : ℕ) (f : Forest) : total z 0 m f = 1 := by
  have h : outputs 0 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro u t
    obtain ⟨l,r⟩ := (Walk.mem _ _).mp t
    exact l.not_ge r
  cases m <;> simp [Walk.total,op,h]

theorem lostInitial (z : ℝ) (hz : 0 < z) (N : ℕ) :
    (∑ l ∈ chains N 0 leaf, z ^ lengthOf l) = z ∧
    (∑ l ∈ chains N 0 leaf, z ^ lengthOf l) ≠ 0 := by
  simp [chains,lengthOf,weight,hz.ne']

theorem zeroAlpha : ¬ ∃ D : Input, D.α = 0 := by
  rintro ⟨D,h⟩
  exact D.ha.ne' h

theorem endpoint (y : ℚ) : x 1 y = 0 := by
  simp [x]

theorem wrongScale (D : Input) (h : D.α < 1) :
    normPrice D.α D.H leaf ≠ (D.α : ℝ) ∧ normPrice D.α D.H leaf ≠ 1 := by
  rw [Walk.initial]
  have u : (D.α : ℝ) < 1 := by exact_mod_cast h
  have v := (one_lt_div₀ (Rat.cast_pos.mpr D.ha)).mpr u
  exact ⟨(u.trans v).ne',v.ne'⟩

def asym := (Forest.node leaf .nil).join leaf
def top := Forest.node asym .nil
def tag (w : Graph.Word) : ℚ := if w = bits (key asym) then 2 else 1

theorem mirror : V tag top = 1 ∧ RootStep.price (rate (height tag)) top = 2 := by
  have hp : Prices (height tag) := by
    intro w _
    apply Rat.cast_pos.mpr
    unfold tag
    split <;> norm_num
  have hs := priceShort (height tag) (goodKey hp)
  have diff : bits (key asym.mirror) ≠ bits (key asym) := by decide
  rw [V,RootStep.telescope _ _ hs top.mirror (by decide),
    RootStep.telescope _ _ hs top (by decide)]
  change height tag (key asym.mirror) * 1 = 1 ∧ height tag (key asym) * 1 = 2
  simp [height,tag,diff]

theorem reversedMask : ¬ Weave [false,true] [0] [1] ([0,1] : List ℕ) := by
  intro h
  cases h

theorem twoPoint : ∃ l, Layout leaf l ([1,0] : List ℕ) [0,1] ∧
    ¬ Layout leaf l [0,1] [0,1] := by
  let a : Edge := ⟨leaf,leaf,[false,true],(GapOrder.byVertices _ _ _).mpr
    ⟨rfl,rfl,.inr rfl⟩,noFour rfl _ _⟩
  have tr (i : ℕ) : Tracks leaf.mirror [i] [i] := Tracks.node i .nil .nil
  have h : Layout leaf [a] [1,0] [0,1] := by
    rw [Layout]
    refine ⟨rfl,Nat.zero_lt_one,[0],[0],[1],[1,0],[1],[],tr 0,?_,rfl,rfl,?_⟩
    · exact Weave.second 1 (.first 0 .nil)
    exact tr 1
  exact ⟨[a],h,fun t => (show ([1,0] : List ℕ) ≠ [0,1] by decide)
    ((layout_unique h t).mpr rfl)⟩

theorem normalizedClient (D : Input) (N : ℕ) (f : Forest) :
    1 + (∑ u ∈ outputs N, (Charge.multiplicity f u : ℝ) *
      (((D.α : ℝ) * (1-D.α) * D.y)^vertices u *
        (RootStep.price (rate (height D.H)) u.mirror / (D.α : ℝ)^vertices u))) ≤
      RootStep.price (rate (height D.H)) f.mirror / (D.α : ℝ)^vertices f := by
  exact supersolution D N f

theorem seriesClient (D : Input) (N m : ℕ) :
    (∑ j ∈ Finset.range (m+1), (op (x D.α D.y) N)^[j] (fun _ => 1) leaf) ≤
      1 / (D.α : ℝ) := by
  rw [← Walk.expand,← Walk.initial D]
  exact iterate_le D N m leaf

theorem weightedClient (D : Input) (N m : ℕ) :
    (∑ l ∈ chains N m leaf, x D.α D.y ^ (1 + (l.map cost).sum)) ≤ x D.α D.y / D.α := by
  exact chain_bound D N m

theorem countClient (cover : Coverage) (D : Input) (hr : ratio D < 1) (n : ℕ) :
    (Nat.card {π : Equiv.Perm (Fin n) // Avoids π} : ℝ) * x D.α D.y ^ n ≤
      (1 - x D.α D.y / D.α)⁻¹ := by
  exact count_weighted (fromLayouts cover) D hr n

end WalkTests
