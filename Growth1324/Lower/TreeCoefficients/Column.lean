module

public import Growth1324.Lower.TreeCoefficients.Counts

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents BlockRenewal VectorSupport
noncomputable section

variable {m : ℕ} (hm : 2 ≤ m) (S : Finset Tree) {p : ℝ}

def table (p : ℝ) : MaskedJoins.Table (trees hm S) :=
  fun k => T p (MaskedJoins.children k.1.val) (MaskedJoins.children k.2.val)

theorem table_pos (hp : 1/4 ≤ p) (hq : p < 1/2) :
    0 < table hm S p (MaskedJoins.ss (trees hm S)) := by
  change 0 < T p (MaskedJoins.children (node [])) (MaskedJoins.children (node []))
  rw [node_eq, MaskedJoins.children_node, T, (Rule.at_zero hp hq).1]
  have h : 0 < p := by linarith
  have h' : 0 < 1-p := by linarith
  exact mul_pos (by positivity) (smallRoot_pos hp hq)

abbrev RootPairs (D : Forest) :=
  Σ F : Forest, OnePick true (node F) leaf × OnePick false (node F) (node D)

def pairs {D : Forest} (u : RootPairs D) : JointPick (trees hm S) Set.univ (node D) :=
  ⟨(u.2.1.val,u.2.2.val),u.2.1.property.1.trans u.2.2.property.1.symm,
    trivial,u.2.1.property.2,u.2.2.property.2⟩

theorem pairs_bij (D : Forest) : Function.Bijective (pairs hm S (D := D)) := by
  constructor
  · rintro ⟨F,x,y⟩ ⟨G,v,w⟩ h
    have e : (x.val,y.val) = (v.val,w.val) := congrArg Subtype.val h
    obtain ⟨hx,hy⟩ := Prod.mk.inj e
    have hf := node_inj (x.property.1.symm.trans
      ((congrArg Selection.tree hx).trans v.property.1))
    subst G
    rw [show x = v from Subtype.ext hx, show y = w from Subtype.ext hy]
  · rintro ⟨⟨x,y⟩,h,_,hx,hy⟩
    obtain ⟨F,hf⟩ := children y.tree
    exact ⟨⟨F,⟨x,h.trans hf,hx⟩,⟨y,hf,hy⟩⟩,rfl⟩

theorem column_node (hp : 0 < p) (hq : p < 1/2) (D : Forest) :
    HasSum (fun z : JointPick (trees hm S) Set.univ (node D) =>
      DecoratedStacks.B p [z.val.2.tree]) (T p D []) := by
  let e : RootPairs D ≃ Joint [] D := Equiv.sigmaCongrRight fun F => jointEquiv F [] D
  let g := Equiv.ofBijective _ (pairs_bij hm S D)
  apply g.hasSum_iff.mp
  have h := ((sum_joint hp hq [] D).mul_left (p^2 / (1-p)^2))
  refine (e.hasSum_iff.mpr h).congr_fun ?_
  intro u
  change DecoratedStacks.B p [u.2.2.val.tree] = p^2 / (1-p)^2 * (p^2)^size u.1
  rw [u.2.2.property.1, node_weight]

theorem column (hp : 0 < p) (hq : p < 1/2) (J : Index (trees hm S))
    (d : (trees hm S).shape) (hd : d ∈ J.val) :
    HasSum (fun z : JointPick (trees hm S) Set.univ d =>
      DecoratedStacks.B p [z.val.2.tree])
      (MaskedJoins.entry (table hm S p) d (trees hm S).single) := by
  have hu : MaskedJoins.Used (trees hm S) d := ⟨J,hd⟩
  have ha : MaskedJoins.Used (trees hm S) (trees hm S).single :=
    (MaskedJoins.unitSymbol (trees hm S)).property
  rw [MaskedJoins.entry, dite_eq_left hu, dite_eq_left ha]
  obtain ⟨D,hD⟩ := children d
  subst d
  change HasSum _ (T p (MaskedJoins.children (node D)) (MaskedJoins.children (node [])))
  rw [node_eq, MaskedJoins.children_node, MaskedJoins.children_node]
  exact column_node hm S hp hq D

end
end Growth1324.Lower.TreeCoefficients
