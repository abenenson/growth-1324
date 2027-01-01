module

public import Growth1324.Lower.VectorSupport.Words

@[expose] public section

/-! Transfer the three projected words into the exact endpoint update.
The shape data describe individual trees and the actual entries used by
the map. No estimate on an iterate is part of these data. -/
namespace Growth1324.Lower.VectorSupport
open Growth1324.Forest.Trace TreeGaps BlockRenewal AlignedTransfer EndpointTransfer
open scoped ENNReal
noncomputable section
variable {D : Library} {S : Model} {p : ℝ}

/-- Independent rank choices over a common true tree, retaining multiplicity. -/
abbrev JointPick (D : Library) (A : Set Tree) (d : D.shape) :=
  {xy : Selection × Selection // xy.1.tree = xy.2.tree ∧ xy.2.tree ∈ A ∧
    D.stat true xy.1 = D.single ∧ D.stat false xy.2 = d}

/-- A witness for a letter in a supported output. Zeros mean every rank
is kept on Y. The X reading of this very tree must give the singleton. -/
def Full (D : Library) (A : Set Tree) (d : D.shape) :=
  ∃ y : Selection, y.tree ∈ A ∧ y.runs = List.replicate (half y.tree) 0 ∧
    D.stat false y = d ∧ D.stat true (root y.tree) = D.single

/-- The reference stage names the supported lists. The true endpoint
alphabet A may be infinite. Only the singleton column is needed, with
its same-tree expansion for letters that actually occur. The kernel
may omit other entries. Q can be restricted to the indicated words.
Its primitive sum must be included in the exact numerator, before the
geometric factor. All comparisons use the original coordinates. -/
structure Support (E : Approximation S p) where
  B : Stage S p
  A : Set Tree
  full : ∀ J : Index B.D, ∀ d ∈ J.val, Full B.D A d
  K : B.D.shape → B.D.shape → ℝ
  ss : K B.D.single B.D.single = E.limit S.ss
  column : ∀ J : Index B.D, ∀ d ∈ J.val,
    HasSum (fun z : JointPick B.D A d => DecoratedStacks.B p [z.val.2.tree]) (K d B.D.single)
  P : Kernel B.D
  nonneg : ∀ J I : Index B.D, 0 ≤ P J.val I.val
  keeps : ∀ (J : Index B.D) (j : Fin B.D.m), J.val.length = j.val+1 →
    cost B.D.order J.val (flat j).val ≤ B.D.m →
    P J.val (flat j).val = tensor K J.val (flat j).val
  Q : Test B.D
  legal : Excludes Q
  lone : ∀ j : Fin B.D.m, j.val = 0 → Q (flat j) [] [true]
  seed : ∀ j : Fin B.D.m, Q (flat j) [doubleton B.D] (word B.D (j.val+1) [B.D.pair])
  returnWord : ∀ (J : Index B.D) (j : Fin B.D.m), extra B.D J.val = j.val+1 →
    Q (flat j) [J] (word B.D 1 J.val)
  numerator : Vec B.D → Vec B.D
  includes : ∀ w : Vec B.D, 0 ≤ w → U w < 1 → ∀ I,
    0 ≤ numerator w I ∧ C Q p w I ≤ ENNReal.ofReal (numerator w I)
  step : ∀ w : Vec B.D, 0 ≤ w → U w < 1 →
    S.step E.limit (B.pull w) =
      B.pull (applyKernel P (fun I => numerator w I * (1 - U w)⁻¹))

variable {E : Approximation S p}

private theorem full_order {A : Set Tree} {d : D.shape} (h : Full D A d)
    (one : D.order d = 1) : d = D.single := by
  obtain ⟨y,_,_,hy,_⟩ := h
  have eq := y.eq_root (by rw [← D.ranks false, hy, one])
  exact hy.symm.trans ((congrArg (D.stat false) eq).trans (D.roots _))

private theorem flat_list {A : Set Tree} (J : List D.shape) (h : ∀ d ∈ J, Full D A d)
    (z : extra D J = 0) : J = List.replicate J.length D.single := by
  induction J with
  | nil => rfl
  | cons d J ih =>
    change D.order d + vertices D J - (J.length + 1) = 0 at z
    have := D.pos d
    have := length_bound D J
    rw [List.length_cons, List.replicate_succ]
    exact congr (congrArg List.cons (full_order (h d (by simp)) (by omega)))
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) (by unfold extra; omega))

private theorem letter {A : Set Tree} {d : D.shape} {c : ℝ}
    (hp : 0 < p) (hp' : p < 1) (h : Full D A d)
    (col : HasSum (fun z : JointPick D A d => DecoratedStacks.B p [z.val.2.tree]) c) :
    p^(2 * D.order d) ≤ c := by
  obtain ⟨y,mem,all,ey,ex⟩ := h
  let z : JointPick D A d := ⟨(root y.tree,y),rfl,mem,ex,ey⟩
  have e : D.order d = half y.tree := by rw [← ey, D.ranks, all, List.length_replicate]
  have le : DecoratedStacks.B p [y.tree] ≤ c :=
    le_hasSum col z fun i _ => (DecoratedStacks.B_pos hp hp' _).le
  refine le_trans ?_ le
  rw [DecoratedStacks.B, size_cons, show size [] = 0 from rfl, add_zero, e]
  exact le_div_self (pow_nonneg hp.le _) (pow_pos (sub_pos.mpr hp') _)
    (pow_le_one₀ (sub_nonneg.mpr hp'.le) (sub_le_self _ hp.le))

private theorem aligned_cost (D : Library) (L : List D.shape) :
    cost D.order L (List.replicate L.length D.single) = vertices D L := by
  induction L with
  | nil => rfl
  | cons d L ih =>
    rw [List.length_cons, List.replicate_succ]
    change max (D.order d) (D.order D.single) + cost D.order L _ =
      D.order d + vertices D L
    rw [D.one, max_eq_left (D.pos d), ih]

private theorem aligned_product {K : D.shape → D.shape → ℝ} (hp : 0 < p)
    (L : List D.shape) (h : ∀ d ∈ L, p^(2 * D.order d) ≤ K d D.single) :
    p^(2 * vertices D L) ≤ tensor K L (List.replicate L.length D.single) := by
  induction L with
  | nil => simp [vertices, tensor]
  | cons d L ih =>
    rw [List.length_cons, List.replicate_succ, tensor,
      show vertices D (d :: L) = D.order d + vertices D L from rfl, Nat.mul_add, pow_add]
    have hd := h d (by simp)
    exact mul_le_mul hd (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
      (pow_nonneg hp.le _) ((pow_nonneg hp.le _).trans hd)

private theorem flat_product {A : Type} (K : A → A → ℝ) (d : A) (n : ℕ) :
    tensor K (List.replicate n d) (List.replicate n d) = K d d ^ n := by
  induction n with
  | zero => simp [tensor]
  | succ n ih => rw [List.replicate_succ, tensor, ih, pow_succ']

namespace Support
variable (W : Support E)

/-- Exactly the zero-extra case reduces to an ordinary flat coordinate. -/
theorem flat_of_zero (i : S.Coord) (z : extra W.B.D (W.B.coord i).val = 0) :
    ∃ j, i = S.flats j := by
  let J := W.B.coord i
  have hn := List.length_pos_of_ne_nil J.property.1
  have hb := (length_bound W.B.D J.val).trans J.property.2.1
  let j : Fin W.B.D.m := ⟨J.val.length - 1, by omega⟩
  refine ⟨W.B.lengths.symm j, W.B.coord.injective ?_⟩
  rw [W.B.flat_eq, Equiv.apply_symm_apply]
  apply Subtype.ext
  change J.val = List.replicate (j.val + 1) W.B.D.single
  rw [show j.val + 1 = J.val.length by dsimp [j]; omega]
  exact flat_list J.val (W.full J) z

private theorem kernel (J : Index W.B.D) (j : Fin W.B.D.m)
    (len : J.val.length = j.val+1) :
    W.P J.val (flat j).val =
      tensor W.K J.val (List.replicate J.val.length W.B.D.single) := by
  rw [len]
  apply W.keeps J j len
  change cost W.B.D.order J.val (List.replicate (j.val+1) W.B.D.single) ≤ _
  rw [← len, aligned_cost]
  exact J.property.2.1

theorem restore (hp : 0 < p) (hp' : p < 1) (J : Index W.B.D) (j : Fin W.B.D.m)
    (len : J.val.length = j.val+1) :
    p^(2 * vertices W.B.D J.val) ≤ W.P J.val (flat j).val := by
  rw [W.kernel J j len]
  exact aligned_product hp J.val fun d hd => letter hp hp' (W.full J d hd) (W.column J d hd)

private theorem diagonal (j : Fin W.B.D.m) :
    W.P (flat j).val (flat j).val = E.limit S.ss ^ (j.val+1) := by
  have len : (flat j).val.length = j.val+1 := by simp [flat]
  rw [W.kernel _ _ len, len]
  change tensor W.K (List.replicate (j.val+1) W.B.D.single) _ = _
  rw [flat_product, W.ss]

private theorem contribution {v : S.Coord → ℝ} (hv : S.Interior v) (i : S.Coord)
    {I : Index W.B.D} {y : List (Index W.B.D)} {s : Bits}
    (h : IsPrimitive W.Q I y s) (a : ℝ)
    (he : ENNReal.ofReal a =
      ENNReal.ofReal (projectedV W.B.D p I.val (shapes y) s) *
        BlockRenewal.pay (nn (v ∘ W.B.coord.symm)) y) :
    W.P (W.B.coord i).val I.val * a ≤ S.step E.limit v i := by
  let w : Vec W.B.D := v ∘ W.B.coord.symm
  have ew : W.B.pull w = v := by ext; simp [Stage.pull, w]
  have hw : 0 ≤ w := fun j => hv.1 (W.B.coord.symm j)
  have hu : U w < 1 := by rw [← W.B.mass_pull, ew]; exact hv.2
  have hn := W.includes w hw hu
  have le : a ≤ W.numerator w I := by
    apply (ENNReal.ofReal_le_ofReal_iff (hn I).1).mp
    rw [he]
    exact le_trans (le_tsum (fun t : Prim W.Q I =>
      ENNReal.ofReal (projectedV W.B.D p I.val (shapes t.val.1) t.val.2) *
        BlockRenewal.pay (nn w) t.val.1) ⟨(y,s),h⟩) (hn I).2
  have hu0 : 0 ≤ U w := tsum_nonneg fun j => hw (flat j)
  have hg : 1 ≤ (1-U w)⁻¹ := (one_le_inv₀ (sub_pos.mpr hu)).mpr (sub_le_self _ hu0)
  let : Finite S.Coord := S.finiteCoord
  let : Finite (Index W.B.D) := Finite.of_surjective _ W.B.coord.surjective
  have eq := W.step w hw hu
  rw [ew] at eq
  rw [eq]
  refine (mul_le_mul_of_nonneg_left
    (le.trans (le_mul_of_one_le_right (hn I).1 hg)) (W.nonneg (W.B.coord i) I)).trans ?_
  unfold Stage.pull applyKernel
  exact (Summable.of_finite (L := .unconditional _)).le_tsum I fun J _ =>
    mul_nonneg (W.nonneg (W.B.coord i) J) (mul_nonneg (hn J).1 (zero_le_one.trans hg))

private theorem one_block (hp : p < 1) {v : S.Coord → ℝ} (hv : S.Interior v)
    (i b : S.Coord) (j : Fin W.B.D.m) {l : ℕ} (hl : 0 < l)
    (hj : extra W.B.D (W.B.coord b).val * l = j.val+1)
    (hq : W.Q (flat j) [W.B.coord b] (word W.B.D l (W.B.coord b).val)) :
    W.P (W.B.coord i).val (flat j).val * ((1-p)^(j.val+1) * v b) ≤ S.step E.limit v i := by
  obtain ⟨pr,price⟩ := block_word hl hj hq p
  have h0 := pow_nonneg (sub_nonneg.mpr hp.le) (j.val+1)
  apply W.contribution hv i pr
  rw [price, ENNReal.ofReal_mul h0]
  simp [BlockRenewal.pay, nn]

include W in
/-- The first update uses the full two-vertex tree and the X-only primitive. -/
theorem first (hp : 0 < p) (hp' : p < 1) {v : S.Coord → ℝ} (hv : S.Interior v) :
    p^4 ≤ S.step E.limit v S.pair := by
  let j : Fin W.B.D.m := ⟨0, by have := W.B.D.bound; omega⟩
  obtain ⟨pr,price⟩ := lone_word (j := j) rfl (W.lone j rfl) p
  have a := W.contribution hv S.pair pr 1 (by simp [price, BlockRenewal.pay])
  rw [W.B.pair_eq, mul_one] at a
  have b := W.restore hp hp' (doubleton W.B.D) j rfl
  simpa [vertices, doubleton, W.B.D.two] using b.trans a

/-- Read the two closes around all X trees and restore the desired output. -/
theorem second (hp : 0 < p) (hp' : p < 1) {v : S.Coord → ℝ} (hv : S.Interior v)
    (i : S.Coord) :
    p^(2 * vertices W.B.D (W.B.coord i).val) *
      ((1-p)^(W.B.coord i).val.length * v S.pair) ≤ S.step E.limit v i := by
  let J := W.B.coord i
  have hn := List.length_pos_of_ne_nil J.property.1
  have hb := (length_bound W.B.D J.val).trans J.property.2.1
  let j : Fin W.B.D.m := ⟨J.val.length - 1, by omega⟩
  have len : J.val.length = j.val+1 := by dsimp [j]; omega
  have h := W.one_block hp' hv i S.pair j (l := j.val+1) (by omega)
    (by rw [W.B.pair_eq]; simp [extra, doubleton, vertices, W.B.D.two])
    (by rw [W.B.pair_eq]; exact W.seed j)
  rw [← len] at h
  exact le_trans (mul_le_mul_of_nonneg_right (W.restore hp hp' J j len)
    (mul_nonneg (pow_nonneg (sub_nonneg.mpr hp'.le) _) (hv.1 _))) h

/-- Every nonflat coordinate feeds the flat of length k, at index k-1. -/
theorem feedback (hp : p < 1) (i : S.Coord) {k : ℕ}
    (hk : extra W.B.D (W.B.coord i).val = k) (pos : 0 < k) :
    ∃ j : Fin S.m, j.val+1 = k ∧ ∀ v, S.Interior v →
      (1-p)^k * E.limit S.ss ^ k * v i ≤ S.step E.limit v (S.flats j) := by
  have hb := (W.B.coord i).property.2.1
  unfold extra at hk
  let a : Fin W.B.D.m := ⟨k-1, by omega⟩
  have ea : a.val+1 = k := by dsimp [a]; omega
  let j := W.B.lengths.symm a
  have ej : W.B.lengths j = a := W.B.lengths.apply_symm_apply a
  refine ⟨j, by rw [← W.B.length_eq, ej, ea], ?_⟩
  intro v hv
  have h := W.one_block hp hv (S.flats j) i a (l := 1) (by decide)
    (by rw [mul_one, ea]; exact hk) (W.returnWord _ a (hk.trans ea.symm))
  rw [W.B.flat_eq, ej, W.diagonal, ea] at h
  rw [mul_comm ((1-p)^k), mul_assoc]
  exact h

end Support

end
end Growth1324.Lower.VectorSupport
