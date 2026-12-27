import Tests.Paper.Bundles
import Tests.Paper.DropSum
import Growth1324.Lower.Finite.Blocks.Columns.StackPotential

/-! # A potential for one joining cell

Section 4.6, "A potential" and equation (35). -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

variable {a b m : ℕ}

/-! ### The definitions of the page -/

/-- δ₀ is a number as in Lemma 18. -/
def IsDrop (δ₀ : ℝ) : Prop := 0 < δ₀ ∧ ∀ t : ℝ, 0 < t → ∀ L L' : List Forest,
  dropSum (t*δ₀) L L' ≤ (1+t)^(nodes (joinAll L) + nodes (joinAll L')) * J₂ (joinAll L) (joinAll L')

/-- K(𝔵,𝔶), the number K_t for the forward list of 𝔵 and the backward list of 𝔶, where σ = tδ₀. -/
def bundleK (σ : ℝ) (x y : Bundle a b m) : ℝ := dropSum σ (forward x) (backward y)

/-- C₀ = (1-Lz)⁻². -/
def chainC₀ : ℝ := ((1 - stanleyWilf1324*z)⁻¹)^2

/-- C = (1+t)^{2m(a+b)} (1-Lz)⁻³. -/
def chainC (t : ℝ) (a b m : ℕ) : ℝ := (1+t)^(2*m*(a+b)) * ((1 - stanleyWilf1324*z)⁻¹)^3

/-- Ψ₀ = 1 and Ψ_{i+1}(𝔵) = ∑ K(𝔵,𝔶) q(𝔶) Ψ_i(𝔶), where the sum is over all bundles 𝔶. -/
def Ψit (σ : ℝ) : ℕ → Bundle a b m → ℝ
  | 0, _ => 1
  | i+1, x => ∑ y, bundleK σ x y * bundleWeight y * Ψit σ i y

/-- Ψ = ∑ Ψ_i/(2C)^i, where the sum is over all i ≤ N. -/
def Ψ (σ C : ℝ) (N : ℕ) (x : Bundle a b m) : ℝ := ∑ i ∈ range (N+1), Ψit σ i x / (2*C)^i

/-! ### Bundles without their interleavings -/

private abbrev SizedPair (a b : ℕ) := ↥(level a ×ˢ level b)

private def shape (p : SizedPair a b) : Pair := (p.val.1,p.val.2.mirror)

private def types (u : UnitOf a b) : SizedPair a b × SizedPair a b := (u.1.1,u.2.1)

private def rowOf (x : Bundle a b m) : Column.Row (SizedPair a b) m := fun i ↦ types (x i)

private theorem sized : Column.Sized (shape (a := a) (b := b)) a b := fun p ↦ by
  have h := mem_product.mp p.2
  refine ⟨(mem_filter.mp h.1).2,?_⟩
  change nodes p.val.2.mirror = b
  rw [nodes_mirror]
  exact (mem_filter.mp h.2).2

private theorem shape_inj : Function.Injective (shape (a := a) (b := b)) := fun p q e ↦ by
  have s : p.val.2.mirror.mirror = q.val.2.mirror.mirror :=
    congrArg (fun r : Pair ↦ r.2.mirror) e
  rw [Forest.mirror_mirror,Forest.mirror_mirror] at s
  have f := congrArg (fun r : Pair ↦ r.1) e
  exact Subtype.ext (Prod.ext f s)

private theorem side_units (l : List (UnitOf a b)) : Column.side shape (l.map types) =
    (l.reverse.flatMap fun u ↦ [DominoOf.U u.2,(DominoOf.T u.1).mirror]).reverse := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons,Column.side,ih,List.reverse_cons,List.flatMap_append,List.reverse_append,
      List.flatMap_singleton]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    exact congrArg₂ List.cons rfl (congrArg₂ List.cons (Forest.mirror_mirror _) rfl)

private theorem row_list (x : Bundle a b m) : List.ofFn (rowOf x) = (List.ofFn x).map types :=
  (List.map_ofFn (f := x) (g := types)).symm

private theorem top_list (y : Bundle a b m) : Column.top shape (rowOf y) = (backward y).reverse := by
  rw [Column.top,row_list]
  exact side_units _

private theorem bottom_list (x : Bundle a b m) :
    Column.bottom shape (rowOf x) = (forward x).reverse := by
  have s := side_units ((List.ofFn x).reverse.map UnitOf.bar)
  rw [← List.map_reverse,List.reverse_reverse,List.flatMap_map,List.map_map] at s
  rw [Column.bottom,Column.flipSide,row_list,← List.map_reverse,List.map_map]
  exact s

private theorem layout_count (T U : Forest) :
    (Fintype.card (Context.Layout T U) : ℝ) = shuffles (T,U.mirror) := by
  rw [← Nat.card_eq_fintype_card]
  exact Eight.allCount_eq T U

private theorem domino_sum (p : SizedPair a b) :
    ∑ d : DominoOf a b with d.1 = p, z^(a+b) = z^(a+b) * shuffles (shape p) := by
  have e (p' : SizedPair a b) :
      ∑ _l : Context.Layout p'.val.1 p'.val.2, (if p' = p then z^(a+b) else 0) =
        if p' = p then z^(a+b) * shuffles (shape p') else 0 := by
    rw [sum_const,card_univ,nsmul_eq_mul,layout_count]
    split_ifs
    · exact mul_comm _ _
    · exact mul_zero _
  rw [sum_filter,Fintype.sum_sigma]
  refine (sum_congr rfl fun p' _ ↦ e p').trans ?_
  rw [sum_ite_eq',ite_eq_left (mem_univ _)]

private theorem unit_sum (r : SizedPair a b × SizedPair a b) : ∑ u : UnitOf a b with types u = r, UnitOf.q u =
    (z^(a+b) * shuffles (shape r.1)) * (z^(a+b) * shuffles (shape r.2)) := by
  have e : (univ.filter fun u : UnitOf a b ↦ types u = r) =
      (univ.filter fun d : DominoOf a b ↦ d.1 = r.1) ×ˢ
        (univ.filter fun d : DominoOf a b ↦ d.1 = r.2) := by
    ext u
    simp only [mem_filter,mem_product,mem_univ,true_and]
    exact Prod.ext_iff
  rw [e,sum_product,← domino_sum r.1,← domino_sum r.2,sum_mul_sum]
  refine sum_congr rfl fun d _ ↦ sum_congr rfl fun d' _ ↦ ?_
  change z^(2*(a+b)) = _
  rw [two_mul]
  exact pow_add z (a+b) (a+b)

private theorem bundle_sum (r : Column.Row (SizedPair a b) m) :
    ∑ x : Bundle a b m with rowOf x = r, bundleWeight x = Column.columnMass shape z a b r := by
  have e : (univ.filter fun x : Bundle a b m ↦ rowOf x = r) =
      Fintype.piFinset fun i ↦ univ.filter fun u : UnitOf a b ↦ types u = r i := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,mem_univ,true_and]
    exact funext_iff
  rw [e]
  exact (prod_univ_sum (fun i ↦ univ.filter fun u : UnitOf a b ↦ types u = r i)
    (fun _ u ↦ UnitOf.q u)).symm.trans (prod_congr rfl fun i _ ↦ unit_sum (r i))

/-- A sum over all bundles is a sum over the forests of their dominoes, with the numbers of interleavings as factors. -/
private theorem by_rows (H : Column.Row (SizedPair a b) m → ℝ) :
    ∑ x : Bundle a b m, bundleWeight x * H (rowOf x) =
      ∑ r, Column.columnMass shape z a b r * H r := by
  rw [← sum_fiberwise univ rowOf (fun x : Bundle a b m ↦ bundleWeight x * H (rowOf x))]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← bundle_sum,sum_mul]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.mp hx).2]

/-! ### The bound for long chains -/

private def listK (σ : ℝ) : Column.Interface := fun l k ↦ dropSum σ l.reverse k.reverse

private def rowK (σ : ℝ) (r s : Column.Row (SizedPair a b) m) : ℝ :=
  listK σ (Column.bottom shape r) (Column.top shape s)

private theorem bundleK_rows (σ : ℝ) (x y : Bundle a b m) :
    bundleK σ x y = rowK σ (rowOf x) (rowOf y) := by
  rw [rowK,listK,bottom_list,top_list,List.reverse_reverse,List.reverse_reverse,bundleK]

private theorem Ψit_rows (σ : ℝ) (i : ℕ) (x : Bundle a b m) :
    Ψit σ i x = Domino.Transfer.Walk.tail (Column.columnMass shape z a b) (rowK σ) i (rowOf x) := by
  induction i generalizing x with
  | zero => simp [Ψit,Domino.Transfer.Walk.tail]
  | succ i ih =>
    rw [Ψit,Domino.Transfer.Walk.shift]
    have h := by_rows (a := a) (b := b) (m := m) fun r ↦ rowK σ (rowOf x) r *
      Domino.Transfer.Walk.tail (Column.columnMass shape z a b) (rowK σ) i r
    refine Eq.trans (sum_congr rfl fun y _ ↦ ?_) (h.trans (sum_congr rfl fun r _ ↦ ?_))
    · rw [ih,bundleK_rows]
      ring
    · rw [Domino.Transfer.Walk.step]
      ring

theorem bundleK_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (x y : Bundle a b m) :
    0 ≤ bundleK σ x y := dropSum_nonneg hσ _ _

theorem Ψit_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (i : ℕ) (x : Bundle a b m) :
    0 ≤ Ψit σ i x := by
  induction i generalizing x with
  | zero => exact zero_le_one
  | succ i ih =>
    exact sum_nonneg fun y _ ↦ mul_nonneg
      (mul_nonneg (bundleK_nonneg hσ x y) (bundleWeight_pos y).le) (ih y)

/-- Lz < 1 for L < g. -/
theorem Lz_lt_one (low : stanleyWilf1324 < g) : stanleyWilf1324*z < 1 := by
  have h := Join.below low
  rwa [rate_z] at h

theorem chainC₀_pos (low : stanleyWilf1324 < g) : 0 < chainC₀ :=
  pow_pos (inv_pos.mpr (sub_pos.mpr (Lz_lt_one low))) 2

theorem chainC_pos (low : stanleyWilf1324 < g) {t : ℝ} (ht : 0 < t) (a b m : ℕ) : 0 < chainC t a b m :=
  mul_pos (pow_pos (by linarith) _) (pow_pos (inv_pos.mpr (sub_pos.mpr (Lz_lt_one low))) 3)

/-- The bound for long chains gives ∑ q(𝔵) Ψ_i(𝔵) ≤ C₀ Cⁱ. -/
theorem chain_bound (low : stanleyWilf1324 < g) {δ₀ t : ℝ} (drops : IsDrop δ₀)
    (ht : 0 < t) (i : ℕ) :
    ∑ x : Bundle a b m, bundleWeight x * Ψit (t*δ₀) i x ≤ chainC₀ * chainC t a b m ^ i := by
  have nn (l k : List Forest) : 0 ≤ listK (t*δ₀) l k :=
    dropSum_nonneg (mul_nonneg ht.le drops.1.le) _ _
  have pay (l k : List Forest) : listK (t*δ₀) l k ≤
      (1+t)^(nodes (Jump.combine l) + nodes (Jump.combine k)) *
        Column.physicalK (Cuts.rate Join.grid) l k := by
    have h := drops.2 t ht l.reverse k.reverse
    rw [← combine_reverse l.reverse,← combine_reverse k.reverse,List.reverse_reverse l,
      List.reverse_reverse k,J₂_eq] at h
    rw [rate_z]
    exact h
  have rows : ∑ x : Bundle a b m, bundleWeight x * Ψit (t*δ₀) i x =
      Domino.Transfer.Walk.mass (Column.columnMass (shape (a := a) (b := b)) z a b)
        (rowK (m := m) (t*δ₀)) i := by
    rw [Domino.Transfer.Walk.start,← by_rows]
    exact sum_congr rfl fun x _ ↦ by rw [Ψit_rows]
  have chain := Column.frame_le (shape (a := a) (b := b)) sized shape_inj Bind.root_ok (Join.below low) m i
  have each (v : Fin (i+1) → Column.Row (SizedPair a b) m) :=
    Column.weight_le (shape (a := a) (b := b)) sized Bind.root_ok (listK (t*δ₀)) nn pay v
  rw [rate_z] at chain
  simp only [rate_z] at each
  rw [rows]
  change ∑ v : Fin (i+1) → Column.Row (SizedPair a b) m, Column.weightAt shape z a b (listK (t*δ₀)) v ≤ _
  refine (sum_le_sum fun v _ ↦ each v).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left chain (by positivity)).trans_eq ?_
  rw [chainC₀,chainC]
  generalize (1 - stanleyWilf1324*z)⁻¹ = V
  rw [show m*(a+b)+m*(a+b) = 2*m*(a+b) by ring,mul_pow,pow_add V (3*i) 2,pow_mul V 3 i]
  ring

/-! ### The potential -/

/-- The first equality in (35) for any positive number C and any N. -/
theorem Ψ_step (σ : ℝ) {C : ℝ} (hC : 0 < C) (N : ℕ) (x : Bundle a b m) :
    ∑ y, bundleK σ x y * bundleWeight y * Ψ σ C N y =
      2*C * (Ψ σ C N x - 1 + Ψit σ (N+1) x / (2*C)^(N+1)) := by
  have next : Ψ σ C N x + Ψit σ (N+1) x / (2*C)^(N+1) =
      ∑ i ∈ range (N+1), Ψit σ (i+1) x / (2*C)^(i+1) + 1 := by
    rw [Ψ,← sum_range_succ (fun i ↦ Ψit σ i x / (2*C)^i) (N+1),
      sum_range_succ' (fun i ↦ Ψit σ i x / (2*C)^i) (N+1)]
    simp only [Ψit,pow_zero,div_one]
  have e : Ψ σ C N x - 1 + Ψit σ (N+1) x / (2*C)^(N+1) =
      ∑ i ∈ range (N+1), Ψit σ (i+1) x / (2*C)^(i+1) := by linarith only [next]
  rw [e,mul_sum]
  simp only [Ψ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Ψit,sum_div,mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [pow_succ]
  field_simp

/-- **Equation (35)**: for one large N the function Ψ is positive, and it satisfies the equality and the inequality of
the page for all bundles 𝔵. -/
theorem eq_column (low : stanleyWilf1324 < g) {δ₀ t : ℝ} (drops : IsDrop δ₀)
    (ht : 0 < t) (a b m : ℕ) : ∃ N : ℕ, ∀ x : Bundle a b m,
      ∑ y, bundleK (t*δ₀) x y * bundleWeight y * Ψ (t*δ₀) (chainC t a b m) N y =
        2 * chainC t a b m * (Ψ (t*δ₀) (chainC t a b m) N x - 1 +
          Ψit (t*δ₀) (N+1) x / (2 * chainC t a b m)^(N+1)) ∧
      2 * chainC t a b m * (Ψ (t*δ₀) (chainC t a b m) N x - 1 +
          Ψit (t*δ₀) (N+1) x / (2 * chainC t a b m)^(N+1)) ≤
        2 * chainC t a b m * Ψ (t*δ₀) (chainC t a b m) N x ∧
      0 < Ψ (t*δ₀) (chainC t a b m) N x := by
  have hσ : 0 ≤ t*δ₀ := mul_nonneg ht.le drops.1.le
  have hC := chainC_pos low ht a b m
  have hC₀ := chainC₀_pos low
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt
    (∑ x : Bundle a b m, chainC₀ / bundleWeight x) (by norm_num : (1:ℝ) < 2)
  refine ⟨N,fun x ↦ ⟨Ψ_step _ hC N x,?_,?_⟩⟩
  · have hx := bundleWeight_pos x
    have le : chainC₀ / bundleWeight x ≤ (2:ℝ)^(N+1) := by
      have one := single_le_sum (f := fun y : Bundle a b m ↦ chainC₀ / bundleWeight y)
        (fun y _ ↦ div_nonneg hC₀.le (bundleWeight_pos y).le) (mem_univ x)
      exact (one.trans hN.le).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ N))
    have total := chain_bound (a := a) (b := b) (m := m) low drops ht (N+1)
    have single := single_le_sum (f := fun y : Bundle a b m ↦ bundleWeight y * Ψit (t*δ₀) (N+1) y)
      (fun y _ ↦ mul_nonneg (bundleWeight_pos y).le (Ψit_nonneg hσ _ y)) (mem_univ x)
    have last : Ψit (t*δ₀) (N+1) x / (2 * chainC t a b m)^(N+1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity),one_mul,mul_pow]
      refine le_of_mul_le_mul_left ((single.trans total).trans ?_) hx
      rw [← mul_assoc,mul_comm (bundleWeight x)]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hx).mp le) (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith only [last]) (by positivity)
  · have first : Ψit (t*δ₀) 0 x / (2 * chainC t a b m)^0 ≤ Ψ (t*δ₀) (chainC t a b m) N x :=
      single_le_sum (f := fun i ↦ Ψit (t*δ₀) i x / (2 * chainC t a b m)^i)
        (fun i _ ↦ div_nonneg (Ψit_nonneg hσ i x) (by positivity))
        (mem_range.mpr (Nat.succ_pos N))
    rw [Ψit,pow_zero,div_one] at first
    exact zero_lt_one.trans_le first

/-- info: 'PaperLower.chain_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain_bound
/-- info: 'PaperLower.eq_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_column

end
end PaperLower
