module

public import Growth1324.Lower.TreeCoefficients.SparsePacket
public import Tests.Paper.FixedVector
public import Tests.Paper.LowValues
public import Tests.Paper.WordSums

@[expose] public section

/-! # The lower bound, a map G below Φ

The data are a `SparsePacket`. Its sheet has the rows, as in the file on the certificate, and `C.coord` is the list of the
shapes that belong to the coordinates. `C.grid.z A D` and `C.grid.v (A_e) D` are the numbers Ẑ(A,D) and Ê(A_e,D), and
`C.grid.c` is c. The rest of the data are claims.

A claim is a finite sum of terms a h^e y_λ y_μ ⋯, a list of tuples of a, of e and of the places λ, μ, …. The empty list is
the claim 0. `Form.Within f g` says that the claim f is a part of the sum g: each product of a power of h and of numbers
y_γ has in f at most the coefficient that it has in g. The claims are
* `rest A T S true` for p(A,T)(S) if A ≠ ∅, and `rest A T S false` for r(A,T)(S), with r(∅,T) = v(T),
* `peel A T S` for r°(A,T)(S) if A ≠ ∅, and for A = ∅ for the part of z(T)(S) or v(T)(S) that belongs to the words
  with the first letter Y,
* `restart A T` for r(A,T)(∅) if A ≠ ∅, and for the same part of z(T)(∅) if A = ∅,
* `start I` for Γ_v(I), and `full I` for Γ_v(I)/(1-U(v)),
* `aligned J I` for the product of the numbers τ̂(D_i,A_i) over the trees D_i of J and A_i of I,
* `inverse` for 1/(1-U(v)) and for 1/(1-Λ(v)).
`cell D A` is the number of the constant that is τ̂(D,A), and it is `none` if τ̂(D,A) = 0. `shifts A T D` is a list of pairs
of a set b of vertices of the first i trees of AT and of the forest D, as in the operators C(E,e). For such a pair d the
state after these trees is `d.active` = A_{>i} and `d.tail` = T_{>i-t(A)}. -/

open Growth1324.Lower TreeGaps RoundedParents Finset
open ProductRows TreeCoefficients
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m n : ℕ} {hm : 2 ≤ m}

/-! ## The map G -/

/-- The shape that belongs to the coordinate j. -/
def shapeAt (C : SparsePacket hm ∅ n) (j : Fin n) : Shape m := (shapeEquiv hm ∅).symm (C.coord j)

/-- The map G of the data. G(v)(J) = h^(e_J) y_(o(J)) for the shapes J of the list, where the numbers y satisfy the rows
for the coordinates v(J), and G(v)(J) = 0 for all other shapes. See `mapG_spec`. -/
def mapG (C : SparsePacket hm ∅ n) (h : ℝ) (v : Shape m → ℝ) : Shape m → ℝ :=
  C.sheet.extended h (shapeAt C) v

theorem mapG_spec (C : SparsePacket hm ∅ n) (different : Function.Injective (shapeAt C)) (rows : C.sheet.Linked)
    (h : ℝ) (v : Shape m → ℝ) :
    ∃ y, C.sheet.Values h (v ∘ shapeAt C) y ∧
      (∀ j, mapG C h v (shapeAt C j) = h ^ (C.sheet.out j).1 * y (C.sheet.out j).2) ∧
      ∀ J, (∀ j, shapeAt C j ≠ J) → mapG C h v J = 0 :=
  ⟨_,C.sheet.value_spec h _ rows,fun j ↦ different.extend_apply _ _ j,
    fun _ no ↦ Function.extend_apply' _ _ _ fun ⟨j,e⟩ ↦ no j e⟩

/-! ## The tests -/

/-- The coefficient test. It consists of (T1) and (T2) and of the inequality for each number τ̂. -/
structure CoefficientTest (C : SparsePacket hm ∅ n) (p : ℚ) : Prop where
  nonneg : ∀ A D, InRange m A D → 0 ≤ C.grid.z A D ∧ ∀ e ≤ A.length, 0 ≤ C.grid.v (cutAt A e) D
  T1 : (0 ≤ C.grid.c ∧ 0 ≤ 1 - 2 * p ^ 2 * C.grid.c ∧ 1 - 4 * p ^ 2 ≤ (1 - 2 * p ^ 2 * C.grid.c) ^ 2) ∧
    C.grid.z [] [] = C.grid.c ∧ C.grid.v ([],[]) [] = C.grid.c
  T2 : ∀ A D, InRange m A D → ¬ (A = [] ∧ D = []) →
    (1 - 2 * p ^ 2 * C.grid.c) * C.grid.z A D ≤ ∑ e ∈ range (A.length + 1), lowB p C.grid.z C.grid.v A D e ∧
    ∀ e ≤ A.length, (1 - p ^ 2 * C.grid.c) * C.grid.v (cutAt A e) D ≤
      lowB p C.grid.z C.grid.v A D e + if e = A.length then p ^ 2 * C.grid.c * C.grid.z A D else 0
  /-- If τ̂(•(D),•(A)) is the constant k/σ, then the pair (A,D) is in the range of (T2), and k/σ ≤ p²/(1-p)² Ẑ(A,D). -/
  tau : ∀ D A i, C.claims.cell (node D) (node A) = some i → InRange m A D ∧
    ∃ k, C.sheet.constants[i]? = some k ∧ (k : ℚ) / C.sheet.scale ≤ p ^ 2 / (1 - p) ^ 2 * C.grid.z A D

/-- The recursion test. `Reach T f g` says that f is a part of g, or that f is a single term h^e y_γ, that γ has a row,
and that this term with the row inserted for y_γ is a part of g. The sums on the right are formed with the claims. The
function `times` multiplies out, `pow e` is the term h^e, and ++ is the sum. -/
structure RecursionTest (C : SparsePacket hm ∅ n) (h : ℝ) : Prop where
  /-- The shapes of the list are different. -/
  different : Function.Injective C.coord
  /-- In each row a ≥ 1, and ϱ, λ and μ are places before the row. -/
  rows : C.sheet.Linked
  shifts : ∀ A T D, ∀ d ∈ C.claims.shifts A T D, d.val.child = D
  /-- p(A,T), r(A,T) and v(T) by the first letter. `base` belongs to the words with the first letter X and to a word that
  is already complete, and `close A T S` is `peel A T S` + [S = o_j or S = ∅] h^j `restart A T`. -/
  rest : ∀ A T S y, Reach C.sheet (C.claims.rest A T S y)
    (C.claims.base A T S y ++ Claims.guarded A S (C.claims.close A T S))
  nil : ∀ A T, C.claims.peel A T [] = []
  /-- The next tree of the Y. It is a single vertex, or its other vertices are read together with the first trees of AT.
  The factor is h if A ≠ ∅, and otherwise it cancels with the free cut. -/
  peel : ∀ A T a S, Reach C.sheet (C.claims.peel A T (a :: S))
    (Form.times (Form.pow (if A = [] then 0 else 1))
      ((if [] = MaskedJoins.children a then C.claims.base A T S true ++ Claims.guarded A S (C.claims.peel A T S)
        else []) ++
        (C.claims.shifts A T (MaskedJoins.children a)).toList.flatMap fun d ↦
          C.claims.rest d.val.active d.val.tail S true))
  /-- The return at S = ∅, with the shapes J of the list. -/
  restart : ∀ A T, Reach C.sheet (C.claims.restart A T)
    (Form.times (if A = [] then Form.pow 0 else C.claims.inverse.2)
      ((List.finRange n).flatMap fun j ↦
        Form.times [(1,0,[1 + j.val])] (C.claims.peel A T (C.coord j).val)))
  /-- Γ_v(I) = h^(t(I)) z(I)(∅). -/
  start : ∀ I, Reach C.sheet (C.claims.start I) (Form.times (Form.pow I.val.length)
    (C.claims.opening [] I.val [] false ++ C.claims.close [] I.val []))
  full : ∀ I, Reach C.sheet (C.claims.full I) (Form.times (C.claims.start I) C.claims.inverse.1)
  alignedNil : C.claims.aligned [] [] = Form.pow 0
  aligned : ∀ d J a I, Reach C.sheet (C.claims.aligned (d :: J) (a :: I))
    (Form.times (C.claims.cellForm (n := n) d a) (C.claims.aligned J I))
  unequal : ∀ J I, J.length ≠ I.length → C.claims.aligned J I = []
  /-- The claims for 1/(1-U(v)) and 1/(1-Λ(v)) are the sums of U(v)^i for i < 32 and of Λ(v)^i for i < 16. -/
  inverse : ∀ (v : Shape m → ℝ) (y : ℕ → ℝ), C.sheet.Values h (v ∘ shapeAt C) y →
    C.claims.inverse.1.value h y = ∑ i ∈ range 32, U v ^ i ∧
    C.claims.inverse.2.value h y = ∑ i ∈ range 16, Lam h v ^ i
  /-- The output of the shape J of the list and the sum of Γ_v(I)/(1-U(v)) ∏ τ̂(D_i,A_i) over a set of shapes I. -/
  output : ∀ j, Reach C.sheet [(1,(C.sheet.out j).1,[(C.sheet.out j).2])]
    (C.claims.starts.toList.flatMap fun I ↦ Form.times (C.claims.aligned (C.coord j).val I.val) (C.claims.full I))

/-! ## The lemma -/

theorem geom_le {x : ℝ} (nn : 0 ≤ x) (lt : x < 1) (k : ℕ) : ∑ i ∈ range k, x ^ i ≤ (1 - x)⁻¹ := by
  rw [← one_div,le_div_iff₀ (sub_pos.mpr lt),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg nn _)

theorem closed_of {C : SparsePacket hm ∅ n} {h : ℝ} (price : MaskedJoins.PriceOK h) (R : RecursionTest C h) :
    C.claims.Closed (reading hm ∅) C.coord h C.sheet where
  child := R.shifts
  rest := R.rest
  nil := R.nil
  peel := R.peel
  restart := by
    rw [show (reading hm ∅).forest = fun I ↦ I from funext (forest_id hm ∅)]
    exact R.restart
  start := by
    rw [show (reading hm ∅).forest = fun I ↦ I from funext (forest_id hm ∅)]
    exact R.start
  full := R.full
  alignedNil := R.alignedNil
  aligned := R.aligned
  unequal := R.unequal
  inverse w hw y hy := by
    let v (I : Shape m) : ℝ := w (shapeEquiv hm ∅ I)
    have back : pull hm ∅ v = w := rfl
    have nn : 0 ≤ v := fun I ↦ hw.1 (shapeEquiv hm ∅ I)
    have eu : BlockRenewal.U w = U v := (u_eq hm ∅ v).symm
    have el : MaskedJoins.discount h w = Lam h v := lam_eq hm h v
    obtain ⟨a,b⟩ := R.inverse v y hy
    obtain ⟨l0,l1⟩ := MaskedJoins.discount_bounds price.1.le price.2 hw.1
    have lt := hw.2
    rw [eu] at l1 lt
    rw [el] at l0 l1
    rw [a,b,eu,el]
    exact ⟨geom_le (u_nonneg nn) lt _,geom_le l0 (l1.trans_lt lt) _⟩
  output := R.output

theorem tau_low {C : SparsePacket hm ∅ n} {p : ℚ} (lo : 1 / 4 ≤ p) (hi : p < 1 / 2) (test : CoefficientTest C p)
    (d a : Tree) (i : ℕ) (e : C.claims.cell d a = some i) : ∃ k, C.sheet.constants[i]? = some k ∧
      (k : ℝ) / C.sheet.scale ≤
        MaskedJoins.entry (B := trees hm ∅) (TreeCoefficients.table hm ∅ (p : ℝ)) d a := by
  have lo' : 1 / 4 ≤ (p : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo
    push_cast at h
    exact h
  have hi' : (p : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hi
    push_cast at h
    exact h
  obtain ⟨D,rfl⟩ := children d
  obtain ⟨A,rfl⟩ := children a
  obtain ⟨range,k,at',le⟩ := test.tau D A i e
  have low := (lemma_lowvalues m lo hi C.grid.z C.grid.v test.nonneg test.T1 test.T2 A D range).1
  have value := (formula_tauZ (by linarith : 0 < (p : ℝ)) hi' A D).2
  have used : MaskedJoins.Used (trees hm ∅) (node D) :=
    used_tree (by rw [node_eq,MaskedJoins.children_node]; exact range.2.1)
  have used' : MaskedJoins.Used (trees hm ∅) (node A) :=
    used_tree (by rw [node_eq,MaskedJoins.children_node]; exact range.1)
  refine ⟨k,at',?_⟩
  have key := MaskedJoins.entry_key (B := trees hm ∅) (TreeCoefficients.table hm ∅ (p : ℝ))
    (⟨node D,used⟩,⟨node A,used'⟩)
  refine le_trans ?_ ((value.symm.trans (tau_eq (by linarith) hi' (node D) (node A))).trans key.symm).le
  have le' := (Rat.cast_le (K := ℝ)).mpr le
  push_cast at le'
  exact le'.trans (mul_le_mul_of_nonneg_left low (by positivity))

/-- The lemma on the map G. Let m ≥ 2 and let p be rational with 1/4 ≤ p < 1/2. Suppose that the data pass the
coefficient test and the recursion test. If v ≥ 0 and U(v) < 1, then 0 ≤ G(v) ≤ Φ(v) at every shape, where Φ = Φ_{τ_p}. -/
theorem lemma_below (C : SparsePacket hm ∅ n) {p : ℚ} (lo : 1 / 4 ≤ p) (hi : p < 1 / 2)
    (coefficients : CoefficientTest C p) (recursion : RecursionTest C (1 - (p : ℝ))) (v : Shape m → ℝ) (hv : 0 ≤ v)
    (hu : U v < 1) :
    0 ≤ mapG C (1 - p) v ∧ mapG C (1 - p) v ≤ Phi p (tau p) v := by
  have lo' : 1 / 4 ≤ (p : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr lo
    push_cast at h
    exact h
  have hi' : (p : ℝ) < 1 / 2 := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hi
    push_cast at h
    exact h
  have price := MaskedJoins.price_ok lo' hi'
  have : Finite (BlockRenewal.Index (trees hm ∅)) := index_finite hm ∅
  have inside : MaskedJoins.Inside (pull hm ∅ v) := ⟨pull_nonneg hm ∅ hv,(u_eq hm ∅ v).symm.trans_lt hu⟩
  have step (J : Shape m) : Phi p (tau p) v J =
      (reading hm ∅).step price (TreeCoefficients.table hm ∅ p) (pull hm ∅ v) (shapeEquiv hm ∅ J) := by
    rw [step_tau hm ∅ (by linarith) hi' price]
    exact congrFun (phi_eq hm price ∅ (tau p) hv hu).2 (shapeEquiv hm ∅ J)
  have different : Function.Injective (shapeAt C) := (shapeEquiv hm ∅).symm.injective.comp recursion.different
  have at' (J : Shape m) : 0 ≤ mapG C (1 - p) v J ∧ mapG C (1 - p) v J ≤ Phi p (tau p) v J := by
    rw [step]
    unfold mapG Sheet.extended
    by_cases e : ∃ j, shapeAt C j = J
    · obtain ⟨j,rfl⟩ := e
      rw [different.extend_apply]
      exact outputs_lower (reading hm ∅) price C.sheet C.coord C.claims (TreeCoefficients.table hm ∅ p) recursion.rows
        recursion.different (table_nn hm ∅ p) (tau_low lo hi coefficients) (closed_of price recursion) (pull hm ∅ v)
        inside j
    · rw [Function.extend_apply' _ _ _ e]
      exact ⟨le_rfl,step_nn price inside (table_nn hm ∅ p) _⟩
  exact ⟨fun J ↦ (at' J).1,fun J ↦ (at' J).2⟩

end
end PaperLower

/-- info: 'PaperLower.lemma_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_below
