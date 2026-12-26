import Growth1324.Upper.Check.Guards.CoefficientReads

open Assembly FreeRound Graph.Binding.Mask
namespace Coefficient

/-- H factors the discarded coordinates of each feature through z.
The last two fields supply upper bounds on the norm after applying H. -/
structure Transfer (n : ℕ) where
  m : ℕ
  H : Fin m → Row
  V : Row
  z : Fin n → Fin m → ℚ
  dest : ℕ → ℕ → ℚ
  label : ℕ → ℚ

def lost (width : ℕ) (x : Row) : Row :=
  fun j => if width ≤ j.val ∧ j.val < 20 then x j else 0

def sq {m : ℕ} (x : Fin m → ℚ) := ∑ k, x k ^ 2

variable {n : ℕ} (b : PayCheck.Book n) (P : Policy) (M : Transfer n)

def factor :=
  decide (∀ j : Field, j ≠ 0 → j.val < 20 → M.V j = 0) &&
    PayCheck.every fun i : Fin n =>
      let f := unpack (b.φ i)
      decide ((∀ j, lost P.width f j = mix M.H (M.z i) j) ∧
        0 ≤ eval f M.V ∧ sq (M.z i) ≤ eval f M.V ^ 2)

def major (x : Row) (g : ℚ) : Row := fun j =>
  x j - lost P.width x j + g * M.V j

def formed (x : Row) (g : ℚ) (w : Vec) :=
  decide (0 ≤ g ∧ sq (fun k => eval x (M.H k)) ≤ g^2) &&
  padded P.width w &&
  PayCheck.every fun j =>
    if j = 0 ∨ 20 ≤ j.val then ceilingOK (major P M x g j) (unpack w j)
    else decide (major P M x g j = unpack w j)

theorem cs {m : ℕ} {x z : Fin m → ℚ} {g v : ℚ}
    (hg : 0 ≤ g) (hv : 0 ≤ v) (hx : sq x ≤ g^2) (hz : sq z ≤ v^2) :
    (∑ k, x k * z k) ≤ g * v := by
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x z).trans
    (mul_le_mul hx hz (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  exact (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg (mul_nonneg hg hv)))

theorem dropped (width : ℕ) (f x : Row) :
    eval f (lost width x) = eval x (lost width f) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [lost,mul_ite,mul_zero,mul_comm]

theorem major_bound (hf : factor b P M = true) (i : Fin n) (x : Row) (g : ℚ)
    (hg : 0 ≤ g) (hx : sq (fun k => eval x (M.H k)) ≤ g^2) :
    eval (unpack (b.φ i)) x ≤ eval (unpack (b.φ i)) (major P M x g) := by
  obtain ⟨expr,sign,size⟩ := of_decide_eq_true
    (PayCheck.all_sites.mp (Bool.and_eq_true_iff.mp hf).2 i)
  have h : eval (unpack (b.φ i)) (lost P.width x) ≤ g * eval (unpack (b.φ i)) M.V := by
    rw [dropped,funext expr,eval_mix]
    exact cs hg sign hx size
  have eq (f : Row) : eval f (major P M x g) =
      eval f x - eval f (lost P.width x) + g * eval f M.V := by
    simp only [eval,major,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.mul_sum,mul_left_comm g]
  rw [eq]
  linarith only [h]

theorem direct_bound {f x : Row} {g : ℚ} {w : Vec} (s : siteOK P f = true)
    (h : formed P M x g w = true) : eval f (major P M x g) ≤ eval f (unpack w) := by
  unfold siteOK at s
  obtain ⟨_,_,one,ho,_⟩ := of_decide_eq_true s
  refine Finset.sum_le_sum fun j _ => ?_
  rw [formed,Bool.and_eq_true] at h
  have a := PayCheck.all_sites.mp h.2 j
  split at a
  next hj =>
    unfold ceilingOK at a
    refine mul_le_mul_of_nonneg_left (of_decide_eq_true a).1 ?_
    rcases hj with h0 | hω
    · rw [h0,one]
      exact zero_le_one
    exact ho j hω
  next => exact le_of_eq (congrArg (f j * ·) (of_decide_eq_true a))

def compareCopy (v : Vec) (g : ℚ) : Option Vec → Bool
  | none => false
  | some w => formed P M (unpack v) g w

theorem covers_of (hs : sites b P = true) (hf : factor b P M = true)
    (v : Vec) (g : ℚ) (w : Option Vec) (h : compareCopy P M v g w = true) :
    covers b v w = true := by
  cases w with
  | none => exact h
  | some w =>
    rw [compareCopy] at h
    have hw := h
    rw [formed,Bool.and_eq_true,Bool.and_eq_true] at h
    obtain ⟨sg,norm⟩ := of_decide_eq_true h.1.1
    rw [covers]
    apply PayCheck.all_sites.mpr
    intro i
    have le := (major_bound b P M hf i (unpack v) g sg norm).trans
      (direct_bound P M (PayCheck.all_sites.mp hs i) hw)
    rw [eval_word,eval_word,ExactGap.val,ExactGap.val,
      div_le_div_iff_of_pos_right (pow_pos ExactGap.posU 2)] at le
    rw [decide_eq_true_eq]
    exact_mod_cast le

variable (p : Plan) (u : CopiesInt)

def smallCopies :=
  PayCheck.every (fun t : Fin 392348 => PayCheck.every fun s : Fin 8 =>
    if Used p t s ∧ p.coarse t = false ∧ p.usc t < 256 ∧ (p.usc t).testBit s = true
    then compareCopy P M (b.out t s) (M.dest t s) (u.dest t s) else true) &&
  PayCheck.every fun l : Fin 6919 =>
    if 0 < l.val ∧ l.val ≤ 6918 ∧ p.labc l = true
    then compareCopy P M (b.label l) (M.label l) (u.label l) else true
/-- With the site and factor tests, the smaller copy checks imply the full copy test. -/
theorem copyGuard (hs : sites b P = true) (hf : factor b P M = true)
    (h : smallCopies b P M p u = true) : copyOK b p u = true := by
  rw [smallCopies,Bool.and_eq_true] at h
  obtain ⟨a,z⟩ := h
  unfold copyOK
  apply decide_eq_true
  constructor
  · intro t s
    have ok := PayCheck.all_sites.mp (PayCheck.all_sites.mp a t) s
    unfold targetOK
    split
    next need =>
      rw [ite_eq_left need] at ok
      exact covers_of b P M hs hf _ _ _ ok
    next => rfl
  intro l
  have ok := PayCheck.all_sites.mp z l
  unfold tagOK
  split
  next need =>
    rw [ite_eq_left need] at ok
    exact covers_of b P M hs hf _ _ _ ok
  next => rfl

end Coefficient
