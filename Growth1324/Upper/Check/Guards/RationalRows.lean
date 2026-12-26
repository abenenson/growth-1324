import Growth1324.Upper.Rounding.Dual.RowBound

open Folded Signed Signed.Gap.RealGap
namespace Assembly

abbrev QMat (I J : Type) := I → Pay J

variable {I J : Type}

noncomputable def realMat (A : QMat I J) : Mat I J := fun i => liftPay (A i)
def qmv [Fintype J] (A : QMat I J) (x : Pay J) : Pay I := fun i => ∑ j, A i j * x j
def qslots (A : QMat I J) : QMat (Fin 8 × I) (Fin 8 × J) :=
  fun i j => if i.1 = j.1 then A i.2 j.2 else 0

theorem cast_mv [Fintype J] (A : QMat I J) (x : Pay J) :
    liftPay (qmv A x) = mv (realMat A) (liftPay x) := by
  funext i
  simp only [liftPay,qmv,Rat.cast_sum,Rat.cast_mul,mv,dot,realMat]

theorem cast_slots (A : QMat I J) : realMat (qslots A) = slots (realMat A) := by
  funext i j
  simp only [realMat,liftPay,qslots,slots]
  split <;> simp

variable {k r : ℕ}

def prev (x : Pay (Fin 8 × Fin k)) (j : Fin k) : ℕ → ℚ
  | 0 => 0
  | t+1 => if h : t < 8 then x (⟨t,h⟩,j) else 0

theorem cast_prev (x : Pay (Fin 8 × Fin k)) (j : Fin k) (t : ℕ) :
    (prev x j t : ℝ) = before (liftPay x) j t := by
  cases t with
  | zero => simp [prev,before]
  | succ t =>
    rw [prev,before]
    split <;> simp [liftPay]

def normOK (H : QMat (Fin r) (Fin 8 × Fin k)) (σ x : Pay (Fin 8 × Fin k)) (g : ℚ) :=
  decide (0 ≤ g ∧ ((∑ i, qmv H x i ^ 2) +
    ∑ j, (σ j * (x j - prev x j.2 j.1.val)) ^ 2) ≤ g^2)

theorem norm_bound {H : QMat (Fin r) (Fin 8 × Fin k)} {σ x : Pay (Fin 8 × Fin k)} {g : ℚ}
    (h : normOK H σ x g = true) :
    gauge (reserve 8 (Fin k)) (realMat H) (liftPay σ) (liftPay x) ≤ (g : ℝ) := by
  unfold normOK at h
  obtain ⟨sign,hs⟩ := of_decide_eq_true h
  apply Real.sqrt_le_iff.mpr
  refine ⟨Rat.cast_nonneg.mpr sign,?_⟩
  have p := (Rat.cast_le (K := ℝ)).mpr hs
  simp only [Rat.cast_add,Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,cast_prev] at p
  unfold gaugeSq energy
  rw [← cast_mv]
  exact p

def columnOK [Fintype I] [Fintype J] (α : ℚ) (M : Kernel I) (F R : QMat I J) :=
  decide (∀ i j, step α M (fun u => F u j) (fun u => R u j) i ≤ R i j)

theorem column_bound [Fintype I] [Fintype J] {α : ℚ} {M : Kernel I} {F R : QMat I J}
    (h : columnOK α M F R = true) (i : I) (j : J) :
    (α : ℝ) * realMat F i j + (1-(α : ℝ)) * token M (tr (realMat R) j) i ≤
      realMat R i j := by
  unfold columnOK at h
  have bound := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h i j)
  rw [castStep] at bound
  exact bound

end Assembly
