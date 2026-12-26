import Growth1324.Upper.Reader.Token
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

open Filter Topology Signed Signed.Gap Signed.Gap.RealGap
noncomputable section
namespace GapHistory
variable {I : Type} {α : ℚ} {B : Kernel I}

/-- Surviving paths immediately before decision k. No stop factor at the cut. -/
def active (α : ℚ) (B : Kernel I) : ℕ → I → List (Path I)
  | 0, i => [⟨[],i,1⟩]
  | k+1, i => (B i).flatMap fun e ↦ (active α B k e.1).map (extend α e)

def collect (X : I → ℝ) (ps : List (Path I)) : ℝ :=
  (ps.map fun p ↦ (p.weight : ℝ) * X p.last).sum

def front (α : ℚ) (B : Kernel I) (X : I → ℝ) : ℕ → I → ℝ
  | 0, i => X i
  | k+1, i => (1-(α : ℝ)) * row (front α B X k) (B i)

def stop (α : ℚ) (X : I → ℝ) (i : I) := (α : ℝ) * X i

theorem listed (X : I → ℝ) (ps : I → List (Path I)) (r : Row I) :
    collect X (r.flatMap fun e ↦ (ps e.1).map (extend α e)) =
      (1-(α : ℝ)) * row (fun i ↦ collect X (ps i)) r := by
  induction r with
  | nil => simp [collect, row]
  | cons e r ih =>
    rw [List.flatMap_cons]
    have ex : collect X ((ps e.1).map (extend α e)) =
        (1-(α : ℝ)) * (e.2 : ℝ) * collect X (ps e.1) := by
      induction ps e.1 with
      | nil => simp [collect]
      | cons p l hp =>
        simp only [collect, List.map_cons, List.sum_cons, extend, Rat.cast_mul, Rat.cast_sub,
          Rat.cast_one] at hp ⊢
        rw [hp, mul_add, mul_assoc]
    unfold collect at ex ih ⊢
    rw [List.map_append,List.sum_append,ex,ih]
    simp only [row,List.map_cons,List.sum_cons]
    rw [mul_add, mul_assoc]

theorem survivors (X : I → ℝ) (k : ℕ) (i : I) :
    collect X (active α B k i) = front α B X k i := by
  induction k generalizing i with
  | zero => simp [collect, active, front]
  | succ k ih => rw [active, listed, funext ih, front]

theorem continuation (X : I → ℝ) (n m : ℕ) (i : I) :
    collect X (later α B m n i) = front α B (partialPay α B X m) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ k ih => rw [later, listed, funext ih, front]

theorem depth (X : I → ℝ) (k : ℕ) (i : I) :
    collect X (later α B 1 k i) = front α B (stop α X) k i := by
  have e : partialPay α B X 1 = stop α X := by
    funext j
    simp [partialPay, paths, stop]
    induction B j with
    | nil => rfl
    | cons e r ih => exact ih
  rw [continuation, e]

theorem stepPay (X : I → ℝ) (m : ℕ) (i : I) :
    partialPay α B X (m+1) i =
      stop α X i + (1-(α : ℝ)) * row (partialPay α B X m) (B i) := by
  unfold partialPay
  rw [paths,List.map_cons,List.sum_cons]
  exact congrArg (stop α X i + ·) (listed X (paths α B m) (B i))

theorem rowPlus (X Y : I → ℝ) (r : Row I) :
    row (fun i ↦ X i + Y i) r = row X r + row Y r := by
  induction r with
  | nil => simp [row]
  | cons p r ih =>
    change (p.2 : ℝ) * (X p.1 + Y p.1) + row (fun i ↦ X i + Y i) r =
      ((p.2 : ℝ) * X p.1 + row X r) + ((p.2 : ℝ) * Y p.1 + row Y r)
    rw [ih,mul_add]
    ac_rfl

/-- The second term restores precisely the active continuations. -/
theorem cut (X : I → ℝ) (n m : ℕ) (i : I) :
    partialPay α B X (n+m) i =
      partialPay α B X n i + front α B (partialPay α B X m) n i := by
  induction n generalizing i with
  | zero => rw [Nat.zero_add,front,show partialPay α B X 0 i = 0 from rfl,zero_add]
  | succ n ih =>
    rw [Nat.succ_add, stepPay, stepPay X n, funext ih, rowPlus, mul_add, front, add_assoc]

theorem increment (X : I → ℝ) (n : ℕ) (i : I) :
    front α B (stop α X) n i = partialPay α B X (n+1) i - partialPay α B X n i := by
  rw [← depth, continuation, cut X n 1, add_sub_cancel_left]

theorem rowBoundReal {X : I → ℝ} {K : ℝ} (b : ∀ i, |X i| ≤ K)
    (r : Row I) (w : ∀ e ∈ r, 0 ≤ e.2) :
    |row X r| ≤ (mass r : ℝ) * K := by
  induction r with
  | nil => simp [row,mass]
  | cons e r ih =>
    change |(e.2 : ℝ) * X e.1 + row X r| ≤ _
    rw [mass,Rat.cast_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun p hp ↦ w p (List.mem_cons_of_mem _ hp))))
    have a := Rat.cast_nonneg (K := ℝ) |>.mpr (w e List.mem_cons_self)
    rw [abs_mul,abs_of_nonneg a]
    exact mul_le_mul_of_nonneg_left (b _) a

theorem frontBound (h : Law α B) {X : I → ℝ} {K : ℝ} (b : ∀ i, |X i| ≤ K)
    (n : ℕ) (i : I) : |front α B X n i| ≤ K * (1-(α : ℝ))^n := by
  have q : 0 ≤ 1-(α : ℝ) := sub_nonneg.mpr (by exact_mod_cast h.one)
  induction n generalizing i with
  | zero => simpa [front] using b i
  | succ n ih =>
    rw [front,abs_mul,abs_of_nonneg q,pow_succ,← mul_assoc,mul_comm _ (1-(α : ℝ))]
    apply mul_le_mul_of_nonneg_left _ q
    exact (rowBoundReal ih (B i) (h.weights i)).trans
      (mul_le_of_le_one_left ((abs_nonneg _).trans (ih i)) (by exact_mod_cast h.bound i))

theorem series [Finite I] (h : Law α B) (X : I → ℝ) (i : I) :
    HasSum (fun k ↦ front α B (stop α X) k i) (value α B X i) := by
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨j,b⟩ := Finite.exists_max (fun j ↦ |stop α X j|)
  have q : 0 ≤ 1-(α : ℝ) := sub_nonneg.mpr (by exact_mod_cast h.one)
  have lt : 1-(α : ℝ) < 1 := sub_lt_self _ (Rat.cast_pos.mpr h.pos)
  have s : Summable (fun k ↦ front α B (stop α X) k i) :=
    Summable.of_abs (.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ frontBound h b k i)
      ((summable_geometric_of_lt_one q lt).mul_left _))
  have t := s.hasSum.tendsto_sum_nat
  simp only [increment, Finset.sum_range_sub (fun n ↦ partialPay α B X n i),
    show partialPay α B X 0 i = 0 from rfl, sub_zero] at t
  rw [value, t.limUnder_eq]
  simpa only [increment] using s.hasSum

end GapHistory
