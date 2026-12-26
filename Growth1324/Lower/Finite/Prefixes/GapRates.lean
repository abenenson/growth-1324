module

public import Growth1324.Lower.Finite.Prefixes.FixedSizeLimit

/-! # Synchronizing the traversal with the predictor

Start immediately after the virtual empty gap. At each of the next
gaps, including the one after the whole forest, use the record just
updated by that gap. No test is needed for the dummy rate at zero.
-/
@[expose] public section
namespace Domino.Motif.Frozen
open Forest Real Predictor Checker Checker.Direct Checker.Direct.Cuts
noncomputable section

variable {m : Menu} (t : Frozen m) (f : Forest)

def visits := (Context.gaps f ++ [f]).drop 1

def stateAt (j : ℕ) := ((visits f).take j).foldl Record.next initial.advance

def rateAt (j : ℕ) := t.actual (stateAt f j).trigger (stateAt f j).depth

theorem visits_length : (visits f).length = nodes f := by
  simp [visits,Context.gap_length]

theorem visited {j : ℕ} (hj : j < (visits f).length) :
    (Context.gaps f ++ [f])[j+1]? = some (visits f)[j] := by
  rw [first_gap,List.getElem?_cons_succ]
  exact List.getElem?_eq_getElem hj

theorem state_step {j : ℕ} (hj : j < (visits f).length) :
    stateAt f (j+1) = (stateAt f j).next (visits f)[j] := by
  unfold stateAt
  rw [List.take_succ_eq_append_getElem hj,List.foldl_append]
  rfl

theorem prefix_step {j : ℕ} (hj : j < nodes f) :
    t.prefixZ f (j+1) = t.prefixZ f j * t.rateAt f (j+1) := by
  have h : j < (visits f).length := (visits_length f).symm ▸ hj
  change exp (t.scanLog initial.advance ((visits f).take (j+1))) = _
  rw [List.take_succ_eq_append_getElem h,t.scan_append,scanLog,scanLog,add_zero,exp_add,
    exp_log (t.actual_pos _ _),rateAt,state_step f h]
  rfl

theorem prefix_product (d : Driver) (same : ∀ j < nodes f, d.r (j+1) = t.rateAt f (j+1))
    {j : ℕ} (hj : j ≤ nodes f) : d.Z j = t.prefixZ f j := by
  induction j with
  | zero => simp [Driver.Z,prefixZ,scanLog]
  | succ j ih =>
    rw [Driver.Z,ih (by omega),same j hj,t.prefix_step f hj]

open Finset Jump

variable (p : Code) (z d : ℝ)

/-- A unit step for the empty extension, and every eligible single
jump. The empty label and the singleton both pay at distance one. -/
def ordinary (i j : ℕ) :=
  (if i+1 = j then (1:ℝ) else 0) +
    ∑ u ∈ jumps p, if u.1 = j ∧ fromGap u = i then single z d p u else 0

variable {p} {g : ℕ} {r : ℝ}

theorem at_prefix (hr : SmallRoot g r) (hp : Normal p) (j : ℕ) :
    run (Cuts.rate g) (den g r) (p.take j) =
      1 + ∑ u ∈ jumps p, if u.1 ≤ j then single (Cuts.rate g) (den g r) p u *
        run (Cuts.rate g) (den g r) (Jump.before p u) else 0 := by
  rw [last_run hr (hp.take j),jumps_take,← sum_filter]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  rw [single,single,label_take hu,before_take hu]

theorem ordinary_step (hr : SmallRoot g r) (hp : Normal p) (n : ℕ) :
    run (Cuts.rate g) (den g r) (p.take (n+1)) =
      ∑ i ∈ range (n+1), run (Cuts.rate g) (den g r) (p.take i) *
        ordinary p (Cuts.rate g) (den g r) i (n+1) := by
  simp only [ordinary,mul_add,mul_sum,sum_add_distrib,Nat.succ.injEq,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq' _ n,ite_eq_left (mem_range.mpr (Nat.lt_succ_self _)),sum_comm,
    at_prefix hr hp,at_prefix hr hp n,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u hu ↦ ?_
  by_cases h : u.1 = n+1
  · have e := from_lt hu
    simp [h,sum_ite_eq,mem_range,show fromGap u < n+1 by omega,Jump.before,mul_comm]
  · simp [h,show u.1 ≤ n+1 ↔ u.1 ≤ n by omega]

open Transport Transport.Gibbs

variable {κ : Type} [Fintype κ] {B : Prices κ} {M : Code → κ → ℝ}
variable (hr : SmallRoot g r) (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
  (X : κ → ℝ) (hx : ∀ i, X i ∈ scores)

/-- Discount the actual color masses before differencing the bills. -/
def driver (discount : κ → ℝ) : Driver where
  Q := ordinary (Context.code f) (Cuts.rate g) (den g r)
  M i j := if i < j then
    ∑ k, M (Jump.suffix ((Context.code f).take j) i) k * discount k else 0
  strict _ _ h := ite_eq_right (not_lt.mpr h)
  R j := run (Cuts.rate g) (den g r) ((Context.code f).take j)
  initial := by simp [run,Cuts.paths]
  runs := ordinary_step hr (Context.code_whole f).1
  r := t.rateAt f
  positive _ := t.actual_pos _ _

def rebuild (a : Fin 80) (discount point : κ → ℝ) (c : Chain t)
    (feasible : ∀ i, point i ∈ Transport.box)
    (pay : ∀ i, discount i ≤ Network.trial (X i - site a) (point i))
    (steps : ∀ n < nodes f, c.Terminal (t.driver f (M := M) hr discount) (stateAt f) n) :
    (t.network hr rows X hx f).Rebuilt a where
  driver := t.driver f (M := M) hr discount
  rates j := by
    apply t.prefix_product f _ (fun _ _ ↦ rfl)
    rw [← Context.code_length f]
    exact Nat.le_of_lt_succ j.isLt
  runs _ := rfl
  point _ i := point i.2
  feasible _ _ := feasible _
  lower j i hij := by
    have h : i.val < j.val := hij
    simp only [driver,network,sampler,ite_eq_left h]
    exact sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (pay k) ((rows _).nn hr k)
  menu := m
  frozen := t
  chain := c
  state := stateAt f
  initial := rfl
  check := by rw [Context.code_length]; exact steps

include hr in
theorem ordinary_nonneg (p : Code) (i j : ℕ) :
    0 ≤ ordinary p (Cuts.rate g) (den g r) i j := by
  unfold ordinary
  apply add_nonneg
  · split <;> norm_num
  refine sum_nonneg fun u _ ↦ ?_
  split
  · exact single_nn hr p u
  exact le_rfl

theorem empty_step (i : ℕ) {n : ℕ} (h : n < (visits f).length)
    (empty : (visits f)[n] = .nil) :
    ordinary (Context.code f) z d i (n+1) =
      if i = n then 1 + retained z [] [] / d else 0 := by
  have w := Context.gap_width (visited f h)
  rw [empty,nodes] at w
  let u : Index := ⟨n+1,n+1⟩
  have hu : u ∈ jumps (Context.code f) := by
    rw [visits_length] at h
    rw [Jump.mem_iff,Context.code_length]
    simp only [u,w]
    omega
  rw [ordinary,sum_eq_single_of_mem u hu]
  · have e : label (Context.code f) u = [] := by simp [label,part,u,clip]
    rw [single,e]
    by_cases k : i = n
    · simp [u,fromGap,k]
    simp [u,fromGap,k,Ne.symm k]
  intro x hx ne
  refine ite_eq_right fun hx' ↦ ne ?_
  obtain ⟨j,l⟩ := x
  have e : j = n+1 := hx'.1
  subst j
  have a := bounds hx
  simp only [w] at a
  rw [show l = n+1 by omega]

/-- At an empty gap the signed bill tests just one earlier marked
interval. Its vanishing is precisely the ordinary extension identity. -/
theorem empty_bill (discount : κ → ℝ) (i : ℕ) {n : ℕ} (h : n < (visits f).length)
    (empty : (visits f)[n] = .nil) :
    let D := t.driver f (M := M) hr discount
    D.bill i (n+1) = D.M i (n+1) -
      D.M i n * (1 + retained (Cuts.rate g) [] [] / den g r) := by
  intro D
  have e (k : ℕ) : D.Q k (n+1) = if k = n then
      1 + retained (Cuts.rate g) [] [] / den g r else 0 := empty_step f _ _ k h empty
  rw [Driver.bill]
  simp only [e,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.lt_succ_self,ite_true]

end
end Domino.Motif.Frozen
