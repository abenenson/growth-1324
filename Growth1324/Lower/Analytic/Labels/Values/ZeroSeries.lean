module

public import Growth1324.Lower.Analytic.Labels.Slices.ThreeMarkers

/-! # Kernel-evaluable anchor cells

`seedTable` fills most entries with `around`, a floor of a real number that the kernel cannot evaluate.
This file replaces `around` where the certified cells already determine the anchor, and names the rest.

* Section 1: three anchors in closed form, from a pointwise identity of the observables.
* Sections 2 to 5: every `(none, false, u)`, from Taylor cells at the red root. The analytic facts are the
  theorems `end_exact`, `end_exact_state`, `end_exact_parent` and `end_red`. No new number is needed.
* Section 6 obtains `(some d, false, nil)` from two integers that pass `rootValue` at the red root.
* Section 7: a strict gate. An entry without a certificate is refused. It is never filled in. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Det
open Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 4096

/-- The actual turn size and the red root at that size. -/
abbrev τ : ℝ := actual.point.2.1
abbrev redAt : ℝ := Eight.p τ

theorem redAt_mem : redAt ∈ Ioo 0 actual.marker :=
  ⟨(p_bounds actual.cert.turn.size_pos actual.cert.turn.upper).1,actual.cert.off.small⟩

/-! ## 1. Three anchors in closed form -/

theorem mirror_ne {f : Forest} (h : f ≠ .nil) : f.mirror ≠ .nil := by
  intro z
  apply h
  have e := congrArg Forest.mirror z
  rw [Forest.mirror_mirror] at e
  exact e

theorem join_ne {c a : Forest} (h : leaf ≠ .node c a) : c.join a ≠ .nil := by
  intro z
  apply h
  cases c with
  | nil =>
    have e : a = .nil := z
    rw [e]
    rfl
  | node x y => exact absurd z (by simp [Forest.join])

/-- Every nonempty forest passes through the leaf, because promotion removes one vertex at a time. -/
theorem censor_leaf (n : ℕ) : ∀ f : Forest, nodes f ≤ n → f ≠ .nil → Rates.censored leaf f = 1 := by
  induction n with
  | zero =>
    intro f h ne
    cases f with
    | nil => exact absurd rfl ne
    | node c a => simp [nodes] at h
  | succ n ih =>
    intro f h ne
    cases f with
    | nil => exact absurd rfl ne
    | node c a =>
      rw [censored_node]
      by_cases e : leaf = .node c a
      · obtain ⟨rfl,rfl⟩ := node.inj e.symm
        have z : Rates.censored leaf (Forest.nil.join .nil) = 0 := censored_nil leaf
        rw [z,ite_eq_left e,add_zero]
      rw [ite_eq_right e,zero_add]
      refine ih _ ?_ (join_ne e)
      rw [nodes] at h
      rw [nodes_join]
      omega

theorem blank_seen (f : Forest) : labelObs none false .nil f = if f = .nil then 1 else 0 := by
  change uEvent false .nil f = _
  rw [u_exact]
  by_cases h : f = .nil
  · subst h
    rfl
  rw [ite_eq_right h,ite_eq_right (mirror_ne h).symm]

theorem leaf_seen (f : Forest) : labelObs none true leaf f = if f = .nil then 0 else 1 := by
  change uEvent true leaf f = _
  rw [u_censored]
  by_cases h : f = .nil
  · subst h
    exact (censored_nil leaf).trans (ite_eq_left rfl).symm
  rw [ite_eq_right h]
  exact censor_leaf _ _ le_rfl (mirror_ne h)

/-- At depth zero every root is deep enough, and exactly the last one has nothing after it. -/
theorem depth_seen (f : Forest) : labelObs (some 0) false .nil f = if f = .nil then 0 else 1 := by
  change vEvent false .nil 0 f = _
  induction f with
  | nil => rfl
  | node c a _ ih =>
    rw [vEvent,ih,u_exact,ite_eq_left (Nat.zero_le _)]
    by_cases h : a = .nil
    · subst h
      simp [Forest.mirror]
    rw [ite_eq_right h,ite_eq_right (mirror_ne h).symm,zero_add]
    exact (ite_eq_right (by simp)).symm

theorem base_summable : Summable (fun p ↦ τ ^ size p * reference p) :=
  Physical.unmarked actual.cert.turn.sum_end actual.cert.turn.pos.le actual.cert.turn.size_pos.le

/-- An observable that sees every nonempty forest once has the anchor `base - blank`. -/
theorem base_split {G : Obs} (e : ∀ f, G f = if f = .nil then 0 else 1) :
    (∑' p, τ ^ size p * reference p * G p.1) = baseValue τ-anchored none false .nil τ := by
  have pos (p : Pair) : 0 ≤ τ ^ size p * reference p :=
    mul_nonneg (pow_nonneg actual.cert.turn.size_pos.le _) (reference_nn p)
  have b : Summable (fun p ↦ τ ^ size p * reference p * labelObs none false .nil p.1) :=
    Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (pos p) (u_range _ _ _).1)
      (fun p ↦ mul_le_of_le_one_right (pos p) (u_range _ _ _).2) base_summable
  rw [baseValue,anchored,← base_summable.tsum_sub b]
  refine tsum_congr fun p ↦ ?_
  rw [e,blank_seen]
  split <;> ring

/-- Entry `(none, true, leaf)`. -/
theorem marked_leaf : anchored none true leaf τ = baseValue τ-anchored none false .nil τ :=
  base_split leaf_seen

/-- Entry `(some 0, false, nil)`. It is the same number. -/
theorem depth_zero : anchored (some 0) false .nil τ = baseValue τ-anchored none false .nil τ :=
  base_split depth_seen

/-- The computed seed again, now without a slice certificate: it is `u` at the turn size. -/
theorem blank_anchor : anchored none false .nil τ = Eight.u τ := by
  have t := actual.cert.turn
  have hp := (p_bounds t.size_pos t.upper).1
  have hv := (v_bounds t.size_pos.le t.upper).1
  have ht := t.size_pos
  have hx := x_pos
  have b : chosen.cs redAt τ*Eight.u τ = 1 := by
    have key (x t r v : ℝ) (hr : 0 < r) (e : r = t*x*v) : x*t*(1+1/r)*(v/(1+r)) = 1 := by
      have h : 1+r ≠ 0 := (add_pos one_pos hr).ne'
      have q : 1+1/r = (1+r)/r := by rw [add_div,div_self hr.ne',add_comm]
      have m : x*t*((1+r)/r)*(v/(1+r)) = t*x*v/r*((1+r)/(1+r)) := by ring
      rw [q,m,div_self h,mul_one,← e,div_self hr.ne']
    exact key chosen.x τ redAt (Eight.v τ) hp rfl
  have nz : chosen.cs redAt τ ≠ 0 := fun z ↦ by
    rw [z,zero_mul] at b
    exact zero_ne_one b
  have e := t.end_exact actual.cert.off none .nil
  rw [blank_blue] at e
  have j : chosen.J redAt τ unitSix = 1 := by simp [Weights.J,unitSix]
  refine e.trans ?_
  change chosen.J redAt τ unitSix/chosen.cs redAt τ = Eight.u τ
  rw [j,div_eq_iff nz,mul_comm]
  exact b.symm

def unitC : Num := redsC.u
def restC : Num := baseCell-unitC

theorem unitC_sound : Holds unitC (anchored none false .nil τ) := by
  rw [blank_anchor]
  exact reds_sound.u

theorem restC_sound : Holds restC (baseValue τ-anchored none false .nil τ) :=
  (cellSound 31).sub base_value.1 unitC_sound

/-! ## 2. Truncated Taylor series over any arithmetic -/

section Series
variable {α : Type} [Ops α] {n : ℕ}

/-- `n` is the length at which products and quotients are cut. Missing coefficients read as zero. -/
structure Ser (n : ℕ) (α : Type) where
  list : List α

def Ser.co (a : Ser n α) (i : ℕ) : α := a.list.getD i 0
def build (n : ℕ) (f : ℕ → α) : Ser n α := ⟨(List.range n).map f⟩

def upTo : ℕ → (ℕ → α) → α
  | 0, _ => 0
  | k+1, f => upTo k f+f k

/-- Coefficients of a quotient, one after the other. Only `b 0` is a divisor. -/
def quoL (a b : ℕ → α) : ℕ → List α
  | 0 => []
  | k+1 =>
    let q := quoL a b k
    q ++ [(a k-upTo k fun i ↦ q.getD i 0*b (k-i))/b 0]

instance serOps (n : ℕ) : Ops (Ser n α) where
  add a b := build n fun i ↦ a.co i+b.co i
  sub a b := build n fun i ↦ a.co i-b.co i
  mul a b := build n fun k ↦ upTo (k+1) fun i ↦ a.co i*b.co (k-i)
  div a b := ⟨quoL a.co b.co n⟩
  zero := ⟨[]⟩
  one := ⟨[1]⟩

def con (a : α) : Ser n α := ⟨[a]⟩
def var (a : α) : Ser n α := ⟨[a,1]⟩

/-- Drop both constant terms at a common zero where the denominator has a simple zero. One order is lost. -/
def zeroDiv (a b : Ser n α) : Ser n α := ⟨quoL (fun i ↦ a.co (i+1)) (fun i ↦ b.co (i+1)) n⟩

theorem co_build {f : ℕ → α} {i : ℕ} (h : i < n) : (build n f).co i = f i := by
  simp [Ser.co,build,List.getD_eq_getElem?_getD,h]

theorem quo_length (a b : ℕ → α) (k : ℕ) : (quoL a b k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [quoL,ih]

/-- A longer quotient list starts with the shorter one. -/
theorem quo_prefix (a b : ℕ → α) {m l i : ℕ} (le : m ≤ l) (hi : i < m) :
    (quoL a b l).getD i 0 = (quoL a b m).getD i 0 := by
  induction l, le using Nat.le_induction with
  | base => rfl
  | succ l le ih =>
    have len : i < (quoL a b l).length := by
      rw [quo_length]
      omega
    rw [← ih]
    simp [quoL,List.getD_eq_getElem?_getD,List.getElem?_append_left len]
end Series

/-! ## 3. Taylor cells of an analytic function -/

noncomputable instance fnOps : Ops (ℝ → ℝ) where

def tay (f : ℝ → ℝ) (s : ℝ) (i : ℕ) : ℝ := iteratedDeriv i f s/(i.factorial : ℝ)

theorem tay_zero (f : ℝ → ℝ) (s : ℝ) : tay f s 0 = f s := by
  simp [tay]

theorem tay_congr {f g : ℝ → ℝ} {s : ℝ} (e : f =ᶠ[𝓝 s] g) (i : ℕ) : tay f s i = tay g s i := by
  rw [tay,tay,(e.iteratedDeriv i).eq_of_nhds]

theorem upTo_real (k : ℕ) (f : ℕ → ℝ) : upTo k f = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ,← ih]
    rfl

theorem tay_mul {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s) (hg : AnalyticAt ℝ g s) (k : ℕ) :
    tay (f*g) s k = upTo (k+1) fun i ↦ tay f s i*tay g s (k-i) := by
  rw [upTo_real,tay,iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have c : ((k.choose i : ℕ) : ℝ)*(i.factorial : ℝ)*((k-i).factorial : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  have a : (i.factorial : ℝ) ≠ 0 := by positivity
  have b : ((k-i).factorial : ℝ) ≠ 0 := by positivity
  have d : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [tay,tay,div_mul_div_comm,div_eq_div_iff d (mul_ne_zero a b)]
  linear_combination iteratedDeriv i f s*iteratedDeriv (k-i) g s*c

section Quotient
variable {α ρ : Type} [Ops α] [Ops ρ] {rel : α → ρ → Prop} {safe : α → Prop} (H : Sound rel safe)
include H

theorem upTo_rel {f : ℕ → α} {F : ℕ → ρ} (k : ℕ) (h : ∀ i < k, rel (f i) (F i)) :
    rel (upTo k f) (upTo k F) := by
  induction k with
  | zero => exact H.zero
  | succ k ih => exact H.add (ih fun i hi ↦ h i (by omega)) (h k (by omega))

/-- One lemma for ordinary division and for division at a simple zero. -/
theorem quoL_rel {a b : ℕ → α} {A B Q : ℕ → ρ} {n : ℕ} (ha : ∀ i < n, rel (a i) (A i))
    (hb : ∀ i < n, rel (b i) (B i)) (g : safe (b 0))
    (e : ∀ k < n, Q k = (A k-upTo k fun i ↦ Q i*B (k-i))/B 0) :
    ∀ k ≤ n, (quoL a b k).length = k ∧ ∀ i < k, rel ((quoL a b k).getD i 0) (Q i) := by
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨rfl,fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro le
    obtain ⟨len,q⟩ := ih (by omega)
    have x : rel ((a k-upTo k fun i ↦ (quoL a b k).getD i 0*b (k-i))/b 0) (Q k) := by
      rw [e k (by omega)]
      exact H.div g (H.sub (ha k (by omega)) (upTo_rel H k fun i hi ↦
        H.mul (q i hi) (hb (k-i) (by omega)))) (hb 0 (by omega))
    refine ⟨by simp [quoL,len],fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · have r : (quoL a b (k+1)).getD i 0 = (quoL a b k).getD i 0 := by
        simp [quoL,List.getD_eq_getElem?_getD,List.getElem?_append_left (len.symm ▸ l)]
      rw [r]
      exact q i l
    have r : (quoL a b (i+1)).getD i 0 =
        (a i-upTo i fun j ↦ (quoL a b i).getD j 0*b (i-j))/b 0 := by
      simp [quoL,List.getD_eq_getElem?_getD,len]
    rw [r]
    exact x
end Quotient

/-- The first `m` coefficients of `a` enclose the Taylor coefficients of `f` at `s`. -/
def Taylor {n : ℕ} (m : ℕ) (s : ℝ) (a : Ser n Num) (f : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ f s ∧ ∀ i < m, Holds (a.co i) (tay f s i)

theorem Taylor.weaken {n m l : ℕ} {s : ℝ} {a : Ser n Num} {f : ℝ → ℝ} (h : Taylor m s a f)
    (le : l ≤ m) : Taylor l s a f := ⟨h.1,fun i hi ↦ h.2 i (hi.trans_le le)⟩

theorem Taylor.congr {n m : ℕ} {s : ℝ} {a : Ser n Num} {f g : ℝ → ℝ} (h : Taylor m s a f)
    (e : f =ᶠ[𝓝 s] g) : Taylor m s a g :=
  ⟨h.1.congr e,fun i hi ↦ tay_congr e i ▸ h.2 i hi⟩

theorem Taylor.head {n m : ℕ} {s : ℝ} {a : Ser n Num} {f : ℝ → ℝ} (h : Taylor m s a f)
    (pos : 0 < m) : Holds (a.co 0) (f s) := tay_zero f s ▸ h.2 0 pos

theorem con_sound {n m : ℕ} {s x : ℝ} {a : Num} (h : Holds a x) :
    Taylor m s (con a : Ser n Num) (fun _ ↦ x) := by
  refine ⟨analyticAt_const,fun i _ ↦ ?_⟩
  cases i with
  | zero => exact (tay_zero (fun _ ↦ x) s).symm ▸ h
  | succ i =>
    have e : tay (fun _ ↦ x) s (i+1) = 0 := by simp [tay,iteratedDeriv_const]
    rw [e]
    exact (cellSound 31).zero

theorem var_sound {n m : ℕ} {s : ℝ} {a : Num} (h : Holds a s) :
    Taylor m s (var a : Ser n Num) (fun y ↦ y) := by
  refine ⟨analyticAt_id,fun i _ ↦ ?_⟩
  match i with
  | 0 => exact (tay_zero (fun y ↦ y) s).symm ▸ h
  | 1 =>
    have e : tay (fun y ↦ y) s 1 = 1 := by simp [tay,iteratedDeriv_one]
    rw [e]
    exact (cellSound 31).one
  | i+2 =>
    have e : tay (fun y ↦ y) s (i+2) = 0 := by
      have d : deriv (fun y : ℝ ↦ y) = fun _ ↦ 1 := deriv_id''
      simp [tay,iteratedDeriv_succ',d,iteratedDeriv_const]
    rw [e]
    exact (cellSound 31).zero

/-- Taylor cells are an arithmetic with four operations, so every generic state formula applies to them. -/
theorem taylorSound {n m : ℕ} (le : m ≤ n) (pos : 0 < m) (s : ℝ) :
    Sound (Taylor (n := n) m s) (fun b ↦ (b.co 0).Safe) where
  zero := by
    refine ⟨analyticAt_const,fun i _ ↦ ?_⟩
    have e : tay (0 : ℝ → ℝ) s i = 0 := by
      change tay (fun _ ↦ (0:ℝ)) s i = 0
      simp [tay]
    rw [e]
    exact (cellSound 31).zero
  one := con_sound (cellSound 31).one
  add {a b f g} ha hb := by
    refine ⟨ha.1.add hb.1,fun i hi ↦ ?_⟩
    have e : tay (f+g) s i = tay f s i+tay g s i := by
      rw [tay,iteratedDeriv_add ha.1.contDiffAt hb.1.contDiffAt,add_div]
      rfl
    rw [e]
    have c : (a+b : Ser n Num).co i = a.co i+b.co i := co_build (hi.trans_le le)
    rw [c]
    exact (cellSound 31).add (ha.2 i hi) (hb.2 i hi)
  sub {a b f g} ha hb := by
    refine ⟨ha.1.sub hb.1,fun i hi ↦ ?_⟩
    have e : tay (f-g) s i = tay f s i-tay g s i := by
      rw [tay,iteratedDeriv_sub ha.1.contDiffAt hb.1.contDiffAt,sub_div]
      rfl
    rw [e]
    have c : (a-b : Ser n Num).co i = a.co i-b.co i := co_build (hi.trans_le le)
    rw [c]
    exact (cellSound 31).sub (ha.2 i hi) (hb.2 i hi)
  mul {a b f g} ha hb := by
    refine ⟨ha.1.mul hb.1,fun k hk ↦ ?_⟩
    rw [tay_mul ha.1 hb.1]
    have c : (a*b : Ser n Num).co k = upTo (k+1) fun i ↦ a.co i*b.co (k-i) :=
      co_build (hk.trans_le le)
    rw [c]
    exact upTo_rel (cellSound 31) (k+1) fun i hi ↦
      (cellSound 31).mul (ha.2 i (by omega)) (hb.2 (k-i) (by omega))
  div {a b f g} safe ha hb := by
    have nz : g s ≠ 0 := Promoted.guard_ne safe (hb.head pos)
    have an : AnalyticAt ℝ (f/g) s := ha.1.div hb.1 nz
    have e : f =ᶠ[𝓝 s] (f/g)*g := by
      filter_upwards [hb.1.continuousAt.eventually_ne nz] with y hy
      exact (div_mul_cancel₀ (f y) hy).symm
    refine ⟨an,fun k hk ↦ ?_⟩
    have q (k : ℕ) : tay (f/g) s k =
        (tay f s k-upTo k fun i ↦ tay (f/g) s i*tay g s (k-i))/tay g s 0 := by
      have r := (tay_congr e k).trans (tay_mul an hb.1 k)
      have r' : tay f s k = (upTo k fun i ↦ tay (f/g) s i*tay g s (k-i))+
          tay (f/g) s k*tay g s (k-k) := r
      rw [Nat.sub_self] at r'
      rw [eq_div_iff (by rw [tay_zero]; exact nz),r']
      exact (add_sub_cancel_left _ _).symm
    have h := (quoL_rel (cellSound 31) (A := tay f s) (B := tay g s) (Q := tay (f/g) s) (n := m)
      ha.2 hb.2 safe (fun k _ ↦ q k) m le_rfl).2 k hk
    rw [← quo_prefix a.co b.co le hk] at h
    exact h

/-- MAIN ANALYTIC STEP. At a simple zero of `D` the cofactor is found from the shifted coefficients.
Neither constant term is read, so the numerator cell `a.co 0` may straddle zero. -/
theorem zeroDiv_sound {n m : ℕ} (le : m ≤ n) {s : ℝ} {a b : Ser n Num} {N D B : ℝ → ℝ}
    (ha : Taylor (m+1) s a N) (hb : Taylor (m+1) s b D) (z : D s = 0) (hB : AnalyticAt ℝ B s)
    (e : N =ᶠ[𝓝 s] D*B) (g : (b.co 1).Safe) : Taylor m s (zeroDiv a b) B := by
  refine ⟨hB,fun k hk ↦ ?_⟩
  have nz : tay D s 1 ≠ 0 := Promoted.guard_ne g (hb.2 1 (by omega))
  have q (k : ℕ) : tay B s k =
      (tay N s (k+1)-upTo k fun i ↦ tay B s i*tay D s (k-i+1))/tay D s 1 := by
    have r : tay N s (k+1) = upTo (k+2) fun i ↦ tay B s i*tay D s (k+1-i) :=
      (tay_congr (e.trans (.of_eq (mul_comm D B))) (k+1)).trans (tay_mul hB hb.1 (k+1))
    have r' : tay N s (k+1) = ((upTo k fun i ↦ tay B s i*tay D s (k+1-i))+
        tay B s k*tay D s (k+1-k))+tay B s (k+1)*tay D s (k+1-(k+1)) := r
    have c : (upTo k fun i ↦ tay B s i*tay D s (k+1-i)) =
        upTo k fun i ↦ tay B s i*tay D s (k-i+1) := by
      rw [upTo_real,upTo_real]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have l := Finset.mem_range.mp hi
      rw [show k+1-i = k-i+1 by omega]
    rw [Nat.sub_self,tay_zero,z,mul_zero,add_zero,show k+1-k = 1 by omega,c] at r'
    rw [eq_div_iff nz,r']
    exact (add_sub_cancel_left _ _).symm
  have h := (quoL_rel (cellSound 31) (a := fun i ↦ a.co (i+1)) (b := fun i ↦ b.co (i+1))
    (A := fun i ↦ tay N s (i+1)) (B := fun i ↦ tay D s (i+1)) (Q := tay B s) (n := m)
    (fun i hi ↦ ha.2 (i+1) (by omega)) (fun i hi ↦ hb.2 (i+1) (by omega)) g
    (fun k _ ↦ q k) m le_rfl).2 k hk
  rwa [← quo_prefix (fun i ↦ a.co (i+1)) (fun i ↦ b.co (i+1)) le hk] at h

/-! ## 4. The evaluator at the red root -/

/-- Data read by the exact undepthed rows. There is no full vector and no anchor slot, so nothing is
filled with a dummy. -/
structure Root (α : Type) where
  K : Coef α
  t : α
  red : Red α
  shapes : Shapes α
  last : Forest → Local α
  whole : Forest → Local α

variable {n : ℕ}

/-- `cs * anchor = J W` at the red root. -/
def Root.first (Z : Root (Ser n Num)) (W : Vec (Ser n Num)) : Num :=
  (Z.red.J W).co 0/Z.red.cs.co 0

/-- The recursion of `states`, with the red division carried out at its simple zero. -/
def Root.trip (Z : Root (Ser n Num)) : Forest → Trip (Ser n Num)
  | .nil => ⟨Z.shapes.pure,Vec.unit,Vec.unit⟩
  | .node c a =>
    let A := (Z.trip a).A
    let W := (A.cat (Z.trip c).K).scale Z.t
    ⟨W.restore Z.K.y Z.t (zeroDiv (Z.red.J W-Z.red.cs*con (Z.first W)) Z.red.div),W,
      upOf Z.K Z.t W ((A.cat (lastOf Z.K (Z.last c) Z.shapes)).plus
        (wholeOf Z.K (Z.whole (.node c a)) Z.shapes))⟩

def coefJ (n : ℕ) : Coef (Ser n Num) :=
  ⟨con coefC.x,con coefC.y,con coefC.c,con coefC.d,con coefC.a,con coefC.i,con coefC.o,
    con coefC.h,con coefC.b,con coefC.ell,con coefC.m⟩
def localJ (n : ℕ) (w : Local Num) : Local (Ser n Num) :=
  ⟨con w.j,con w.e,con w.h,con w.b,con w.a,con w.i,con w.o⟩
def redsJ (n : ℕ) : Reds (Ser n Num) := ⟨con redsC.u,con redsC.k,con redsC.du,con redsC.dk⟩

/-- The red root. `wBox` is the cell of `1 + p`. No new literal. -/
def rootC : Num := ⟨SharedRed.wBox⟩-1

theorem rootC_sound : Holds rootC redAt := by
  have w : Holds (⟨SharedRed.wBox⟩ : Num) (1+Eight.p τ) := SharedRed.wBound time_sound
  have h := (cellSound 31).sub w (cellSound 31).one
  have e : 1+Eight.p τ-1 = redAt := add_sub_cancel_left _ _
  exact e ▸ h

def rootSite (n : ℕ) : Root (Ser n Num) where
  K := coefJ n
  t := con timeC
  red := redOf (coefJ n) (var rootC) (con timeC)
  shapes := shapesOf (coefJ n).y (con timeC) (pureOf (redsJ n) (var rootC))
    (cutOf (redsJ n) (var rootC) (con timeC))
  last c := localJ n (lastCells (uFour false c))
  whole u := localJ n (wholeCells (uFour false u))

/-- Five signs, all independent of the label. The last one is the slope of the red divisor. -/
def rootPass (n : ℕ) : Bool :=
  decide (1 < n) && (safeB coefC.x && (safeB rootC &&
    (safeB ((gapOf (redsJ n) (var rootC)).co 0) && (safeB ((rootSite n).red.cs.co 0) &&
      safeB ((rootSite n).red.div.co 1)))))

/-- THE COMPUTED ANCHOR of an exact undepthed label, for `nodes u < n`. -/
def exactCell (n : ℕ) (u : Forest) : Num := (rootSite n).first ((rootSite n).trip u).W

/-! ## 5. Soundness of the evaluator -/

/-- A curve of six-vectors, read slot by slot. -/
def lift (A : ℝ → Six) : Vec (ℝ → ℝ) :=
  ⟨fun y ↦ (A y).empty,fun y ↦ (A y).single,fun y ↦ (A y).val,fun y ↦ (A y).l,
    fun y ↦ (A y).tree,fun y ↦ (A y).ll⟩
def coefF : Coef (ℝ → ℝ) :=
  ⟨fun _ ↦ coefR.x,fun _ ↦ coefR.y,fun _ ↦ coefR.c,fun _ ↦ coefR.d,fun _ ↦ coefR.a,
    fun _ ↦ coefR.i,fun _ ↦ coefR.o,fun _ ↦ coefR.h,fun _ ↦ coefR.b,fun _ ↦ coefR.ell,
    fun _ ↦ coefR.m⟩
def localF (w : Local ℝ) : Local (ℝ → ℝ) :=
  ⟨fun _ ↦ w.j,fun _ ↦ w.e,fun _ ↦ w.h,fun _ ↦ w.b,fun _ ↦ w.a,fun _ ↦ w.i,fun _ ↦ w.o⟩
def redF : Red (ℝ → ℝ) :=
  ⟨fun y ↦ chosen.dl y τ,fun y ↦ chosen.dt y τ,fun y ↦ chosen.dll y τ,fun y ↦ chosen.cs y τ,
    fun y ↦ redDiv τ y⟩
def shapesF : Shapes (ℝ → ℝ) :=
  ⟨lift fun y ↦ pureSix y τ,lift fun y ↦ leafSix y τ,lift fun y ↦ oneSix y τ,
    lift fun y ↦ twigSix y τ,lift fun y ↦ twoSix y τ⟩
def tripF (u : Forest) : Trip (ℝ → ℝ) :=
  ⟨lift fun y ↦ stateA none false u y τ,lift fun y ↦ stateW none false u y τ,
    lift fun y ↦ stateK none false u y τ⟩

/-! The generic operations on curves are the given operations at each marker. Each identity is checked once
here, so later proofs compare terms and unfold nothing. -/

theorem lift_scale (A : ℝ → Six) (t : ℝ) :
    (lift A).scale (fun _ ↦ t) = lift fun y ↦ (A y).scale t := rfl
theorem lift_cat (A B : ℝ → Six) : (lift A).cat (lift B) = lift fun y ↦ (A y).cat (B y) := rfl
theorem lift_plus (A B : ℝ → Six) : (lift A).plus (lift B) = lift fun y ↦ (A y).plus (B y) := rfl
theorem lift_restore (A : ℝ → Six) (v : ℝ → ℝ) (t : ℝ) :
    (lift A).restore coefF.y (fun _ ↦ t) v = lift fun y ↦ Eight.restore t (v y) (A y) := rfl
theorem lift_up (A B : ℝ → Six) (t : ℝ) : upOf coefF (fun _ ↦ t) (lift A) (lift B) =
    lift fun y ↦ ((A y).scale chosen.x).plus ((B y).scale t) := rfl
theorem lift_last (w : Weights) :
    lastOf coefF (localF (localR w)) shapesF = lift fun y ↦ lastLocal w y τ := rfl
theorem lift_whole (w : Weights) :
    wholeOf coefF (localF (localR w)) shapesF = lift fun y ↦ wholeLocal w y τ := rfl
theorem lift_J (A : ℝ → Six) : redF.J (lift A) = fun y ↦ chosen.J y τ (A y) := rfl

/-- `twigSix` is defined with a start term, which is zero. So this identity is not `rfl`. -/
theorem shapes_lift : shapesOf coefF.y (fun _ ↦ τ) (fun y ↦ pureValue y τ) (fun y ↦ cutValue y τ) =
    shapesF := by
  have e (g : Shapes ℝ → ℝ) :
      (fun y ↦ g (shapesOf chosen.y τ (pureValue y τ) (cutValue y τ))) = fun y ↦ g (shapesR y τ) :=
    funext fun y ↦ congrArg g (shapes_formula y τ)
  exact congrArg (fun T ↦ (⟨lift fun y ↦ pureSix y τ,lift fun y ↦ leafSix y τ,
    lift fun y ↦ oneSix y τ,T,lift fun y ↦ twoSix y τ⟩ : Shapes (ℝ → ℝ)))
    (Vec.ext (e fun s ↦ s.twig.empty) (e fun s ↦ s.twig.single) (e fun s ↦ s.twig.val)
      (e fun s ↦ s.twig.l) (e fun s ↦ s.twig.tree) (e fun s ↦ s.twig.ll))

theorem VecRel.weaken {m l : ℕ} {s : ℝ} {a : Vec (Ser n Num)} {A : Vec (ℝ → ℝ)}
    (h : VecRel (Taylor m s) a A) (le : l ≤ m) : VecRel (Taylor l s) a A :=
  ⟨h.empty.weaken le,h.single.weaken le,h.val.weaken le,h.l.weaken le,h.tree.weaken le,
    h.ll.weaken le⟩

theorem VecRel.near {m : ℕ} {s : ℝ} {a : Vec (Ser n Num)} {A B : ℝ → Six}
    (h : VecRel (Taylor m s) a (lift A)) (e : A =ᶠ[𝓝 s] B) : VecRel (Taylor m s) a (lift B) :=
  ⟨h.empty.congr (e.fun_comp Six.empty),h.single.congr (e.fun_comp Six.single),
    h.val.congr (e.fun_comp Six.val),h.l.congr (e.fun_comp Six.l),h.tree.congr (e.fun_comp Six.tree),
    h.ll.congr (e.fun_comp Six.ll)⟩

/-- Data relations at every order up to `n`. They hold for all labels, so no label set is needed. -/
structure RootRel (n : ℕ) : Prop where
  K : CoefRel (rel := Taylor n redAt) (rootSite n).K coefF
  t : Taylor n redAt (rootSite n).t (fun _ ↦ τ)
  red : RedRel (rel := Taylor n redAt) (rootSite n).red redF
  shapes : ShapesRel (rel := Taylor n redAt) (rootSite n).shapes shapesF
  last : ∀ c, LocalRel (rel := Taylor n redAt) ((rootSite n).last c)
    (localF (localR (lastPrices (uEvent false c))))
  whole : ∀ u, LocalRel (rel := Taylor n redAt) ((rootSite n).whole u)
    (localF (localR (wholePrices (labelObs none false u))))

theorem local_sound {w : Local Num} {W : Local ℝ} (h : LocalRel (rel := Holds) w W) :
    LocalRel (rel := Taylor n redAt) (localJ n w) (localF W) :=
  ⟨con_sound h.j,con_sound h.e,con_sound h.h,con_sound h.b,con_sound h.a,con_sound h.i,
    con_sound h.o⟩

theorem root_rel (g : rootPass n = true) : RootRel n := by
  simp only [rootPass,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨pos,gx,gs,gg,_,_⟩ := g
  have H := taylorSound (le_refl n) (by omega) redAt
  have c := coef_sound
  have K : CoefRel (rel := Taylor n redAt) (coefJ n) coefF :=
    ⟨con_sound c.x,con_sound c.y,con_sound c.c,con_sound c.d,con_sound c.a,con_sound c.i,
      con_sound c.o,con_sound c.h,con_sound c.b,con_sound c.ell,con_sound c.m⟩
  have t : Taylor n redAt (con timeC : Ser n Num) (fun _ ↦ τ) := con_sound time_sound
  have s : Taylor n redAt (var rootC : Ser n Num) (fun y ↦ y) := var_sound rootC_sound
  let R : Reds (ℝ → ℝ) := ⟨fun _ ↦ Eight.u τ,fun _ ↦ Eight.k τ,fun _ ↦ deriv Eight.u τ,
    fun _ ↦ deriv Eight.k τ⟩
  have r : RedsRel (Taylor n redAt) (redsJ n) R :=
    ⟨con_sound reds_sound.u,con_sound reds_sound.k,con_sound reds_sound.du,con_sound reds_sound.dk⟩
  have pv : Taylor n redAt (pureOf (redsJ n) (var rootC)) (fun y ↦ pureValue y τ) :=
    pureRel H r s (safeB_iff.mp gg)
  have cv : Taylor n redAt (cutOf (redsJ n) (var rootC) (con timeC)) (fun y ↦ cutValue y τ) := by
    refine Taylor.congr (cutRel H r s t (safeB_iff.mp gg)) ?_
    have one : redAt < 1 := (redAt_mem.2.trans marker_half).trans (by norm_num)
    filter_upwards [gt_mem_nhds one] with y hy
    exact cut_real time_domain hy.le
  exact {
    K := K
    t := t
    red := H.redRel K s t (safeB_iff.mp gx) (safeB_iff.mp gs)
    shapes := shapes_lift ▸ H.shapesRel K.y t pv cv
    last := fun c ↦ local_sound (last_sound (u_reads false c))
    whole := fun u ↦ local_sound (whole_sound (u_reads false u)) }

/-- A label with `k` vertices loses at most `k` orders. This fixes the truncation length. -/
theorem trip_sound (g : rootPass n = true) (u : Forest) (h : nodes u < n) :
    TripRel (rel := Taylor (n-nodes u) redAt) ((rootSite n).trip u) (tripF u) := by
  have R := root_rel g
  have t := actual.cert.turn
  have o := actual.cert.off
  have near : ∀ᶠ y in 𝓝 redAt, y ∈ Ioo 0 actual.marker := Ioo_mem_nhds redAt_mem.1 redAt_mem.2
  induction u with
  | nil =>
    change TripRel (rel := Taylor n redAt) _ _
    have H := taylorSound (le_refl n) (by omega) redAt
    have un: VecRel (Taylor n redAt) (Vec.unit : Vec (Ser n Num)) (lift fun _ ↦ unitSix) := H.vunit
    refine ⟨VecRel.near R.shapes.pure ?_,VecRel.near un ?_,VecRel.near un ?_⟩
    · filter_upwards [near] with y hy
      exact (t.end_blank o hy).symm
    · exact .of_eq (funext fun y ↦ (blank_blue y τ).symm)
    exact .of_eq (funext fun y ↦ (blank_parent y τ).symm)
  | node c a ic ia =>
    have hn : nodes (.node c a) = nodes c+nodes a+1 := rfl
    simp only [rootPass,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨_,_,_,_,gc,gd⟩ := g
    obtain ⟨m,hm⟩ : ∃ m, m = n-nodes (.node c a) := ⟨_,rfl⟩
    rw [← hm]
    have H₁ := taylorSound (n := n) (m := m+1) (by omega) (by omega) redAt
    have H := taylorSound (n := n) (m := m) (by omega) (by omega) redAt
    have A₁ : VecRel (Taylor (m+1) redAt) ((rootSite n).trip a).A
        (lift fun y ↦ stateA none false a y τ) :=
      VecRel.weaken (ia (by omega)).A (show m+1 ≤ n-nodes a by omega)
    have C₁ : VecRel (Taylor (m+1) redAt) ((rootSite n).trip c).K
        (lift fun y ↦ stateK none false c y τ) :=
      VecRel.weaken (ic (by omega)).K (show m+1 ≤ n-nodes c by omega)
    have le : m+1 ≤ n := by omega
    have red₁ : RedRel (rel := Taylor (m+1) redAt) (rootSite n).red redF :=
      ⟨R.red.dl.weaken le,R.red.dt.weaken le,R.red.dll.weaken le,R.red.cs.weaken le,
        R.red.div.weaken le⟩
    have W₁ : VecRel (Taylor (m+1) redAt) ((rootSite n).trip (.node c a)).W
        (lift fun y ↦ stateW none false (.node c a) y τ) := by
      have w := H₁.vscale (R.t.weaken le) (H₁.vcat A₁ C₁)
      rw [lift_cat,lift_scale] at w
      refine VecRel.near w ?_
      filter_upwards [near] with y hy
      have e := t.end_exact_state o hy none a c
      rw [scale_eq] at e
      exact e.symm
    have J := H₁.jRel red₁ W₁
    rw [lift_J] at J
    have b : Holds ((rootSite n).first ((rootSite n).trip (.node c a)).W)
        (anchored none false (.node c a) τ) := by
      rw [show anchored none false (.node c a) τ = _ from t.end_exact o none (.node c a)]
      exact (cellSound 31).div (safeB_iff.mp gc) (J.head (by omega)) (red₁.cs.head (by omega))
    have v : Taylor m redAt (zeroDiv ((rootSite n).red.J ((rootSite n).trip (.node c a)).W-
        (rootSite n).red.cs*con ((rootSite n).first ((rootSite n).trip (.node c a)).W))
          (rootSite n).red.div) (fun y ↦ (stateA none false (.node c a) y τ).val) := by
      refine zeroDiv_sound (by omega) (H₁.sub J (H₁.mul red₁.cs (con_sound b))) red₁.div
        (sub_eq_zero.mpr (small_zero t.size_pos t.upper))
        (t.end_six o redAt_mem le_rfl (label_bound none false (.node c a))).val ?_ (safeB_iff.mp gd)
      filter_upwards [near] with y hy
      exact (t.end_red o hy none false (.node c a)).value.symm
    have W := VecRel.weaken W₁ (Nat.le_succ m)
    have A₀ := VecRel.weaken A₁ (Nat.le_succ m)
    have le' : m ≤ n := by omega
    have K₀ : CoefRel (rel := Taylor m redAt) (rootSite n).K coefF :=
      ⟨R.K.x.weaken le',R.K.y.weaken le',R.K.c.weaken le',R.K.d.weaken le',R.K.a.weaken le',
        R.K.i.weaken le',R.K.o.weaken le',R.K.h.weaken le',R.K.b.weaken le',R.K.ell.weaken le',
        R.K.m.weaken le'⟩
    have S₀ : ShapesRel (rel := Taylor m redAt) (rootSite n).shapes shapesF :=
      ⟨VecRel.weaken R.shapes.pure le',VecRel.weaken R.shapes.leaf le',
        VecRel.weaken R.shapes.one le',VecRel.weaken R.shapes.twig le',
        VecRel.weaken R.shapes.two le'⟩
    have loc {w : Local (Ser n Num)} {W : Local (ℝ → ℝ)} (h : LocalRel (rel := Taylor n redAt) w W) :
        LocalRel (rel := Taylor m redAt) w W :=
      ⟨h.j.weaken le',h.e.weaken le',h.h.weaken le',h.b.weaken le',h.a.weaken le',h.i.weaken le',
        h.o.weaken le'⟩
    refine ⟨?_,W,?_⟩
    · have r := H.vrestore K₀.y (R.t.weaken le') v W
      rw [lift_restore] at r
      refine VecRel.near r ?_
      filter_upwards [near] with y hy
      exact (t.end_red o hy none false (.node c a)).restore_eq.symm
    have r := H.upRel K₀ (R.t.weaken le') W (H.vplus (H.vcat A₀ (H.lastRel K₀ (loc (R.last c)) S₀))
      (H.wholeRel K₀ (loc (R.whole (.node c a))) S₀))
    rw [lift_last,lift_whole,lift_cat,lift_plus,lift_up] at r
    refine VecRel.near r ?_
    filter_upwards [near] with y hy
    exact (t.end_exact_parent o hy none a c).symm

/-- Every `(none, false, u)` with `nodes u < n`. The only premise is one label-free kernel test. -/
theorem exact_sound (g : rootPass n = true) (u : Forest) (h : nodes u < n) :
    Holds (exactCell n u) (anchored none false u τ) := by
  have R := root_rel g
  have T := trip_sound g u h
  simp only [rootPass,Bool.and_eq_true,decide_eq_true_eq] at g
  obtain ⟨_,_,_,_,gc,_⟩ := g
  have H := taylorSound (n := n) (m := n-nodes u) (by omega) (by omega) redAt
  have le : n-nodes u ≤ n := Nat.sub_le _ _
  have red : RedRel (rel := Taylor (n-nodes u) redAt) (rootSite n).red redF :=
    ⟨R.red.dl.weaken le,R.red.dt.weaken le,R.red.dll.weaken le,R.red.cs.weaken le,
      R.red.div.weaken le⟩
  rw [show anchored none false u τ = _ from actual.cert.turn.end_exact actual.cert.off none u]
  exact (cellSound 31).div (safeB_iff.mp gc) ((H.jRel red T.W).head (by omega))
    (red.cs.head (by omega))

/-! ## 6. Depth entries from a red-root bracket

`fullA` and `fullQ` at the red root need `markerValue τ redAt`. `Data/Slope/Scales.lean` gives a bracket for this value.
Here `rootValue` takes two integers `l`, `r` and checks additional guards on the whole interval and `cs`. -/

/-- The table at the red root is computed. It needs no literal. -/
def rootTable : Table :=
  ⟨redOf coefC rootC timeC,lastOf coefC plainC (rawShapes rootC),
    wholeOf coefC plainC (rawShapes rootC)⟩

/-- Check the red-root bracket starting at `baseLow`, with additional guards on the hull and `cs`. -/
def rootValue (l r : ℤ) : Bool :=
  rootTable.check rootC && (rootTable.solves (pt baseLow) && (rootTable.solves (pt l) &&
    (rootTable.solves (pt r) && (decide ((rootTable.res baseCell (pt baseLow)).cell.hi < 0) &&
      (decide ((rootTable.res baseCell (pt l)).cell.hi < 0) &&
        (decide (0 < (rootTable.res baseCell (pt r)).cell.lo) &&
          (rootTable.solves ⟨⟨l,r,true⟩⟩ && (safeB rootTable.red.cs &&
            decide (S31 ≤ baseLow ∧ S31 ≤ l ∧ 5*l ≤ 13*S31 ∧ baseLow ≤ r)))))))))

theorem root_value {l r : ℤ} (ok : rootValue l r = true) :
    Holds (⟨⟨l,r,true⟩⟩ : Num) (markerValue τ redAt) := by
  simp only [rootValue,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,gm,gl,gr,sm,sl,sr,_,_,im,il,iu,mr⟩ := ok
  have half : redAt ≤ 1/2 := (redAt_mem.2.trans marker_half).le
  have f := (Table.sound rootC_sound (half.trans (by norm_num)) tc).1
  have b : Bound baseCell.cell (baseValue τ) := base_value.1
  have known : at31 baseLow ≤ markerValue τ redAt :=
    ((div_le_iff₀ (Compact.Cell.pos 31)).mpr b.mem.1).trans
      (actual.cert.turn.value_strip (Ioo_subset_Icc_self redAt_mem)).1
  have v := actual.cert.turn.bracket_from (l := at31 l) (r := at31 r) redAt_mem half time_domain.2
    base_value.2 value_top known (at31_one im) ⟨at31_one il,at31_top iu⟩ (at31_mono mr)
    (Promoted.guard_neg (f.res base_value.1 (pt_sound _) gm) sm)
    (Promoted.guard_neg (f.res base_value.1 (pt_sound _) gl) sl)
    (Promoted.guard_pos (f.res base_value.1 (pt_sound _) gr) sr)
  exact ⟨rfl,(div_le_iff₀ (Compact.Cell.pos 31)).mp v.1.le,(le_div_iff₀ (Compact.Cell.pos 31)).mp v.2.le⟩

/-- Blue and parent vectors at depth `d`. The parent supplies the next depth. No red completion is formed, so
nothing is divided by the red divisor here. -/
def rootQ (y : Num) : Vec Num := fullOf coefC timeC redsC.u y rootTable.last rootTable.whole
def rootA (y : Num) : Vec Num :=
  (completeOf coefC timeC redsC.u y rootTable.last rootTable.whole).restore coefC.y timeC y

def depthNext (y : Num) (d : ℕ) (Q : Vec Num) : Vec Num × Vec Num :=
  let W := ((rootA y).cat Q).scale timeC
  (W,upOf coefC timeC W (((rootA y).cat (lastOf coefC (lastCells (gateFour d)) (rawShapes rootC))).plus
    (wholeOf coefC (wholeCells (vFour false .nil d)) (rawShapes rootC))))

def depthPair (y : Num) : ℕ → Vec Num × Vec Num
  | 0 => depthNext y 0 (rootQ y)
  | d+1 => depthNext y (d+1) (depthPair y d).2

def depthCell (y : Num) (d : ℕ) : Num := rootTable.red.J (depthPair y d).1/rootTable.red.cs

/-- Both full vectors at the red root. Same argument as `Cert.vectors`. -/
theorem root_vectors {l r : ℤ} (ok : rootValue l r = true) :
    VecRel Holds (rootQ ⟨⟨l,r,true⟩⟩) (vec (blueAt redAt)) ∧
      VecRel Holds (rootA ⟨⟨l,r,true⟩⟩) (vec (fullAt redAt)) := by
  have y := root_value ok
  simp only [rootValue,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,_,_,_,_,_,_,gs,_,_,_,_,_⟩ := ok
  have half : redAt ≤ 1/2 := (redAt_mem.2.trans marker_half).le
  have f := (Table.sound rootC_sound (half.trans (by norm_num)) tc).1
  have H := cellSound 31
  have S := Table.solves_sound gs
  have F := fullRel H coef_sound time_sound reds_sound.u y f.last f.whole S
  have A := H.vrestore coef_sound.y time_sound y
    (completeRel H coef_sound time_sound reds_sound.u y f.last f.whole S)
  have v := actual.cert.turn.value_strip (Ioo_subset_Icc_self redAt_mem)
  have hx : ((redAt,τ,markerValue τ redAt) : Point) ∈ Station.rect :=
    ⟨⟨redAt_mem.1.le,time_domain.1,base_value.2.trans v.1⟩,
      ⟨half,time_domain.2,v.2.trans value_top⟩⟩
  have safe := Station.safe_rect.safe hx
  have q : blueAt redAt = fullQ (redAt,τ,markerValue τ redAt) :=
    actual.cert.turn.marker_Q actual.cert.off redAt_mem safe
  have a : fullAt redAt = fullA (redAt,τ,markerValue τ redAt) :=
    actual.cert.turn.marker_A actual.cert.off redAt_mem safe
  rw [q,a]
  exact ⟨F,A⟩

theorem depth_next {l r : ℤ} (ok : rootValue l r = true) (d : ℕ) {Q : Vec Num}
    (hQ : VecRel Holds Q (vec (six blueCount (priced (gate d)) redAt τ))) :
    VecRel Holds (depthNext ⟨⟨l,r,true⟩⟩ d Q).1 (vec (stateW (some d) false .nil redAt τ)) ∧
      VecRel Holds (depthNext ⟨⟨l,r,true⟩⟩ d Q).2 (vec (stateK (some d) false .nil redAt τ)) := by
  have hA := (root_vectors ok).2
  simp only [rootValue,Bool.and_eq_true,decide_eq_true_eq] at ok
  have small : redAt ≤ 1 := (redAt_mem.2.trans marker_half).le.trans (by norm_num)
  have sh := Table.shapes_sound rootC_sound small ok.1
  have H := cellSound 31
  have t := actual.cert.turn
  have o := actual.cert.off
  have w : vec (stateW (some d) false .nil redAt τ) = ((vec (fullAt redAt)).cat
      (vec (six blueCount (priced (gate d)) redAt τ))).scale τ :=
    congrArg vec (t.end_initial_state o redAt_mem d)
  have k : vec (stateK (some d) false .nil redAt τ) = upOf coefR τ
      (vec (stateW (some d) false .nil redAt τ)) (((vec (fullAt redAt)).cat
        (lastOf coefR (localR (lastPrices (gate d))) (shapesR redAt τ))).plus
          (wholeOf coefR (localR (wholePrices (labelObs (some d) false .nil)))
            (shapesR redAt τ))) :=
    congrArg vec (t.end_initial_parent o redAt_mem d)
  have W : VecRel Holds (depthNext ⟨⟨l,r,true⟩⟩ d Q).1
      (vec (stateW (some d) false .nil redAt τ)) := by
    rw [w]
    exact H.vscale time_sound (H.vcat hA hQ)
  refine ⟨W,?_⟩
  rw [k]
  exact H.upRel coef_sound time_sound W (H.vplus
    (H.vcat hA (H.lastRel coef_sound (last_sound (gate_reads d)) sh))
    (H.wholeRel coef_sound (whole_sound (v_reads false .nil d)) sh))

theorem depth_pair {l r : ℤ} (ok : rootValue l r = true) (d : ℕ) :
    VecRel Holds (depthPair ⟨⟨l,r,true⟩⟩ d).1 (vec (stateW (some d) false .nil redAt τ)) ∧
      VecRel Holds (depthPair ⟨⟨l,r,true⟩⟩ d).2 (vec (stateK (some d) false .nil redAt τ)) := by
  induction d with
  | zero =>
    refine depth_next ok 0 ?_
    rw [gate_zero,priced_one]
    exact (root_vectors ok).1
  | succ d ih =>
    refine depth_next ok (d+1) ?_
    have e : stateK (some d) false .nil redAt τ = six blueCount (priced (gate (d+1))) redAt τ := by
      rw [stateK,gate_step]
    exact e ▸ ih.2

/-- `(some d, false, nil)` for every `d`, once the bracket passes. -/
theorem depth_sound {l r : ℤ} (ok : rootValue l r = true) (d : ℕ) :
    Holds (depthCell ⟨⟨l,r,true⟩⟩ d) (anchored (some d) false .nil τ) := by
  have W := (depth_pair ok d).1
  simp only [rootValue,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨tc,_,_,_,_,_,_,_,gc,_⟩ := ok
  have small : redAt ≤ 1 := (redAt_mem.2.trans marker_half).le.trans (by norm_num)
  have f := (Table.sound rootC_sound small tc).1
  have H := cellSound 31
  rw [show anchored (some d) false .nil τ = _ from
    actual.cert.turn.end_exact actual.cert.off (some d) .nil]
  exact H.div (safeB_iff.mp gc) (H.jRel f.red W) f.red.cs

/-! ## 7. The strict literal gate -/

abbrev Row := Option ℕ × Bool × Forest

/-- The optional value bracket at the red root, as two integers over `10^31`. Use `none` until a
bracket has been certified. -/
abbrev Bracket := Option (ℤ × ℤ)

/-- A candidate cell on the 31-digit grid, certified when `ready` passes, or `none`. The only explicit zero is the
promoted empty label, whose anchor is zero by `anchor_blank`. -/
def settled (n : ℕ) (v : Bracket) (x : Row) : Option Num :=
  if x.2.1 = true ∧ x.2.2 = .nil then some 0
  else if x.1 = none ∧ x.2.1 = false then
    if nodes x.2.2 < n then some (exactCell n x.2.2) else none
  else if x = (none,true,leaf) ∨ x = (some 0,false,.nil) then some restC
  else match v, x with
    | some y, (some d,false,.nil) => some (depthCell ⟨⟨y.1,y.2,true⟩⟩ d)
    | _, _ => none

/-- Check `1 < n`, five signs at the red root, and the bracket if supplied. -/
def ready (n : ℕ) (v : Bracket) : Bool :=
  rootPass n && match v with
    | none => true
    | some y => rootValue y.1 y.2

variable {v : Bracket}

theorem settled_sound (r : ready n v = true) {x : Row} {b : Num} (e : settled n v x = some b) :
    Holds b (anchored x.1 x.2.1 x.2.2 τ) := by
  obtain ⟨g,q⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨k,c,u⟩ := x
  unfold settled at e
  split at e
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    obtain rfl := Option.some.inj e
    rw [anchor_blank]
    exact (cellSound 31).zero
  split at e
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    split at e
    · rename_i l
      obtain rfl := Option.some.inj e
      exact exact_sound g u l
    exact absurd e (by simp)
  split at e
  · rename_i h
    obtain rfl := Option.some.inj e
    rcases h with h|h
    · obtain ⟨rfl,rfl,rfl⟩ : k = none ∧ c = true ∧ u = leaf := by simpa using h
      exact marked_leaf ▸ restC_sound
    obtain ⟨rfl,rfl,rfl⟩ : k = some 0 ∧ c = false ∧ u = .nil := by simpa using h
    exact depth_zero ▸ restC_sound
  rcases v with _|y
  · exact (Option.some_ne_none b e.symm).elim
  rcases k with _|d
  · exact (Option.some_ne_none b e.symm).elim
  rcases c with _|_
  · rcases u with _|⟨f,g⟩
    · obtain rfl := Option.some.inj e
      exact depth_sound q d
    exact (Option.some_ne_none b e.symm).elim
  exact (Option.some_ne_none b e.symm).elim

def readRow (a : AnchorTable) (x : Row) : SCell 20 := a x.1 x.2.1 x.2.2

/-- The literal contains the computed cell and is at most `w` units wide. A row without a certificate
FAILS. The width test is needed: a true but wide cell satisfies `AnchorCells`. -/
def litRow (n : ℕ) (v : Bracket) (w : ℤ) (a : AnchorTable) (x : Row) : Bool :=
  match settled n v x with
  | some b => nest20 b.cell (readRow a x).cell &&
      decide ((readRow a x).cell.hi ≤ (readRow a x).cell.lo+w)
  | none => false

def litPass (n : ℕ) (v : Bracket) (w : ℤ) (L : List Row) (a : AnchorTable) : Bool :=
  ready n v && L.all (litRow n v w a)

theorem lit_sound {w : ℤ} {L : List Row} {a : AnchorTable} (ok : litPass n v w L a = true) :
    ∀ x ∈ L, Holds (readRow a x) (anchored x.1 x.2.1 x.2.2 τ) := by
  intro x hx
  obtain ⟨g,h⟩ := Bool.and_eq_true_iff.mp ok
  have r := List.all_eq_true.mp h x hx
  unfold litRow at r
  split at r
  · rename_i b e
    exact nest20_sound (settled_sound g e) (Bool.and_eq_true_iff.mp r).1
  exact absurd r Bool.false_ne_true

/-- Twelve rows per occurrence of a label in the list. -/
def rowsOf (L : List Forest) : List Row :=
  L.flatMap fun u ↦ [none,some 0,some 1,some 2,some 3,some 4].flatMap fun k ↦
    [(k,false,u),(k,true,u)]

def paid (n : ℕ) (v : Bracket) (L : List Forest) : List Row :=
  (rowsOf L).filter fun x ↦ (settled n v x).isSome
/-- THE EXACT MISSING ENTRIES, as a list that the kernel can evaluate. -/
def owed (n : ℕ) (v : Bracket) (L : List Forest) : List Row :=
  (rowsOf L).filter fun x ↦ (settled n v x).isNone

/-- `AnchorCells` from a literal table: the paid rows by one Boolean, the owed rows as a visible premise.
With `owed n v L = []` only the `rest` premise is vacuous. -/
theorem cells_of_lit {N : Finset Forest} {L : List Forest} (hL : ∀ u ∈ N, u ∈ L) {w : ℤ}
    {a : AnchorTable} (ok : litPass n v w (paid n v L) a = true)
    (rest : ∀ x ∈ owed n v L, Holds (readRow a x) (anchored x.1 x.2.1 x.2.2 τ)) :
    AnchorCells N a := by
  intro k near c u hu
  have mem : (k,c,u) ∈ rowsOf L := by
    refine List.mem_flatMap.mpr ⟨u,hL u hu,List.mem_flatMap.mpr ⟨k,?_,by cases c <;> simp⟩⟩
    cases k with
    | none => simp
    | some d =>
      have l : d < 5 := near
      interval_cases d <;> simp
  by_cases h : (settled n v (k,c,u)).isSome = true
  · exact lit_sound ok _ (List.mem_filter.mpr ⟨mem,h⟩)
  exact rest _ (List.mem_filter.mpr ⟨mem,by simpa using h⟩)

/-- For the three fixed certificates, `pass_site` transfers the bare checks to every anchor table. All numerical content of
the anchors enters through `litPass` and `rest`. -/
def lit_twelve {m : Menu} {L : List Forest} (hL : ∀ u ∈ m.labels, u ∈ L) {w : ℤ} {a : AnchorTable}
    (ok : litPass n v w (paid n v L) a = true)
    (rest : ∀ x ∈ owed n v L, Holds (readRow a x) (anchored x.1 x.2.1 x.2.2 τ)) :
    Bind.TwelveFacts m (Bind.tableOf (cert1900.site full1900 a))
      (Bind.tableOf (cert3500.site full3500 a)) (Bind.tableOf (cert4870.site full4870 a)) :=
  threeInputs (cells_of_lit hL ok rest)

end
end Domino.Motif.Eight.Arith.Det
