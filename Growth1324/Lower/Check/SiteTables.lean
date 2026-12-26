module

public import Growth1324.Lower.Law.Rates
public import Growth1324.Lower.Finite.Sites.PrefixCostBounds
public import Growth1324.Lower.Finite.Sites.Roster
public import Growth1324.Lower.Finite.Prices.Layout.OrderedPrices

/-! # Integer tables for the eighty site proofs

All site integers have scale 10^16, except the points (10^4) and the coordinates (10^8).
The run and coefficient bounds do not depend on the site and enter once, as `RunFacts`. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Transport Transport.Gibbs

/-! ## Finite data and finite laws -/

structure ChainTable where
  a : ℤ
  b : ℤ
  z : ℕ → ℤ

abbrev ChainLaw (m : Menu) (R : RateTable) (S : FloorTable) (C : ChainTable) : Prop :=
  (0 ≤ C.b ∧ C.b < baseN ∧ C.z 4 ≤ unit16 ∧
    C.z 4*(baseN-C.b) ≤ (C.a-baseN)*unit16) ∧
  (∀ d ∈ range 5, 0 ≤ C.z d) ∧
  (∀ d ∈ range 4, C.z d ≤ C.z (d+1)) ∧
  (∀ d ∈ range 5, 1 ≤ d → C.z d ≤ S.lower .nil d) ∧
  ∀ f ∈ m.labels, f ≠ .nil → ∀ mode : Bool,
    (∀ d ∈ range 5, 0 ≤ S.slack mode f d) ∧
    ∀ d ∈ range 4, (unit16+S.slack mode f (d+1))*R.rate mode f (d+1) ≤
      C.a*unit16+C.b*S.slack mode f d

/-- Numerator of the projected coordinate minus the site, over 10^13. -/
def shift (x y : ℤ) (a : Fin 80) : ℤ := 98197*x+18900*y-500000000000*((a.val:ℤ)-14)

/-- Numerator over 10^20 of `(Y/10^13)*(v/10^4) - penalty (v/10^4) - 65/100000` in real units. -/
def payoff (Y v : ℤ) : ℤ :=
  Y*v*1000-v*v*(388800000000-2600000*v+125*(v*v))-65*10^15

/-- The exponent `e` is below the true one. The common denominator contains the prime 59. -/
abbrev ExpoLaw (Y v e : ℤ) : Prop := e*236000000 ≤ 4956*payoff Y v-441*10^20

def climb (E : ℤ) : ℕ → ℤ → ℤ
  | 0, u => u
  | k+1, u => climb E k (u*u/E)

def deep : ℤ := 10^30
def begin30 (k : ℕ) (e : ℤ) : ℤ := deep+e*deep/(10^16*2^k)

abbrev PayLaw (k : ℕ) (Y v e w : ℤ) : Prop :=
  (-7500 ≤ v ∧ v ≤ 12500) ∧ ExpoLaw Y v e ∧ 0 ≤ begin30 k e ∧
    w*deep ≤ climb deep k (begin30 k e)*10^16

def upperZ (a l h : ℤ) : ℤ := a*(if 0 ≤ a then h else l)
def lowerZ (a l h : ℤ) : ℤ := a*(if 0 ≤ a then l else h)

section Rows
variable {κ : Type} [DecidableEq κ]

def pickOf (L : List (Code × κ)) (p : Code) : Option κ :=
  (L.find? fun a ↦ a.1 == p).map Prod.snd

def priorN (L : List (Code × κ)) (p : Code) : Finset ℕ :=
  (range p.length).filter fun k ↦ k = 0 ∨ pickOf L (p.take k) ≠ none

/-- Independent of the site. -/
structure RunTable where
  left : Code → ℕ → ℤ
  right : Code → ℕ → ℤ
  keep : Code → ℤ

structure BillTable where
  lo : Code → ℤ
  hi : Code → ℤ

abbrev BillLaw (L : List (Code × κ)) (seed : κ) (bud w : κ → ℤ) (T : RunTable)
    (C : ChainTable) (D : BillTable) : Prop :=
  (D.lo []*unit16 ≤ bud seed*w seed ∧ bud seed*w seed ≤ D.hi []*unit16) ∧
  C.b ≤ unit16+T.keep [] ∧ C.a ≤ unit16+T.keep []+D.lo [] ∧
  ∀ a ∈ L,
    D.lo a.1*unit16 ≤ bud a.2*w a.2-
      ∑ k ∈ priorN L a.1, upperZ (D.hi (a.1.take k)) (T.left a.1 k) (T.right a.1 k) ∧
    bud a.2*w a.2-
      ∑ k ∈ priorN L a.1, lowerZ (D.lo (a.1.take k)) (T.left a.1 k) (T.right a.1 k) ≤
        D.hi a.1*unit16 ∧
    0 ≤ T.keep a.1+D.lo a.1

/-! ### Plans -/

def capN (R : RateTable) : Hint → ℤ
  | .initial d => if d ≤ 4 then R.cap .nil d else baseN
  | .seen masked p d =>
    if d ≤ 4 then (if masked then R.upper p d else R.rate false p d) else baseN

def storedN (S : FloorTable) (C : ChainTable) : Hint → ℤ
  | .initial d => if d = 0 then min (C.z (min 1 4)) (S.lower .nil 0) else C.z (min d 4)
  | .seen masked p d =>
    if d ≤ 4 then
      if d = 0 then (if masked then S.lower p d else S.slack false p d)
      else max (if masked then S.lower p d else S.slack false p d) (C.z (min d 4))
    else C.z (min 4 4)

def kid (p : Forest) (k : ℕ) : Forest := ((Context.trace p)[k]?.getD (false,.nil)).2

/-- Candidates for the two lower bounds in `amounts_low`, which requires correct codes on menu labels. -/
def lowStep (codes : Forest → Code) (T : RunTable) (C : ChainTable) (p : Forest) (j : ℕ) : ℤ :=
  (if j = 1 then C.b else 0)+T.keep (codes (Context.trim (nodes p-j) p))

def lowInc (codes : Forest → Code) (L : List (Code × κ)) (T : RunTable) (C : ChainTable)
    (D : BillTable) (p : Forest) (j : ℕ) : ℤ :=
  (if j = 1 then C.a else 0)+(T.keep (codes (Context.trim (nodes p-j) p))+
    if pickOf L (codes (Context.trim (nodes p-j) p)) = none then 0
      else D.lo (codes (Context.trim (nodes p-j) p)))

structure PassTable where
  step : ℕ → ℤ
  inc : ℕ → ℤ
  V : ℕ → ℤ

abbrev PassLaw (U H s i : ℕ → ℤ) (size u : ℕ) (P : PassTable) : Prop :=
  P.V 0 = 0 ∧ ∀ k ∈ range u,
    0 < U k ∧ 0 ≤ P.V k ∧
    (0 ≤ P.step k ∧ P.step k ≤ if u-k ≤ size then s (u-k) else 0) ∧
    (0 ≤ P.inc k ∧ P.inc k ≤ if u-k ≤ size then i (u-k) else 0) ∧
    P.V (k+1)*unit16*U k ≤
      P.V k*unit16*unit16+P.inc k*unit16*U k+P.step k*H k*U k

/-- `pass j` ends at position `j`; the last one has `j = nodes p`. -/
structure PlanTable where
  H : ℕ → ℤ
  pass : ℕ → PassTable

abbrev PlanLaw (R : RateTable) (S : FloorTable) (C : ChainTable) (codes : Forest → Code)
    (L : List (Code × κ)) (T : RunTable) (D : BillTable) (mode : Bool) (p : Forest)
    (P : PlanTable) : Prop :=
  (∀ k ∈ range (nodes p), 0 ≤ P.H k ∧ 0 < capN R (Hint.read mode p k)) ∧
  P.H 0 ≤ storedN S C (Hint.read mode p 0) ∧
  (∀ k ∈ range (nodes p), k+1 < nodes p →
    (kid p (k+1) = .nil →
      P.H (k+1) ≤ storedN S C (Hint.read mode p (k+1)) ∨
      (P.H (k+1)+unit16)*capN R (Hint.read mode p (k+1)) ≤ C.a*unit16+C.b*P.H k) ∧
    (kid p (k+1) ≠ .nil →
      PassLaw (fun j ↦ capN R (Hint.read mode p j)) P.H (lowStep codes T C (kid p (k+1)))
        (lowInc codes L T C D (kid p (k+1))) (nodes (kid p (k+1))) (k+1) (P.pass (k+1)) ∧
      (P.H (k+1) ≤ storedN S C (Hint.read mode p (k+1)) ∨
       (P.H (k+1)+unit16)*capN R (Hint.read mode p (k+1)) ≤
         (P.pass (k+1)).V (k+1)*unit16))) ∧
  PassLaw (fun j ↦ capN R (Hint.read mode p j)) P.H (lowStep codes T C p)
    (lowInc codes L T C D p) (nodes p) (nodes p) (P.pass (nodes p)) ∧
  (unit16+S.slack mode p 0)*R.rate mode p 0 ≤ (P.pass (nodes p)).V (nodes p)*unit16

end Rows

noncomputable section

/-! ## The chain -/

section Chain
variable {m : Menu} {R : RateTable} {S : FloorTable} {C : ChainTable}

def ChainTable.level (C : ChainTable) (d : ℕ) : ℝ := tick (C.z (min d 4))

theorem level_low {d : ℕ} (h : d ≤ 4) : C.level d = tick (C.z d) := by
  rw [ChainTable.level,min_eq_left h]

theorem level_top {d : ℕ} (h : 4 ≤ d) : C.level d = tick (C.z 4) := by
  rw [ChainTable.level,min_eq_right h]

private theorem fixed_real {z a b : ℤ} (hb : b < baseN)
    (h : z*(baseN-b) ≤ (a-baseN)*unit16) :
    tick z ≤ (tick a-Eight.base8)/(Eight.base8-tick b) := by
  rw [← tick_base,le_div_iff₀ (sub_pos.mpr (tick_lt hb))]
  have e : (z:ℝ)*(baseN-b) ≤ (a-baseN)*10^16 := by
    change z*(baseN-b) ≤ (a-baseN)*10^16 at h
    exact_mod_cast h
  unfold tick
  linarith only [e]

private theorem payment_real {s' q a b s : ℤ} (h : (unit16+s')*q ≤ a*unit16+b*s) :
    (1+tick s')*tick q ≤ tick a+tick b*tick s := by
  have e : ((10:ℝ)^16+s')*q ≤ a*10^16+b*s := by
    change (10^16+s')*q ≤ a*10^16+b*s at h
    exact_mod_cast h
  unfold tick
  linarith only [e]

def chainOf (hr : RateLaw m R) (hs : FloorLaw m S) (h : ChainLaw m R S C) :
    Chain (frozenOf R S hr hs) where
  a := tick C.a
  b := tick C.b
  nonneg := tick_nn h.1.1
  strict := by
    change tick C.b < Eight.base8
    rw [← tick_base]
    exact tick_lt h.1.2.1
  z := C.level
  positive d := tick_nn (h.2.1 (min d 4) (mem_range.mpr (by omega)))
  mono := monotone_nat_of_le_succ fun d ↦ by
    by_cases l : d < 4
    · rw [level_low l.le,level_low (Nat.succ_le_of_lt l)]
      exact tick_mono (h.2.2.1 d (mem_range.mpr l))
    rw [level_top (not_lt.mp l),level_top ((not_lt.mp l).trans d.le_succ)]
  limit d hd := by rw [level_top hd,level_top le_rfl]
  start := by
    rw [level_top le_rfl,← tick_one]
    exact tick_mono h.1.2.2.1
  fixed := by
    rw [level_top le_rfl]
    exact fixed_real h.1.2.1 h.1.2.2.2
  frozen d hd le := by
    rw [level_low le]
    exact tick_mono (h.2.2.2.1 d (mem_range.mpr (by omega)) hd)
  safe mode f hf ne d hd :=
    tick_nn ((h.2.2.2.2 f hf ne mode).1 d (mem_range.mpr (by omega)))
  payments mode f hf ne d hd := by
    rw [rate_low (Nat.succ_le_of_lt hd)]
    exact payment_real ((h.2.2.2.2 f hf ne mode).2 d (mem_range.mpr hd))

end Chain

/-! ## Discounts below the Gaussian trial -/

theorem climb_sound {E : ℤ} (hE : 0 < E) (k : ℕ) {u : ℤ} {x : ℝ} (nn : 0 ≤ u)
    (le : (u:ℝ) ≤ E*Real.exp x) : ((climb E k u : ℤ):ℝ) ≤ E*Real.exp (2^k*x) := by
  induction k generalizing u x with
  | zero => simpa [climb] using le
  | succ k ih =>
    have pos : (0:ℝ) < E := by exact_mod_cast hE
    have next : 0 ≤ u*u/E := Int.ediv_nonneg (mul_nonneg nn nn) hE.le
    have floor : ((u*u/E : ℤ):ℝ)*E ≤ (u:ℝ)*u := by
      exact_mod_cast Int.ediv_mul_le (u*u) hE.ne'
    have sq : (u:ℝ)*u ≤ (E*Real.exp x)*(E*Real.exp x) :=
      mul_self_le_mul_self (by exact_mod_cast nn) le
    have grow : ((u*u/E : ℤ):ℝ) ≤ E*Real.exp (2*x) := by
      refine le_of_mul_le_mul_right ((floor.trans sq).trans_eq ?_) pos
      rw [two_mul,Real.exp_add]
      ring
    rw [climb,show (2:ℝ)^(k+1)*x = 2^k*(2*x) by ring]
    exact ih next grow

theorem begin_sound (k : ℕ) (e : ℤ) :
    ((begin30 k e : ℤ):ℝ) ≤ deep*Real.exp (tick e/2^k) := by
  have pos : (0:ℤ) < 10^16*2^k := by positivity
  have floor : ((e*deep/(10^16*2^k) : ℤ):ℝ)*(10^16*2^k) ≤ e*deep := by
    exact_mod_cast Int.ediv_mul_le (e*deep) pos.ne'
  have le : ((e*deep/(10^16*2^k) : ℤ):ℝ) ≤ deep*(tick e/2^k) := by
    have p : (0:ℝ) < 10^16*2^k := by positivity
    refine le_of_mul_le_mul_right (floor.trans_eq ?_) p
    unfold tick
    field_simp
  have d : (0:ℝ) ≤ deep := by norm_num [deep]
  have t := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (tick e/2^k)) d
  have s : ((begin30 k e : ℤ):ℝ) = deep+((e*deep/(10^16*2^k) : ℤ):ℝ) := by
    unfold begin30
    push_cast
    rfl
  rw [s]
  linarith only [le,t]

theorem discount_sound {k : ℕ} {e w : ℤ} (nn : 0 ≤ begin30 k e)
    (h : w*deep ≤ climb deep k (begin30 k e)*10^16) : tick w ≤ Real.exp (tick e) := by
  have c := climb_sound (by norm_num [deep]) k nn (begin_sound k e)
  rw [show (2:ℝ)^k*(tick e/2^k) = tick e by field_simp] at c
  have h' : (w:ℝ)*deep ≤ ((climb deep k (begin30 k e) : ℤ):ℝ)*10^16 := by exact_mod_cast h
  have d : (0:ℝ) < deep := by norm_num [deep]
  refine le_of_mul_le_mul_right ?_ d
  unfold tick at c ⊢
  linarith only [c,h']

private theorem expo_real {x y v e : ℤ} {a : Fin 80} (h : ExpoLaw (shift x y a) v e) :
    tick e ≤ Transport.price*((project ((x:ℝ)/10^8) ((y:ℝ)/10^8)-site a)*((v:ℝ)/10^4)-
      Transport.penalty ((v:ℝ)/10^4)-65/100000)-Transport.price^2/(2*γ) := by
  have h' : (e:ℝ)*236000000 ≤ 4956*((98197*x+18900*y-500000000000*((a.val:ℝ)-14))*v*1000-
      v*v*(388800000000-2600000*v+125*(v*v))-65*10^15)-441*10^20 := by
    unfold ExpoLaw payoff shift at h
    exact_mod_cast h
  have eq : Transport.price*((project ((x:ℝ)/10^8) ((y:ℝ)/10^8)-site a)*((v:ℝ)/10^4)-
      Transport.penalty ((v:ℝ)/10^4)-65/100000)-Transport.price^2/(2*γ) =
      (4956*((98197*x+18900*y-500000000000*((a.val:ℝ)-14))*v*1000-
        v*v*(388800000000-2600000*v+125*(v*v))-65*10^15)-441*10^20)/(236*10^22) := by
    unfold Transport.price project site Transport.penalty Transport.coeff γ
    ring
  rw [eq,show tick e = ((e:ℝ)*236000000)/(236*10^22) by unfold tick; ring]
  exact div_le_div_of_nonneg_right h' (by norm_num)

theorem pay_sound {k : ℕ} {x y v e w : ℤ} {a : Fin 80}
    (h : PayLaw k (shift x y a) v e w) :
    ((v:ℝ)/10^4) ∈ Transport.box ∧
    tick w ≤ Network.trial (project ((x:ℝ)/10^8) ((y:ℝ)/10^8)-site a) ((v:ℝ)/10^4) := by
  obtain ⟨⟨l,u⟩,ex,nn,cl⟩ := h
  constructor
  · have l' : (-7500:ℝ) ≤ v := by exact_mod_cast l
    have u' : (v:ℝ) ≤ 12500 := by exact_mod_cast u
    constructor <;> linarith only [l',u']
  exact (discount_sound nn cl).trans (Real.exp_le_exp.mpr (expo_real ex))

/-! ## Bills and the ledger -/

variable {κ : Type} [Fintype κ] [DecidableEq κ] {m : Menu} {B : Prices κ}
variable {A : Assignment m B} {g : ℕ} {r : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem pickOf_mem {L : List (Code × κ)} {p : Code} {i : κ} (h : pickOf L p = some i) :
    (p,i) ∈ L := by
  unfold pickOf at h
  cases e : L.find? fun a ↦ a.1 == p with
  | none => simp [e] at h
  | some a =>
    rw [e,Option.map_some,Option.some.injEq] at h
    have q : a.1 = p := by simpa using List.find?_some e
    rw [← q,← h]
    exact List.mem_of_find?_eq_some e

omit [Fintype κ] [DecidableEq κ] in
/-- A finite roster and a proved code table give the computable selector. -/
theorem roster_pick (Z : Roster m B) {L : List (Code × κ)}
    (h : Z.entries.map (fun a ↦ (Context.code a.1,a.2)) = L) (p : Code) :
    Z.assignment.pick p = pickOf L p := by
  subst h
  rw [pickOf,List.find?_map,Option.map_map]
  rfl

omit [Fintype κ] [DecidableEq κ] in
theorem prior_eq {L : List (Code × κ)} (h : ∀ p, A.pick p = pickOf L p) (p : Code) :
    A.prior p = priorN L p := by
  ext k
  simp only [Assignment.prior,priorN,mem_filter,h]

/-- The only real estimates about runs and retained sums. One proof serves all sites. -/
structure RunFacts (A : Assignment m B) (g : ℕ) (r : ℝ) (T : RunTable) : Prop where
  paths : ∀ p i, A.pick p = some i → ∀ k ∈ A.prior p,
    let V := run (Cuts.rate g) (den g r) (Jump.suffix p (max 1 k))
    tick (T.left p k) ≤ V ∧ V ≤ tick (T.right p k)
  keep : ∀ p, tick (T.keep p) ≤ coefficient g r p

private theorem sign_tick {a : ℤ} : 0 ≤ tick a ↔ 0 ≤ a := by
  constructor
  · intro h
    by_contra n
    have l := tick_lt (not_le.mp n)
    rw [tick_zero] at l
    exact (not_lt.mpr h) l
  exact tick_nn

private theorem high_real (a l h : ℤ) :
    highProduct (tick a) (tick l) (tick h) = ((upperZ a l h : ℤ):ℝ)/(10^16*10^16) := by
  simp only [highProduct,upperZ,sign_tick]
  split <;> (unfold tick; push_cast; ring)

private theorem low_real (a l h : ℤ) :
    lowProduct (tick a) (tick l) (tick h) = ((lowerZ a l h : ℤ):ℝ)/(10^16*10^16) := by
  simp only [lowProduct,lowerZ,sign_tick]
  split <;> (unfold tick; push_cast; ring)

private theorem below_real {l b w s : ℤ} (h : l*unit16 ≤ b*w-s) :
    tick l ≤ tick b*tick w-(s:ℝ)/(10^16*10^16) := by
  have e : (l:ℝ)*10^16 ≤ b*w-s := by
    change l*10^16 ≤ b*w-s at h
    exact_mod_cast h
  unfold tick
  linarith only [e]

private theorem above_real {u b w s : ℤ} (h : b*w-s ≤ u*unit16) :
    tick b*tick w-(s:ℝ)/(10^16*10^16) ≤ tick u := by
  have e : (b:ℝ)*w-s ≤ u*10^16 := by
    change b*w-s ≤ u*10^16 at h
    exact_mod_cast h
  unfold tick
  linarith only [e]

variable {L : List (Code × κ)} {bud w : κ → ℤ} {T : RunTable} {C : ChainTable} {D : BillTable}

def billsOf (pick : ∀ p, A.pick p = pickOf L p) (budget : ∀ i, B.budget i = tick (bud i))
    (F : RunFacts A g r T) (h : BillLaw L A.seed bud w T C D) :
    BillBounds A (fun i ↦ tick (w i)) g r where
  lo p := tick (D.lo p)
  hi p := tick (D.hi p)
  left p k := tick (T.left p k)
  right p k := tick (T.right p k)
  seed := by
    rw [budget]
    have l := below_real (s := 0) (by simpa using h.1.1)
    have u := above_real (s := 0) (by simpa using h.1.2)
    simp only [Int.cast_zero,zero_div,sub_zero] at l u
    exact ⟨l,u⟩
  paths := F.paths
  lower p i hp := by
    have q := (h.2.2.2 (p,i) (pickOf_mem ((pick p).symm.trans hp))).1
    rw [prior_eq pick,budget]
    simp only [high_real]
    rw [← Finset.sum_div,← Int.cast_sum]
    exact below_real q
  upper p i hp := by
    have q := (h.2.2.2 (p,i) (pickOf_mem ((pick p).symm.trans hp))).2.1
    rw [prior_eq pick,budget]
    simp only [low_real]
    rw [← Finset.sum_div,← Int.cast_sum]
    exact above_real q

variable {R : RateTable} {S : FloorTable} {hr : RateLaw m R} {hs : FloorLaw m S}

omit [DecidableEq κ] in
theorem ledgerOf (root : SmallRoot g r) (pick : ∀ p, A.pick p = pickOf L p)
    (budget : ∀ i, B.budget i = tick (bud i)) (F : RunFacts A g r T)
    (hc : ChainLaw m R S C) (h : BillLaw L A.seed bud w T C D) :
    Ledger A (fun i ↦ tick (w i)) g r (chainOf hr hs hc) := by
  refine (billsOf pick budget F h).ledger root (fun p ↦ tick (T.keep p)) ?_ ?_ ?_
  · have l := tick_mono h.2.1
    rw [tick_add,tick_one] at l
    exact l.trans (add_le_add le_rfl (F.keep []))
  · have l := tick_mono h.2.2.1
    rw [tick_add,tick_add,tick_one] at l
    exact l.trans (add_le_add (add_le_add le_rfl (F.keep [])) le_rfl)
  intro f _ _ i hp
  have q := (h.2.2.2 _ (pickOf_mem ((pick _).symm.trans hp))).2.2
  refine ⟨F.keep _,?_⟩
  have e := tick_nn q
  rwa [tick_add] at e

/-! ## Plans -/

theorem cap_eq (a : Hint) : a.cap (frozenOf R S hr hs) = tick (capN R a) := by
  cases a with
  | initial d =>
    simp only [Hint.cap,capN]
    by_cases h : d ≤ 4
    · rw [ite_eq_left h,ite_eq_left h]
      rfl
    rw [ite_eq_right h,ite_eq_right h]
    exact tick_base.symm
  | seen masked p d =>
    simp only [Hint.cap,capN]
    by_cases h : d ≤ 4
    · rw [ite_eq_left h,ite_eq_left h]
      cases masked
      · exact entry_low h
      rfl
    rw [ite_eq_right h,ite_eq_right h]
    exact tick_base.symm

theorem stored_eq (hc : ChainLaw m R S C) (a : Hint) :
    a.stored (chainOf hr hs hc) = tick (storedN S C a) := by
  cases a with
  | initial d =>
    simp only [Hint.stored,storedN]
    by_cases h : d = 0
    · rw [ite_eq_left h,ite_eq_left h]
      exact (tick_mono.map_min ..).symm
    rw [ite_eq_right h,ite_eq_right h]
    rfl
  | seen masked p d =>
    simp only [Hint.stored,storedN]
    by_cases h : d ≤ 4
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases z : d = 0
      · rw [ite_eq_left z,ite_eq_left z]
        cases masked <;> rfl
      rw [ite_eq_right z,ite_eq_right z,tick_mono.map_max]
      cases masked <;> rfl
    rw [ite_eq_right h,ite_eq_right h]
    rfl

theorem trim_mem {p : Forest} (hp : p ∈ m.labels) (n : ℕ) : Context.trim n p ∈ m.labels := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Context.trim,Function.iterate_succ_apply']
    exact m.closed _ ih

omit [DecidableEq κ] in
theorem amounts_low (root : SmallRoot g r) (pick : ∀ p, A.pick p = pickOf L p)
    (budget : ∀ i, B.budget i = tick (bud i)) {codes : Forest → Code}
    (hcode : ∀ f ∈ m.labels, codes f = Context.code f) (F : RunFacts A g r T)
    (hc : ChainLaw m R S C) (h : BillLaw L A.seed bud w T C D) {p : Forest}
    (hp : p ∈ m.labels) {j : ℕ} (hj : 0 < j) (le : j ≤ nodes p) :
    tick (lowStep codes T C p j) ≤
      (Ledger.amounts A (fun i ↦ tick (w i)) g r (chainOf hr hs hc) p j).1 ∧
    tick (lowInc codes L T C D p j) ≤
      (Ledger.amounts A (fun i ↦ tick (w i)) g r (chainOf hr hs hc) p j).2 := by
  have mem := trim_mem hp (nodes p-j)
  have len : 0 < (Context.code (Context.trim (nodes p-j) p)).length := by
    rw [Context.code_length,Context.trim_nodes]
    omega
  have k := F.keep (Context.code (Context.trim (nodes p-j) p))
  have i := (billsOf pick budget F h).increment_le root len k
  constructor
  · rw [lowStep,tick_add,tick_if,hcode _ mem]
    exact add_le_add le_rfl k
  rw [lowInc,tick_add,tick_if,hcode _ mem,tick_add]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) i)
  rw [BillBounds.increment,pick]
  congr 1
  split
  · exact tick_zero
  rfl

private theorem ratio (v u : ℤ) : tick v/tick u = (v:ℝ)/u :=
  div_div_div_cancel_right₀ (by norm_num) _ _

private theorem pass_real {v' v u i s h : ℤ} (hu : 0 < u)
    (le : v'*unit16*u ≤ v*unit16*unit16+i*unit16*u+s*h*u) :
    tick v' ≤ tick v/tick u+tick i+tick s*tick h := by
  have pos : (0:ℝ) < u := by exact_mod_cast hu
  have e : (v':ℝ)*10^16*u ≤ v*10^16*10^16+i*10^16*u+s*h*u := by
    change v'*10^16*u ≤ v*10^16*10^16+i*10^16*u+s*h*u at le
    exact_mod_cast le
  have q : (v:ℝ)/u*u = v := div_mul_cancel₀ _ pos.ne'
  rw [ratio]
  generalize (v:ℝ)/u = c at q ⊢
  have f : (v':ℝ)*10^16 ≤ c*10^16*10^16+i*10^16+s*h := by
    refine le_of_mul_le_mul_right (e.trans_eq ?_) pos
    rw [← q]
    ring
  unfold tick
  linarith only [f]

private theorem next_real {h u a b k : ℤ} (hu : 0 < u)
    (le : (h+unit16)*u ≤ a*unit16+b*k) :
    tick h ≤ (tick a+tick b*tick k)/tick u-1 := by
  have e : ((h:ℝ)+10^16)*u ≤ a*10^16+b*k := by
    change (h+10^16)*u ≤ a*10^16+b*k at le
    exact_mod_cast le
  rw [le_sub_iff_add_le,le_div_iff₀ (tick_pos hu)]
  unfold tick
  linarith only [e]

private theorem last_real {h u v : ℤ} (hu : 0 < u) (le : (h+unit16)*u ≤ v*unit16) :
    tick h ≤ tick v/tick u-1 := by
  have e : ((h:ℝ)+10^16)*u ≤ v*10^16 := by
    change (h+10^16)*u ≤ v*10^16 at le
    exact_mod_cast le
  rw [le_sub_iff_add_le,le_div_iff₀ (tick_pos hu)]
  unfold tick
  linarith only [e]

private theorem finish_real {s q v : ℤ} (h : (unit16+s)*q ≤ v*unit16) :
    (1+tick s)*tick q ≤ tick v := by
  have e : ((10:ℝ)^16+s)*q ≤ v*10^16 := by
    change (10^16+s)*q ≤ v*10^16 at h
    exact_mod_cast h
  unfold tick
  linarith only [e]

variable {t : Frozen m} {c : Chain t} {W : κ → ℝ}

def passOf {U H s i : ℕ → ℤ} {u : ℕ} {P : PassTable} {p : Forest} {X Y : ℕ → ℝ}
    (h : PassLaw U H s i (nodes p) u P) (hX : ∀ k < u, X k = tick (U k))
    (hY : ∀ k < u, Y k = tick (H k))
    (low : ∀ j, 0 < j → j ≤ nodes p → tick (s j) ≤ (Ledger.amounts A W g r c p j).1 ∧
      tick (i j) ≤ (Ledger.amounts A W g r c p j).2) : LocalPass A W g r c X Y p u where
  step k := tick (P.step k)
  inc k := tick (P.inc k)
  V k := tick (P.V k)
  zero := by rw [h.1,tick_zero]
  nn k hk := tick_nn (h.2 k (mem_range.mpr hk)).2.1
  test k hk := by
    obtain ⟨_,_,a,b,_⟩ := h.2 k (mem_range.mpr hk)
    dsimp only
    by_cases le : u-k ≤ nodes p
    · rw [ite_eq_left le] at a b ⊢
      obtain ⟨x,y⟩ := low (u-k) (by omega) le
      exact ⟨⟨tick_nn a.1,(tick_mono a.2).trans x⟩,tick_nn b.1,(tick_mono b.2).trans y⟩
    rw [ite_eq_right le] at a b ⊢
    exact ⟨⟨tick_nn a.1,(tick_mono a.2).trans_eq tick_zero⟩,
      tick_nn b.1,(tick_mono b.2).trans_eq tick_zero⟩
  pass k hk := by
    obtain ⟨pos,_,_,_,e⟩ := h.2 k (mem_range.mpr hk)
    rw [hX k hk,hY k hk]
    exact pass_real pos e

def planOf {codes : Forest → Code} (hc : ChainLaw m R S C) {mode : Bool} {p : Forest}
    (hp : p ∈ m.labels) {P : PlanTable} (h : PlanLaw R S C codes L T D mode p P)
    (low : ∀ q ∈ m.labels, ∀ j, 0 < j → j ≤ nodes q →
      tick (lowStep codes T C q j) ≤ (Ledger.amounts A W g r (chainOf hr hs hc) q j).1 ∧
      tick (lowInc codes L T C D q j) ≤ (Ledger.amounts A W g r (chainOf hr hs hc) q j).2) :
    LabelPlan A W g r (chainOf hr hs hc) mode p where
  H k := tick (P.H k)
  nn k hk := tick_nn (h.1 k (mem_range.mpr hk)).1
  start := by
    rw [guarantee,stored_eq]
    exact tick_mono h.2.1
  earlier k hk x hx := by
    have e : kid p (k+1) = x.2 := by simp [kid,hx]
    have q := h.2.2.1 k (mem_range.mpr (by omega)) hk
    have pos := (h.1 (k+1) (mem_range.mpr hk)).2
    rw [e] at q
    dsimp only
    rw [guarantee,stored_eq,ceilings,cap_eq]
    split
    · rename_i z
      rcases q.1 z with l|l
      · exact le_max_of_le_left (tick_mono l)
      exact le_max_of_le_right (next_real pos l)
    · rename_i z
      obtain ⟨a,b⟩ := q.2 z
      have mem : x.2 ∈ m.labels :=
        m.internal p hp x.2 (List.mem_map_of_mem (List.mem_of_getElem? hx))
      refine ⟨passOf a (fun j _ ↦ cap_eq _) (fun _ _ ↦ rfl) (low _ mem),?_⟩
      rcases b with l|l
      · exact le_max_of_le_left (tick_mono l)
      exact le_max_of_le_right (last_real pos l)
  finish := by
    refine ⟨passOf h.2.2.2.1 (fun j _ ↦ cap_eq _) (fun _ _ ↦ rfl) (low p hp),?_⟩
    rw [rate_low (Nat.zero_le 4)]
    exact finish_real h.2.2.2.2

/-! ## One site, then all eighty -/

/-- Everything that does not depend on the site. -/
structure Shared (P : LawPacket m) (A : Assignment m B) (x y : κ → ℝ) (g : ℕ) (r : ℝ) where
  root : SmallRoot g r
  picks : List (Code × κ)
  picks_eq : ∀ p, A.pick p = pickOf picks p
  codes : Forest → Code
  codes_eq : ∀ f ∈ m.labels, codes f = Context.code f
  budget : κ → ℤ
  budget_eq : ∀ i, B.budget i = tick (budget i)
  xN : κ → ℤ
  yN : κ → ℤ
  x_eq : ∀ i, x i = (xN i:ℝ)/10^8
  y_eq : ∀ i, y i = (yN i:ℝ)/10^8
  runs : RunTable
  facts : RunFacts A g r runs

structure SiteTable (κ : Type) where
  floors : FloorTable
  chain : ChainTable
  power : ℕ
  point : κ → ℤ
  expo : κ → ℤ
  discount : κ → ℤ
  bills : BillTable
  plan : Bool → Forest → PlanTable

variable {P : LawPacket m} {x y : κ → ℝ}

/-- Five integer tests. `plans` is indexed by both modes and every nonempty label. -/
structure SiteLaw (Z : Shared P A x y g r) (a : Fin 80) (Q : SiteTable κ) : Prop where
  floors : FloorLaw m Q.floors
  chain : ChainLaw m P.rates Q.floors Q.chain
  pay : ∀ i, PayLaw Q.power (shift (Z.xN i) (Z.yN i) a) (Q.point i) (Q.expo i) (Q.discount i)
  bills : BillLaw Z.picks A.seed Z.budget Q.discount Z.runs Q.chain Q.bills
  plans : ∀ mode, ∀ p ∈ m.labels, p ≠ .nil →
    PlanLaw P.rates Q.floors Q.chain Z.codes Z.picks Z.runs Q.bills mode p (Q.plan mode p)

def siteOf (Z : Shared P A x y g r) {a : Fin 80} {Q : SiteTable κ} (h : SiteLaw Z a Q) :
    SiteProof A g r P.law (fun i ↦ project (x i) (y i)) a where
  localTable := P.site Q.floors h.floors
  common := P.site_common h.floors
  chain := chainOf P.rate_ok h.floors h.chain
  discount i := tick (Q.discount i)
  point i := (Q.point i:ℝ)/10^4
  feasible i := (pay_sound (h.pay i)).1
  pay i := by
    rw [Z.x_eq i,Z.y_eq i]
    exact (pay_sound (h.pay i)).2
  ledger := ledgerOf Z.root Z.picks_eq Z.budget_eq Z.facts h.chain h.bills
  plans mode p hp ne := ⟨planOf h.chain hp (h.plans mode p hp ne) fun _ hq _ pos le ↦
    amounts_low Z.root Z.picks_eq Z.budget_eq Z.codes_eq Z.facts h.chain h.bills hq pos le⟩

/-- `laws` is a total function on `Fin 80`, so a missing or repeated index cannot be hidden. -/
def allSites (Z : Shared P A x y g r) (tables : Fin 80 → SiteTable κ)
    (laws : ∀ a, SiteLaw Z a (tables a)) (a : Fin 80) :
    SiteProof A g r P.law (fun i ↦ project (x i) (y i)) a := siteOf Z (laws a)

abbrev RangeLaw (x y : ℤ) : Prop :=
  -(7*10^12) ≤ 98197*x+18900*y ∧ 98197*x+18900*y ≤ 325*10^11

theorem range_sound {x y : ℤ} (h : RangeLaw x y) :
    project ((x:ℝ)/10^8) ((y:ℝ)/10^8) ∈ scores := by
  have l : -(7*10^12) ≤ 98197*(x:ℝ)+18900*y := by exact_mod_cast h.1
  have u : 98197*(x:ℝ)+18900*y ≤ 325*10^11 := by exact_mod_cast h.2
  unfold project scores
  constructor <;> linarith only [l,u]

end
end Domino.Motif.Bind
