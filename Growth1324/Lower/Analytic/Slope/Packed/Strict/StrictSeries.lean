module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.CoefficientLists

/-! # Strict series of any length, and strict series with an unknown top coefficient

`SSer n` and `STop j` have their own arithmetic. `RS a b` says that the strict series `a` has the coefficients
of the interval series `b`, exactly, below the length. `serSound` and `topSoundS` preserve the respective relations with safe divisors. With related inputs and these guards, every generic
formula of `Growth1324.Lower.Markers.Cells.StateFormulas` and `Growth1324.Lower.Analytic.Labels.Values.ValueFormulas` gives the same cells in
both arithmetics. `Via` turns such a relation into an enclosure of a function, and `serGermS` is `serGerm` for the strict series. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Finset
open Pack (nf nf_eq)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The two types -/

structure SSer (n : ℕ) where
  l : List Cl

/-- Reading missing entries of `l` as zero gives the `j+1` known coefficients and the constant part of the next one. `q` is its slope. -/
structure STop (j : ℕ) where
  l : List Cl
  q : Cl

section Steps
variable {R : Type}

def hd (l : List Cl) : Cl := List.rec (motive := fun _ ↦ Cl) .zero (fun x _ _ ↦ x) l
/-- `x*q'+q*y` -/
def dualC (x q' q y : Cl) (k : Cl → R) : R :=
  term x q' 0 0 0 0 fun a b c d ↦ term q y a b c d fun a b c d ↦ mk4 a b c d k
/-- `(q-x*q')/y` for well-formed inputs with `y.Safe`. -/
def qdivC (q x q' y : Cl) (k : Cl → R) : R :=
  term x q' 0 0 0 0 fun a b c d ↦ acc q c d a b fun a b c d ↦ mk4 a b c d fun r ↦ quot r y k
end Steps

def two {n : ℕ} (a b : SSer n) (f : List Cl → List Cl → SSer n) : SSer n :=
  SSer.rec (motive := fun _ ↦ SSer n) (fun as ↦ SSer.rec (motive := fun _ ↦ SSer n) (fun bs ↦ f as bs) b) a
def twoT {j : ℕ} (a b : STop j) (f : List Cl → Cl → List Cl → Cl → STop j) : STop j :=
  STop.rec (motive := fun _ ↦ STop j) (fun as q ↦ STop.rec (motive := fun _ ↦ STop j) (fun bs q' ↦ f as q bs q') b) a

instance serOpsS (n : ℕ) : Ops (SSer n) where
  add a b := two a b fun as bs ↦ addL as bs SSer.mk
  sub a b := two a b fun as bs ↦ subL as bs SSer.mk
  mul a b := two a b fun as bs ↦ mulL n as bs SSer.mk
  div a b := two a b fun as bs ↦ divL n as bs SSer.mk
  zero := ⟨[]⟩
  one := ⟨[.pos unit unit]⟩

instance topOpsS (j : ℕ) : Ops (STop j) where
  add a b := twoT a b fun as q bs q' ↦ addL as bs fun l ↦ addC q q' fun r ↦ ⟨l,r⟩
  sub a b := twoT a b fun as q bs q' ↦ subL as bs fun l ↦ negC q' fun q' ↦ addC q q' fun r ↦ ⟨l,r⟩
  mul a b := twoT a b fun as q bs q' ↦ mulL (j+2) as bs fun l ↦ dualC (hd as) q' q (hd bs) fun r ↦ ⟨l,r⟩
  div a b := twoT a b fun as q bs q' ↦ divL (j+2) as bs fun l ↦ qdivC q (hd l) q' (hd bs) fun r ↦ ⟨l,r⟩
  zero := ⟨[],.zero⟩
  one := ⟨[.pos unit unit],.zero⟩

/-! ## 2. The relation for series -/

/-- The same cells below the length. Every stored cell has its ends in order. -/
structure RS {n : ℕ} (a : SSer n) (b : Ser n Num) : Prop where
  good : Good a.l
  co : ∀ i < n, b.co i = (at' a.l i).num

theorem hd_eq (l : List Cl) : hd l = at' l 0 := by cases l <;> rfl

theorem one_num : (Cl.pos unit unit).num = 1 := by
  refine num_ext ?_ ?_ rfl
  · exact unit_scale
  exact unit_scale

theorem ser_zero (n i : ℕ) : (0 : Ser n Num).co i = 0 := rfl
theorem ser_one (n i : ℕ) : (1 : Ser n Num).co i = (at' [.pos unit unit] i).num := by
  cases i with
  | zero => exact one_num.symm
  | succ i => rfl

/-- The interval quotient satisfies its recurrence. -/
theorem quo_rec (a b : ℕ → Num) (n : ℕ) : ∀ k < n, (quoL a b n).getD k 0 =
    (a k-upTo k fun i ↦ (quoL a b n).getD i 0*b (k-i))/b 0 := by
  intro k hk
  have e : (quoL a b (k+1)).getD k 0 = (a k-upTo k fun i ↦ (quoL a b k).getD i 0*b (k-i))/b 0 := by
    simp [quoL,List.getD_eq_getElem?_getD,quo_length]
  rw [quo_prefix a b (Nat.succ_le_of_lt hk) (Nat.lt_succ_self k),e]
  congr 2
  refine upTo_congr fun i hi ↦ ?_
  rw [quo_prefix a b (Nat.le_of_lt hk) hi]

theorem serSound (n : ℕ) : Sound (RS (n := n)) (fun a ↦ (at' a.l 0).Safe) where
  zero := ⟨good_nil,fun i _ ↦ rfl⟩
  one := ⟨good_cons (le_refl unit) good_nil,fun i _ ↦ ser_one n i⟩
  add {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := addL_makes ha.good hb.good
    have t : a+b = ⟨l⟩ := e _ SSer.mk
    rw [t]
    refine ⟨g,fun i hi ↦ ?_⟩
    have c : (x+y : Ser n Num).co i = x.co i+y.co i := co_build hi
    rw [c,ha.co i hi,hb.co i hi]
    exact m i trivial
  sub {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := subL_makes ha.good hb.good
    have t : a-b = ⟨l⟩ := e _ SSer.mk
    rw [t]
    refine ⟨g,fun i hi ↦ ?_⟩
    have c : (x-y : Ser n Num).co i = x.co i-y.co i := co_build hi
    rw [c,ha.co i hi,hb.co i hi]
    exact m i trivial
  mul {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := mulL_makes n ha.good hb.good
    have t : a*b = ⟨l⟩ := e _ SSer.mk
    rw [t]
    refine ⟨g,fun k hk ↦ ?_⟩
    have c : (x*y : Ser n Num).co k = upTo (k+1) fun i ↦ x.co i*y.co (k-i) := co_build hk
    rw [c,← m k hk]
    exact upTo_congr fun i hi ↦ by rw [ha.co i (by omega),hb.co (k-i) (by omega)]
  div {a b x y} s ha hb := by
    obtain ⟨l,e,g,m⟩ := divL_makes n ha.good hb.good s (Q := (x/y : Ser n Num).co) fun k hk ↦ by
      refine (quo_rec x.co y.co n k hk).trans ?_
      rw [ha.co k hk,hb.co 0 (by omega)]
      congr 2
      exact upTo_congr fun i hi ↦ by rw [hb.co (k-i) (by omega)]; rfl
    have t : a/b = ⟨l⟩ := e _ SSer.mk
    rw [t]
    exact ⟨g,m⟩

/-! ## 3. The relation for the top coefficient -/

structure RT {j : ℕ} (a : STop j) (b : Top j Num) : Prop where
  good : Good a.l
  low : ∀ i < j+1, b.low.co i = (at' a.l i).num
  p : b.p = (at' a.l (j+1)).num
  wq : a.q.Wf
  q : b.q = a.q.num

theorem dualC_gives {x q' q y : Cl} (hx : x.Wf) (hq' : q'.Wf) (hq : q.Wf) (hy : y.Wf) :
    Gives (fun {_} ↦ dualC x q' q y) (x.num*q'.num+q.num*y.num) := by
  obtain ⟨a₁,b₁,c₁,d₁,e₁,ab₁,cd₁,l₁,h₁⟩ := term_spec hx hq' (le_refl 0) (le_refl 0)
  obtain ⟨a₂,b₂,c₂,d₂,e₂,ab₂,cd₂,l₂,h₂⟩ := term_spec hq hy ab₁ cd₁
  obtain ⟨r,e,w,n⟩ := mk4_gives ab₂ cd₂ (l := tlo x q'+tlo q y) (h := thi x q'+thi q y)
    (by rw [l₂,l₁]; simp) (by rw [h₂,h₁]; simp)
  exact ⟨r,fun R k ↦ ((e₁ R _).trans (e₂ R _)).trans (e R k),w,n⟩

theorem qdivC_gives {q x q' y : Cl} (hq : q.Wf) (hx : x.Wf) (hq' : q'.Wf) (hy : y.Wf) (s : y.Safe) :
    Gives (fun {_} ↦ qdivC q x q' y) ((q.num-x.num*q'.num)/y.num) := by
  obtain ⟨a₁,b₁,c₁,d₁,e₁,ab₁,cd₁,l₁,h₁⟩ := term_spec hx hq' (le_refl 0) (le_refl 0)
  obtain ⟨a₂,b₂,c₂,d₂,e₂,ab₂,cd₂,l₂,h₂⟩ := acc_spec hq cd₁ ab₁
  obtain ⟨r,e,w,n⟩ := mk4_gives ab₂ cd₂ (l := q.lo+ -thi x q') (h := q.hi+ -tlo x q')
    (by rw [l₂]; simp only [Nat.cast_zero,sub_zero,zero_add] at h₁; rw [← h₁]; ring)
    (by rw [h₂]; simp only [Nat.cast_zero,sub_zero,zero_add] at l₁; rw [← l₁]; ring)
  obtain ⟨t,e₃,w₃,n₃⟩ := quot_spec w hy s
  refine ⟨t,fun R k ↦ ((e₁ R _).trans (e₂ R _)).trans ((e R _).trans (e₃ R k)),w₃,?_⟩
  rw [← n₃,← n]
  rfl

theorem topSoundS (j : ℕ) : Sound (RT (j := j)) (fun a ↦ (at' a.l 0).Safe) where
  zero := ⟨good_nil,fun i _ ↦ rfl,rfl,trivial,rfl⟩
  one := ⟨good_cons (le_refl unit) good_nil,fun i _ ↦ ser_one (j+1) i,rfl,trivial,rfl⟩
  add {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := addL_makes ha.good hb.good
    obtain ⟨r,e',w,n⟩ := addC_gives ha.wq hb.wq
    have t : a+b = ⟨l,r⟩ := (e (STop j) _).trans (e' (STop j) _)
    rw [t]
    refine ⟨g,fun i hi ↦ ?_,?_,w,?_⟩
    · have c : (x.low+y.low : Ser (j+1) Num).co i = x.low.co i+y.low.co i := co_build hi
      change (x.low+y.low : Ser (j+1) Num).co i = _
      rw [c,ha.low i hi,hb.low i hi]
      exact m i trivial
    · change x.p+y.p = _
      rw [ha.p,hb.p]
      exact m (j+1) trivial
    change x.q+y.q = _
    rw [ha.q,hb.q]
    exact n
  sub {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := subL_makes ha.good hb.good
    obtain ⟨r,e',w,n⟩ := addC_gives ha.wq (flip_wf hb.wq)
    have t : a-b = ⟨l,r⟩ := ((e (STop j) _).trans (negC_spec b.q (STop j) _)).trans (e' (STop j) _)
    rw [t]
    refine ⟨g,fun i hi ↦ ?_,?_,w,?_⟩
    · have c : (x.low-y.low : Ser (j+1) Num).co i = x.low.co i-y.low.co i := co_build hi
      change (x.low-y.low : Ser (j+1) Num).co i = _
      rw [c,ha.low i hi,hb.low i hi]
      exact m i trivial
    · change x.p-y.p = _
      rw [ha.p,hb.p]
      exact m (j+1) trivial
    change x.q-y.q = _
    rw [ha.q,hb.q,sub_flip]
    exact n
  mul {a b x y} ha hb := by
    obtain ⟨l,e,g,m⟩ := mulL_makes (j+2) ha.good hb.good
    obtain ⟨r,e',w,n⟩ := dualC_gives (good_at ha.good 0) hb.wq ha.wq (good_at hb.good 0)
    have t : a*b = ⟨l,r⟩ := by
      refine (e (STop j) fun l ↦ dualC (hd a.l) b.q a.q (hd b.l) fun r ↦ ⟨l,r⟩).trans ?_
      rw [hd_eq,hd_eq]
      exact e' (STop j) _
    rw [t]
    refine ⟨g,fun k hk ↦ ?_,?_,w,?_⟩
    · have c : (x.low*y.low : Ser (j+1) Num).co k = upTo (k+1) fun i ↦ x.low.co i*y.low.co (k-i) := co_build hk
      change (x.low*y.low : Ser (j+1) Num).co k = _
      rw [c,← m k (by omega)]
      exact upTo_congr fun i hi ↦ by rw [ha.low i (by omega),hb.low (k-i) (by omega)]
    · change x.low.co 0*y.p+midOf j x.low.co y.low.co+x.p*y.low.co 0 = _
      have top := m (j+1) (by omega)
      beta_reduce at top
      rw [← top,upTo,upTo_head,ha.p,hb.p,ha.low 0 (by omega),hb.low 0 (by omega),Nat.sub_self,Nat.sub_zero]
      congr 2
      refine upTo_congr fun i hi ↦ ?_
      rw [ha.low (i+1) (by omega),hb.low (j-i) (by omega),Nat.add_sub_add_right]
    change x.low.co 0*y.q+x.q*y.low.co 0 = _
    rw [ha.q,hb.q,ha.low 0 (by omega),hb.low 0 (by omega)]
    exact n
  div {a b x y} s ha hb := by
    let Q : ℕ → Num := fun i ↦ if i < j+1 then (x.low/y.low : Ser (j+1) Num).co i else
      (x.p-(x.low/y.low : Ser (j+1) Num).co 0*y.p-midOf j (x.low/y.low : Ser (j+1) Num).co y.low.co)/y.low.co 0
    have low (i : ℕ) (hi : i < j+1) : Q i = (x.low/y.low : Ser (j+1) Num).co i := ite_eq_left hi
    have step : ∀ k < j+2, Q k = ((at' a.l k).num-upTo k fun i ↦ Q i*(at' b.l (k-i)).num)/(at' b.l 0).num := by
      intro k hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
      · refine (low k lt).trans ((quo_rec x.low.co y.low.co (j+1) k lt).trans ?_)
        rw [ha.low k lt,hb.low 0 (by omega)]
        congr 2
        refine upTo_congr fun i hi ↦ ?_
        rw [low i (by omega),hb.low (k-i) (by omega)]
        rfl
      have e : Q (j+1) = (x.p-(x.low/y.low : Ser (j+1) Num).co 0*y.p-
          midOf j (x.low/y.low : Ser (j+1) Num).co y.low.co)/y.low.co 0 := ite_eq_right (Nat.lt_irrefl _)
      rw [e,upTo_head,num_sub_add,ha.p,hb.p,hb.low 0 (by omega),low 0 (by omega)]
      congr 2
      refine upTo_congr fun i hi ↦ ?_
      rw [low (i+1) (by omega),hb.low (j-i) (by omega),Nat.add_sub_add_right]
    obtain ⟨l,e,g,m⟩ := divL_makes (j+2) ha.good hb.good s step
    obtain ⟨r,e',w,n⟩ := qdivC_gives ha.wq (good_at g 0) hb.wq (good_at hb.good 0) s
    have t : a/b = ⟨l,r⟩ := by
      refine (e (STop j) fun l ↦ qdivC a.q (hd l) b.q (hd b.l) fun r ↦ ⟨l,r⟩).trans ?_
      rw [hd_eq,hd_eq]
      exact e' (STop j) _
    rw [t]
    refine ⟨g,fun i hi ↦ (low i hi).symm.trans (m i (by omega)),?_,w,?_⟩
    · exact (ite_eq_right (Nat.lt_irrefl _) : Q (j+1) = _).symm.trans (m (j+1) (by omega))
    change (x.q-(x.low/y.low : Ser (j+1) Num).co 0*y.q)/y.low.co 0 = _
    rw [ha.q,hb.q,hb.low 0 (by omega),← low 0 (by omega),m 0 (by omega)]
    exact n

/-! ## 4. Constants -/

/-- The flag is set and the ends are in order. Every cell that holds a number has this. -/
def GoodNum (a : Num) : Prop := a.cell.ok = true ∧ a.cell.lo ≤ a.cell.hi

theorem holds_good {a : Num} {x : ℝ} (h : Holds a x) : GoodNum a := by
  refine ⟨h.ok,?_⟩
  have : (a.cell.lo:ℝ) ≤ a.cell.hi := h.mem.1.trans h.mem.2
  exact_mod_cast this

theorem good_cell {a : Num} (g : GoodNum a) : a = cell a.cell.lo a.cell.hi := num_ext rfl rfl g.1

/-- A cell from endpoints `lo ≤ hi`. -/
def ofInts {R : Type} (lo hi : ℤ) (k : Cl → R) : R :=
  Int.rec (motive := fun _ ↦ R)
    (fun n ↦ Int.rec (motive := fun _ ↦ R)
      (fun h ↦ nf h fun h ↦ sel (Nat.beq h 0) (k .zero) (nf n fun n ↦ k (.pos n h))) (fun _ ↦ k .zero) hi)
    (fun l ↦ nf (Nat.succ l) fun l ↦ Int.rec (motive := fun _ ↦ R) (fun h ↦ nf h fun h ↦ k (.mix l h))
      (fun h ↦ nf (Nat.succ h) fun h ↦ k (.neg h l)) hi) lo

theorem ofInts_gives {lo hi : ℤ} (le : lo ≤ hi) : Gives (fun {_} ↦ ofInts lo hi) (cell lo hi) := by
  cases lo with
  | ofNat n =>
    cases hi with
    | ofNat h =>
      have le : n ≤ h := Int.ofNat_le.mp le
      by_cases z : h = 0
      · subst z
        obtain rfl : n = 0 := Nat.le_zero.mp le
        exact ⟨.zero,fun R k ↦ rfl,trivial,rfl⟩
      refine ⟨.pos n h,fun R k ↦ ?_,le,rfl⟩
      simp only [ofInts,nf_eq]
      rw [show Nat.beq h 0 = false from Bool.eq_false_iff.mpr fun t ↦ z (Nat.eq_of_beq_eq_true t)]
      rfl
    | negSucc h => exact absurd ((Int.natCast_nonneg n).trans le) (Int.not_le.mpr (Int.negSucc_lt_zero h))
  | negSucc l =>
    cases hi with
    | ofNat h =>
      refine ⟨.mix (l+1) h,fun R k ↦ ?_,trivial,rfl⟩
      simp only [ofInts,nf_eq]
    | negSucc h =>
      refine ⟨.neg (h+1) (l+1),fun R k ↦ ?_,?_,rfl⟩
      · simp only [ofInts,nf_eq]
      change h+1 ≤ l+1
      have := Int.negSucc_eq l
      have := Int.negSucc_eq h
      omega

def conS {n : ℕ} (a : Num) : SSer n := ofInts a.cell.lo a.cell.hi fun c ↦ ⟨[c]⟩
def varS {n : ℕ} (a : Num) : SSer n := ofInts a.cell.lo a.cell.hi fun c ↦ ⟨[c,.pos unit unit]⟩
def topConS {j : ℕ} (a : Num) : STop j := ofInts a.cell.lo a.cell.hi fun c ↦ ⟨[c],.zero⟩
def topVarS {j : ℕ} (a : Num) : STop j := ofInts a.cell.lo a.cell.hi fun c ↦ ⟨[c,.pos unit unit],.zero⟩

theorem con_co {n : ℕ} {a : Num} {c : Cl} (e : a = c.num) (i : ℕ) : (Det.con a : Ser n Num).co i = (at' [c] i).num := by
  cases i with
  | zero => exact e
  | succ i => rfl

theorem var_co {n : ℕ} {a : Num} {c : Cl} (e : a = c.num) (i : ℕ) :
    (Det.var a : Ser n Num).co i = (at' [c,.pos unit unit] i).num := by
  match i with
  | 0 => exact e
  | 1 => exact one_num.symm
  | i+2 => rfl

theorem conS_rel {n : ℕ} {a : Num} (g : GoodNum a) : RS (conS (n := n) a) (Det.con a) := by
  obtain ⟨c,e,w,m⟩ := ofInts_gives g.2
  have t : conS (n := n) a = ⟨[c]⟩ := e _ _
  rw [t]
  exact ⟨good_cons w good_nil,fun i _ ↦ con_co ((good_cell g).trans m) i⟩

theorem varS_rel {n : ℕ} {a : Num} (g : GoodNum a) : RS (varS (n := n) a) (Det.var a) := by
  obtain ⟨c,e,w,m⟩ := ofInts_gives g.2
  have t : varS (n := n) a = ⟨[c,.pos unit unit]⟩ := e _ _
  rw [t]
  exact ⟨good_cons w (good_cons (le_refl unit) good_nil),fun i _ ↦ var_co ((good_cell g).trans m) i⟩

theorem topConS_rel {j : ℕ} {a : Num} (g : GoodNum a) : RT (topConS (j := j) a) (topCon a) := by
  obtain ⟨c,e,w,m⟩ := ofInts_gives g.2
  have t : topConS (j := j) a = ⟨[c],.zero⟩ := e _ _
  rw [t]
  exact ⟨good_cons w good_nil,fun i _ ↦ con_co ((good_cell g).trans m) i,rfl,trivial,rfl⟩

theorem topVarS_rel {j : ℕ} {a : Num} (g : GoodNum a) : RT (topVarS (j := j) a) (topVar a) := by
  obtain ⟨c,e,w,m⟩ := ofInts_gives g.2
  have t : topVarS (j := j) a = ⟨[c,.pos unit unit],.zero⟩ := e _ _
  rw [t]
  refine ⟨good_cons w (good_cons (le_refl unit) good_nil),fun i _ ↦ var_co ((good_cell g).trans m) i,?_,trivial,rfl⟩
  cases j with
  | zero => exact one_num.symm
  | succ j => rfl

/-! ## 5. Transfer to functions -/

/-- `a` encloses `f` through an interval object. -/
def Via {α β ρ : Type} (R : α → β → Prop) (rel : β → ρ → Prop) (a : α) (f : ρ) : Prop := ∃ b, R a b ∧ rel b f

theorem via_sound {α β ρ : Type} [Ops α] [Ops β] [Ops ρ] {R : α → β → Prop} {rel : β → ρ → Prop} {safe : α → Prop}
    {safe' : β → Prop} (H : Sound R safe) (K : Sound rel safe') (t : ∀ {a b}, R a b → safe a → safe' b) :
    Sound (Via R rel) safe where
  zero := ⟨0,H.zero,K.zero⟩
  one := ⟨1,H.one,K.one⟩
  add := fun ⟨x,r,k⟩ ⟨y,r',k'⟩ ↦ ⟨x+y,H.add r r',K.add k k'⟩
  sub := fun ⟨x,r,k⟩ ⟨y,r',k'⟩ ↦ ⟨x-y,H.sub r r',K.sub k k'⟩
  mul := fun ⟨x,r,k⟩ ⟨y,r',k'⟩ ↦ ⟨x*y,H.mul r r',K.mul k k'⟩
  div := fun s ⟨x,r,k⟩ ⟨y,r',k'⟩ ↦ ⟨x/y,H.div s r r',K.div (t r' s) k k'⟩

/-- The guard of a strict divisor. -/
def serTestS {n : ℕ} (a : SSer n) : Bool :=
  Cl.rec (motive := fun _ ↦ Bool) false (fun m _ ↦ Nat.blt 0 m) (fun m _ ↦ Nat.blt 0 m) (fun _ _ ↦ false) (hd a.l)

theorem serTestS_iff {n : ℕ} (a : SSer n) : serTestS a = true ↔ (at' a.l 0).Safe := by
  rw [serTestS,hd_eq]
  cases at' a.l 0 with
  | zero => exact ⟨fun h ↦ (Bool.false_ne_true h).elim,fun h ↦ h.elim⟩
  | pos m M => exact iff_of_eq Nat.blt_eq
  | neg m M => exact iff_of_eq Nat.blt_eq
  | mix l h => exact ⟨fun h ↦ (Bool.false_ne_true h).elim,fun h ↦ h.elim⟩

/-- `serGerm` FOR STRICT SERIES. Every lemma about a `Germ` applies to them. -/
theorem serGermS {n m : ℕ} (le : m ≤ n) (pos : 0 < m) {s : ℝ} {a : Num} (h : Holds a s) :
    Germ s (conS (n := n)) (varS a) serTestS (Via RS (Taylor (n := n) m s)) (fun b ↦ (at' b.l 0).Safe) where
  sound := via_sound (serSound n) (taylorSound le pos s) fun r t ↦ by
    rw [r.co 0 (pos.trans_le le)]
    exact Cl.safe_num t
  con := fun h ↦ ⟨_,conS_rel (holds_good h),con_sound h⟩
  var := ⟨_,varS_rel (holds_good h),var_sound h⟩
  congr := fun ⟨b,r,t⟩ e ↦ ⟨b,r,t.congr e⟩
  test := (serTestS_iff _).mp

end
end Domino.Motif.Eight.Arith.Strict
