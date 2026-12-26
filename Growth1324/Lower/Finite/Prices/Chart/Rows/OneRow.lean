module

public import Growth1324.Lower.Finite.Prices.Chart.Lanes.ColumnTurns
public import Growth1324.Lower.Finite.Prices.Chart.Tails.RowTelescope
public import Growth1324.Lower.Finite.Prices.Chart.Tails.FullSum
public import Growth1324.Lower.Finite.Prices.Chart.Rows.Statements

/-! # One row: the numbers of the test are the numerator and the claimed product

`Ready` collects what the address tests, the word tests and the tests of the turns give for row `i`.
The two sides of the quotient test are then `gross` and `claimed` of the interface in every column.
-/
@[expose] public section
set_option autoImplicit false
set_option exponentiation.threshold 120000
namespace Domino.Checker.Direct.Chart.Whole.Rowwise
open Domino.Lanes
open Finset

variable {g : Grid} {h : Params} {q : Plan} {size : ℕ → ℕ} {s : Store} {z : Bool} {i : ℕ}

/-! ## Addresses -/

theorem cuts_of (empty : (g.row 0).key = [])
    (ok : cutsOk g (g.row i).key.length (letter g i) i = true) :
    RowFits g i ∧ ∀ k < letter g i, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k := by
  simp only [cutsOk,Bool.and_eq_true,Grid.every_iff,atNat_eq,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨pos,len⟩,le⟩,x0⟩,y0⟩,xm⟩,top⟩,each⟩,chain⟩,tail⟩ := ok
  refine ⟨⟨empty,pos,len,le,fun k hk ↦ (each k (Nat.lt_succ_of_le hk)).1,⟨x0,y0⟩,xm,?_,?_,chain⟩,tail⟩
  · intro f
    have e : letter g i = (g.row i).key.length :=
      beq_iff_eq.mp (show (letter g i == (g.row i).key.length) = true from f)
    rw [e,Nat.beq_refl,Bool.cond_true] at top
    exact Nat.eq_of_beq_eq_true top
  · intro k hk km
    have x := (each k (Nat.lt_succ_of_le km)).2
    rw [Nat.ble_eq.mpr hk,Bool.cond_true] at x
    exact Nat.eq_of_beq_eq_true x

theorem fits_on (fits : RowFits g i) : RowFits (s.on g) i :=
  ⟨fits.empty,fits.pos,fits.size,fits.last_le,fits.reads,fits.start,fits.stop,fits.whole,fits.flat,fits.chain⟩

theorem plan_on (plan : q.Fits g) : q.Fits (s.on g) :=
  ⟨plan.size,plan.reads,plan.start,plan.stop,plan.tail,plan.distinct,plan.inner,plan.right,plan.same,plan.turn⟩

/-! ## The facts about one row -/

structure Ready (g : Grid) (q : Plan) (s : Store) (i : ℕ) : Prop where
  plan : q.Fits g
  fits : RowFits g i
  chain : ∀ k < letter g i, (g.row ((g.row i).y (k+1))).y k = (g.row i).y k
  read : ∀ z, Read g s z i
  rise : ∀ z, ∀ j < g.breadth, ∀ v ∈ q.turns j,
    riseOk g s z (g.row i).key.length (letter g i) i ((g.col j).y v) = true

theorem ready_of (plan : q.Fits g) (zero : RowZero g s) (empty : (g.row 0).key = []) (step : s.step = 64)
    (wide : 0 < g.breadth) (cuts : cutsOk g (g.row i).key.length (letter g i) i = true)
    (lines : linesOk g s (g.row i).key.length (letter g i) i = true)
    (turns : turnsOk g q s (g.row i).key.length (letter g i) i = true) : Ready g q s i := by
  obtain ⟨fits,chain⟩ := cuts_of empty cuts
  simp only [linesOk,Bool.and_eq_true,Grid.every_iff,atNat_eq] at lines
  obtain ⟨⟨xs,ys⟩,borrow⟩ := lines
  have tails (k : ℕ) (hk : k ≤ (g.row i).key.length) : Line s g.breadth ((g.row i).y k) := by
    rcases Nat.lt_or_ge (letter g i) k with lt|ge
    · rw [fits.flat k lt.le hk]
      exact line_of step (ys _ (Nat.lt_succ_self _))
    · exact line_of step (ys k (Nat.lt_succ_of_le ge))
  refine ⟨plan,fits,chain,fun z ↦ read_of z zero fits wide
    (fun k hk ↦ line_of step (xs k (Nat.lt_succ_of_le hk))) tails borrow,?_⟩
  intro z j hj v hv
  simp only [turnsOk,Grid.every_iff,List.all_eq_true,atNat_eq,Bool.and_eq_true] at turns
  cases z
  · exact (turns j hj v hv).1
  · exact (turns j hj v hv).2

namespace Ready
variable (r : Ready g q s i)
include r

theorem turn_reads {j v : ℕ} (hj : j < g.breadth) (hv : v ∈ q.turns j) :
    (g.col j).y v < g.breadth ∧ (g.col ((g.col j).y v)).x 1 < g.breadth := by
  have inner := r.plan.inner j hj v hv
  have pos : 0 < (g.col j).key.length := by omega
  have t := r.plan.tail j hj pos
  have ht : q.tail j < g.breadth := by
    rw [t.1]; exact (r.plan.reads j hj 1 pos).1
  refine ⟨(r.plan.reads j hj v inner.2.le).2,?_⟩
  rw [r.plan.turn j hj v hv]
  exact (r.plan.reads _ ht (v-1) (by omega)).2

theorem loaded : Loaded (s.on g) q i where
  small k hk j hj := by
    refine ⟨⟨(r.read false).pre_bound k hk j hj,(r.read true).pre_bound k hk j hj⟩,
      ⟨(r.read false).inc_bound hk hj,(r.read true).inc_bound hk hj⟩,
      (r.read false).suf_bound k hk j hj,(r.read true).suf_bound k hk j hj⟩
  climb p hp k hk j hj := by
    rcases hp with rfl|rfl
    · exact (r.read false).climb k hk j hj
    · exact (r.read true).climb k hk j hj
  grow p hp j hj v hv k hk := by
    have a := r.turn_reads hj hv
    rcases hp with rfl|rfl
    · exact (rises_eq (r.read false) r.fits r.chain a.1 a.2 (r.rise false j hj v hv)).1 k hk
    · exact (rises_eq (r.read true) r.fits r.chain a.1 a.2 (r.rise true j hj v hv)).1 k hk

end Ready

/-! ## The products with column zero -/

/-- The partner of tail `k` in cell `j % 64` of word `j / 64`. -/
theorem partner_cell (r : Ready g q s i) {k j : ℕ} (hj : j < g.breadth) :
    lane 192 (partner g s z (g.row i).key.length (letter g i) i k (j/64)) (j%64) =
      if k < letter g i then inc (s.on g) (side z) i ((g.row i).key.length-k) j
        else pre (s.on g) (side z) i ((g.row i).key.length-k) j := by
  have e (b : ℕ) : partner g s z (g.row i).key.length (letter g i) i k b =
      atNat ((g.row i).key.length-k) fun t ↦ atNat ((g.row i).x t) fun u ↦
        bif Nat.blt k (letter g i) then step g s z t u b else edge s z u b := rfl
  rw [e,atNat_eq,atNat_eq]
  by_cases lt : k < letter g i
  · rw [Nat.blt_eq.mpr lt,Bool.cond_true,ite_eq_left lt]
    exact (r.read z).inc_cell _ (Nat.sub_le _ _) j hj
  · rw [show Nat.blt k (letter g i) = false from Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp lt),
      Bool.cond_false,ite_eq_right lt]
    exact (r.read z).pre_cell _ (Nat.sub_le _ _) j hj

theorem partner_small (r : Ready g q s i) {k b v : ℕ} (hb : b < wordCount g.breadth) (hv : v < 64) :
    lane 192 (partner g s z (g.row i).key.length (letter g i) i k b) v < 2^128 := by
  have e : partner g s z (g.row i).key.length (letter g i) i k b =
      atNat ((g.row i).key.length-k) fun t ↦ atNat ((g.row i).x t) fun u ↦
        bif Nat.blt k (letter g i) then step g s z t u b else edge s z u b := rfl
  rw [e,atNat_eq,atNat_eq]
  cases Nat.blt k (letter g i)
  · exact (r.read z).pre_small _ (Nat.sub_le _ _) b hb v hv
  · exact (r.read z).inc_small _ (Nat.sub_le _ _) b hb v hv

theorem head_partner (r : Ready g q s i) (k : ℕ) :
    headPartner g s z (g.row i).key.length (letter g i) i k =
      if k < letter g i then inc (s.on g) (side z) i ((g.row i).key.length-k) 0
        else pre (s.on g) (side z) i ((g.row i).key.length-k) 0 := by
  have e : headPartner g s z (g.row i).key.length (letter g i) i k =
      atNat ((g.row i).key.length-k) fun t ↦ atNat ((g.row i).x t) fun u ↦
        bif Nat.blt k (letter g i) then headStep g s z t u else head s z u := rfl
  rw [e,atNat_eq,atNat_eq]
  by_cases lt : k < letter g i
  · rw [Nat.blt_eq.mpr lt,Bool.cond_true,ite_eq_left lt]
    exact (r.read z).inc_head _ (Nat.sub_le _ _)
  · rw [show Nat.blt k (letter g i) = false from Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp lt),
      Bool.cond_false,ite_eq_right lt]
    exact (r.read z).pre_head _ (Nat.sub_le _ _)

/-- The lanes of `leftBlock`. -/
noncomputable def leftLane (g : Grid) (s : Store) (z : Bool) (i b c v : ℕ) : ℕ :=
  ∑ k ∈ range (letter g i+1),
    lane 192 (partner g s z (g.row i).key.length (letter g i) i k b) (2*v+c) * suf (s.on g) (side z) i k 0

/-- The lanes of `rightBlock`. -/
noncomputable def rightLane (g : Grid) (s : Store) (z : Bool) (i b c v : ℕ) : ℕ :=
  ∑ k ∈ range (letter g i+1), lane 192 (edge s z ((g.row i).y k) b) (2*v+c) *
    headPartner g s z (g.row i).key.length (letter g i) i k

theorem left_eq (r : Ready g q s i) (b c : ℕ) :
    leftBlock g s z (g.row i).key.length (letter g i) i b c = pack 384 32 (leftLane g s z i b c) := by
  have e : leftBlock g s z (g.row i).key.length (letter g i) i b c =
      sumTo (letter g i+1) fun k ↦ Nat.mul (cells c (partner g s z (g.row i).key.length (letter g i) i k b))
        (atNat ((g.row i).y k) (head s z)) := rfl
  rw [e,products_eq]
  refine pack_congr fun v _ ↦ sum_congr rfl fun k hk ↦ ?_
  have le := r.fits.last_le
  rw [atNat_eq,(r.read z).suf_head k (by have := mem_range.mp hk; omega)]

theorem right_eq (b c : ℕ) :
    rightBlock g s z (g.row i).key.length (letter g i) i b c = pack 384 32 (rightLane g s z i b c) := by
  have e : rightBlock g s z (g.row i).key.length (letter g i) i b c =
      sumTo (letter g i+1) fun k ↦ Nat.mul (cells c (atNat ((g.row i).y k) fun u ↦ edge s z u b))
        (headPartner g s z (g.row i).key.length (letter g i) i k) := rfl
  rw [e,products_eq]
  exact pack_congr fun v _ ↦ sum_congr rfl fun k _ ↦ by rw [atNat_eq]

theorem place_eq (j : ℕ) : 2*(j%64/2)+j%2 = j%64 := by omega

theorem left_pair (r : Ready g q s i) {j : ℕ} (hj : j < g.breadth) (wide : 0 < g.breadth) :
    leftLane g s z i (j/64) (j%2) (j%64/2) = pair (s.on g) (side z) i j 0 := by
  rw [pair_short (s.on g) q (side z) i j 0 (side_end z) (fits_on r.fits) r.loaded hj wide,leftLane,
    sum_range_succ,place_eq,partner_cell r hj,ite_eq_right (Nat.lt_irrefl _)]
  refine congrArg (· + _) (sum_congr rfl fun k hk ↦ ?_)
  have lt : k < letter g i := mem_range.mp hk
  rw [partner_cell r hj,ite_eq_left lt]
  rfl

theorem right_pair (r : Ready g q s i) {j : ℕ} (hj : j < g.breadth) (wide : 0 < g.breadth) :
    rightLane g s z i (j/64) (j%2) (j%64/2) = pair (s.on g) (side z) i 0 j := by
  have le := r.fits.last_le
  rw [pair_short (s.on g) q (side z) i 0 j (side_end z) (fits_on r.fits) r.loaded wide hj,rightLane,
    sum_range_succ,place_eq,head_partner r,ite_eq_right (Nat.lt_irrefl _),(r.read z).suf_cell _ le j hj,
    Nat.mul_comm]
  refine congrArg (· + _) (sum_congr rfl fun k hk ↦ ?_)
  have lt : k < letter g i := mem_range.mp hk
  rw [head_partner r,ite_eq_left lt,(r.read z).suf_cell k (by omega) j hj,Nat.mul_comm]
  rfl

theorem right_bound (r : Ready g q s i) (wide : 0 < g.breadth) {b c v : ℕ} (hb : b < wordCount g.breadth)
    (hc : c < 2) (hv : v < 32) : rightLane g s z i b c v ≤ 19*(2^128*2^128) := by
  have le := r.fits.last_le
  have len := r.fits.size
  have each : ∀ k ∈ range (letter g i+1), lane 192 (edge s z ((g.row i).y k) b) (2*v+c) *
      headPartner g s z (g.row i).key.length (letter g i) i k ≤ 2^128*2^128 := by
    intro k hk
    have lt := mem_range.mp hk
    refine Nat.mul_le_mul ((r.read z).suf_small k (by omega) b hb _ (by omega)).le ?_
    rw [head_partner r]
    split
    · exact ((r.read z).inc_bound (Nat.sub_le _ _) wide).le
    · exact ((r.read z).pre_bound _ (Nat.sub_le _ _) 0 wide).le
  refine (sum_le_sum each).trans ?_
  rw [sum_const,card_range,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ## One sum for each column -/

/-- What `sizesOk` gives. -/
structure Sizes (g : Grid) (q : Plan) (size : ℕ → ℕ) : Prop where
  zero : (g.col 0).key.length = 0
  stop : ∀ j < g.breadth, size j = 0 → j = 0
  move : ∀ j < g.breadth, size j ≠ 0 → j ≠ 0 ∧ size (q.tail j)+1 = size j

theorem sizes_of (ok : sizesOk g q size = true) : Sizes g q size := by
  simp only [sizesOk,Bool.and_eq_true,Grid.every_iff,atNat_eq,List.isEmpty_iff] at ok
  refine ⟨by rw [ok.1]; rfl,fun j hj e ↦ ?_,fun j hj ne ↦ ?_⟩
  · have x := ok.2 j hj
    rw [e,Nat.beq_refl,Bool.cond_true] at x
    exact Nat.eq_of_beq_eq_true x
  · have x := ok.2 j hj
    rw [beq_off ne,Bool.cond_false,Bool.and_eq_true] at x
    refine ⟨fun e ↦ ?_,Nat.eq_of_beq_eq_true x.2⟩
    rw [e,Nat.beq_refl] at x
    exact Bool.noConfusion x.1

theorem front_eq (r : Ready g q s i) (sizes : Sizes g q size) (n : ℕ) : ∀ j < g.breadth, size j = n →
    front g s z q (g.row i).key.length (letter g i) i n j = early (s.on g) (side z) i j := by
  induction n with
  | zero =>
    intro j hj e
    have j0 := sizes.stop j hj e
    subst j0
    exact (early_zero (s.on g) q (side z) i 0 (plan_on r.plan) hj sizes.zero).2.symm
  | succ n ih =>
    intro j hj e
    obtain ⟨ne,down⟩ := sizes.move j hj (by omega)
    have wide : 0 < g.breadth := by omega
    have pos : 0 < (g.col j).key.length := by
      refine Nat.pos_of_ne_zero fun len ↦ ne ?_
      exact (early_zero (s.on g) q (side z) i j (plan_on r.plan) hj len).1
    have tail : q.tail j < g.breadth := by
      rw [(r.plan.tail j hj pos).1]; exact (r.plan.reads j hj 1 pos).1
    have open_ : front g s z q (g.row i).key.length (letter g i) i (n+1) j =
        atNat (q.tail j) (fun t ↦ front g s z q (g.row i).key.length (letter g i) i n t) +
          (atNat (j/64) fun b ↦ atNat (j%2) fun c ↦
            nth 384 (leftBlock g s z (g.row i).key.length (letter g i) i b c) (j%64/2)) +
          nth 272 (turned g s z (g.row i).key.length (letter g i) i j (q.turns j)) (g.row i).key.length := rfl
    have bound : ∀ v < 32, leftLane g s z i (j/64) (j%2) v < 2^384 := by
      intro v hv
      have le := r.fits.last_le
      have len := r.fits.size
      have each : ∀ k ∈ range (letter g i+1),
          lane 192 (partner g s z (g.row i).key.length (letter g i) i k (j/64)) (2*v+j%2) *
            suf (s.on g) (side z) i k 0 ≤ 2^128*2^128 := by
        intro k hk
        have lt := mem_range.mp hk
        exact Nat.mul_le_mul (partner_small r (count_lt hj) (by omega)).le
          ((r.read z).suf_bound k (by omega) 0 wide).le
      have all := sum_le_sum each
      rw [sum_const,card_range,smul_eq_mul] at all
      have few : (letter g i+1)*(2^128*2^128) ≤ 19*(2^128*2^128) := Nat.mul_le_mul_right _ (by omega)
      exact (all.trans few).trans_lt (by norm_num)
    rw [open_,atNat_eq,atNat_eq,atNat_eq,ih _ tail (by omega),nth_eq,left_eq r,
      pack_lane bound (by omega),left_pair r hj wide,
      turns_eq (r.read z) r.fits r.plan r.chain hj (r.rise z j hj)]
    exact (early_step (s.on g) q (side z) i j (side_end z) (plan_on r.plan) r.loaded hj pos).symm

/-- The lanes of `gathered`. -/
noncomputable def frontLane (g : Grid) (s : Store) (z : Bool) (i b c v : ℕ) : ℕ :=
  if 64*b+2*v+c < g.breadth then early (s.on g) (side z) i (64*b+2*v+c) else 0

theorem gathered_eq (r : Ready g q s i) (sizes : Sizes g q size) (b c : ℕ) :
    gathered g s z q size (g.row i).key.length (letter g i) i b c = pack 384 32 (frontLane g s z i b c) := by
  rw [gathered,sumTo_eq,pack]
  refine sum_congr rfl fun v _ ↦ ?_
  change atNat (64*b+2*v+c) (fun j ↦ bif Nat.blt j g.breadth then
    Nat.shiftLeft (front g s z q (g.row i).key.length (letter g i) i (size j) j) (384*v) else 0) = _
  rw [atNat_eq,frontLane]
  by_cases lt : 64*b+2*v+c < g.breadth
  · rw [Nat.blt_eq.mpr lt,Bool.cond_true,ite_eq_left lt,front_eq r sizes _ _ lt rfl,shl_eq]
  · rw [show Nat.blt (64*b+2*v+c) g.breadth = false from Bool.eq_false_iff.mpr (mt Nat.blt_eq.mp lt),
      Bool.cond_false,ite_eq_right lt,Nat.zero_mul]

/-! ## The quotients -/

theorem under_pack {d : ℕ} {x y : ℕ → ℕ} (hd : d ≤ 2^100) (hx : ∀ v < 32, x v < 2^383)
    (hy : ∀ v < 32, y v < 2^383) (ok : under 384 32 100 d (pack 384 32 x) (pack 384 32 y) = true) {v : ℕ}
    (hv : v < 32) : y v ≤ x v ∧ x v - y v < d := by
  have up {f : ℕ → ℕ} (hf : ∀ v < 32, f v < 2^383) : ∀ v < 32, f v < 2^384 := fun v hv ↦
    (hf v hv).trans_le (Nat.pow_le_pow_right (by decide) (by decide))
  have small {f : ℕ → ℕ} (hf : ∀ v < 32, f v < 2^383) : ∀ v < 32, lane 384 (pack 384 32 f) v < 2^(384-1) := by
    intro v hv
    rw [pack_lane (up hf) hv]
    exact hf v hv
  have e := (underIff 384 32 100 d _ _ (by decide) hd (packLt (up hx)) (packLt (up hy)) (small hx)
    (small hy)).mp ok v hv
  rwa [pack_lane (up hx) hv,pack_lane (up hy) hv] at e

/-- The lanes of `grossWord`. -/
noncomputable def grossLane (g : Grid) (h : Params) (s : Store) (z : Bool) (i b c v : ℕ) : ℕ :=
  frontLane g s z i b c v + rightLane g s z i b c v +
    lane 192 (edge s z ((g.row i).x ((g.row i).key.length-1)) b) (2*v+c) *
      (if full g i then side z h.root else 0)

/-- The lanes of `claimedWord`. -/
noncomputable def claimedLane (g : Grid) (h : Params) (s : Store) (z : Bool) (i b c v : ℕ) : ℕ :=
  lane 192 (step g s z (g.row i).key.length i b) (2*v+c) *
      (dividing h z (g.row i).key.length (letter g i) + side z h.root) +
    lane 192 (edge s z i b) (2*v+c) * (if full g i then side z h.root else 0)

theorem full_iff : full g i = true ↔ Nat.beq (letter g i) (g.row i).key.length = true := by
  rw [Nat.beq_eq]
  simp only [full,letter,beq_iff_eq]

theorem full_mul (w t : ℕ) (c : ℕ) :
    (bif Nat.beq (letter g i) (g.row i).key.length then Nat.mul (cells c w) t else 0) =
      pack 384 32 fun v ↦ lane 192 w (2*v+c) * (if full g i then t else 0) := by
  rw [packScale,← cells_eq]
  by_cases f : full g i = true
  · rw [full_iff.mp f,Bool.cond_true,ite_eq_left f]; rfl
  · rw [Bool.eq_false_iff.mpr (mt full_iff.mpr f),Bool.cond_false,ite_eq_right f,Nat.mul_zero]

theorem gross_eq (r : Ready g q s i) (sizes : Sizes g q size) (b c : ℕ) :
    grossWord g h q size s z (g.row i).key.length (letter g i) i b c =
      pack 384 32 (grossLane g h s z i b c) := by
  have e : grossWord g h q size s z (g.row i).key.length (letter g i) i b c =
      gathered g s z q size (g.row i).key.length (letter g i) i b c +
        rightBlock g s z (g.row i).key.length (letter g i) i b c +
        (bif Nat.beq (letter g i) (g.row i).key.length then
          Nat.mul (cells c (atNat ((g.row i).x ((g.row i).key.length-1)) fun u ↦ edge s z u b))
            (side z h.root) else 0) := rfl
  rw [e,full_mul,gathered_eq r sizes,right_eq,← packAdd,← packAdd,atNat_eq]
  rfl

theorem claimed_eq (b c : ℕ) : claimedWord g h s z (g.row i).key.length (letter g i) i b c =
    pack 384 32 (claimedLane g h s z i b c) := by
  have e : claimedWord g h s z (g.row i).key.length (letter g i) i b c =
      cells c (step g s z (g.row i).key.length i b) *
        (dividing h z (g.row i).key.length (letter g i) + side z h.root) +
        (bif Nat.beq (letter g i) (g.row i).key.length then
          Nat.mul (cells c (edge s z i b)) (side z h.root) else 0) := rfl
  rw [e,full_mul,cells_eq,← packScale,← packAdd]
  rfl

theorem dividing_eq (z : Bool) : dividing h z (g.row i).key.length (letter g i) =
    divisor (s.on g) h (side z) i := by
  change h.g - (bif Nat.beq (letter g i) (g.row i).key.length then 2 else 1) * side z h.root =
    h.g - (if full g i then 2 else 1) * side z h.root
  by_cases f : full g i = true
  · rw [full_iff.mp f,Bool.cond_true,ite_eq_left f]
  · rw [Bool.eq_false_iff.mpr (mt full_iff.mpr f),Bool.cond_false,ite_eq_right f]

theorem root_bound (r : Ready g q s i) (wide : 0 < g.breadth) (corner : Corner (s.on g) h) :
    side z h.root < 2^128 := by
  have x := (r.read z).pre_bound 0 (Nat.zero_le _) 0 wide
  change side z ((s.on g).get ((g.row i).x 0) 0).total < 2^128 at x
  rwa [r.fits.start.1,corner] at x

theorem gross_at (r : Ready g q s i) (wide : 0 < g.breadth) {j : ℕ} (hj : j < g.breadth) :
    grossLane g h s z i (j/64) (j%2) (j%64/2) = gross (s.on g) h (side z) i j := by
  have p : 64*(j/64)+2*(j%64/2)+j%2 = j := by omega
  rw [grossLane,frontLane,p,ite_eq_left hj,right_pair r hj wide,place_eq,
    (r.read z).pre_cell _ (Nat.sub_le _ _) j hj]
  change _ = early (s.on g) (side z) i j + pair (s.on g) (side z) i 0 j +
    (if full g i then pre (s.on g) (side z) i ((g.row i).key.length-1) j * side z h.root else 0)
  split
  · rfl
  · rw [Nat.mul_zero]

theorem claimed_at (r : Ready g q s i) {j : ℕ} (hj : j < g.breadth) :
    claimedLane g h s z i (j/64) (j%2) (j%64/2) = claimed (s.on g) h (side z) i j := by
  have a := (r.read z).inc_cell _ le_rfl j hj
  have b := (r.read z).pre_cell _ le_rfl j hj
  rw [r.fits.stop] at a b
  rw [claimedLane,place_eq,a,b,dividing_eq (s := s)]
  change inc (s.on g) (side z) i (g.row i).key.length j * _ + _ =
    side z ((s.on g).get i j).last * _ +
      (if full g i then side z ((s.on g).get i j).total * side z h.root else 0)
  have x : inc (s.on g) (side z) i (g.row i).key.length j = side z ((s.on g).get i j).last := by
    change side z ((s.on g).get ((g.row i).x (g.row i).key.length) j).last = _
    rw [r.fits.stop]
  have y : pre (s.on g) (side z) i (g.row i).key.length j = side z ((s.on g).get i j).total := by
    change side z ((s.on g).get ((g.row i).x (g.row i).key.length) j).total = _
    rw [r.fits.stop]
  rw [x,y]
  split
  · rfl
  · rw [Nat.mul_zero]

theorem gross_small (r : Ready g q s i) (wide : 0 < g.breadth) (corner : Corner (s.on g) h) {b c v : ℕ}
    (hb : b < wordCount g.breadth) (hc : c < 2) (hv : v < 32) : grossLane g h s z i b c v < 2^383 := by
  have x : frontLane g s z i b c v ≤ 361*(2^128*2^128) := by
    rw [frontLane]
    split
    · next lt =>
      exact (Nat.le_add_right _ _).trans (numer_bound (s.on g) q (side z) i _ (side_end z) (plan_on r.plan)
        (fits_on r.fits) r.loaded lt)
    · exact Nat.zero_le _
  have y := right_bound (z := z) r wide hb hc hv
  have w : lane 192 (edge s z ((g.row i).x ((g.row i).key.length-1)) b) (2*v+c) *
      (if full g i then side z h.root else 0) ≤ 2^128*2^128 := by
    refine Nat.mul_le_mul ((r.read z).pre_small _ (Nat.sub_le _ _) b hb _ (by omega)).le ?_
    split
    · exact (root_bound r wide corner).le
    · exact Nat.zero_le _
  rw [grossLane]
  norm_num at x y w ⊢
  omega

theorem claimed_small (r : Ready g q s i) (wide : 0 < g.breadth) (corner : Corner (s.on g) h)
    (room : dividing h z (g.row i).key.length (letter g i) ≤ 2^100) {b c v : ℕ}
    (hb : b < wordCount g.breadth) (hc : c < 2) (hv : v < 32) : claimedLane g h s z i b c v < 2^383 := by
  have root := root_bound (z := z) r wide corner
  have a := (r.read z).inc_small _ le_rfl b hb (2*v+c) (by omega)
  have e := (r.read z).pre_small _ le_rfl b hb (2*v+c) (by omega)
  rw [r.fits.stop] at a e
  have x : lane 192 (step g s z (g.row i).key.length i b) (2*v+c) *
      (dividing h z (g.row i).key.length (letter g i) + side z h.root) ≤ 2^128*(2^100+2^128) :=
    Nat.mul_le_mul a.le (Nat.add_le_add room root.le)
  have y : lane 192 (edge s z i b) (2*v+c) * (if full g i then side z h.root else 0) ≤ 2^128*2^128 := by
    refine Nat.mul_le_mul e.le ?_
    split
    · exact root.le
    · exact Nat.zero_le _
  rw [claimedLane]
  norm_num at x y ⊢
  omega

/-- With row, size, corner and divisor hypotheses, the quotient test for `j / 64` and parity `j % 2` yields `CellFits` at `j`. -/
theorem cells_of (r : Ready g q s i) (sizes : Sizes g q size) (corner : Corner (s.on g) h)
    (low : dividing h false (g.row i).key.length (letter g i) ≤ 2^100)
    (high : dividing h true (g.row i).key.length (letter g i) ≤ 2^100) {j : ℕ} (hj : j < g.breadth)
    (ok : quotients g h q size s (g.row i).key.length (letter g i) i (j/64) (j%2) = true) :
    CellFits (s.on g) h i j := by
  have wide : 0 < g.breadth := by omega
  have hb := count_lt hj
  have hc : j%2 < 2 := Nat.mod_lt _ (by decide)
  have hv : j%64/2 < 32 := by omega
  rw [quotients,Bool.and_eq_true] at ok
  simp only [gross_eq r sizes,claimed_eq] at ok
  have a := under_pack low (fun v ↦ gross_small r wide corner hb hc)
    (fun v ↦ claimed_small r wide corner low hb hc) ok.1 hv
  have b := under_pack high (fun v ↦ claimed_small r wide corner high hb hc)
    (fun v ↦ gross_small r wide corner hb hc) ok.2 hv
  rw [gross_at r wide hj,claimed_at r hj,dividing_eq (s := s)] at a b
  have ne : i ≠ 0 := by
    intro e
    have pos := r.fits.pos
    rw [e,r.fits.empty] at pos
    exact Nat.lt_irrefl _ pos
  refine ⟨?_,a,b⟩
  have x := r.loaded.small (g.row i).key.length le_rfl j hj
  rw [show (g.row i).key.length = ((s.on g).row i).key.length from rfl,(fits_on (s := s) r.fits).stop,
    Grid.get_pos ne] at x
  simp only [Grid.fits,Bool.and_eq_true,Nat.blt_eq]
  exact ⟨⟨x.1,x.2.1.1⟩,x.2.1.2⟩

end Domino.Checker.Direct.Chart.Whole.Rowwise
