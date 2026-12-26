import Growth1324.Upper.Check.Rows.Copies.Shared.LayoutReady
import Growth1324.Upper.Check.Rows.Copies.Shared.BlockTest

/-! `light` is the copy test of the packet: 26 fields, the gauge and the square test of one slot
on raw words, against `CopyZ.compareZ` on the packet's own layout. The large constants stay
variables, tied by `Fixed`. -/
namespace SharedRead
open Assembly Packed P9Leaf PacketJoin

/-! ### One field -/

theorem tick_iff (d : ℤ) : tick d = true ↔ 0 ≤ d ∧ d < 2^40 := by
  cases d with
  | ofNat n =>
    change Nat.blt n (2^40) = true ↔ 0 ≤ (n : ℤ) ∧ (n : ℤ) < 2^40
    rw [Nat.blt_eq]
    omega
  | negSucc n => exact iff_of_false Bool.false_ne_true fun h => absurd h.1 (by omega)

theorem two_inj {u v : ℕ} (hu : u < 2^64) (hv : v < 2^64) :
    Decode.two 64 u = Decode.two 64 v ↔ u = v := by
  rw [Decode.two_val (b := 63) hu, Decode.two_val (b := 63) hv]
  constructor
  · intro e
    split at e <;> split at e <;> omega
  · rintro rfl
    rfl

theorem gauge_iff (g : ℕ) (hg : g < 2^64) :
    (0 ≤ Decode.two 64 g ∧ Decode.two 64 g < 2^59) ↔ g < 2^59 := by
  rw [Decode.two_val (b := 63) hg]
  split <;> omega

theorem gauge_val {g : ℕ} (hg : g < 2^59) : Decode.two 64 g = g := by
  rw [Decode.two_val (b := 63) (by omega), ite_eq_left (by omega)]

variable {X : Tables}

/-- The rank of the packet's transfer, 20. -/
abbrev moveRank (X : Tables) : ℕ := (Unified.transfer (move X)).m

theorem layout_g : CopyZ.Layout.g (m := moveRank X) (copyLayout X) = 40 := rfl
theorem layout_e : CopyZ.Layout.e (m := moveRank X) (copyLayout X) = 40 := rfl

theorem fr_eq : CopyZ.fr (m := moveRank X) (copyLayout X) = 40 := by
  simp only [CopyZ.fr, layout_g, layout_e]

theorem scale_eq : 40 + CopyZ.fr (m := moveRank X) (copyLayout X) -
    (CopyZ.Layout.g (m := moveRank X) (copyLayout X) +
      CopyZ.Layout.e (m := moveRank X) (copyLayout X)) = 0 := by
  simp only [fr_eq, layout_g, layout_e]

theorem base40 : base 40 = 2^40 := by norm_num [base]
theorem base0 : base 0 = 1 := rfl

theorem delta_eq (v w : FreeRound.Vec) (G : ℤ) (j : Fin 26) (n : j = 0 ∨ 20 ≤ j.val) :
    CopyZ.delta (policy true) (Unified.transfer (move X)) (copyLayout X) v G w j =
      (w j - v j)*2^40 - G*(copyLayout X).V j := by
  have k : CopyZ.kept (policy true) v j = v j := by
    refine ite_eq_right fun d => ?_
    have d := of_decide_eq_true d
    change 10 ≤ j.val ∧ j.val < 20 at d
    rcases n with rfl | n
    · exact absurd d.1 (by decide)
    · omega
  unfold CopyZ.delta
  rw [k, scale_eq, fr_eq, base40, base0, mul_one]

theorem cell_eq {u v w g : ℕ} {j : ℕ} (hj : j < 26)
    (hu : Decode.i64 u j = (copyLayout X).V ⟨j,hj⟩) :
    cell u v w g j = CopyZ.fieldZ (policy true) (Unified.transfer (move X)) (copyLayout X)
      (Decode.vec v) g (Decode.vec w) ⟨j,hj⟩ := by
  rw [Bool.eq_iff_iff]
  unfold CopyZ.fieldZ cell
  by_cases n : j = 0 ∨ 20 ≤ j
  · have b : or (Nat.beq j 0) (Nat.ble 20 j) = true := by
      rw [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
      exact n
    have n' : (⟨j,hj⟩ : Fin 26) = 0 ∨ 20 ≤ (⟨j,hj⟩ : Fin 26).val :=
      n.imp (fun e => Fin.ext e) id
    have dr : CopyZ.droppedAt (policy true) ⟨j,hj⟩ = false := by
      refine decide_eq_false ?_
      change ¬(10 ≤ j ∧ j < 20)
      omega
    rw [b, ite_eq_left n']
    dsimp only
    rw [decide_eq_true_eq, dr, delta_eq _ _ _ _ n', Bool.cond_true, tick_iff,
      fr_eq, base40, ← hu]
    exact ⟨fun h => ⟨fun z => absurd z Bool.false_ne_true,h⟩,fun h => h.2⟩
  · have b : or (Nat.beq j 0) (Nat.ble 20 j) = false := by
      rw [← Bool.not_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq]
      exact n
    have n' : ¬((⟨j,hj⟩ : Fin 26) = 0 ∨ 20 ≤ (⟨j,hj⟩ : Fin 26).val) := fun h =>
      n (h.imp (fun e => congrArg Fin.val e) id)
    rw [b, ite_eq_right n', decide_eq_true_eq, Bool.cond_false]
    by_cases l : j < 10
    · have k : CopyZ.kept (policy true) (Decode.vec v) ⟨j,hj⟩ = Decode.i64 v j := by
        refine ite_eq_right fun d => ?_
        have d := of_decide_eq_true d
        change 10 ≤ j ∧ j < 20 at d
        omega
      rw [k, show Nat.blt j 10 = true from Nat.blt_eq.mpr l, Bool.cond_true, Nat.beq_eq]
      change _ ↔ Decode.two 64 (field 64 v j) = Decode.two 64 (field 64 w j)
      rw [two_inj (field_lt _ _ _) (field_lt _ _ _)]
      exact eq_comm
    · have k : CopyZ.kept (policy true) (Decode.vec v) ⟨j,hj⟩ = 0 := by
        refine ite_eq_left (decide_eq_true ?_)
        change 10 ≤ j ∧ j < 20
        omega
      rw [k, show Nat.blt j 10 = false from Bool.eq_false_iff.mpr fun h => l (Nat.blt_eq.mp h),
        Bool.cond_false, Nat.beq_eq]
      change _ ↔ 0 = Decode.two 64 (field 64 w j)
      rw [← two_zero, two_inj (by decide) (field_lt _ _ _)]
      exact eq_comm

/-! ### The square test -/

theorem square_eq {y : ℤ} {B : ℤ} {g b top k : ℕ} (hB : base ((319+1)*(2*20-1)) = B)
    (hb : (b : ℤ) = BlockZ.bias 319 79)
    (hm : BlockZ.mask 319 79 (BlockZ.middle 20) (fun _ => 319) = top)
    (ht : BlockZ.target 319 79 (BlockZ.middle 20) = top)
    (hk : (k : ℤ) = B*(2*(base 40*base 40))) :
    BlockZ.squareTest 319 20 y ((g*base 40)^2) = Nat.beq (Nat.land (Nat.sub (Nat.add
      (Nat.mul (Nat.mul g g) k) b) (Nat.mul y.natAbs y.natAbs)) top) top := by
  unfold BlockZ.squareTest
  rw [ite_eq_right (by decide)]
  change BlockZ.test (base ((319+1)*(2*20-1)) * (2*(g*base 40)^2) - y*y) (BlockZ.bias 319 79)
    (BlockZ.mask 319 79 (BlockZ.middle 20) fun _ => 319)
    (BlockZ.target 319 79 (BlockZ.middle 20)) = _
  rw [hm, ht, hB, ← hb]
  have e : B*(2*(g*base 40)^2) - y*y + b =
      ((g*g*k+b : ℕ) : ℤ) - ((y.natAbs*y.natAbs : ℕ) : ℤ) := by
    rw [Int.natAbs_mul_self, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hk]
    ring
  unfold BlockZ.test
  rw [e, Int.toNat_sub, Bool.eq_iff_iff, decide_eq_true_eq, Nat.beq_eq]
  rfl

/-! ### The whole slot -/

/-- What the constants of `withConstants` are. -/
structure Fixed (X : Tables) (c : List ℕ) (o b top k u : ℕ) : Prop where
  bias : (b : ℤ) = BlockZ.bias 319 79
  mask : BlockZ.mask 319 79 (BlockZ.middle 20) (fun _ => 319) = top
  target : BlockZ.target 319 79 (BlockZ.middle 20) = top
  scale : (k : ℤ) = base ((319+1)*(2*20-1))*(2*(base 40*base 40))
  column : ∀ j : Fin 10, Int.subNatNat (nth c j.val) o = (copyLayout X).C j
  vector : ∀ j : Fin 26, Decode.i64 u j.val = (copyLayout X).V j

variable {c : List ℕ} {o b top k u : ℕ}

theorem image_eq (h : Fixed X c o b top k u) (v : ℕ) :
    image c o v = CopyZ.packedY (copyLayout X) (Decode.vec v) := by
  unfold image
  rw [sumZ_eq, Finset.sum_range]
  exact Finset.sum_congr rfl fun j _ => congrArg (Decode.i64 v (10+j.val) * ·) (h.column j)

theorem room_fact : 3*20*(2^122*2^122) < 2^319 ∧
    2*(2^59*2^40)^2 + 2*20*(2^122*2^122) < 2^319 := by decide +kernel

theorem room_ok {g : ℕ} (hg : g < 2^59) :
    BlockZ.room 319 20 (2^122) ((g*base 40)^2) = true := by
  have e : ((g*base 40)^2 : ℤ).natAbs = (g*2^40)^2 := by
    rw [base40, Int.natAbs_pow, Int.natAbs_mul]
    rfl
  refine decide_eq_true ⟨room_fact.1, ?_⟩
  rw [e]
  have l : (g*2^40)^2 ≤ (2^59*2^40)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hg.le) 2
  exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 l) _) room_fact.2

/-- **One slot.** The raw test and the test of the packet are the same Boolean. -/
theorem light_eq (h : Fixed X c o b top k u) (v r : ℕ) :
    light c o b top k u v r = CopyZ.compareZ (policy true) (Unified.transfer (move X))
      (copyLayout X) (Decode.vec v) (Decode.i64 r 0) (some (Decode.vec (Nat.shiftRight r 64))) := by
  have gl : field 64 r 0 < 2^64 := field_lt _ _ _
  change _ = (CopyZ.norm (copyLayout X) (Decode.vec v) (Decode.two 64 (field 64 r 0)) &&
    PayCheck.every (CopyZ.fieldZ (policy true) (Unified.transfer (move X)) (copyLayout X)
      (Decode.vec v) (Decode.two 64 (field 64 r 0)) (Decode.vec (Nat.shiftRight r 64))))
  unfold light
  rw [force_eq, force_eq, force_eq]
  generalize field 64 r 0 = g at gl ⊢
  generalize Nat.shiftRight r 64 = w
  by_cases hg : g < 2^59
  · rw [gauge_val hg, show Nat.blt g (Nat.pow 2 59) = true from Nat.blt_eq.mpr hg, Bool.true_and,
      Bool.and_comm]
    refine congrArg₂ and ?_ ?_
    · unfold ball
      rw [force_eq, image_eq h]
      have q : CopyZ.q (copyLayout X) g = (g*base 40)^2 := rfl
      unfold CopyZ.norm CopyZ.valid
      dsimp only
      rw [q]
      have s : decide (0 ≤ (g : ℤ) ∧ (g : ℤ) < base (copyLayout X).beta) = true := by
        refine decide_eq_true ⟨Int.natCast_nonneg _, ?_⟩
        exact Int.ofNat_lt.mpr hg
      rw [s, show BlockZ.room (copyLayout X).t 20 (copyLayout X).b ((g*base 40)^2) = true from
        room_ok hg, Bool.true_and, Bool.true_and]
      exact (square_eq rfl h.bias h.mask h.target h.scale).symm
    · rw [Bool.eq_iff_iff, each_iff, PayCheck.all_sites]
      exact ⟨fun a j => (cell_eq j.isLt (h.vector j)).symm.trans (a j.val j.isLt),
        fun a j hj => (cell_eq hj (h.vector ⟨j,hj⟩)).trans (a ⟨j,hj⟩)⟩
  · rw [show Nat.blt g (Nat.pow 2 59) = false from
      Bool.eq_false_iff.mpr fun z => hg (Nat.blt_eq.mp z), Bool.false_and]
    have z : decide (0 ≤ Decode.two 64 g ∧ Decode.two 64 g < base (copyLayout X).beta) = false :=
      decide_eq_false fun a => hg ((gauge_iff g gl).mp a)
    unfold CopyZ.norm CopyZ.valid
    dsimp only
    rw [z, Bool.false_and, Bool.false_and, Bool.false_and]

end SharedRead
