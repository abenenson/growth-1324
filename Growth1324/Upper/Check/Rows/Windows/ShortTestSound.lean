import Growth1324.Upper.Check.Rows.Dense.PackedRowTest
import Growth1324.Upper.Check.Rows.Windows.ShortTest

/-! `served`, `light` and the second half of every row, with clean copies and labels, give
`Decode.rowOK` for every row. Nothing is evaluated here except closed facts about the unit, the
zero word and the sign mask.

An output that a row reads is clean because the second half of its own row accepts it: `rest` tests
the same range and the same padding. -/
namespace WindowLight
open Decode Finset
open P9Leaf (force each sumZ field fld used)
open RowLeaf (within nonneg isZero forceZ readAt readOne wordZ wordAt widthAt before leaf rowOf slotOf)

variable {F : Files}

/-- What `clean` tests. -/
def Clean (n w : Nat) : Prop := ∀ j, j < 26 → (i64 w j).natAbs ≤ valueCap ∧
  (n ≤ j → j < 20 → i64 w j = 0)

theorem forceZ_eq {α : Type} (z : Int) (f : Int → α) : forceZ z f = f z := by
  cases z with
  | ofNat n => exact force_eq n fun n => f (Int.ofNat n)
  | negSucc n => exact force_eq n fun n => f (Int.negSucc n)

theorem within_of {z : Int} {c : Nat} (h : z.natAbs ≤ c) : within z c = true :=
  Nat.ble_eq_true_of_le h
theorem isZero_of {z : Int} (h : z = 0) : isZero z = true := by
  subst h
  rfl

theorem clean_iff {n w : Nat} : clean n w = true ↔ Clean n w := by
  unfold clean Clean
  rw [force_eq,each_iff]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq]
  refine and_congr (Nat.ble_eq ▸ Iff.rfl) ⟨?_,fun h => ?_⟩
  · rintro ((a | a) | a) lo hi
    · omega
    · omega
    · exact Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true a)
  · by_cases a : j < n
    · exact .inl (.inl a)
    · by_cases d : 20 ≤ j
      · exact .inl (.inr d)
      · exact .inr (isZero_of (h (by omega) (by omega)))

/-! ### The packed equation of a read -/

theorem extras {s : Nat} (hs : s < 8) (g : Nat → Int) :
    ∑ l ∈ range 48, (if l/6 = s then g (l%6) else 0) = ∑ w ∈ range 6, g w := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sum_range_succ]

theorem equation {k s : Nat} (hk : k ≤ 20) (hs : s < 8) (P v : Nat → Int)
    (z : ∀ j, k ≤ j → j < 20 → v j = 0) :
    (∑ j ∈ range k, v j * P j) +
      (∑ l ∈ range 48, if l/6 = s then v (20+l%6) * P (20+l%6) else 0) =
        ∑ j ∈ range 26, P j * v j := by
  rw [extras hs fun w => v (20+w) * P (20+w)]
  have a : ∑ j ∈ range 26, P j * v j =
      ∑ j ∈ range 20, P j * v j + ∑ w ∈ range 6, P (20+w) * v (20+w) :=
    sum_range_add (fun j => P j * v j) 20 6
  have c : ∑ j ∈ range k, P j * v j = ∑ j ∈ range 20, P j * v j :=
    sum_subset (range_mono hk) fun j hj nj => by
      rw [z j (Nat.le_of_not_lt (mt mem_range.mpr nj)) (mem_range.mp hj),mul_zero]
  rw [a,← c]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => mul_comm _ _)
    (sum_congr rfl fun w _ => mul_comm _ _)

/-- The weight of field `j`. -/
def weight (j : Nat) : Int := Int.ofNat (Nat.pow 2 (Nat.mul 128 j))

theorem sum_x {b s : Nat} (hs : s < 8) :
    sumZ (fun j => Int.mul (fld 64 (xWord F b) (Nat.add (Nat.mul s (colsOf (tierE (edge F b)))) j))
      (readX s j)) (colsOf (tierE (edge F b))) =
    ∑ j ∈ range (colsOf (tierE (edge F b))), i64 (readW F b s) j * weight j := by
  rw [P9Leaf.sumZ_eq]
  exact sum_congr rfl fun j hj =>
    congrArg (fun z => Int.mul z (weight j)) (x_fld hs (mem_range.mp hj))

theorem sum_b {b s : Nat} :
    sumZ (fun l => Int.mul (fld 64 (bWord F b) l) (readB s l)) 48 =
    ∑ l ∈ range 48, if l/6 = s then i64 (readW F b s) (20+l%6) * weight (20+l%6) else 0 := by
  rw [P9Leaf.sumZ_eq]
  refine sum_congr rfl fun l hl => ?_
  rw [b_fld (mem_range.mp hl)]
  unfold readB
  by_cases g : l/6 = s
  · have e : Nat.beq (Nat.div l 6) s = true := by
      rw [Nat.beq_eq]
      exact g
    rw [ite_eq_left g,e]
    subst g
    rfl
  · have e : Nat.beq (Nat.div l 6) s = false := by
      rw [← Bool.not_eq_true,Nat.beq_eq]
      exact g
    rw [ite_eq_right g,e]
    exact mul_zero _

theorem sum_v {W : Nat} {v : Nat → Int} (e : ∀ j, j < 26 → v j = i64 W j) :
    wordZ readDigit v = ∑ j ∈ range 26, weight j * i64 W j := by
  unfold wordZ
  rw [P9Leaf.sumZ_eq]
  refine sum_congr rfl fun j hj => ?_
  rw [e j (mem_range.mp hj)]
  rfl

theorem balance {X Y Z : Int} (h : X + Y = Z) :
    Int.sub (Int.add X Y) (Int.mul (Int.ofNat (Nat.pow 2 readShift)) Z) = 0 := by
  subst h
  change X + Y - 1*(X + Y) = 0
  ring

/-- **A read of a clean vector passes,** because the row words hold the same vector. -/
theorem readAt_ok {b s n : Nat} (hs : s < 8) (hn : n ≤ colsOf (tierE (edge F b)))
    {v : Nat → Int} (e : ∀ j, j < 26 → v j = i64 (readW F b s) j) (c : Clean n (readW F b s)) :
    readAt (tierOf F (tierE (edge F b))) (xWord F b) (bWord F b) s n v = true := by
  unfold readAt
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨each_iff.mpr fun j hj => ?_,each_iff.mpr fun j hj => ?_,isZero_of ?_⟩
  · rw [e j hj,Bool.or_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq]
    by_cases a : j < n
    · exact .inl a
    · by_cases d : 20 ≤ j
      · exact .inr (.inl d)
      · exact .inr (.inr (isZero_of ((c j hj).2 (by omega) (by omega))))
  · rw [e j hj]
    exact within_of (c j hj).1
  · have total := equation (cols_le (tierE (edge F b))) hs weight (i64 (readW F b s))
      fun j lo hi => (c j (by omega)).2 (Nat.le_trans hn lo) hi
    rw [← sum_x hs,← sum_b,← sum_v e] at total
    exact balance total

/-! ### The biased word of a clean vector is not 0, and the unit is clean -/

theorem bias_pos {n w : Nat} (c : Clean n w) : Nat.blt 0 (bias w) = true := by
  rw [Nat.blt_eq]
  rcases Nat.eq_zero_or_pos (bias w) with h | h
  · have a := bias_fld w (show 0 < 26 by decide)
    have q := (c 0 (by decide)).1
    rw [← a,h] at q
    exact absurd q (by decide +kernel)
  · exact h

theorem unit_fld : ∀ j, j < 26 → RowLeaf.unit j = i64 unitW j := by decide +kernel
theorem unit_small : ∀ j, j < 26 → (i64 unitW j).natAbs ≤ valueCap ∧
    (1 ≤ j → i64 unitW j = 0) := by decide +kernel
theorem unit_clean {n : Nat} (h : 1 ≤ n) : Clean n unitW := fun j hj =>
  ⟨(unit_small j hj).1,fun lo _ => (unit_small j hj).2 (Nat.le_trans h lo)⟩

theorem cols_ge (t : Bool) : 10 ≤ colsOf t := by cases t <;> decide

theorem width_le (c : Bool) (f : Nat) : widthAt (rowsOf F) c f ≤ colsOf c := by
  rw [width_eq]
  cases c <;> cases (and (Nat.blt 6918 f) (tierE (edge F (rowAt f)))) <;> decide

/-! The kernel must not count down from 6918 or 6919, so the cases are settled on variables. -/

theorem pick_word {a k d g c m n o q r : Bool} {L C O U : Nat} (hk : k = false)
    (p : cond a (and (Bool.not c) m) (cond k n (and o (cond d (and g q) r))) = true) :
    cond a (cond c 0 (bias L)) (cond d (cond g (bias C) 0) (bias O)) =
      bias (cond a (cond c 0 L) (cond k U (cond d C O))) := by
  subst hk
  cases a <;> cases c <;> cases d <;> cases g <;> simp_all

/-- The row test reads the biased form of the vector, if the read passes `present`. -/
theorem word_present {c : Bool} {f : Nat} (p : present F c f = true) (u : f ≠ 6918) :
    wordAt (rowsOf F) c f = bias (fetchW F c f) := by
  have k : Nat.beq f 6918 = false := by
    rw [← Bool.not_eq_true,Nat.beq_eq]
    exact u
  rw [look_eq]
  unfold present copyStored at p
  unfold lookW fetchW copied
  exact pick_word k p

theorem fetch_unit (c : Bool) : fetchW F c 6918 = unitW := by
  have a : Nat.blt 6918 6918 = false := by decide +kernel
  have k : Nat.beq 6918 6918 = true := by decide +kernel
  unfold fetchW
  rw [a,k,Bool.cond_false,Bool.cond_true]

theorem slot_lt (f : Nat) : slotAt f < 8 := by
  unfold slotAt
  generalize Nat.sub f 6919 = q
  exact Nat.mod_lt q (by decide)

theorem readOne_ok {b s f : Nat} (hs : s < 8) (r : readW F b s = fetchW F (tierE (edge F b)) f)
    (p : present F (tierE (edge F b)) f = true)
    (c : Clean (widthAt (rowsOf F) (tierE (edge F b)) f) (readW F b s)) :
    readOne (tierOf F (tierE (edge F b))) (rowsOf F) (tierE (edge F b)) (xWord F b) (bWord F b) s
      f = true := by
  have hn := width_le (F := F) (tierE (edge F b)) f
  unfold readOne
  cases k : Nat.beq f 6918 with
  | true =>
    have w : readW F b s = unitW := by
      rw [r,Nat.eq_of_beq_eq_true k]
      exact fetch_unit _
    rw [Bool.cond_true]
    exact readAt_ok hs hn (fun j hj => (unit_fld j hj).trans (by rw [w])) c
  | false =>
    have u : f ≠ 6918 := by
      rw [← Bool.not_eq_true,Nat.beq_eq] at k
      exact k
    rw [Bool.cond_false,force_eq,word_present p u,← r,Bool.and_eq_true]
    exact ⟨bias_pos c,readAt_ok hs hn (fun j hj => bias_fld _ hj) c⟩

/-! ### Signs -/

theorem signs_eq : signs = tops 64 48 := by decide +kernel

theorem signs_ok {w l : Nat} (m : Nat.beq (Nat.land w signs) signs = true) (hl : l < 48) :
    nonneg (fld 64 w l) = true := by
  have e : w &&& tops 64 48 = tops 64 48 := by
    rw [← signs_eq]
    exact Nat.eq_of_beq_eq_true m
  have t : field 64 (tops 64 48) l = 2^63 :=
    field_join (f := fun _ => Nat.pow 2 (Nat.pred 64)) (fun _ _ => by decide) hl
  have a : field 64 (w &&& tops 64 48) l = field 64 w l &&& field 64 (tops 64 48) l := by
    rw [field_def,field_def,field_def,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  rw [e,t] at a
  have top : 2^63 ≤ field 64 w l := a ▸ Nat.and_le_left
  have v : fld 64 w l = (field 64 w l : Int) - 9223372036854775808 := by
    unfold fld
    rw [Int.subNatNat_eq_coe]
    rfl
  unfold nonneg
  rw [v,Nat.beq_eq]
  change (-((field 64 w l : Int) - 9223372036854775808)).toNat = 0
  omega

/-! ### One row -/

theorem ranges_ok {b : Nat} (g : within (gaugeZ F b) valueCap = true) {n : Nat → Nat}
    (cl : ∀ s, s < 8 → Clean (n s) (readW F b s)) :
    RowLeaf.ranges (tierOf F (tierE (edge F b))) (xWord F b) (gaugeZ F b) (bWord F b) = true := by
  unfold RowLeaf.ranges
  rw [Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨each_iff.mpr fun c hc => ?_,g,each_iff.mpr fun l hl => ?_⟩
  · have hc : c < 8*colsOf (tierE (edge F b)) := hc
    have lo := cols_ge (tierE (edge F b))
    have hi := cols_le (tierE (edge F b))
    have a : c/colsOf (tierE (edge F b)) < 8 :=
      Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hc)
    have m : c%colsOf (tierE (edge F b)) < colsOf (tierE (edge F b)) :=
      Nat.mod_lt _ (by omega)
    have e := x_fld (F := F) (b := b) a m
    rw [Nat.div_add_mod'] at e
    change within (fld 64 (xWord F b) c) valueCap = true
    rw [e]
    exact within_of (cl _ a _ (by omega)).1
  · have hl : l < 48 := hl
    change within (fld 64 (bWord F b) l) valueCap = true
    rw [b_fld hl]
    exact within_of (cl (l/6) (by omega) (20+l%6) (by omega)).1

/-- **One row.** Its eight vectors have to be clean at the widths that the row test asks for. -/
theorem row_of_light {b : Nat} (sv : served F b = true) (li : light F b = true)
    (se : second F b = true)
    (cl : ∀ s, s < 8 → Clean (widthAt (rowsOf F) (tierE (edge F b)) (laneE (edge F b) s))
      (readW F b s)) : rowOK F b = true := by
  have p := (served_iff.mp sv).2
  unfold light lightRow lightOn at li
  rw [tier_with,force_eq,forceZ_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true] at li
  obtain ⟨⟨g,h⟩,m,ba⟩ := li
  rw [rowOK,force_eq,force_eq,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨sv,?_,se⟩
  unfold before
  rw [force_eq,forceZ_eq,force_eq,force_eq,x_def,g_def,b_def,up_def,Bool.and_eq_true,
    Bool.and_eq_true]
  refine ⟨⟨ranges_ok g cl,?_⟩,each_iff.mpr fun s hs => ?_⟩
  · unfold RowLeaf.norm
    rw [Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨h,each_iff.mpr fun l hl => signs_ok m hl⟩,ba⟩
  · have f : RowLeaf.code (rowWord F b) s = laneE (edge F b) s := row_field hs
    rw [force_eq,f]
    exact readOne_ok hs (read_eq b s) (p s hs).2 (cl s hs)

/-! ### Every vector that a row reads is clean -/

/-- **An accepted second half leaves clean outputs.** -/
theorem out_clean {r s : Nat} (hs : s < 8) (u : used (useE (edge F r)) s = true)
    (h : second F r = true) : Clean (colsOf (tierE (edge F r))) (outW F r s) := by
  unfold second at h
  generalize tierE (edge F r) = t at h ⊢
  have a := (RowLeaf.leaf_signed h).1
  unfold RowLeaf.signed at a
  rw [force_eq,force_eq] at a
  have len : s < (rowOf (tierOf F t) (rowsOf F) r).slots.length := by
    change s < ((List.range 8).map (slotOf (tierOf F t) (rowsOf F) r)).length
    rw [List.length_map,List.length_range]
    exact hs
  have q := (P9Leaf.eachFrom_iff 0).mp a s len
  have o : (rowOf (tierOf F t) (rowsOf F) r).slots[s] = slotOf (tierOf F t) (rowsOf F) r s := by
    have e : ∀ h : s < ((List.range 8).map (slotOf (tierOf F t) (rowsOf F) r)).length,
        ((List.range 8).map (slotOf (tierOf F t) (rowsOf F) r))[s] =
          slotOf (tierOf F t) (rowsOf F) r s := fun h => by
      rw [List.getElem_map,List.getElem_range]
    exact e len
  rw [o,Nat.zero_add] at q
  have v : used (rowOf (tierOf F t) (rowsOf F) r).use s = true := u
  rw [v,Bool.cond_true,each_iff] at q
  have w : (slotOf (tierOf F t) (rowsOf F) r s).out = bias (outW F r s) := by
    change (rowsOf F).out (Nat.add (Nat.mul 8 r) s) = _
    have x : Nat.div (Nat.add (Nat.mul 8 r) s) 8 = r := by
      change (8*r+s)/8 = r
      omega
    have y : Nat.mod (Nat.add (Nat.mul 8 r) s) 8 = s := by
      change (8*r+s)%8 = s
      omega
    rw [out_def,x,y]
  intro j hj
  have g := q j hj
  unfold RowLeaf.rest at g
  rw [w,Bool.and_eq_true,Bool.and_eq_true] at g
  obtain ⟨g1,g2,_⟩ := g
  have f : fld 64 (bias (outW F r s)) j = i64 (outW F r s) j := bias_fld _ hj
  change within (fld 64 (bias (outW F r s)) j) valueCap = true at g1
  rw [f] at g1
  refine ⟨Nat.le_of_ble_eq_true g1,fun lo hi => ?_⟩
  have e : RowLeaf.pinned (sizeOf t) j = true := by
    have k := cols_ge t
    unfold RowLeaf.pinned
    rw [Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.blt_eq]
    exact ⟨by omega,lo,hi⟩
  rw [e] at g2
  change (false || isZero (fld 64 (bias (outW F r s)) j)) = true at g2
  rw [f,Bool.false_or] at g2
  exact Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true g2)

theorem copy_clean (co : ∀ a, a < F.copy.n → clean 10 (copyVec F a) = true) {r s : Nat}
    (h : copyStored F r s = true) : Clean 10 (copyW F r s) := by
  unfold copyStored at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨u,_,i⟩ := h
  rw [Nat.blt_eq] at i
  unfold copyW copyR
  rw [force_eq,u,Bool.cond_true]
  exact clean_iff.mp (co _ i)

/-- Label `l > 0` is record `l-1`. -/
theorem label_clean (la : ∀ a, a < F.label.n → clean 20 (labelVec F a) = true) {l : Nat}
    (lo : 1 ≤ l) (hi : l ≤ F.label.n) : Clean 20 (labelW F l) := by
  have nz : Nat.beq l 0 = false := by
    rw [← Bool.not_eq_true,Nat.beq_eq]
    omega
  have i : Nat.pred l < F.label.n := by
    rw [Nat.pred_eq_sub_one]
    omega
  unfold labelW
  rw [nz,Bool.cond_false]
  exact clean_iff.mp (la _ i)

/-- What a served row reads is a clean label, the unit, a clean copy, or an output that the second
half of its own row accepts. -/
theorem read_clean (se : ∀ r, r < F.edge.n → second F r = true)
    (co : ∀ a, a < F.copy.n → clean 10 (copyVec F a) = true)
    (la : ∀ a, a < F.label.n → clean 20 (labelVec F a) = true) {c : Bool} {f : Nat}
    (p : present F c f = true) : Clean (widthAt (rowsOf F) c f) (fetchW F c f) := by
  rw [width_eq]
  unfold present at p
  unfold fetchW
  cases a : Nat.blt f 6918 with
  | true =>
    rw [a,Bool.cond_true,Bool.and_eq_true,Nat.ble_eq] at p
    rw [Nat.blt_eq] at a
    have z : Nat.blt 6918 f = false := by
      rw [← Bool.not_eq_true,Nat.blt_eq]
      omega
    have l : 1 ≤ Nat.sub 6918 f := Nat.sub_pos_of_lt a
    rw [z,Bool.false_and,Bool.or_false,Bool.cond_true]
    cases c with
    | true => exact absurd p.1 (by decide)
    | false =>
      rw [Bool.cond_false]
      exact label_clean la l p.2
  | false =>
    cases k : Nat.beq f 6918 with
    | true =>
      rw [Bool.cond_false,Bool.cond_true]
      exact unit_clean (Nat.le_trans (by decide) (cols_ge _))
    | false =>
      rw [a,k,Bool.cond_false,Bool.cond_false,Bool.and_eq_true] at p
      have far : Nat.blt 6918 f = true := by
        rw [← Bool.not_eq_true,Nat.blt_eq] at a
        rw [← Bool.not_eq_true,Nat.beq_eq] at k
        rw [Nat.blt_eq]
        omega
      rw [far,Bool.true_and,Bool.cond_false,Bool.cond_false]
      cases d : crosses F c f with
      | true =>
        rw [d,Bool.cond_true] at p
        unfold crosses at d
        rw [Bool.and_eq_true] at d
        rw [d.1,Bool.true_or,Bool.cond_true]
        exact copy_clean co p.2
      | false =>
        rw [d,Bool.cond_false] at p
        have g : (or c (tierE (edge F (rowAt f)))) = tierE (edge F (rowAt f)) := by
          unfold crosses at d
          generalize tierE (edge F (rowAt f)) = q at d ⊢
          cases c <;> cases q <;> first | rfl | exact absurd d (by decide)
        rw [g,Bool.cond_false]
        have q := p.2
        unfold outStored at q
        rw [Bool.and_eq_true] at q
        exact out_clean (slot_lt f) q.1 (se _ (header_iff.mp p.1).stored)

/-- **The shorter test implies `Decode.rowOK`.** Every row is served, passes `light` and passes the
second half, and the copies and labels are clean. Then every row passes `Decode.rowOK`. The premise
`size` is field `Checks.size`: without it a row could read an output of a row that is not tested. -/
theorem rows_of_light (size : F.edge.n ≤ 392348)
    (sv : ∀ b, b < 392348 → served F b = true) (li : ∀ b, b < 392348 → light F b = true)
    (se : ∀ b, b < 392348 → second F b = true)
    (co : ∀ a, a < F.copy.n → clean 10 (copyVec F a) = true)
    (la : ∀ a, a < F.label.n → clean 20 (labelVec F a) = true) :
    ∀ b, b < 392348 → rowOK F b = true := by
  intro b hb
  refine row_of_light (sv b hb) (li b hb) (se b hb) fun s hs => ?_
  rw [read_eq]
  exact read_clean (fun r hr => se r (Nat.lt_of_lt_of_le hr size)) co la
    ((served_iff.mp (sv b hb)).2 s hs).2

end WindowLight
