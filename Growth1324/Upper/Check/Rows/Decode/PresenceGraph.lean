import Growth1324.Upper.Check.Rows.Decode.RowSide

/-! When `F.edge.n ≤ 392348`, `served F b` implies `blockOK`, the graph row check
(`Mask.blocksOK`) at row `b`, for the plan and the codes that the decoder supplies. So a row with a
missing foreign header, an unused target, an absent required copy or an out-of-range code fails `served`. -/
namespace Decode
open Graph.Binding Graph.Binding.Mask Assembly
open P9Leaf (field used)

variable {F : Files} {b s : ℕ}

theorem used_land {u v : ℕ} (h : used (Nat.land u v) s = true) :
    u.testBit s = true ∧ v.testBit s = true := by
  rw [RowLeaf.used_eq] at h
  change (u &&& v).testBit s = true at h
  rwa [Nat.testBit_and,Bool.and_eq_true] at h

/-- The codes of a served row are in range, so a field value is its code plus 6918. -/
theorem served_lane (h : served F b = true) (hs : s < 8) :
    ((laneE (edge F b) s : ℕ) : ℤ) = codeE (edge F b) s + 6918 :=
  lane_code (codeIn_iff.mp ((served_iff.mp h).2 s hs).1)

theorem served_header (h : served F b = true) : Header (F := F) b := by
  have o := (served_iff.mp h).1
  unfold own at o
  simp only [Bool.and_eq_true] at o
  exact header_iff.mp o.1.1

/-- One read that passes `present` is one that the graph test allows. -/
theorem present_need (n : F.edge.n ≤ 392348) {c : Bool} {f : ℕ} {x : ℤ} (e : (f : ℤ) = x+6918)
    (h : present F c f = true) : need (plan F) c x = true := by
  unfold present at h
  unfold need
  cases u : Nat.blt f 6918 with
  | true =>
    rw [u,Bool.cond_true,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [Nat.blt_eq] at u
    rw [ite_eq_left (by omega)]
    refine decide_eq_true ⟨by omega,fun a => ?_⟩
    rw [h.1] at a
    exact absurd a Bool.false_ne_true
  | false =>
    rw [u,Bool.cond_false] at h
    rw [← Bool.not_eq_true,Nat.blt_eq] at u
    cases v : Nat.beq f 6918 with
    | true =>
      rw [v,Bool.cond_true,Bool.or_eq_true,Bool.not_eq_true'] at h
      rw [Nat.beq_eq] at v
      have z : x = 0 := by omega
      subst z
      rw [ite_eq_left (Int.le_refl 0)]
      refine decide_eq_true ⟨Nat.zero_le _,fun a => ?_⟩
      rcases h with h | h
      · rw [h] at a
        exact absurd a Bool.false_ne_true
      · exact h
    | false =>
      rw [v,Bool.cond_false,Bool.and_eq_true] at h
      rw [← Bool.not_eq_true,Nat.beq_eq] at v
      rw [ite_eq_right (by omega)]
      have q : (x.toNat-1)/8 = rowAt f := by
        change _ = (f-6919)/8
        omega
      have r : (x.toNat-1)%8 = slotAt f := by
        change _ = (f-6919)%8
        omega
      have hd := header_iff.mp h.1
      have lt : slotAt f < 8 := Nat.mod_lt _ (by decide)
      dsimp only
      rw [q,r]
      refine decide_eq_true ?_
      have d := h.2
      cases w : crosses F c f with
      | true =>
        rw [w,Bool.cond_true] at d
        unfold copyStored at d
        rw [Bool.and_eq_true] at d
        have k : Bool.not (tierE (edge F (rowAt f))) = true := by
          unfold crosses at w
          rw [Bool.and_eq_true] at w
          exact w.2
        rw [Bool.not_eq_true'] at k
        have m := d.1
        unfold copyE at m
        rw [k,Bool.cond_false] at m
        have two := used_land m
        exact ⟨⟨Nat.lt_of_lt_of_le hd.stored n,lt,hd.use.2,two.1⟩,
          fun _ _ => ⟨hd.usc,two.2⟩⟩
      | false =>
        rw [w,Bool.cond_false] at d
        unfold outStored at d
        rw [Bool.and_eq_true,RowLeaf.used_eq] at d
        refine ⟨⟨Nat.lt_of_lt_of_le hd.stored n,lt,hd.use.2,d.1⟩,fun a k => ?_⟩
        unfold crosses at w
        have k' : tierE (edge F (rowAt f)) = false := k
        rw [a,k'] at w
        exact absurd w (by decide)

theorem rows_some (hb : b < 392348) :
    rowsD F b = some (List.ofFn fun s : Fin 8 => codeE (edge F b) s.val) := ite_eq_left hb

/-- If the edge file has at most 392348 rows, a served row passes the graph test. -/
theorem served_block (n : F.edge.n ≤ 392348) (h : served F b = true) (B : Rest) :
    blockOK (source F B).d (source F B).p (source F B).strict b = true := by
  have hd := served_header h
  have hb : b < 392348 := Nat.lt_of_lt_of_le hd.stored n
  have r : fetchRow (source F B).d b =
      some (List.ofFn fun s : Fin 8 => codeE (edge F b) s.val) := by
    unfold fetchRow
    rw [ite_eq_left hb]
    change (match rowsD F b with
      | none => none
      | some xs => if xs.length = 8 then some xs else none) = _
    rw [rows_some hb]
    exact ite_eq_left (List.length_ofFn)
  unfold blockOK
  rw [r]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hd.use.1,hd.use.2,hd.usc⟩,?_⟩
  refine List.all_eq_true.mpr fun x hx => ?_
  obtain ⟨s,rfl⟩ := List.mem_ofFn.mp hx
  refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true fun a => absurd a Bool.false_ne_true⟩
  exact present_need n (served_lane h s.isLt) ((served_iff.mp h).2 s.val s.isLt).2

/-- The two free fields of a stored row are those of the plan and the graph. -/
theorem canonical (F : Files) (B : Rest) : BatchZ.Canonical (blocks F B) where
  coarse := fun _ => rfl
  code := fun i => funext fun j => by
    change codeE (edge F i.val) j.val = (Tv (source F B).d i.val j).getD 0
    have r : (source F B).d.rows i.val = _ := rows_some (F := F) i.isLt
    rw [Tv,r,Option.bind_some,List.getElem?_ofFn,dite_eq_left j.isLt]
    rfl

/-- The graph word of a served row holds its codes. -/
theorem word_rows (n : F.edge.n ≤ 392348) (h : served F b = true) :
    KeyPack.rowList (rowWord F b) = rowsD F b := by
  rw [KeyPack.rowList,ite_eq_left (row_small b),
    rows_some (Nat.lt_of_lt_of_le (served_header h).stored n)]
  refine congrArg some (congrArg List.ofFn (funext fun s => ?_))
  have e : Word22.field (rowWord F b) s.val = laneE (edge F b) s.val := row_field s.isLt
  rw [e,served_lane h s.isLt]
  omega

/-! ### Missing vectors -/

theorem copy_none (B : Rest) (h : copied F b s = false) : (source F B).u.dest b s = none := by
  change (if copied F b s = true then some (vec (copyW F b s)) else none) = none
  rw [h]
  exact ite_eq_right Bool.false_ne_true
theorem copy_some (B : Rest) (h : copied F b s = true) :
    (source F B).u.dest b s = some (vec (copyW F b s)) := ite_eq_left h
theorem label_none (B : Rest) (l : ℕ) : (source F B).u.label l = none := rfl

end Decode
