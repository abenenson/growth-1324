import Growth1324.Upper.Check.Payments.Labels.LabelJoin

open GlobalCheck Sharded PayShard
open Graph.Binding
namespace PayControls

variable (x : Input)

theorem typed
    (b : ∀ j, j < pieces x.data.n → foundation x j = true)
    (h : ∀ j, j < 6 → headers x j = true)
    (s : ∀ i : Fin 23714, i.val ≠ 0 → ∀ j, j < pieces x.data.n → sites i x j = true)
    (r : ∀ j, j < 6 → starts x j = true)
    (contour : ContourBinding.accept (book x.data) x.data.tree = true)
    (tiers : tierGuards x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    StanleyWilf.Bound 12 := by
  exact (PayShard.fromReceipts x
    ⟨fun j hj => ⟨b j hj⟩,fun j hj => ⟨h j hj⟩,fun i hi j hj => ⟨s i hi j hj⟩⟩
    (fun j hj => ⟨r j hj⟩) contour tiers keys masks rows copies tags).1

theorem lastWindows :
    Mask.start 5 = 20480 ∧ width 23714 5 = 3234 ∧
    Mask.start 5 + width 23714 5 = 23714 ∧ pieces 0 = 0 ∧
    pieces 4096 = 1 ∧ pieces 4097 = 2 ∧ width 4097 1 = 1 ∧
    pieces 16796 = 5 ∧ width 16796 4 = 412 := by
  decide

/-- Any omitted index can hide the only failing check, including the last one. -/
theorem hole {n : ℕ} (i : Fin n) :
    let p := fun a : Fin n => decide (a ≠ i)
    (∀ j, j < pieces n → j ≠ i.val / 4096 → window p j = true) ∧
      window p (i.val / 4096) ≠ true := by
  intro p
  constructor
  · intro j bound ne
    refine (window_iff p).mpr ⟨(siteCover _ _).mpr bound,?_⟩
    intro a ha
    exact decide_eq_true (fun e => ne (ha.symm.trans (congrArg (fun t : Fin n => t.val / 4096) e)))
  intro h
  exact (of_decide_eq_true (((window_iff p).mp h).2 i rfl) : i ≠ i) rfl

theorem codeTail :
    let p := fun a : Fin 23714 => decide (a ≠ ⟨23713,by decide⟩)
    (∀ j, j < 5 → window p j = true) ∧ window p 5 ≠ true := by
  obtain ⟨ok,bad⟩ := hole (n := 23714) ⟨23713,by decide⟩
  exact ⟨fun j hj => ok j (lt_trans hj (by decide)) hj.ne,bad⟩

theorem siteTail :
    let p := fun a : Fin 4097 => decide (a ≠ ⟨4096,by decide⟩)
    window p 0 = true ∧ window p 1 ≠ true := by
  obtain ⟨ok,bad⟩ := hole (n := 4097) ⟨4096,by decide⟩
  exact ⟨ok 0 (by decide) (by decide),bad⟩

theorem endRequired (hg : guards x = true) (i : Fin 23714) (hi : i.val ≠ 0)
    (j : ℕ) (hj : j < pieces x.data.n) :
    Receipt x headers 5 ∧ Receipt x starts 5 ∧ Receipt x foundation j ∧ Receipt x (sites i) j := by
  obtain ⟨⟨⟨⟨base,h,s⟩,_⟩,r⟩,_⟩ := (guardsIff x).mp hg
  exact ⟨h 5 (by decide),r 5 (by decide),base j hj,s i hi j hj⟩

theorem extra {n j : ℕ} (p : Fin n → Bool) (out : pieces n ≤ j) : window p j ≠ true := by
  exact fun h => (not_lt.mpr out) ((siteCover _ _).mp ((window_iff p).mp h).1)

theorem extraCode : headers x 6 ≠ true ∧ starts x 6 ≠ true := by
  exact ⟨extra (n := 23714) (j := 6) _ (by decide),extra (n := 23714) (j := 6) _ (by decide)⟩

theorem extraSite (i : Fin 23714) (j : ℕ) (hj : pieces x.data.n ≤ j) :
    foundation x j ≠ true ∧ sites i x j ≠ true := by
  refine ⟨extra _ hj,?_⟩
  unfold sites tile
  split
  · exact Bool.false_ne_true
  split
  · exact Bool.false_ne_true
  exact fun h => extra _ hj (Bool.and_eq_true_iff.mp h).2

theorem emptyRule (j : ℕ) :
    scalar x.data.d (payBook x.data) [] =
      (decide (0 < x.data.h []) && decide (x.data.h [] = ExactGap.U)) ∧
    tile x.data.e x.data.q x.data.d (payBook x.data) [] j = false ∧
    seedAt x.data.d x.data.p [] = true := by
  exact ⟨rfl,rfl,rfl⟩

theorem missing (i : Fin 23714) (ne : PayShard.code i ≠ [])
    (bad : Mask.readRoot x.data.d (PayShard.code i) = none) :
    headers x (i.val / 4096) ≠ true ∧ starts x (i.val / 4096) ≠ true := by
  have miss := (directEq x.data.d (PayShard.decode i).1).trans bad
  constructor
  · intro h
    have a : scalar x.data.d (payBook x.data) (PayShard.code i) = true := ((window_iff _).mp h).2 i rfl
    simp only [scalar,ite_eq_right ne,miss,Bool.and_false,Bool.false_eq_true] at a
  intro h
  have a : seedAt x.data.d x.data.p (PayShard.code i) = true := ((window_iff _).mp h).2 i rfl
  simp only [seedAt,miss,Bool.false_eq_true] at a

theorem rejectedSeed (i : Fin 23714) (b : ℕ)
    (read : direct x.data.d (PayShard.code i) = some (jump b 0))
    (off : x.data.p.use b = 0) : starts x (i.val / 4096) ≠ true := by
  intro h
  have a : seedAt x.data.d x.data.p (PayShard.code i) = true := ((window_iff _).mp h).2 i rfl
  rw [seedAt,read] at a
  exact Mask.used_nonzero ((Mask.need_jump (by decide : 0 < 8)).mp a).1 off

end PayControls
