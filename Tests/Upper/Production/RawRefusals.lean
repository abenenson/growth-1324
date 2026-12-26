import Growth1324.Upper.Check.Production.Raw.PacketOfTables

/-! Refusal tests. In `missing_read`, `flipped_flag` and `exchanged`, two banks differ in one field. The
meets every pin of the second bank, so it meets every pin of the first bank but that one.
In these cases the first bank passes the relevant raw check and the packet fails the corresponding check. -/

open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace RawJoin
open Assembly Sharded PayTab Graph.Binding

/-! ### Rows with 8 equal slots -/

/-- 8 fields `f` and a mask word: all 8 slots used, no slot in the narrow mask. -/
def rowWord (f : ℕ) (coarse : Bool) : ℕ :=
  f * ((2^176-1)/(2^22-1)) + (255 + if coarse then 2^16 else 0) * 2^176

/-- Every slot goes to slot 0 of block 0. -/
def jumps (_ : ℕ) : ℕ := rowWord 6919 true

/-- The same rows. Only the tier flag of row 0 is flipped. -/
def flipped (b : ℕ) : ℕ := rowWord 6919 (decide (b ≠ 0))

/-- Every slot ends at label 1. -/
def ends (_ : ℕ) : ℕ := rowWord 6917 true

/-- The one entry of site `i` is `i`. -/
def names (i : ℕ) : List ℕ := [i]

def yes (_ : ℕ) : Bool := true
def no (_ : ℕ) : Bool := false

theorem row_ok {T : Bank} {b : ℕ} {x : ℤ} (hb : b < 392348)
    (row : T.graph.rows b = some (List.replicate 8 x))
    (live : 0 < T.plan.use b ∧ T.plan.use b < 256 ∧ T.plan.usc b < 256)
    (need : Mask.need T.plan (T.plan.coarse b) x = true) :
    Mask.blockOK T.graph T.plan false b = true := by
  have get : fetchRow T.graph b = some (List.replicate 8 x) := by
    unfold fetchRow
    rw [ite_eq_left hb,row]
    rfl
  unfold Mask.blockOK
  rw [get]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true live,List.all_eq_true.mpr fun y hy => ?_⟩
  obtain rfl := List.eq_of_mem_replicate hy
  exact Bool.and_eq_true_iff.mpr ⟨need,decide_eq_true fun h => absurd h Bool.false_ne_true⟩

theorem parts_iff (T : Bank) : (∀ j, j < 96 → Mask.part T.graph T.plan false j = true) ↔
    ∀ b, b < 392348 → Mask.blockOK T.graph T.plan false b = true := by
  rw [← Mask.blocks_iff,Mask.blocksOK,List.all_eq_true]
  exact forall_congr' fun j => by rw [List.mem_range]

def jumpBank : Bank := small ranks names jumps yes
def flipBank : Bank := small ranks names flipped yes
def endBank : Bank := small ranks names ends yes
def bareBank : Bank := small ranks names ends no

/-- One word `w` in every row. All 96 mask windows pass if row 0 does. -/
theorem word_masks {r : Bool → ℕ} {f : ℕ → List ℕ} {row : ℕ → ℕ} {lab : ℕ → Bool} {x : ℤ} {w : ℕ}
    (same : ∀ b, row b = w) (list : KeyPack.rowList (w % 2^176) = some (List.replicate 8 x))
    (live : 0 < Word22.tagBits w 0 % 2^8 ∧ Word22.tagBits w 0 % 2^8 < 256 ∧
      (Word22.tagBits w 0 >>> 8) % 2^8 < 256)
    (need : Mask.need (small r f row lab).plan ((Word22.tagBits w 0).testBit 16) x = true) :
    ∀ j, j < 96 → Mask.part (small r f row lab).graph (small r f row lab).plan false j = true := by
  refine (parts_iff _).mpr fun b hb => row_ok (x := x) hb ?_ ?_ ?_
  · change KeyPack.rowList (row b % 2^176) = _
    rw [same]
    exact list
  · change 0 < Word22.tagBits (row b) 0 % 2^8 ∧ Word22.tagBits (row b) 0 % 2^8 < 256 ∧
      (Word22.tagBits (row b) 0 >>> 8) % 2^8 < 256
    rw [same]
    exact live
  · change Mask.need _ ((Word22.tagBits (row b) 0).testBit 16) x = true
    rw [same]
    exact need

theorem jump_list : KeyPack.rowList (rowWord 6919 true % 2^176) = some (List.replicate 8 1) := by
  decide +kernel

theorem jump_live : 0 < Word22.tagBits (rowWord 6919 true) 0 % 2^8 ∧
    Word22.tagBits (rowWord 6919 true) 0 % 2^8 < 256 ∧
    (Word22.tagBits (rowWord 6919 true) 0 >>> 8) % 2^8 < 256 := by decide +kernel

theorem jump_need : Mask.need (small ranks names jumps yes).plan
    ((Word22.tagBits (rowWord 6919 true) 0).testBit 16) 1 = true := by decide +kernel

theorem jump_masks : ∀ j, j < 96 → Mask.part jumpBank.graph jumpBank.plan false j = true :=
  word_masks (row := jumps) (fun _ => rfl) jump_list jump_live jump_need

theorem end_list : KeyPack.rowList (rowWord 6917 true % 2^176) = some (List.replicate 8 (-1)) := by
  decide +kernel

theorem end_live : 0 < Word22.tagBits (rowWord 6917 true) 0 % 2^8 ∧
    Word22.tagBits (rowWord 6917 true) 0 % 2^8 < 256 ∧
    (Word22.tagBits (rowWord 6917 true) 0 >>> 8) % 2^8 < 256 := by decide +kernel

theorem end_need : Mask.need (small ranks names ends yes).plan
    ((Word22.tagBits (rowWord 6917 true) 0).testBit 16) (-1) = true := by decide +kernel

theorem end_masks : ∀ j, j < 96 → Mask.part endBank.graph endBank.plan false j = true :=
  word_masks (row := ends) (fun _ => rfl) end_list end_live end_need

theorem flip_masks : ¬ ∀ j, j < 96 → Mask.part flipBank.graph flipBank.plan false j = true := by
  intro h
  have e : Mask.blockOK flipBank.graph flipBank.plan false 1 = false := by decide +kernel
  exact Bool.false_ne_true (e.symm.trans ((parts_iff _).mp h 1 (by decide)))

theorem bare_masks : ¬ ∀ j, j < 96 → Mask.part bareBank.graph bareBank.plan false j = true := by
  intro h
  have e : Mask.blockOK bareBank.graph bareBank.plan false 0 = false := by decide +kernel
  exact Bool.false_ne_true (e.symm.trans ((parts_iff _).mp h 0 (by decide)))

/-- On pinned tables the packet accepts the mask group exactly when the raw check does. -/
theorem masks_iff {p : Gauge.Packet} {T : Bank} (h : Pins p T) :
    Complete (Gauge.input p) Sharded.mask 96 ↔
      ∀ j, j < 96 → Mask.part T.graph T.plan false j = true := by
  refine ⟨fun c j hj => ?_,h.masks⟩
  have e : Mask.part p.d p.p p.strict j = true := (c j hj).success
  rw [h.strict,h.graph.part] at e
  exact e

/-! ### The counterexamples -/

/-- One read missing, here the label flags. `bareBank` differs from `endBank` only in `lab`, and
`lab` occurs only in the pin `lab` and in the range of the pin `label`. The packet meets `label`
at every label, so all pins to `endBank` hold but that one. -/
theorem missing_read :
    bareBank = { endBank with lab := no } ∧ Pins (bareBank.packet smallNear) bareBank ∧
    (∀ l : Fin 6919, (∀ j, (bareBank.packet smallNear).label l j = endBank.label l j) ∧
      (bareBank.packet smallNear).move.label l = endBank.move.label l ∧
      (bareBank.packet smallNear).u.label l = endBank.copy.label l) ∧
    (∀ j, j < 96 → Mask.part endBank.graph endBank.plan false j = true) ∧
    ¬ Complete (Gauge.input (bareBank.packet smallNear)) Sharded.mask 96 ∧
    ¬ Pins (bareBank.packet smallNear) endBank :=
  have pins := small_pins ranks names ends no
  have bad := fun c => bare_masks ((masks_iff pins).mp c)
  ⟨rfl,pins,fun _ => ⟨fun _ => rfl,rfl,rfl⟩,end_masks,bad,fun h => bad (h.masks end_masks)⟩

theorem same_slots (c : Bool) : rowWord 6919 c % 2^176 = rowWord 6919 true % 2^176 := by
  cases c <;> decide +kernel

theorem flip_slots (b : ℕ) : flipped b % 2^176 = jumps b % 2^176 := by
  unfold flipped jumps
  exact same_slots _

theorem flip_word {b : ℕ} (hb : b ≠ 0) : flipped b = jumps b := by
  unfold flipped jumps
  rw [decide_eq_true hb]

/-- The tier flag flipped at row 0 only. The 8 slots of every row stay the same. -/
theorem flipped_flag :
    (∀ b, flipBank.joint.row b % 2^176 = jumpBank.joint.row b % 2^176) ∧
    (∀ b, b ≠ 0 → flipBank.plan.coarse b = jumpBank.plan.coarse b) ∧
    flipBank.plan.coarse 0 ≠ jumpBank.plan.coarse 0 ∧
    Pins (flipBank.packet smallNear) flipBank ∧
    (∀ j, j < 96 → Mask.part jumpBank.graph jumpBank.plan false j = true) ∧
    ¬ Complete (Gauge.input (flipBank.packet smallNear)) Sharded.mask 96 ∧
    ¬ Pins (flipBank.packet smallNear) jumpBank :=
  have pins := small_pins ranks names flipped yes
  have bad := fun c => flip_masks ((masks_iff pins).mp c)
  have far : ∀ b, b ≠ 0 → flipBank.plan.coarse b = jumpBank.plan.coarse b :=
    fun _ hb => congrArg (fun w => (Word22.tagBits w 0).testBit 16) (flip_word hb)
  have near : flipBank.plan.coarse 0 ≠ jumpBank.plan.coarse 0 := by decide +kernel
  ⟨flip_slots,far,near,pins,jump_masks,bad,fun h => bad (h.masks jump_masks)⟩

/-- Sites 0 and 1 exchanged. -/
def crossed (i : ℕ) : List ℕ := if i = 0 then [1] else if i = 1 then [0] else [i]

theorem window_all {f : Fin 16796 → Bool} (h : ∀ i, f i = true) (j : Fin 5) :
    window f j.val = true :=
  (window_iff f).mpr ⟨by have := j.isLt; unfold Mask.start; omega,fun i _ => h i⟩

theorem names_rows : ∀ j : Fin 5, window jumpBank.rowOK j.val = true :=
  window_all fun i => by
    apply decide_eq_true
    change (Tab.fill names 15 0).get [] 15 i.val = names i.val
    rw [Tab.read,ite_eq_left (by have := i.isLt; omega),Nat.zero_add]

/-- Two feature addresses exchanged. The cache still passes the raw row check and fails the
check of the packet. -/
theorem exchanged :
    Pins ({ jumpBank with features := crossed }.packet smallNear)
      { jumpBank with features := crossed } ∧
    (∀ j : Fin 5, window jumpBank.rowOK j.val = true) ∧
    ¬ Five (Gauge.input ({ jumpBank with features := crossed }.packet smallNear))
      (rowOK _ (jumpBank.cache ({ jumpBank with features := crossed }.packet smallNear))) ∧
    ¬ Pins ({ jumpBank with features := crossed }.packet smallNear) jumpBank := by
  refine ⟨witness _ _ fun _ _ _ => rfl,names_rows,fun h => ?_,fun h => ?_⟩
  · have e := of_decide_eq_true ((five_iff _ _).mp h (0 : Fin 16796))
    change (Tab.fill names 15 0).get [] 15 0 =
      crossed (SiteIndex.rank (SiteIndex.unrank 0)).val at e
    rw [Tab.read,SiteIndex.rankUnrank] at e
    exact absurd e (by decide)
  · have e := h.features 0
    change crossed (SiteIndex.rank (SiteIndex.unrank 0)).val = names 0 at e
    rw [SiteIndex.rankUnrank] at e
    exact absurd e (by decide)

/-- Rank 14 in the coarse tier. The rank check refuses the tables, the pins refuse the packet
of rank 12, and the tier record of rank 12 fails its raw check. -/
theorem coarse_rank :
    (small (fun _ => 14) names jumps yes).rankOK = false ∧ jumpBank.rankOK = true ∧
    ¬ Pins (jumpBank.packet smallNear) (small (fun _ => 14) names jumps yes) ∧
    ∀ (u s r : ℕ) (P : Coefficient.Policy),
      decide (record true 12 u s r P = record true 14 u s r P) = false := by
  refine ⟨rfl,rfl,fun h => absurd (h.core true).r (by decide),fun u s r P => ?_⟩
  exact decide_eq_false fun h => absurd (congrArg (fun k => k.sq.m) h) (by decide : (12:ℕ) ≠ 14)

/-- The rank check is needed. The same wrong rank on both sides meets every pin. -/
theorem consistent_rank :
    Pins ((small (fun _ => 14) names jumps yes).packet smallNear)
      (small (fun _ => 14) names jumps yes) := small_pins _ _ _ _

/-! ### False raw checks -/

/-- The raw row check reads site `i` in window `i / 4096`. -/
theorem raw_site {T : Bank} (r : RawReady T) (i : Fin 16796) (j : Fin 5)
    (h : i.val / 4096 = j.val) : T.rows.get [] 15 i.val = T.features i.val :=
  of_decide_eq_true (((window_iff _).mp (r.rows j)).2 i h)

/-- `names` but for the last site. -/
def cut (i : ℕ) : List ℕ := if i = 16795 then [] else names i

/-- A cache that is wrong at the last site only fails window 4. -/
theorem late_site : ¬ RawReady { jumpBank with rows := Tab.fill cut 15 0 } := by
  intro h
  have e := raw_site h ⟨16795,by decide⟩ 4 (by decide)
  change (Tab.fill cut 15 0).get [] 15 16795 = names 16795 at e
  rw [Tab.read] at e
  exact absurd e (by decide +kernel)

/-- A nonzero transfer field among fields 1 to 19 is refused. -/
theorem bad_zero (T : Bank) (h : T.move.layout.V 7 = 1) : ¬ RawFixed T := fun r =>
  absurd (h.symm.trans (r.zeros 7 (by decide) (by decide))) (by decide)

/-- With pins, a false raw mask check is a false check of the packet. -/
theorem bare_refused : ¬ (∀ j, j < 96 → Mask.part bareBank.graph bareBank.plan false j = true) ∧
    ¬ Complete (Gauge.input (bareBank.packet smallNear)) Sharded.mask 96 :=
  ⟨bare_masks,missing_read.2.2.2.2.1⟩

/-- The transfer on a small bank: the packet inherits a whole group. -/
theorem jump_inherits : Complete (Gauge.input (jumpBank.packet smallNear)) Sharded.mask 96 :=
  (small_pins ranks names jumps yes).masks jump_masks

#print axioms missing_read
#print axioms flipped_flag
#print axioms exchanged
#print axioms coarse_rank
#print axioms consistent_rank
#print axioms late_site
#print axioms bad_zero
#print axioms bare_refused
#print axioms jump_inherits
#print axioms masks_iff
end RawJoin
