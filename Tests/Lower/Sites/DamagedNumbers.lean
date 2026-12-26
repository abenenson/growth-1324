module

public import Tests.Support.Lower.DamagedWords
public import Growth1324.Lower.Data.Sites.Labels.Part000

/-! # Refusals on real words

These tests use the first part of the real site words. The floor tests lower one slack at a time.
Each floor threshold has an accepted value one unit before the refusal.
They sample the first, last and several inner lanes. `floor_neighbors` compares lanes 26 and 28. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open SiteWords (Bank)
open Domino.Motif.Bind.Rule.Real

/-- The words of the first part. -/
noncomputable abbrev part : ℕ → ℕ := read sites0

/-! ## Floors: the slack of one site is lowered -/

theorem floor_1024_0 : floorAt (less part 1024 0 0 63024254870684) 1024 = true ∧
    floorAt (less part 1024 0 0 63024254870685) 1024 = false := by decide +kernel
theorem floor_1024_26 : floorAt (less part 1024 26 0 159819944396554) 1024 = true ∧
    floorAt (less part 1024 26 0 159819944396555) 1024 = false := by decide +kernel
theorem floor_1024_27 : floorAt (less part 1024 27 0 177725389018553) 1024 = true ∧
    floorAt (less part 1024 27 0 177725389018554) 1024 = false := by decide +kernel
theorem floor_1024_28 : floorAt (less part 1024 28 0 195537625025415) 1024 = true ∧
    floorAt (less part 1024 28 0 195537625025416) 1024 = false := by decide +kernel
theorem floor_1024_40 : floorAt (less part 1024 40 0 381899311077359) 1024 = true ∧
    floorAt (less part 1024 40 0 381899311077360) 1024 = false := by decide +kernel
theorem floor_1024_41 : floorAt (less part 1024 41 0 394234458576279) 1024 = true ∧
    floorAt (less part 1024 41 0 394234458576280) 1024 = false := by decide +kernel
theorem floor_1024_78 : floorAt (less part 1024 78 0 624768252089790) 1024 = true ∧
    floorAt (less part 1024 78 0 624768252089791) 1024 = false := by decide +kernel
theorem floor_1024_79 : floorAt (less part 1024 79 0 629736683775236) 1024 = true ∧
    floorAt (less part 1024 79 0 629736683775237) 1024 = false := by decide +kernel
theorem floor_752_0 : floorAt (less part 752 0 0 0) 752 = true ∧
    floorAt (less part 752 0 0 1) 752 = false := by decide +kernel
theorem floor_752_26 : floorAt (less part 752 26 0 16522702563377) 752 = true ∧
    floorAt (less part 752 26 0 16522702563378) 752 = false := by decide +kernel
theorem floor_752_27 : floorAt (less part 752 27 0 19390760947767) 752 = true ∧
    floorAt (less part 752 27 0 19390760947768) 752 = false := by decide +kernel
theorem floor_752_28 : floorAt (less part 752 28 0 22109755244019) 752 = true ∧
    floorAt (less part 752 28 0 22109755244020) 752 = false := by decide +kernel
theorem floor_752_40 : floorAt (less part 752 40 0 44586977829786) 752 = true ∧
    floorAt (less part 752 40 0 44586977829787) 752 = false := by decide +kernel
theorem floor_752_41 : floorAt (less part 752 41 0 45571758915149) 752 = true ∧
    floorAt (less part 752 41 0 45571758915150) 752 = false := by decide +kernel
theorem floor_752_78 : floorAt (less part 752 78 0 68973694850865) 752 = true ∧
    floorAt (less part 752 78 0 68973694850866) 752 = false := by decide +kernel
theorem floor_752_79 : floorAt (less part 752 79 0 69520453469848) 752 = true ∧
    floorAt (less part 752 79 0 69520453469849) 752 = false := by decide +kernel

/-- What lane 27 refuses is refused in lane 26, which allows less, and accepted in lane 28, which allows more. -/
theorem floor_neighbors : floorAt (less part 1024 26 0 177725389018554) 1024 = false ∧
    floorAt (less part 1024 28 0 177725389018554) 1024 = true := by decide +kernel

/-! ## Walks: the slack of one site is raised by one unit. The label stands two levels below the cut 197. -/

/-- The walk below the cut 197, two levels deep, with other words and the states of the real ones. -/
noncomputable def below (mode : Bool) (site : ℕ → ℕ) : Bool :=
  walkP (tableOf site) mode (entry part mode) (entry part mode 197) (trunk (fun _ ↦ false) 2 197)

theorem walk_real : below false part = true ∧ below true part = true := by decide +kernel

theorem walk_false_0 : below false (more part 2058 0 0 1) = false := by decide +kernel
theorem walk_false_26 : below false (more part 2058 26 0 1) = false := by decide +kernel
theorem walk_false_27 : below false (more part 2058 27 0 1) = false := by decide +kernel
theorem walk_false_28 : below false (more part 2058 28 0 1) = false := by decide +kernel
theorem walk_false_40 : below false (more part 2058 40 0 1) = false := by decide +kernel
theorem walk_false_41 : below false (more part 2058 41 0 1) = false := by decide +kernel
theorem walk_false_78 : below false (more part 2058 78 0 1) = false := by decide +kernel
theorem walk_false_79 : below false (more part 2058 79 0 1) = false := by decide +kernel
theorem walk_true_0 : below true (more part 2058 0 64 1) = false := by decide +kernel
theorem walk_true_26 : below true (more part 2058 26 64 1) = false := by decide +kernel
theorem walk_true_27 : below true (more part 2058 27 64 1) = false := by decide +kernel
theorem walk_true_28 : below true (more part 2058 28 64 1) = false := by decide +kernel
theorem walk_true_40 : below true (more part 2058 40 64 1) = false := by decide +kernel
theorem walk_true_41 : below true (more part 2058 41 64 1) = false := by decide +kernel
theorem walk_true_78 : below true (more part 2058 78 64 1) = false := by decide +kernel
theorem walk_true_79 : below true (more part 2058 79 64 1) = false := by decide +kernel

/-- The modes exchanged, and every site with the numbers of the next one. -/
theorem walk_swapped : below false (swapped part) = false := by decide +kernel
theorem walk_turned : below false (turned part) = false ∧ below true (turned part) = false := by decide +kernel

/-! ## States at the cuts -/

noncomputable def above (mode : Bool) (e : ℕ → NatState) : Bool := walkP (tableOf part) mode e (none,[]) (trunk cutAt 18 0)

theorem trunk_real : above false (entry part false) = true ∧ above true (entry part true) = true := by decide +kernel

theorem cut_0 : above true (change (entry part true) 300 (off 0)) = false := by decide +kernel
theorem cut_27 : above true (change (entry part true) 300 (off 27)) = false := by decide +kernel
theorem cut_28 : above true (change (entry part true) 300 (off 28)) = false := by decide +kernel
theorem cut_40 : above true (change (entry part true) 300 (off 40)) = false := by decide +kernel
theorem cut_79 : above true (change (entry part true) 300 (off 79)) = false := by decide +kernel
theorem cut_exact : above false (change (entry part false) 625 (off 79)) = false := by decide +kernel
/-- The state of another cut, and none at all. -/
theorem cut_other : above true (change (entry part true) 300 fun _ ↦ entry part true 301) = false ∧
    above true (change (entry part true) 300 fun _ ↦ (none,[])) = false := by decide +kernel

/-! ## Presence and bounds of the words -/

/-- A bit past the last lane. -/
theorem past_last : siteOk (part 1024) = true ∧ siteOk (Nat.add (part 1024) (2^15360)) = false := by decide +kernel
/-- Lane 0 above its bound, and without its number. -/
theorem bound_0 : siteOk (more part 1024 0 0 (2^56) 1024) = false ∧ siteOk (more part 1024 0 64 (2^56) 1024) = false ∧
    siteOk (more part 1024 0 128 (2^60) 1024) = false ∧
    siteOk (Nat.sub (part 1024) (Nat.mul (Nat.pow 2 0) (Nat.mod (Nat.shiftRight (part 1024) 0) (2^64)))) = false := by
  decide +kernel
/-- Lane 27 above its bound, and without its number. -/
theorem bound_27 : siteOk (more part 1024 27 0 (2^56) 1024) = false ∧ siteOk (more part 1024 27 64 (2^56) 1024) = false ∧
    siteOk (more part 1024 27 128 (2^60) 1024) = false ∧
    siteOk (Nat.sub (part 1024) (Nat.mul (Nat.pow 2 5184) (Nat.mod (Nat.shiftRight (part 1024) 5184) (2^64)))) = false := by
  decide +kernel
/-- Lane 40 above its bound, and without its number. -/
theorem bound_40 : siteOk (more part 1024 40 0 (2^56) 1024) = false ∧ siteOk (more part 1024 40 64 (2^56) 1024) = false ∧
    siteOk (more part 1024 40 128 (2^60) 1024) = false ∧
    siteOk (Nat.sub (part 1024) (Nat.mul (Nat.pow 2 7680) (Nat.mod (Nat.shiftRight (part 1024) 7680) (2^64)))) = false := by
  decide +kernel
/-- Lane 79 above its bound, and without its number. -/
theorem bound_79 : siteOk (more part 1024 79 0 (2^56) 1024) = false ∧ siteOk (more part 1024 79 64 (2^56) 1024) = false ∧
    siteOk (more part 1024 79 128 (2^60) 1024) = false ∧
    siteOk (Nat.sub (part 1024) (Nat.mul (Nat.pow 2 15168) (Nat.mod (Nat.shiftRight (part 1024) 15168) (2^64)))) = false := by
  decide +kernel
/-- A word without its last lane, and no word. -/
theorem short : siteOk (Nat.mod (part 1024) (2^15168)) = false ∧ siteOk 0 = false ∧ firstOk 0 = false ∧ secondOk 0 = false := by
  decide +kernel

/-- A range with a missing label, with a word that is not there, and with one label too many. -/
theorem missing_label : holdsBy (fun _ ↦ siteOk) (lose 300 sites0_0) 0 512 = false ∧
    holdsBy (fun _ ↦ siteOk) (put 300 0 sites0_0) 0 512 = false ∧ holdsBy (fun _ ↦ siteOk) sites0_0 0 513 = false ∧
    holdsBy (fun _ ↦ siteOk) sites0_0 0 511 = false ∧ floorAt part 4096 = false := by decide +kernel

/-- The same for a kept row: its first word lost or zero, its second word zero, the first word of the empty label zero,
one word too many, and the first word of a row in the place of its second. -/
theorem missing_row : holdsBy keptOk kept0_1 512 1024 = true ∧ holdsBy keptOk (lose 700 kept0_1) 512 1024 = false ∧
    holdsBy keptOk (put 700 0 kept0_1) 512 1024 = false ∧ holdsBy keptOk (put 701 0 kept0_1) 512 1024 = false ∧
    holdsBy keptOk (put 0 0 kept0_0) 0 512 = false ∧ holdsBy keptOk kept0_1 512 1025 = false ∧
    holdsBy keptOk (put 701 (read kept0_1 700) kept0_1) 512 1024 = false := by decide +kernel

/-- Clear one 64-bit number in each test, in lane 0, 27, 40 or 79 of a kept word. -/
theorem missing_lane : (∀ i ∈ [0,27,40,79], firstOk (Nat.sub (read kept0 700) (Nat.mul (Nat.pow 2 (192*i))
    (Nat.mod (Nat.shiftRight (read kept0 700) (192*i)) (2^64)))) = false) ∧
    ∀ i ∈ [0,27,40,79], secondOk (Nat.sub (read kept0 701) (Nat.mul (Nat.pow 2 (192*i+64))
      (Nat.mod (Nat.shiftRight (read kept0 701) (192*i+64)) (2^64)))) = false := by decide +kernel

end Domino.Motif.Bind.Rule.Lanes.Data
