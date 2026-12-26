import Growth1324.Upper.Check.Rows.Copies.Shared.TierTests
import Growth1324.Upper.Check.Rows.Copies.Shared.LayoutReady

/-! One altered coefficient of `C`, `readC`, `H` or of the copy columns is refused, in every place
and by the test that the packet uses. -/
namespace SharedRefusals
open Assembly PacketJoin SharedRead
open Decode (colsOf)

variable {X : Tables}

/-- One higher at `a`, as it was elsewhere. -/
def bump {J : Type} [DecidableEq J] (f : J → ℤ) (a : J) : J → ℤ := Function.update f a (f a + 1)

theorem bump_at {J : Type} [DecidableEq J] (f : J → ℤ) (a : J) : bump f a a = f a + 1 :=
  Function.update_self a _ f

theorem write_column (h : X.files.maps = mapsFile) (t : Bool) (s : Fin 8)
    (j : BlockZ.Key (core X t).tier) :
    BlockZ.ready (core X t).tier ((side X t).data (basis X t))
      { (side X t).constants with
        C := fun r => if r = s then bump ((side X t).constants.C r) j
          else (side X t).constants.C r } (policy t) = false := by
  refine Bool.eq_false_iff.mpr fun a => ?_
  have good := block_ready h t
  unfold BlockZ.ready BlockZ.colOK at a good
  rw [Bool.and_eq_true, PayCheck.all_sites] at a good
  have x := of_decide_eq_true (Bool.and_eq_true_iff.mp (a.2 s)).1 j
  have y := of_decide_eq_true (Bool.and_eq_true_iff.mp (good.2 s)).1 j
  dsimp only at x
  rw [ite_eq_left rfl, bump_at, y] at x
  omega

theorem square_column (h : X.files.maps = mapsFile) (t : Bool) (j : Assembly.Col (core X t).tier.k) :
    BlockZ.ready (core X t).tier ((side X t).data (basis X t))
      { (side X t).constants with H := bump (side X t).constants.H j } (policy t) = false := by
  refine Bool.eq_false_iff.mpr fun a => ?_
  have good := block_ready h t
  unfold BlockZ.ready BlockZ.normRoom at a good
  rw [Bool.and_eq_true, Bool.and_eq_true] at a good
  have x := (of_decide_eq_true a.1.2).1 j
  have y := (of_decide_eq_true good.1.2).1 j
  dsimp only at x
  rw [bump_at, y] at x
  omega

theorem read_column (t : Bool) (s : Fin 8) (j : ReadZ.Column (core X t).tier) :
    ReadZ.constants (core X t).tier (layout X t) (side X t).constants
      { (side X t).words with
        C := fun r => if r = s then bump ((side X t).words.C r) j else (side X t).words.C r } =
      false := by
  refine Bool.eq_false_iff.mpr fun a => ?_
  have good := read_constants (X := X) t
  unfold ReadZ.constants BlockZ.colOK at a good
  rw [PayCheck.all_sites] at a good
  have x := of_decide_eq_true (Bool.and_eq_true_iff.mp (a s)).1 j
  have y := of_decide_eq_true (Bool.and_eq_true_iff.mp (good s)).1 j
  dsimp only at x
  rw [ite_eq_left rfl, bump_at, y] at x
  omega

theorem copy_column (h : X.files.maps = mapsFile) (j : Fin (copyLayout X).k) :
    CopyZ.ready { copyLayout X with C := bump (copyLayout X).C j } = false := by
  refine Bool.eq_false_iff.mpr fun a => ?_
  have x := (of_decide_eq_true (Bool.and_eq_true_iff.mp a).2).1 j
  have y := (of_decide_eq_true (Bool.and_eq_true_iff.mp (copy h)).2).1 j
  have e : bump (copyLayout X).C j j = CopyZ.column (copyLayout X) j := x
  rw [bump_at, y] at e
  omega

end SharedRefusals
