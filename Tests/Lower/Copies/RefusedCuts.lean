module

public import Tests.Lower.Copies.StoredCopies

/-! # Refused on the page: full steps at width 0, original gap numbers, and cuts at the ends

Each kernel check covers 128 rows. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Ticks.Real

local notation "tens" => (10^16 : ℕ)
local notation "low" => (11125177934813463 : ℕ)
local notation "high" => (11267831542479283 : ℕ)

/-- A cut at next width 0 earns the lower factor. Here every step of a row takes the full one, and the budget
follows that factor. -/
noncomputable def allFull (c : Cell) : Cell :=
  let t := ((bank.get c.cut).elim [] Prod.fst).foldl (fun x _ ↦ x*high/tens) tens
  { c with tick := t, budget := (frame.source c.source).elim 0 Prod.snd*t/tens }

/-- The full-step rule gives 42 refusals. On 470 rows the tick is unchanged. -/
theorem full_refused : (List.range 512).countP (splits allFull) = 42 ∧
    (List.range 512).countP (fun i ↦ Nat.beq (allFull (row i)).tick (row i).tick) = 470 :=
  ⟨(splits_count allFull).trans (count_blocks (a := 9) (b := 17) (c := 12) (d := 4) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    count_blocks (a := 119) (b := 111) (c := 116) (d := 124) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

/-- The original gap numbers in place of `cuts`. -/
noncomputable def originals : Frame :=
  { frame with cuts := fun i ↦ (bank.get i).map fun a ↦ (a.2,a.2) }

/-- 344 rows of the page are refused with the original numbers. The numbers differ on 347. -/
theorem originals_refused :
    (List.range 512).countP (fun i ↦ !cellOk tens low high originals (row i)) = 344 ∧
    (List.range 512).countP (fun i ↦ (bank.get (row i).cut).any fun a ↦ a.1 != a.2) = 347 :=
  ⟨count_blocks (a := 92) (b := 93) (c := 85) (d := 74) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel),
    count_blocks (a := 95) (b := 93) (c := 85) (d := 74) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)⟩

/-- One fixed cut in place of the list. -/
noncomputable def cutAt (k : ℕ) : Frame := { frame with cuts := fun _ ↦ some ([k],[k]) }

/-- Gap 0 and the last gap are refused on every row. -/
theorem ends_refused : (List.range 512).all (fun i ↦ !cellOk tens low high (cutAt 0) (row i) &&
    !cellOk tens low high (cutAt (row i).label.length) (row i)) = true :=
  all_blocks (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Domino.Motif.Bind.Ticks.Real
