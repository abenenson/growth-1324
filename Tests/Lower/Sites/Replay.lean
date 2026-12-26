module

public import Tests.Support.Lower.ReplaySound

/-! # Kernel controls for packed replay

These are synthetic integer checks. No payment, price or growth certificate is
claimed. In mode false the final residual is one, in mode true it is zero. -/
@[expose] public section
namespace Domino.Motif.Bind.PackedSite.Controls
open Forest Checker.Direct.Cuts

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def flat : ℕ → Forest
  | 0 => .nil
  | n+1 => .node .nil (flat n)

def source (n : ℕ) : Source where
  count := n
  marks := 1
  label := flat
  index := nodes
  cap7 _ _ := 14000000
  code _ := []
  budget _ := 0
  x _ := 0
  y _ := 0
  seed := 0
  picks := []

def history (b : Bool) : Trace where
  H _ := 0
  anchor _ := 0
  V u k := if k = u then D4Pack.rep (if b then base else 2*base) else 0

def columns (n : ℕ) := base*((2^(64*n)-1)/(2^64-1))

def testRow (i : ℕ) : Row where
  size := i
  key := (List.range i).foldl (fun v j ↦ 32*v+(j+1)) 0
  parent := i-1
  gaps := (List.range i).foldl (fun v j ↦ v + j*2^(16*j)) 0
  keep := 0
  inc := 0
  rates := columns 10
  high := columns 5
  caps := 1400000000000*((2^320-1)/(2^64-1))
  lower _ := 0
  slack b d := if b || d != 0 || i == 0 then 0 else D4Pack.unit
  exactH := if i = 0 then 0 else D4Pack.unit
  trace := history

def sample (n : ℕ) : Book where
  src := source n
  tape := ⟨n,1,80,base,D4Pack.rep (2*base),0,fun _ ↦ 0,testRow⟩

def replace (r : Row) : Book :=
  let B := sample 3
  { B with tape := { B.tape with row := fun i ↦ if i = 2 then r else testRow i } }

theorem short_valid : verifyAll 3 (sample 3) = true := by decide +kernel

def menu : Menu where
  labels := {flat 0,flat 1,flat 2}
  empty := by decide
  singleton := by decide
  closed := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  internal := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide

private theorem coverage : Covers (sample 3).src menu where
  card := by decide
  inside := by
    intro i hi
    change i < 3 at hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide
  back := by
    intro f hf
    change f ∈ ({flat 0,flat 1,flat 2} : Finset Forest) at hf
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf
    rcases hf with rfl|rfl|rfl <;> decide

theorem short_rates : RateLaw menu (ratesOf (sample 3)) :=
  rates_of_replay coverage short_valid

/-- All earlier nonempty gaps, both modes and all eighty lanes at length eighteen. -/
theorem long_valid : verifyAll 19 (sample 19) = true := by decide +kernel

theorem widths :
    (pointerBits 60000 == 16 && pointerBits 105444 == 17 &&
     ptr 60000 (59941 * 2^(16*17)) 17 == 59941 &&
     ptr 60000 (59999 * 2^(16*17)) 17 == 59999 &&
     ptr 105444 (105443 * 2^(17*17)) 17 == 105443 &&
     decide (keyOf (flat 18) < 2^90)) = true := by decide +kernel

theorem underflow :
    let y := D4Pack.rep (base-1)
    (D4Pack.residual y base 0 == 0 && !terminal y 0 base) = true := by decide +kernel

theorem wrong_exact :
    verifyAll 3 (replace { testRow 2 with exactH := (testRow 2).slack true 0 }) = false := by
  decide +kernel

/-- A masked outer history must use the exact, unmasked residual inside the child. -/
theorem nonroot_exact :
    (anchorOK (sample 3) D4Pack.unit (Hint.read true (.node (flat 2) .nil) 2) &&
    !anchorOK (sample 3) D4Pack.unit (Hint.read true (flat 2) 1)) = true := by
  decide +kernel

theorem wrong_base :
    let B := sample 3
    verifyAll 3 { B with tape := { B.tape with base := base-1 } } = false := by decide +kernel

theorem wrong_parent : verifyAll 3 (replace { testRow 2 with parent := 0 }) = false := by
  decide +kernel

theorem wrong_gap : verifyAll 3 (replace { testRow 2 with gaps := 0 }) = false := by
  decide +kernel

theorem high_gap :
    verifyAll 3 (replace { testRow 2 with gaps := 2^16 + 2^32 }) = false := by decide +kernel

theorem forward_gap :
    verifyAll 3 (replace { testRow 2 with gaps := 2 * 2^16 }) = false := by decide +kernel

theorem wrong_count :
    let B := sample 3
    (!verifyAll 2 B && !verifyAll 3 { B with tape := { B.tape with count := 2 } }) = true := by
  decide +kernel

theorem wrong_key :
    verifyAll 3 (replace { testRow 2 with key := 2 }) = false := by decide +kernel

theorem wrong_label :
    let B := sample 3
    verifyAll 3 { B with src := { B.src with label := fun i ↦ flat (min i 1) } } = false := by
  decide +kernel

theorem wrong_cap :
    let B := sample 3
    verifyAll 3 { B with src := { B.src with cap7 := fun _ _ ↦ 14000001 } } = false := by
  decide +kernel

theorem omitted_site :
    let B := sample 3
    verifyAll 3 { B with tape := { B.tape with sites := 79 } } = false := by decide +kernel

/-- The declared site count is still 80. Row 2 in true mode lacks lane 79 at every diagonal entry of its trace. -/
theorem omitted_lane :
    let t := history true
    let short := D4Pack.rep base - base * 2^(192*79)
    let missing : Trace := { t with V := fun u k ↦ if k = u then short else 0 }
    verifyAll 3 (replace { testRow 2 with trace := fun b ↦ if b then missing else history false })
      = false := by decide +kernel

theorem mixed_branches :
    let left := field (D4Pack.rep 1 - 2^(192*79))
    let right := field (2^(192*79))
    (!Form.le left (field 0) && !Form.le right (field 0) &&
      Form.either left (field 0) right (field 0)) = true := by decide +kernel

theorem invalid_word :
    (!Form.le (field (2^52)) (field 0) &&
     !Form.le (field (2^(192*80))) (field 0) &&
     !Form.le (.times (.word 0) (2^160)) (.scalar 0)) = true := by decide +kernel

end Domino.Motif.Bind.PackedSite.Controls
