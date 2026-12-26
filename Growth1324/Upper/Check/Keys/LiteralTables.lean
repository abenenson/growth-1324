import Growth1324.Upper.Keys.Scan.JoinedScan
import Growth1324.Upper.Check.Walks.TableTree

/-! The three literal tables of a production `Joint`.

`Tab.get` mentions its address at each of 19 levels. The scan passes addresses such as
`start + within k`, so `load` reduces the address to a numeral before the descent. The
scan applies its own `strict` to the returned word. The address guard is in `load`,
which the scan uses for its lookups. The equality below identifies the guarded
reads with ordinary table reads. -/
namespace Graph.Binding.KeyPack
open Word22
open PayTab (Tab)

/-- Height 19 covers 524288 addresses. Every absent word consists of ones. -/
def load (O E W : Tab Nat) : Joint where
  one := fun i => strict i fun i => O.get (2^193-1) 19 i
  oct := fun a => strict a fun a => E.get (2^312-1) 19 a
  row := fun b => strict b fun b => W.get (2^212-1) 19 b

/-- The guards change no value. -/
theorem load_eq (O E W : Tab Nat) :
    load O E W = ⟨O.get (2^193-1) 19,E.get (2^312-1) 19,W.get (2^212-1) 19⟩ := by
  simp only [load,strict_eq]

theorem reach : 520198 ≤ 2^19 ∧ 392348 ≤ 2^19 := by decide

/-- An absent source word names block 4194303 in each of its lanes. -/
theorem absent_blocks : field (2^193-1) 0 = 4194303 ∧
    (∀ r, r < 8 → field (2^312-1) r = 4194303) ∧ ¬ (4194303 : Nat) < 392348 := by
  decide +kernel

/-- A block outside the range stops the lane before any test on the row. -/
theorem lane_outside {J : Joint} {i b m : Nat} {f : Test} (hb : 392348 ≤ b) :
    lane J i b m f = none := by
  have h : Nat.blt b 392348 = false := by
    rw [Bool.eq_false_iff,ne_eq,Nat.blt_eq]
    omega
  rw [lane,strict_eq,h,Bool.false_and]
  rfl

end Graph.Binding.KeyPack
