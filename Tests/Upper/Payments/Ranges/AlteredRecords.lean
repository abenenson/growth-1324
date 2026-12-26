import Growth1324.Upper.Check.Payments.Ranges.Slots.TierConstants

/-! Altered records for the refusal tests. The helpers take arbitrary packed words. -/
namespace PriceSlots
open Word22 CloseRule

/-- Add one at the start of 128-bit field `f`, with possible carry. -/
def bump (Z f : ℕ) : ℕ := Z + 2^(128*f)

/-- Replace piece `a` of width `w` by `v` when `v < 2^w`. -/
def replaced (w a v Z : ℕ) : ℕ := Z - (cut Z w a <<< (w*a)) + (v <<< (w*a))

/-- Pieces `a` and `b` of width `w` exchanged. -/
def exchanged (w a b Z : ℕ) : ℕ :=
  strict (cut Z w a) fun x => strict (cut Z w b) fun y => replaced w b x (replaced w a y Z)

/-- For `q < 26`, feature `q` of the first site. -/
noncomputable def firstX (q : ℕ) : ℕ := (Tables.phiPart0 >>> (44*q)) % 2^44

end PriceSlots
