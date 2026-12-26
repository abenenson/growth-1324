import Growth1324.Upper.Check.Contours.Production.SharedFacts

/-! All 23714 prices are stored. A price without its mark reads as zero. The facts of a state cover its own
price, its parent's price and the expiry price when due. The block tests cover every code whether used or not. -/
namespace RealPacket

/-- The prices with codes `2048*b` to `2048*b+2047`, as far as they are in range. -/
noncomputable def priceBlock (b : ℕ) : Bool :=
  Word22.each (fun j => Word22.strict (2048*b+256*j) fun a =>
    Word22.each (fun i => Word22.strict (a+i) fun c =>
      Nat.ble 23714 c || Nat.blt 0 (RealWalk.real.price c)) 256) 8

theorem prices0 : priceBlock 0 = true := by decide +kernel
theorem prices1 : priceBlock 1 = true := by decide +kernel
theorem prices2 : priceBlock 2 = true := by decide +kernel
theorem prices3 : priceBlock 3 = true := by decide +kernel
theorem prices4 : priceBlock 4 = true := by decide +kernel
theorem prices5 : priceBlock 5 = true := by decide +kernel
theorem prices6 : priceBlock 6 = true := by decide +kernel
theorem prices7 : priceBlock 7 = true := by decide +kernel
theorem prices8 : priceBlock 8 = true := by decide +kernel
theorem prices9 : priceBlock 9 = true := by decide +kernel
theorem prices10 : priceBlock 10 = true := by decide +kernel
theorem prices11 : priceBlock 11 = true := by decide +kernel

theorem price_block (b : ℕ) (hb : b < 12) : priceBlock b = true := by
  match b, hb with
  | 0, _ => exact prices0
  | 1, _ => exact prices1
  | 2, _ => exact prices2
  | 3, _ => exact prices3
  | 4, _ => exact prices4
  | 5, _ => exact prices5
  | 6, _ => exact prices6
  | 7, _ => exact prices7
  | 8, _ => exact prices8
  | 9, _ => exact prices9
  | 10, _ => exact prices10
  | 11, _ => exact prices11
  | b+12, h => exact absurd h (by omega)

/-- **Every price is stored and positive.** -/
theorem price_stored {c : ℕ} (hc : c < 23714) : 0 < RealWalk.real.price c := by
  have h := price_block (c/2048) (by omega)
  rw [priceBlock] at h
  have a := Word22.each_iff.mp h (c%2048/256) (by omega)
  rw [Word22.strict_eq] at a
  have b := Word22.each_iff.mp a (c%256) (by omega)
  rw [Word22.strict_eq,show 2048*(c/2048)+256*(c%2048/256)+c%256 = c by omega,Bool.or_eq_true,
    Nat.ble_eq,Nat.blt_eq] at b
  omega

end RealPacket
