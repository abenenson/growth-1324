import Growth1324.Upper.Check.Contours.Production.Checkpoints.CoarseStep

/-! Pieces of the word walks, for both tiers. A piece starts at the cursor that the table gives for its
first state and ends at the cursor after its last one. -/
namespace RealPacket
open RealWalk

abbrev Piece (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool) (r i n : ℕ) : Prop :=
  hopW RealWalk.real f g n i (cutW RealWalk.real f r i) = some (cutW RealWalk.real f r (i+n))

variable {f : ℕ → ℕ → ℕ} {g : ℕ → ℕ → Bool} {r i m n j : ℕ}

theorem Piece.join (a : Piece f g r i m) (b : Piece f g r (i+m) n) : Piece f g r i (m+n) := by
  have b := b
  unfold Piece at b
  rw [Nat.add_assoc] at b
  exact hopW_add a b

/-- A window of 256 states from eight pieces. -/
theorem full (a : Piece f g r (256*j) 32) (b : Piece f g r (256*j+32) 32)
    (c : Piece f g r (256*j+64) 32) (d : Piece f g r (256*j+96) 32)
    (e : Piece f g r (256*j+128) 32) (u : Piece f g r (256*j+160) 32)
    (v : Piece f g r (256*j+192) 32) (w : Piece f g r (256*j+224) 32) :
    Piece f g r (256*j) 256 := by
  have x : Piece f g r (256*j) 64 := a.join b
  have x : Piece f g r (256*j) 96 := x.join c
  have x : Piece f g r (256*j) 128 := x.join d
  have x : Piece f g r (256*j) 160 := x.join e
  have x : Piece f g r (256*j) 192 := x.join u
  have x : Piece f g r (256*j) 224 := x.join v
  exact x.join w

/-- The last window has 162 states. -/
theorem final (a : Piece f g r (256*j) 32) (b : Piece f g r (256*j+32) 32)
    (c : Piece f g r (256*j+64) 32) (d : Piece f g r (256*j+96) 32)
    (e : Piece f g r (256*j+128) 34) : Piece f g r (256*j) 162 := by
  have x : Piece f g r (256*j) 64 := a.join b
  have x : Piece f g r (256*j) 96 := x.join c
  have x : Piece f g r (256*j) 128 := x.join d
  exact x.join e

end RealPacket
