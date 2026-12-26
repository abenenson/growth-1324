module

public import Growth1324.Lower.Data.Sites.Labels.Table
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part000
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part001
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part002
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part003
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part004
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part005
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part006
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part007
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part008
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part009
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part010
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part011
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part012
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part013
public import Growth1324.Lower.Data.Facts.Sites.Floors.Part014

/-! # The floor tests at every nonempty place -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data

/-- **Every nonempty label passes the floor test, at all eighty sites at once.** -/
theorem floors_ok (p : ℕ) (pos : 0 < p) (hp : p < 60000) : floorAt (read sites) p = true := by
  rcases Nat.lt_or_ge p 4096 with h|h0
  · exact (floorP_part (part0 p h)).trans (floors0 p pos h)
  rcases Nat.lt_or_ge p 8192 with h|h1
  · exact (floorP_part (part1 p h0 h)).trans (floors1 p h0 h)
  rcases Nat.lt_or_ge p 12288 with h|h2
  · exact (floorP_part (part2 p h1 h)).trans (floors2 p h1 h)
  rcases Nat.lt_or_ge p 16384 with h|h3
  · exact (floorP_part (part3 p h2 h)).trans (floors3 p h2 h)
  rcases Nat.lt_or_ge p 20480 with h|h4
  · exact (floorP_part (part4 p h3 h)).trans (floors4 p h3 h)
  rcases Nat.lt_or_ge p 24576 with h|h5
  · exact (floorP_part (part5 p h4 h)).trans (floors5 p h4 h)
  rcases Nat.lt_or_ge p 28672 with h|h6
  · exact (floorP_part (part6 p h5 h)).trans (floors6 p h5 h)
  rcases Nat.lt_or_ge p 32768 with h|h7
  · exact (floorP_part (part7 p h6 h)).trans (floors7 p h6 h)
  rcases Nat.lt_or_ge p 36864 with h|h8
  · exact (floorP_part (part8 p h7 h)).trans (floors8 p h7 h)
  rcases Nat.lt_or_ge p 40960 with h|h9
  · exact (floorP_part (part9 p h8 h)).trans (floors9 p h8 h)
  rcases Nat.lt_or_ge p 45056 with h|h10
  · exact (floorP_part (part10 p h9 h)).trans (floors10 p h9 h)
  rcases Nat.lt_or_ge p 49152 with h|h11
  · exact (floorP_part (part11 p h10 h)).trans (floors11 p h10 h)
  rcases Nat.lt_or_ge p 53248 with h|h12
  · exact (floorP_part (part12 p h11 h)).trans (floors12 p h11 h)
  rcases Nat.lt_or_ge p 57344 with h|h13
  · exact (floorP_part (part13 p h12 h)).trans (floors13 p h12 h)
  exact (floorP_part (part14 p h13)).trans (floors14 p h13 hp)

end Domino.Motif.Bind.Rule.Lanes.Data
