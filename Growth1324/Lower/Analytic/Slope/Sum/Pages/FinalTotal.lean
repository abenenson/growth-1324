module

public import Growth1324.Lower.Analytic.Slope.Sum.Half.FromMixedChunks

/-! # The final test on the total of all 6,860 chunks

This module alone does not say that the total is the sum of the pages. -/
@[expose] public section
namespace Domino.Motif.Bind
open Finset Eight Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial Eight.Arith
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def slopeTotal : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 496977256344544744)),(.ofNat (nat_lit 496977256363752393)),true⟩,⟨(.ofNat (nat_lit 317500743099423470)),(.ofNat (nat_lit 317500743118631106)),true⟩,⟨(.ofNat (nat_lit 12329297576521876673)),(.ofNat (nat_lit 12329297576541084300)),true⟩,⟨(.ofNat (nat_lit 4467512540981406684)),(.ofNat (nat_lit 4467512541000614335)),true⟩,⟨(.ofNat (nat_lit 959660679379177167)),(.ofNat (nat_lit 959660679398384761)),true⟩,⟨(.ofNat (nat_lit 1650203258267220708)),(.ofNat (nat_lit 1650203258286428328)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 9606699)),(.ofNat (nat_lit 9606700)),true⟩,⟨(.negSucc (nat_lit 9606699)),(.ofNat (nat_lit 9606700)),true⟩,⟨(.ofNat (nat_lit 41505509887319698048)),(.ofNat (nat_lit 41505509921669771987)),true⟩,⟨(.ofNat (nat_lit 15866194365612779221)),(.ofNat (nat_lit 15866194383034259416)),true⟩,⟨(.ofNat (nat_lit 3556500247057714476)),(.ofNat (nat_lit 3556500251967548195)),true⟩,⟨(.ofNat (nat_lit 6087217400536832862)),(.ofNat (nat_lit 6087217408095006750)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 24805776609965659)),(.ofNat (nat_lit 24805776629172607)),true⟩,⟨(.ofNat (nat_lit 20506683365072498)),(.ofNat (nat_lit 20506683384279448)),true⟩,⟨(.ofNat (nat_lit 497427158770267457)),(.ofNat (nat_lit 497427158789474390)),true⟩,⟨(.ofNat (nat_lit 192948974894737114)),(.ofNat (nat_lit 192948974913944035)),true⟩,⟨(.ofNat (nat_lit 45541490031108769)),(.ofNat (nat_lit 45541490050315745)),true⟩,⟨(.ofNat (nat_lit 73247914324535762)),(.ofNat (nat_lit 73247914343742694)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 9606698)),(.ofNat (nat_lit 9606699)),true⟩,⟨(.negSucc (nat_lit 9606698)),(.ofNat (nat_lit 9606699)),true⟩,⟨(.ofNat (nat_lit 2578296953366011119)),(.ofNat (nat_lit 2578296955349414689)),true⟩,⟨(.ofNat (nat_lit 864269302465221467)),(.ofNat (nat_lit 864269303142659897)),true⟩,⟨(.ofNat (nat_lit 182586673626051834)),(.ofNat (nat_lit 182586673804099268)),true⟩,⟨(.ofNat (nat_lit 290251587712781577)),(.ofNat (nat_lit 290251587975578081)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 109193295576198723057825)),(.ofNat (nat_lit 109193295576198724690961)),true⟩⟩

theorem slope_accepted :
    passes (tested (totalBox slopeTotal.mass) (closeWide slopeTotal) lineCells headCell) = true := by decide +kernel

end Domino.Motif.Bind
