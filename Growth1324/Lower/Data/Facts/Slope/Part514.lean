module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Places 51400 to 51407

Chunks 5140 to 5140 of `mixedCut`. -/
@[expose] public section
namespace Domino.Motif.Bind.Page514
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000

noncomputable def cells5140 : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 780399076)),(.ofNat (nat_lit 780401637)),true⟩,
      ⟨(.ofNat (nat_lit 2450141523)),(.ofNat (nat_lit 2450144084)),true⟩,
      ⟨(.ofNat (nat_lit 338167095453488)),(.ofNat (nat_lit 338167095456050)),true⟩,
      ⟨(.ofNat (nat_lit 117587796894038)),(.ofNat (nat_lit 117587796896599)),true⟩,
      ⟨(.ofNat (nat_lit 25263641175826)),(.ofNat (nat_lit 25263641178387)),true⟩,
      ⟨(.ofNat (nat_lit 42393749150522)),(.ofNat (nat_lit 42393749153083)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,
      ⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,
      ⟨(.ofNat (nat_lit 6875548224710918)),(.ofNat (nat_lit 6875548231129384)),true⟩,
      ⟨(.ofNat (nat_lit 2394350525296797)),(.ofNat (nat_lit 2394350527655230)),true⟩,
      ⟨(.ofNat (nat_lit 513832849549179)),(.ofNat (nat_lit 513832850083443)),true⟩,
      ⟨(.ofNat (nat_lit 858701452906861)),(.ofNat (nat_lit 858701453774860)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 171172587)),(.ofNat (nat_lit 171175149)),true⟩,
      ⟨(.ofNat (nat_lit 442798151)),(.ofNat (nat_lit 442800712)),true⟩,
      ⟨(.ofNat (nat_lit 8396199286616)),(.ofNat (nat_lit 8396199289177)),true⟩,
      ⟨(.ofNat (nat_lit 2532072242808)),(.ofNat (nat_lit 2532072245369)),true⟩,
      ⟨(.ofNat (nat_lit 587615109012)),(.ofNat (nat_lit 587615111573)),true⟩,
      ⟨(.ofNat (nat_lit 768134500779)),(.ofNat (nat_lit 768134503340)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,
      ⟨(.negSucc (nat_lit 1280)),(.ofNat (nat_lit 1281)),true⟩,
      ⟨(.ofNat (nat_lit 129063703168601)),(.ofNat (nat_lit 129063703379069)),true⟩,
      ⟨(.ofNat (nat_lit 36425334851899)),(.ofNat (nat_lit 36425334911195)),true⟩,
      ⟨(.ofNat (nat_lit 7881122945341)),(.ofNat (nat_lit 7881122959749)),true⟩,
      ⟨(.ofNat (nat_lit 10301128886154)),(.ofNat (nat_lit 10301128904199)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 6175399062016317551)),(.ofNat (nat_lit 6175399062016317768)),true⟩⟩

theorem sums5140 : chunkAt [(nat_lit 51400),(nat_lit 51401),(nat_lit 51402),(nat_lit 51403),(nat_lit 51404),(nat_lit 51405),(nat_lit 51406),(nat_lit 51407)] cells5140 = true := by decide +kernel

end Domino.Motif.Bind.Page514
