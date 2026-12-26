module

public import Growth1324.Lower.Analytic.Turn.Leaf.LeafAssembly

/-! # Downstream verification at 12 decimal places -/
@[expose] public section
namespace Domino.Motif.Eight.LeafTop
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

/-- Untrusted inputs, in value, last, tree and pair order. -/
def prior12 : Prior 12 :=
  ⟨⟨⟨345519212378,345519212436,true⟩,
    ⟨91794386289,91794386319,true⟩,
    ⟨-35814264502,-35814264487,true⟩,
    ⟨47079048403,47079048428,true⟩,
    ⟨-9117123762,-9117123753,true⟩,
    O⟩,
   ⟨⟨396028233308,396028233389,true⟩,
    ⟨102711546330,102711546366,true⟩,
    ⟨-39799935674,-39799935653,true⟩,
    ⟨51798378977,51798379005,true⟩,
    ⟨-9978597797,-9978597786,true⟩,
    O⟩,
   ⟨⟨417353434895,417353434987,true⟩,
    ⟨107320834618,107320834658,true⟩,
    ⟨-41785988469,-41785988444,true⟩,
    ⟨53790907717,53790907747,true⟩,
    ⟨-10407868764,-10407868751,true⟩,
    O⟩,
   ⟨⟨446537254238,446537254342,true⟩,
    ⟨113628706371,113628706413,true⟩,
    ⟨-43785606846,-43785606819,true⟩,
    ⟨56517709551,56517709582,true⟩,
    ⟨-10840071832,-10840071819,true⟩,
    O⟩⟩

def baseRow12 : Base 12 :=
  ⟨⟨⟨451102173789,451102173793,true⟩,
    O,
    ⟨177079160328,177079160329,true⟩,
    O,
    O,
    O⟩,
   ⟨⟨1437318660985,1437318661016,true⟩,
    ⟨24178930465,24178930477,true⟩,
    ⟨210195118820,210195118841,true⟩,
    ⟨12400769630,12400769639,true⟩,
    ⟨2225458761,2225458771,true⟩,
    ⟨80446879851,80446879865,true⟩⟩,
   ⟨⟨643981960026,643981960058,true⟩,
    ⟨3029230223,3029230226,true⟩,
    ⟨293475900765,293475900802,true⟩,
    ⟨1527668705,1527668708,true⟩,
    ⟨1660876635,1660876639,true⟩,
    ⟨52515445678,52515445720,true⟩⟩⟩

def rateRow12 : Rates 12 :=
  ⟨⟨765100000000,765100000000,true⟩,
   ⟨710392291810,710392291811,true⟩,
   ⟨82499917412,82499917413,true⟩,
   ⟨⟨40478812175,40478812176,true⟩,
    ⟨17469191875,17469191876,true⟩,
    O,
    O,
    O,
    O⟩,
   ⟨⟨22630647443,22630647445,true⟩,
    ⟨7809693080,7809693081,true⟩,
    O,
    O,
    O,
    O⟩⟩

def topRow12 : J 12 :=
  ⟨⟨24248345103,24248345110,true⟩,
    ⟨9739077190,9739077196,true⟩,
    ⟨6544501566,6544501575,true⟩,
    ⟨252665889,252665893,true⟩,
    ⟨2635041791,2635041801,true⟩,
    ⟨-2133249103,-2133249092,true⟩⟩

theorem validInputs12 :
    valid prior12.value = true ∧ valid prior12.last = true ∧
    valid prior12.tree = true ∧ valid prior12.pair = true := by
  decide +kernel

theorem baseExact12 : base row12 solve12 prior12 = baseRow12 := by
  decide +kernel

theorem rateExact12 : rates row12 = rateRow12 := by
  decide +kernel

theorem crownExact12 :
    crown row12 solve12 rows12 prior12 rateRow12 baseRow12 = topRow12 := by
  decide +kernel

theorem finishExact12 :
    finishJet row12 solve12 rateRow12 baseRow12 topRow12 = Readout.jet12 := by
  decide +kernel

theorem int12 : assemble row12 solve12 rows12 prior12 = Readout.jet12 := by
  simp only [assemble, rateExact12, baseExact12, crownExact12, finishExact12]

end Domino.Motif.Eight.LeafTop
