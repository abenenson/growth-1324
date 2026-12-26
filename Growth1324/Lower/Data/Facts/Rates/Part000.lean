module

public import Growth1324.Lower.Finite.Rates.FirstPart
public import Growth1324.Lower.Data.Rates.Part001
public import Growth1324.Lower.Data.Rates.Part002
public import Growth1324.Lower.Data.Rates.Part003
public import Growth1324.Lower.Data.Rates.Part004
public import Growth1324.Lower.Data.Rates.Part005
public import Growth1324.Lower.Data.Rates.Part006
public import Growth1324.Lower.Data.Rates.Part007
public import Growth1324.Lower.Data.Rates.Part008
public import Growth1324.Lower.Data.Rates.Part009
public import Growth1324.Lower.Data.Rates.Part010
public import Growth1324.Lower.Data.Rates.Part011
public import Growth1324.Lower.Data.Rates.Part012
public import Growth1324.Lower.Data.Rates.Part013
public import Growth1324.Lower.Data.Rates.Part014

/-! One function on the 3750 blocks. The first walk remains valid, since
promotion never takes a successful read to a later position. -/
set_option Elab.async false
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored

noncomputable def allBlocks (q : ℕ) : ℕ :=
  bif Nat.blt q 256 then part0 q else
    ([part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14].getD
      (q/256-1) fun _ ↦ 0) (q%256)

noncomputable def allData := read allBlocks

theorem pilot_agree {i : ℕ} (hi : i < 4096) : allData i = pilotData i := by
  have lt : i/16 < 256 := by omega
  simp only [allData,pilotData,read,Shard.force_eq,allBlocks,Nat.blt_eq.mpr lt,Bool.cond_true]

theorem rangeFirst : Places (Pass allData) 0 4096 := fun i l r ↦
  pass_extend (range0 i l r) fun _ le ↦ pilot_agree (lt_of_le_of_lt le r)

end Domino.Motif.Bind.Rule.Real.Stored
