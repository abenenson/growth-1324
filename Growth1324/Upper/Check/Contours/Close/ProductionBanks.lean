import Growth1324.Upper.Data.Sites.Features
import Growth1324.Upper.Data.Sites.Fine.CloseTables
import Growth1324.Upper.Data.Sites.Coarse.CloseTables
import Growth1324.Upper.Check.Contours.Close.CloseChecks

/-! The production banks over the raw literals, and the packed constants of both tiers. -/
namespace Tables
open CloseRule

noncomputable def phi : TableCodec.Bank :=
  ⟨44,190650,436696,0,2,.node (.node (.leaf phiPart0) (.leaf phiPart1)) (.node (.leaf phiPart2) (.leaf 0))⟩

noncomputable def fineClose : TableCodec.Bank :=
  ⟨128,65536,27840,170141183460469231731687303715884105728,0,.leaf fineClosePart0⟩

noncomputable def fineUp : TableCodec.Bank :=
  ⟨64,131072,56,9223372036854775808,0,.leaf fineUpPart0⟩

/-- The column of a feature that no lane reads. -/
noncomputable def fineFlat : ℕ := 2^127*fineRep

noncomputable def fineCols : List ℕ :=
  [fineCol0,fineCol1,fineCol2,fineCol3,fineCol4,fineCol5,
   fineCol6,fineCol7,fineCol8,fineCol9,fineCol10,fineCol11,
   fineCol12,fineCol13,fineCol14,fineCol15,fineCol16,fineCol17,
   fineCol18,fineCol19,fineCol20,fineCol21,fineCol22,fineFlat,
   fineCol24,fineCol25]

noncomputable def fineKit : Kit := Kit.of fineCols fineFix fineRep

noncomputable def coarseClose : TableCodec.Bank :=
  ⟨128,65536,7360,170141183460469231731687303715884105728,0,.leaf coarseClosePart0⟩

noncomputable def coarseUp : TableCodec.Bank :=
  ⟨64,131072,56,9223372036854775808,0,.leaf coarseUpPart0⟩

/-- The column of a feature that no lane reads. -/
noncomputable def coarseFlat : ℕ := 2^127*coarseRep

noncomputable def coarseCols : List ℕ :=
  [coarseCol0,coarseCol1,coarseCol2,coarseCol3,coarseCol4,coarseCol5,
   coarseCol6,coarseCol7,coarseCol8,coarseCol9,coarseFlat,coarseFlat,
   coarseFlat,coarseFlat,coarseFlat,coarseFlat,coarseFlat,coarseFlat,
   coarseFlat,coarseFlat,coarseFlat,coarseCol21,coarseFlat,coarseFlat,
   coarseFlat,coarseCol25]

noncomputable def coarseKit : Kit := Kit.of coarseCols coarseFix coarseRep

end Tables
