import Growth1324.Upper.Data.Sites.Coarse.Direct.Part000
import Growth1324.Upper.Data.Sites.Coarse.Plan.Mask
import Growth1324.Upper.Data.Sites.Coarse.Plan.Offsets
import Growth1324.Upper.Data.Sites.Coarse.Plan.Root
import Growth1324.Upper.Data.Sites.Coarse.Plan.Zero
import Growth1324.Upper.Data.Sites.Fine.Direct.Part000
import Growth1324.Upper.Data.Sites.Fine.Plan.Mask
import Growth1324.Upper.Data.Sites.Fine.Plan.Offsets
import Growth1324.Upper.Data.Sites.Fine.Plan.Root
import Growth1324.Upper.Data.Sites.Fine.Plan.Zero
import Growth1324.Upper.Check.Production.TableReaders

/-! The shared direct products and plan constants of both tiers under short names. No copy is made. -/
namespace PacketFields

export Growth1324.Upper.Data.Sites.Coarse.Plan.Mask (coarseMask)
export Growth1324.Upper.Data.Sites.Coarse.Plan.Offsets (coarseOffsets)
export Growth1324.Upper.Data.Sites.Coarse.Plan.Root (coarseRoot)
export Growth1324.Upper.Data.Sites.Coarse.Plan.Zero (coarseZero)
export Growth1324.Upper.Data.Sites.Fine.Plan.Mask (fineMask)
export Growth1324.Upper.Data.Sites.Fine.Plan.Offsets (fineOffsets)
export Growth1324.Upper.Data.Sites.Fine.Plan.Root (fineRoot)
export Growth1324.Upper.Data.Sites.Fine.Plan.Zero (fineZero)

noncomputable def coarseDirect : TableCodec.Bank :=
  ⟨128,65536,7360,2^127,0,.leaf Growth1324.Upper.Data.Sites.Coarse.Direct.coarseDirectPart0⟩

noncomputable def fineDirect : TableCodec.Bank :=
  ⟨128,65536,27840,2^127,0,.leaf Growth1324.Upper.Data.Sites.Fine.Direct.fineDirectPart0⟩

end PacketFields
