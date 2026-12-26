import Growth1324.Upper.Check.Payments.Sites.FeatureBasis
import Growth1324.Upper.Data.Keys.WalkStates
import Growth1324.Upper.Data.Payments.Walks.Part000
import Growth1324.Upper.Data.Payments.Walks.Part001

/-! The three real banks: ranks and records of all 23714 states, walks of all 16796 sites. -/
namespace PaySites

noncomputable def walks : Route.Bank :=
  .fork 95 (.fork 31 PayInputs.walks0 (.fork 63 PayInputs.walks1 PayInputs.walks2))
    (.fork 127 PayInputs.walks3 PayInputs.walks4)

noncomputable def bank : Raw := ⟨PayInputs.ranks,PayInputs.nodes,walks⟩

end PaySites
