import Growth1324.Upper.Check.Keys.Production.Starts.AllStarts
import Growth1324.Upper.Data.Keys.Bare.Table

/-! All bare key words, from the tree `J7.one` of 41 parts, and no octet and no row. -/
namespace PriceKey

noncomputable def seedJoint : Graph.Binding.KeyPack.Joint := thin J7.one (.leaf 0) (.leaf 0)

end PriceKey
