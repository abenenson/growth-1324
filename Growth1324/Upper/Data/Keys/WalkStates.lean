module
public import Growth1324.Upper.Codec.Routing
meta import Growth1324.Shared.TableCommands

/-! The two state tables of the walks, from checked bytes. `ranks` holds the rank plus one of each
state number in chunks of 1024 fields of 16 bits. `nodes` holds the eleven numbers of each rank in
chunks of 128 records of 88 bytes. A number or rank without a record reads as 0. -/

@[expose] public section
namespace PayInputs

noncomputable def ranks : Route.Bank :=
  rawBank% "raw/pay/ranks.bin" 1 256 150 0 150 Route.Bank.fork Route.Bank.slot
noncomputable def nodes : Route.Bank :=
  rawBank% "raw/pay/nodes.bin" 1 1408 186 0 186 Route.Bank.fork Route.Bank.slot

end PayInputs
