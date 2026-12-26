module
public import Growth1324.Upper.Codec.Routing
meta import Growth1324.Shared.TableCommands

/-! The stored walks of sites 4096 to 16795, one file for each window. The last file has four
chunks, and its last 100 records are empty. -/

@[expose] public section
namespace PayInputs

noncomputable def walks1 : Route.Bank :=
  rawBank% "raw/pay/walks1.bin" 1 1408 32 0 32 Route.Bank.fork Route.Bank.slot
noncomputable def walks2 : Route.Bank :=
  rawBank% "raw/pay/walks2.bin" 1 1408 32 0 32 Route.Bank.fork Route.Bank.slot
noncomputable def walks3 : Route.Bank :=
  rawBank% "raw/pay/walks3.bin" 1 1408 32 0 32 Route.Bank.fork Route.Bank.slot
noncomputable def walks4 : Route.Bank :=
  rawBank% "raw/pay/walks4.bin" 1 1408 4 0 4 Route.Bank.fork Route.Bank.slot

end PayInputs
