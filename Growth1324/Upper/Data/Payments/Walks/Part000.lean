module
public import Growth1324.Upper.Codec.Routing
meta import Growth1324.Shared.TableCommands

/-! The stored walks of sites 0 to 4095: 32 chunks of 128 records of 88 bytes, eleven pairs of
closing site and weight. -/

@[expose] public section
namespace PayInputs

noncomputable def walks0 : Route.Bank :=
  rawBank% "raw/pay/walks0.bin" 1 1408 32 0 32 Route.Bank.fork Route.Bank.slot

end PayInputs
