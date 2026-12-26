import Growth1324.Upper.Check.Rows.Copies.Shared.TableReaders
import Growth1324.Upper.Check.Production.CoefficientFile

/-! Sizes of the coefficient file, read from the 43 chunks of the packet. -/
namespace SharedChecks
open SharedRead PacketJoin P9Leaf

/-- Records 0 to 41983 are below `2^50`: 41 whole chunks. -/
theorem chunks_small :
    each (fun q => force (mapsFile.chunk q) fun b => each (fun i => small (raw b i)) 1024) 41 =
      true := by decide +kernel

/-- Records 42136 to 42245, the copy norm, lie in chunk 41. -/
theorem copy_small :
    (force (mapsFile.chunk 41) fun b => each (fun i => small (raw b (Nat.add 152 i))) 110) =
      true := by decide +kernel

/-- Every record of the file is below `2^55`. -/
theorem all_wide :
    each (fun q => force (mapsFile.chunk q) fun b => each (fun i =>
      and (Nat.blt (Nat.sub mid (Nat.pow 2 55)) (raw b i))
        (Nat.blt (raw b i) (Nat.add mid (Nat.pow 2 55)))) 1024) 43 = true := by decide +kernel

end SharedChecks
