import Growth1324.Upper.Check.Production.Join.PacketTables

/-! What the payment and the free-gap columns read from the one packet: rows, features and walks, with
no premise and no evaluation. -/

namespace RealTables
open PacketJoin (input cache real)

/-- The row of site `i` in the cache is the row of the shared feature bank. -/
theorem row_at (i : Fin 16796) : PayTab.rowAt (input (real Y)) (cache (real Y)) i =
    TableCodec.natRow _root_.Tables.phi 26 i.val :=
  of_decide_eq_true (PacketJoin.raw_row (real Y) i)

/-- Entry `j` of that row. -/
theorem value_at (i : Fin 16796) (j : Fin 26) :
    PayTab.value (input (real Y)) (cache (real Y)) i j = _root_.Tables.phi.nat (26*i.val+j.val) := by
  unfold PayTab.value
  rw [row_at]
  unfold TableCodec.natRow
  rw [List.getElem?_map,List.getElem?_range j.isLt]
  rfl

/-- The signed feature. -/
theorem signed_at (i : Fin 16796) (j : Fin 26) :
    PayTab.signed (input (real Y)) (cache (real Y)) i j =
      TableCodec.phi _root_.Tables.phi i.val j.val :=
  congrArg (fun n : ℕ => (n : ℤ) - 2^42) (value_at i j)

/-- **The walk of site `i` in the cache is the stored walk** of `Growth1324.Upper.Data.Payments.Columns.Gap`. -/
theorem walk_at (i : Fin 16796) :
    PayTab.walkAt (input (real Y)) (cache (real Y)) i = GapReal.path i := rfl

theorem columns_eq : (real Y).columns = PayOrig.columns := rfl

end RealTables
