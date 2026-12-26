import Growth1324.Upper.Check.Payments.Codes.FromSharedTables
import Growth1324.Upper.Check.Contours.Production.StateSide

/-! The codes in the common packet `real (fill Y)`.

`Placed Y` lists the tables that `Y` itself has to hold. The coefficient file and the prices
are not in the list: `real` and `fill` supply them. -/

namespace PayCodes

/-- The tables that `Y` itself has to hold. -/
structure Placed (Y : PacketJoin.Tables) : Prop where
  one : ∀ i, J7.one.get 0 19 i = 0 ∨ J7.one.get 0 19 i = Y.one.get (2^193-1) 19 i
  edge : Y.files.edge = Growth1324.Upper.Data.Decode.Edges.file
  start : Y.files.start = Growth1324.Upper.Data.Decode.OutputStarts.file
  out : Y.files.out = Growth1324.Upper.Data.Decode.Outputs.file
  label : Y.files.label = Growth1324.Upper.Data.Decode.Labels.file
  tags : Y.tags = J7.tags
  gauge : Y.freeGauge = J7.freeGauge
  columns : Y.columns = PayOrig.columns

variable {Y : PacketJoin.Tables}

/-- The key words may be given as one equation. -/
theorem one_of_eq (e : Y.one = J7.one) (i : ℕ) :
    J7.one.get 0 19 i = 0 ∨ J7.one.get 0 19 i = Y.one.get (2^193-1) 19 i := by
  rw [e,Base.get_here 0 (2^193-1)]
  split
  · exact .inr rfl
  · exact .inl rfl

/-- A difference of two free numbers. With numerals the compiler would count down. -/
theorem cast_sub (a b : ℕ) : ((a-b : ℕ) : ℤ) = Int.ofNat (Nat.sub a b) := rfl

/-- The price of the walk tables is the price of the packed bank. -/
theorem price_eq (c : ℕ) : ((RealWalk.real.price c : ℕ) : ℤ) =
    Int.ofNat (Nat.sub (WalkTables.prices.nat c) (Nat.pow 2 63)) := by
  have e : RealWalk.real.price c = WalkTables.prices.nat c - 2^63 := rfl
  rw [e,cast_sub]
  exact congrArg (fun k => Int.ofNat (Nat.sub (WalkTables.prices.nat c) k))
    (rfl : (2:ℕ)^63 = Nat.pow 2 63)

theorem Placed.held (p : Placed Y) : Held (RealPacket.X Y) where
  one := p.one
  edge := p.edge
  start := p.start
  out := p.out
  label := p.label
  maps := rfl
  price i := by
    change RealPacket.priceTab.get 1 15 i.val = _
    rw [RealPacket.price_get,ite_eq_left (i.isLt.trans (by decide))]
    exact price_eq i.val
  tags := p.tags
  gauge := p.gauge
  columns := p.columns

/-- The packet `real Y` with no `fill`, for a `Y` that already names the price tree. -/
theorem Placed.held_real (p : Placed Y) (q : Y.price = RealPacket.priceTab) :
    Held (PacketJoin.real Y) where
  one := p.one
  edge := p.edge
  start := p.start
  out := p.out
  label := p.label
  maps := rfl
  price i := by
    change Y.price.get 1 15 i.val = _
    rw [q,RealPacket.price_get,ite_eq_left (i.isLt.trans (by decide))]
    exact price_eq i.val
  tags := p.tags
  gauge := p.gauge
  columns := p.columns

/-- **The codes from `a` up to `b` in the common packet.** -/
theorem slice (p : Placed Y) {a b : ℕ} (s : Span a b) (i : Fin 23714) (lo : a ≤ i.val)
    (hi : i.val < b) : PayOrig.run (RealPacket.X Y).columns
      (PacketJoin.labelWord (RealPacket.X Y)) (PacketJoin.bank (RealPacket.X Y)).graph
      (PacketJoin.book (RealPacket.X Y)) (PayShard.code i) = true :=
  in_packet p.held i (s i lo hi)

/-- **The field `runs`, filled in the list of checks of the common packet.** The other fields come
from `k`. -/
theorem checks {c : Bool → ℕ → TierWalk.Cursor} (p : Placed Y) (all : Span 0 23714)
    (k : PacketJoin.Checks (RealPacket.X Y) c) : PacketJoin.Checks (RealPacket.X Y) c :=
  { k with runs := runs p.held all }

/-- The same field at `real Y`. -/
theorem checks_real {c : Bool → ℕ → TierWalk.Cursor} (p : Placed Y)
    (q : Y.price = RealPacket.priceTab) (all : Span 0 23714)
    (k : PacketJoin.Checks (PacketJoin.real Y) c) : PacketJoin.Checks (PacketJoin.real Y) c :=
  { k with runs := runs (p.held_real q) all }

end PayCodes
