import Growth1324.Upper.Check.Contours.Production.StateSide
import Growth1324.Upper.Check.Contours.Production.Chunks.SampleChunk

/-! The contour fields `path` and `pos` of `PacketJoin.Checks`, with contour chunk 25 as the sample.

The sample has no premise on the tables. `path_of` shows what else the field needs: the other 92
chunks. Its header is proved here. -/
namespace RealPacket
open Contour Folded.Order ContourParts RealWalk
open ContourBinding hiding N

variable (Y : PacketJoin.Tables)

/-- Field `pos`. -/
theorem pos : 0 < (X Y).cap := by
  change 0 < 256
  decide

theorem read_ten : RealWalk.read RealWalk.real 10 = enter start := by
  rw [RealWalk.read,origin.1,origin.2,st_site (by decide)]
  exact congrArg enter ((SiteIndex.zero _).mp (SiteIndex.rankUnrank _))

theorem slot_start : RealWalk.real.slot (addr []) = 11 ∧ 4 * qOf (RealWalk.real.node 10) < 3 * Packed.Q ∧
    priced (current []) 0 = true ∧ RealWalk.real.price 0 = ContourBinding.U := by decide +kernel

theorem first_weight : ((PacketJoin.input (X Y)).data.q (enter start)).val =
    qOf (RealWalk.real.node 10) := by
  rw [← read_ten]
  refine (loose Y).q 10 (by decide) ?_ slot_start.2.1
  rw [Own,read_ten]
  exact slot_start.1

/-- **One of the 93 chunks behind the field `path`:** contour chunk 25, states 6400 to 6655. The book,
the directory and the size bound are those of the field. No premise is left. -/
theorem slice25 : Slice (PacketJoin.bank (X Y)).book (PacketJoin.dir (X Y)) (X Y).cc 6400 256
    (cursor 6400) (cursor 6656) := by
  rw [dir_fill]
  refine slice_ok (loose Y) phi_small (by decide) (Nat.le_refl 256) (by decide) chunk25_walk fun j l r => ?_
  rw [first_weight Y]
  by_cases a : j < 6464
  · exact part_ok chunk25_a l (by omega)
  by_cases b : j < 6528
  · exact part_ok chunk25_b (by omega) (by omega)
  by_cases c : j < 6592
  · exact part_ok chunk25_c (by omega) (by omega)
  exact part_ok chunk25_d (by omega) (by omega)

/-- The header of the walk: the price of the empty word and the entry of the start. -/
theorem header_ok : header (PacketJoin.bank (X Y)).book (PacketJoin.dir (X Y)) = true := by
  rw [dir_fill,header,Bool.and_eq_true,decide_eq_true_eq,hit,decide_eq_true_eq]
  constructor
  · have e : (PacketJoin.bank (X Y)).book.H (suffix (enter start).val) =
        GlobalCheck.prices (PacketJoin.input (X Y)).data (current (enter start).val) :=
      on_stack _ (enter start)
    refine e.trans ?_
    rw [priced_ok (loose Y) (current_member (enter start)) slot_start.2.2.1]
    exact slot_start.2.2.2
  · have r : (RealWalk.dir RealWalk.real).rank (enter start) = 10 :=
      congrArg (· - 1) slot_start.1
    rw [r]
    exact ⟨by decide,read_ten⟩

/-- The slice of contour chunk `j`, between two cursors that are read from the table. -/
def ChunkAt (j n : ℕ) : Prop :=
  Slice (PacketJoin.bank (X Y)).book (PacketJoin.dir (X Y)) (X Y).cc (256*j) n
    (cursor (256*j)) (cursor (256*j+n))

theorem chunk25 : ChunkAt Y 25 256 := slice25 Y

/-- **The field `path` from its 93 chunks,** 92 of 256 states and one of 162. -/
theorem path_of (full : ∀ j, j < 92 → ChunkAt Y j 256) (last : ChunkAt Y 92 162) :
    Receipts (PacketJoin.bank (X Y)).book (X Y).tree (PacketJoin.dir (X Y)) (X Y).cc (X Y).ns := by
  refine ⟨header_ok Y,?_⟩
  have all : ∀ n j, j+n = 92 → Chain (PacketJoin.bank (X Y)).book (PacketJoin.dir (X Y)) (X Y).cc
      (256*j) (cursor (256*j)) (List.replicate n 256 ++ [162]) := by
    intro n
    induction n with
    | zero =>
      intro j e
      obtain rfl : j = 92 := e
      have stop : cursor (256*92+162) = [] := congrArg _ ends
      have l := last
      rw [ChunkAt,stop] at l
      exact .link l .done
    | succ n ih =>
      intro j e
      rw [List.replicate_succ,List.cons_append]
      refine .link (full j (by omega)) ?_
      rw [← Nat.mul_succ]
      exact ih (j+1) (by omega)
  have start := all 92 0 rfl
  change Chain _ _ _ 0 (beginTree realTree) (List.replicate 92 256 ++ [162])
  rw [begins]
  exact start

end RealPacket
