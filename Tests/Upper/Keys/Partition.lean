import Growth1324.Upper.Keys.Scan.RankTables
import Growth1324.Upper.Check.Keys.PackedPacket

/-! Hostile inputs for the partition, its counts, its cuts and the packet transport. -/
namespace Graph.Binding.KeyPack.Tile.Controls
open Word22

variable {S : Store} {a i m n r : Nat}

/-! ### Boundary ranks -/

/-- The last rank is bare, by the class positions. A plan of octets alone would miss it. -/
theorem last_bare : Bare 520197 := by
  have g := marked_good (d := 9) (c := 4861) (s := 0) (by decide) (by decide +kernel) (by decide)
  have b := g.bare 0 (by decide +kernel)
  have e : units + (total groupWidth 9 + 4861 * span 1 (10-9)) + total (layer 1) (0+1) + 0 =
      520197 := by decide +kernel
  rw [e] at b
  exact b

/-! The next three controls evaluate `unrank` itself, independently of the positions. -/

/-- An octet runs from 512468 to 512475. The next rank is bare. -/
theorem last_octet : Head 512468 ∧ digit 512475 = 7 ∧ Bare 512476 :=
  ⟨headB_iff.mp (by decide +kernel),by decide +kernel,bareB_iff.mp (by decide +kernel)⟩

/-- The first octet is 8 to 15. -/
theorem first_octet : Bare 7 ∧ Head 8 ∧ digit 15 = 7 ∧ Bare 16 :=
  ⟨bareB_iff.mp (by decide +kernel),headB_iff.mp (by decide +kernel),by decide +kernel,
    bareB_iff.mp (by decide +kernel)⟩

/-- The existing shard boundary `lo 2` lies inside an octet and moves down by three. -/
theorem mid_octet : lo 2 = 8130 ∧ digit 8130 = 3 ∧ snap 8130 = 8127 := by
  decide +kernel

/-! ### Plans -/

theorem blk_bare (h : Bare i) : blk S i = S.one i := by
  rw [blk,shape_unrank]
  exact congrArg (fun st => tagAt S st i) h

def void : Store := ⟨fun _ => 392348,fun _ => 0,fun _ => 0⟩

/-- Acceptance without the length test proves nothing: the empty plan accepts a store
that the key check rejects. -/
theorem short_plan : scan operands within void 0 [] = true ∧ check (tables void) ≠ true := by
  refine ⟨rfl,fun h => ?_⟩
  have lt := (check_words.mp h 520197 (by decide)).1
  rw [blk_bare last_bare] at lt
  exact absurd lt (Nat.lt_irrefl _)

/-- Dropping a nonempty run anywhere breaks the length. -/
theorem dropped_run {p q : List Run} {t : Run} (h : extent (p ++ t::q) = 520198)
    (pos : 0 < t.len) : extent (p++q) ≠ 520198 := by
  rw [extent_append,extent] at h
  rw [extent_append]
  omega

/-- So does an extra bare rank after the end. -/
theorem past_end : extent (canon ++ [⟨1,0⟩]) ≠ 520198 := by
  rw [extent_append,canon_extent]
  change 520198 + (1 + 8*0 + 0) ≠ 520198
  omega

/-- An octet placed at reserve one or later is refused. -/
theorem late_start (ha : a < 520198) (h : Head a) (h0 : 0 < r) (hr : r < 8) :
    octet operands within S (a+r) ≠ true := by
  intro g
  obtain ⟨_,_,_,_,_,_,lt⟩ := octet_keys ha h hr
  have t := digit_head ((octet_iff lt).mp g).1
  rw [octet_digit ha h hr] at t
  omega

/-- An octet placed on a bare rank is refused. -/
theorem bare_octet (hi : i < 520198) (h : Bare i) : octet operands within S i ≠ true :=
  fun g => bare_not_head h ((octet_iff hi).mp g).1

/-- One bare rank too many shifts every octet of the run, and the run is refused. -/
theorem shifted_run (g : Good a ⟨n,m⟩) (hm : 0 < m) (le : a + (n+1+8*m) ≤ 520198) :
    runOK operands within S a ⟨n+1,m⟩ ≠ true := by
  intro h
  have h0 : Head (a+n) := by
    rw [show a+n = a+n+8*0 by omega]
    exact g.head 0 hm
  have h1 : Head (a+n+1) := by
    rw [show a+n+1 = a+(n+1)+8*0 by omega]
    exact ((run_iff (r := ⟨n+1,m⟩) le).mp h).1 0 hm
  have d := octet_digit (by omega) h0 (show 1 < 8 by decide)
  rw [digit_head h1] at d
  exact absurd d (by decide)

/-! ### Counts -/

/-- The length identity does not determine the split. The count needs the plan. -/
theorem other_split : 30638 + 8*61195 = 520198 ∧ census bareB 0 520198 ≠ 30638 := by
  refine ⟨rfl,?_⟩
  rw [bare_count]
  decide

/-- Scan acceptance does not certify the count. A plan of single ranks is also complete. -/
theorem all_single :
    (scan operands within S 0 [⟨520198,0⟩] = true ↔ check (tables S) = true) ∧
      tally Run.ones [⟨520198,0⟩] ≠ 30630 := by
  have e : 0 + extent [(⟨520198,0⟩ : Run)] = 520198 := by simp [extent,Run.len]
  have st : Starts 0 [(⟨520198,0⟩ : Run)] := by
    rw [Starts]
    exact ⟨fun _ h => absurd h (Nat.not_lt_zero _),True.intro⟩
  constructor
  · rw [scan_iff (Nat.le_of_eq e),span_check,e]
    exact and_iff_right st
  · change 520198 + 0 ≠ 30630
    omega

/-! ### Cuts, on four bare ranks followed by one octet -/

/-- Cuts at 3, at 7 (inside the octet), at the end and past the end. -/
theorem cuts :
    cutAt 3 [⟨4,1⟩] = ([⟨3,0⟩],[⟨1,1⟩]) ∧
    cutAt 7 [⟨4,1⟩] = ([⟨4,0⟩],[⟨0,1⟩]) ∧
    cutAt 12 [⟨4,1⟩] = ([⟨4,1⟩],[]) ∧
    cutAt 99 [⟨4,1⟩] = ([⟨4,1⟩],[]) := ⟨rfl,rfl,rfl,rfl⟩

/-- Repeated, unsorted and oversized cuts still give a complete set. -/
theorem odd_cuts : (∀ x, x ∈ pieces [8130,8130,5,999999] 0 canon →
      scan operands within S x.1 x.2 = true) ↔ check (tables S) = true := shard_scan _

/-- The 127 interior boundaries of the existing shards, without an alignment requirement. -/
theorem old_cuts : (∀ x, x ∈ pieces keyCuts 0 canon →
      scan operands within S x.1 x.2 = true) ↔ check (tables S) = true := shard_scan _

end Graph.Binding.KeyPack.Tile.Controls

namespace GlobalCheck.TransportControls
open Graph.Binding Graph.Binding.KeyPack

/-- The agreement premise is needed. Removing the dictionary rejects every packet. -/
theorem no_blocks (s : Packet) : accept (swap s ⟨fun _ => none,s.d.rows⟩) ≠ true := by
  intro ok
  obtain ⟨c,_,_⟩ := Mask.split_checks (graph _ ok)
  have h := (all_blocks (global_sound c) (show 0 < 520198 by decide)).2.1
  change none = some _ at h
  exact Option.some_ne_none _ h.symm

/-- The graph row check also reads rows. Removing them rejects every packet. -/
theorem no_rows (s : Packet) : accept (swap s ⟨s.d.blocks,fun _ => none⟩) ≠ true := by
  intro ok
  obtain ⟨_,_,b⟩ := Mask.split_checks (graph _ ok)
  obtain ⟨_,_,_,_,row,hr,_⟩ :=
    Mask.block_specification (Mask.blocks_iff.mp b 0 (by decide))
  change none = some row at hr
  exact Option.some_ne_none _ hr.symm

/-- Entries outside the read ranges are irrelevant, so agreement asks nothing of them. -/
theorem outside (s : Packet) (v : Option ℕ) (w : Option (List ℤ)) :
    accept (swap s ⟨fun i => if i < 520198 then s.d.blocks i else v,
      fun c => if c < 392348 then s.d.rows c else w⟩) = accept s :=
  accept_swap s ⟨fun _ hi => (ite_eq_left hi).symm,fun _ hc => (ite_eq_left hc).symm⟩

end GlobalCheck.TransportControls
