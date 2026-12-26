import Growth1324.Upper.Check.Rows.Tables.RangeCheck
import Tests.Support.Shared.Refuses

namespace SliceTests
open SliceGuard Folded.Order.Arithmetic Packed Signed Assembly Sharded GlobalCheck
open Graph.Binding.Mask

/-! Synthetic two-position controls. Both nearest and up use offset one
at shift one, so even equal offsets need not identify the modes. -/
def mixed : Source :=
  ⟨1,4,2,fun j => if j = 0 then -3 else 3,
    fun j => if j = 0 then .nearest else .up,2,45,34,17,17⟩

theorem shared :
    check mixed = true ∧ point (select mixed 0) .nearest (-3) = true ∧
    point (select mixed 1) .up 3 = true ∧ point (select mixed 1) .nearest 3 = false ∧
    point (select mixed 2) .up 3 = false ∧ point (select mixed 0) .nearest 3 = false := by
  decide

theorem signed_ties :
    result (select mixed 0) 1 = -1 ∧ result (select mixed 1) 1 = 2 ∧
    rd 1 .nearest (-3) = -1 ∧ rd 1 .nearest 3 = 2 ∧
    rd 1 .up (-3) = -1 ∧ rd 1 .up (-4) = -2 ∧ rd 1 .nearest (-1) = 0 := by
  decide

theorem signed_recovery :
    readOK (select mixed 0) 1 (-3) = true ∧ upOK (select mixed 1) 1 3 = true := by
  have a := (check_iff mixed).mp shared.1
  exact ⟨(nearest_iff ..).mpr ⟨a,shared.2.1⟩,(upward_iff ..).mpr ⟨a,shared.2.2.1⟩⟩

def aliasWord : Source := { mixed with modes := fun _ => .nearest }

theorem alias_valid :
    check aliasWord = true ∧ aliasWord.input = mixed.input ∧
    aliasWord.offsets = mixed.offsets ∧ aliasWord.mask = mixed.mask ∧
    point (select aliasWord 1) .up 3 = false := by
  decide

theorem alias_rejected : ¬ Uses (fun _ : Fin 1 => mixed) (select aliasWord 1) 1 := by
  rintro ⟨_,h⟩
  have bad := congrArg (fun w : Source => w.modes 1) h
  exact (by decide : Mode.up ≠ Mode.nearest) bad

def carried : Source := { mixed with fields := fun j => if j = 0 then 13 else 2 }

theorem same_integer :
    carried.input = pack carried.stride carried.count carried.fields ∧
      carried.input = mixed.input ∧ check carried = false := by
  decide

def tailCarry : Source :=
  { mixed with fields := fun j => if j = 0 then -3 else 11, input := 173 }

theorem bad_tail :
    tailCarry.input = pack tailCarry.stride tailCarry.count tailCarry.fields ∧
    point (select tailCarry 0) .nearest (-3) = true ∧
    fitsAll 4 2 (fun j => tailCarry.fields j + 4) = true ∧ check tailCarry = false := by
  decide

theorem negative_pre :
    check { mixed with fields := fun j => if j = 0 then -3 else -5, input := -83 } = false := by
  decide

theorem padding :
    check { mixed with input := 301 } = false ∧ check { mixed with biasWord := 290 } = false ∧
    check { mixed with mask := 273 } = false ∧ check { mixed with offsets := 273 } = false ∧
    check { mixed with count := 1 } = false ∧ check { mixed with stride := 1 } = false ∧
    check { mixed with shift := 0 } = false ∧ check { mixed with bias := 3 } = false := by
  decide

theorem zero_shift_control (x : ℤ) : rd 0 .nearest x = x ∧ rd 0 .up x = x :=
  ⟨zero_shift _ _,zero_shift _ _⟩

theorem strict_carry (w : Source) (j : ℕ) (hj : j < w.count)
    (bad : base w.stride ≤ adjusted w.shift w.bias w.modes w.fields j) : check w ≠ true := by
  intro h
  have post := ((check_iff _).mp h).2.2.2.2.2.2
  exact bad.not_gt (fits_of post j hj).2

theorem high_mask (w : Source) (bad : w.mask ≠ low w.stride w.count w.shift) :
    check w ≠ true := fun h => bad ((check_iff _).mp h).2.2.2.2.1

theorem wrong_shift {s : Slice} {i j : ℕ} (bad : i ≠ j) :
    source s i ≠ source s j := fun h => bad (congrArg Source.shift h)

theorem wrong_unselected {s r : Slice} {t j : ℕ} (bad : s.fields j ≠ r.fields j) :
    source s t ≠ source r t := fun h => bad (congrArg (fun w : Source => w.fields j) h)

theorem no_mixing {n : ℕ} (D : Tier n) (z : Reserve n) (a b : Fin D.m)
    (bad : source (D.S (D.idx a) z).sumWord 0 ≠ source (D.S (D.idx b) z).sumWord 0) :
    ¬ Aligned D := fun h => bad (congrArg Quartet.sum (h z a b))

theorem no_empty {n j : ℕ} (f : Fin n → Bool) (bad : n ≤ start j) :
    window f j ≠ true := fun h => bad.not_gt ((window_iff f).mp h).1

theorem partial_window {n j : ℕ} (f : Fin n → Bool) (lo : start j < n) (hi : n < start (j+1)) :
    window f j = true ↔ ∀ i : Fin n, start j ≤ i.val → f i = true := by
  rw [window_iff]
  unfold start at *
  exact ⟨fun h i _ => h.2 i (by omega),fun h => ⟨lo,fun i _ => h i (by omega)⟩⟩

theorem exact_tail {n j : ℕ} (f : Fin n → Bool) (eq : n = start (j+1)) :
    width n j = 4096 ∧ window f (j+1) ≠ true := by
  refine ⟨?_,no_empty f eq.le⟩
  unfold width start at *
  omega

theorem empty_words {n : ℕ} (D : Tier n) (z : Reserve n) (h : D.m = 0) :
    words D (BoundaryParts.rankRow n z) = true ↔ Two D.t (D.rows z) := by
  have bypass : SliceGuard.first D z = true := by
    unfold SliceGuard.first
    rw [dite_eq_right (by omega)]
  simp only [words,Equiv.symm_apply_apply,bypass,Bool.true_and,Bool.and_eq_true,check_iff,Two]

theorem zero_count :
    check { mixed with count := 0, input := 0, biasWord := 0, mask := 0, offsets := 0 } = true ∧
    point (select { mixed with count := 0 } 0) .nearest (-3) = false := by
  decide

theorem zero_sum :
    let w : Source := { mixed with shift := 0, bias := 4, biasWord := 68, mask := 0, offsets := 0 }
    check w = true ∧ result (select w 0) 0 = -3 ∧
      point (select w 0) .nearest (-3) = true ∧ point (select w 1) .nearest 3 = false := by
  decide

theorem one_entry {n : ℕ} {p : Fin n → Source} {i : Fin n} {r s : Slice} {t u : ℕ}
    (a : p i = source r t) (b : p i = source s u) :
    t = u ∧ r = select (source s u) r.lane := by
  have h := a.symm.trans b
  exact ⟨congrArg Source.shift h,(congrArg (fun w => select w r.lane) h)⟩

theorem wrong_tail_source {r s : Slice} {t : ℕ} (bad : r.modes r.count ≠ s.modes r.count) :
    source r t ≠ source s t :=
  fun h => bad (congrArg (fun w : Source => w.modes r.count) h)

theorem missing_last {n : ℕ} (pool : Fin n → Source) (i : Fin n) (last : i.val+1 = n)
    (bad : check (pool i) ≠ true) :
    window (poolTest pool) (BoundaryParts.count n - 1) ≠ true :=
  fun h => bad (((window_iff _).mp h).2 i (by unfold BoundaryParts.count; omega))

variable {x y : Input} {c c' : Hoist.Cache x} {cy : Hoist.Cache y}
  {t : Bool} {j : ℕ} {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem typed (ok : Local x c t .slots j) (_tier : Local x c (!t) .slots j)
    (_cache : Local x c' t .slots j) (_other : Local y cy t .slots j)
    (_next : Local x c t .slots (j+1)) (_row : Local x c t .rows j)
    (v : Valid (x.data.tiers t)) (_foreign : Valid (y.data.tiers t)) :
    BoundaryParts.Ticket x c t .slots j := by
  refuses exact ok
  refuses exact (ticket x c t _foreign .slots j).mp ok
  apply (ticket x c t v .slots j).mp
  refuses exact _tier
  refuses exact _cache
  refuses exact _other
  refuses exact _next
  refuses exact _row
  exact ok

theorem pool_typed {n u : ℕ} {D E : Tier n} {p q : Fin u → Source}
    (pass : Runs (poolTest p)) (links : Binding p D)
    (_wrong : Binding p E) (_table : Binding q D) : Valid D := by
  refuses exact fromPool pass _wrong
  refuses exact fromPool pass _table
  refuses exact pass
  exact fromPool pass links

theorem row_typed {n : ℕ} {D E : Tier n} (pass : Runs (words D)) (eq : Aligned D)
    (_wrong : Runs (words E)) (_other : Aligned E) : Valid D := by
  refuses exact (words_iff D eq).mp _wrong
  refuses exact (words_iff D _other).mp pass
  refuses exact pass
  exact (words_iff D eq).mp pass

theorem partial_point (i : Fin (BoundaryParts.size x t .slots))
    (bad : localTest x c t .slots i ≠ true) : ¬ Points x c t := by
  intro h
  have b := (ownership (j := i.val / 4096)).mpr ⟨i.isLt,rfl⟩
  exact bad ((local_iff.mp (h .slots _ (lt_of_le_of_lt b.1 i.isLt))).2 i rfl)

theorem consumer (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) (once : BoundaryParts.headers x c = true)
    (align : ∀ t, Aligned (x.data.tiers t))
    (tables : ∀ t j, start j < x.data.n*8 → sourceWindow (x.data.tiers t) j = true)
    (pts : ∀ t, Points x c t)
    (walks : ∀ t, TierWalk.Chain x t d.size cap 0 (TierWalk.startStack x t))
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Sharded.Complete x key 128) (masks : Sharded.Complete x mask 96)
    (rows : Sharded.Complete x block 96) (copies : Sharded.Complete x dest 96)
    (tags : Sharded.Complete x label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  have v (a : Bool) := (words_iff _ (align a)).mp ⟨tables a⟩
  apply SliceGuard.endpoint x c r pos h _ pay seed keys masks rows copies tags
  refuses exact ⟨once,fun _ => v false,pts,walks⟩
  refuses exact ⟨once,v,fun _ => pts true,walks⟩
  refuses exact ⟨once,v,pts,fun _ => walks true⟩
  exact ⟨once,v,pts,walks⟩

end SliceTests
