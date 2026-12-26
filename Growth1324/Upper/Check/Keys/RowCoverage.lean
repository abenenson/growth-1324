import Growth1324.Upper.Keys.Scan.JoinedScan
import Growth1324.Upper.Check.Keys.KeyAcceptance

/-! From owner counts to all 392348 rows.

The key check (`Graph.Binding.check`) visits every key. The graph row check (`Mask.blocksOK`) must
hold at every row, also at a row that no key uses. Each row word names one owner rank, and the scan
counts the ranks that own their row. Different owners have different rows. When the owners and a
short literal list of unused rows together number 392348, they are all the rows. The unused rows
keep the original graph row check. -/
namespace Graph.Binding.KeyPack
open Forest Word22
open Tile (Run extent census census_add census_range)

variable {J : Joint} {lab : Nat → Bool} {p : Mask.Plan} {a b i j N : Nat} {ys : List Nat}

/-! ### One row -/

/-- With linked masks, copied tags and bounded block numbers, the joined law gives the graph row check with `strict = false` at a valid key rank. -/
theorem row_ok (link : Linked p J) (cp : Copied J) (small : Small J.store) (hi : i < 520198)
    (h : JoinAt J p.labc i) :
    Mask.blockOK (tables J.store) p false (blk J.store i) = true := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  have w : WordAt J.store (rank (unrank i)) := by
    rw [eq]
    exact h.word
  have addr : Bv (tables J.store) (rank (unrank i)) = blk J.store i := congrArg (blk J.store) eq
  obtain ⟨⟨_,_,lt⟩,row,hr,len,ok⟩ := law_of_word small hk w
  rw [addr] at lt hr
  have get : fetchRow (tables J.store) (blk J.store i) = some row := by
    simp only [fetchRow,lt,hr,len,ite_true]
  have flag : p.coarse (blk J.store i) = (laneTag J (unrank i)).testBit 16 := by
    rw [link.coarse _ lt,h.copy]
  have need := (demand_iff link cp small hk h.word.2.1).mp h.need
  unfold Mask.blockOK
  rw [get]
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨?_,?_,?_⟩,List.all_eq_true.mpr fun z hz => ?_⟩
  · rw [link.use _ lt,h.copy]
    exact h.live
  · rw [link.use _ lt]
    exact Nat.mod_lt _ (by decide)
  · rw [link.usc _ lt]
    exact Nat.mod_lt _ (by decide)
  · obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hz
    obtain ⟨read,_⟩ := ok ⟨j,by omega⟩
    have e : row[j] = code (tables J.store) (stop (unrank i) j) :=
      Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans read)
    rw [e,Mask.slotOK,flag]
    exact Bool.and_eq_true_iff.mpr
      ⟨need ⟨j,by omega⟩,decide_eq_true fun h => absurd h Bool.false_ne_true⟩

/-! ### Counting -/

/-- A list without repetition that is as long as its range contains the whole range. -/
theorem fill {L : List Nat} (nd : L.Nodup) (sub : ∀ x, x ∈ L → x < N) (len : L.length = N)
    (hb : b < N) : b ∈ L := by
  by_contra no
  have nd' : (b::L).Nodup := List.nodup_cons.mpr ⟨no,nd⟩
  have sub' : (b::L) ⊆ List.range N := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact List.mem_range.mpr hb
    · exact List.mem_range.mpr (sub x h)
  have le := (nd'.subperm sub').length_le
  rw [List.length_cons,List.length_range,len] at le
  omega

/-- Strictly increasing from `a`. This is the only test that the literal list needs for
distinctness. -/
def rising : Nat → List Nat → Bool
  | _, [] => true
  | a, y::ys => Nat.ble a y && rising (y+1) ys

theorem rising_spec (h : rising a ys = true) : (∀ y, y ∈ ys → a ≤ y) ∧ ys.Nodup := by
  induction ys generalizing a with
  | nil => exact ⟨fun _ m => absurd m List.not_mem_nil,List.nodup_nil⟩
  | cons y ys ih =>
    rw [rising,Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨first,rest⟩ := h
    obtain ⟨up,nd⟩ := ih rest
    refine ⟨fun x hx => ?_,List.nodup_cons.mpr ⟨fun m => ?_,nd⟩⟩
    · rcases List.mem_cons.mp hx with rfl | m
      · exact first
      · have g := up x m
        omega
    · have g := up y m
      omega

/-- Two ranks that own the same row are equal: the row names one owner. -/
theorem owner_inj (hi : ownB J i = true) (hj : ownB J j = true)
    (e : blk J.store i = blk J.store j) : i = j := by
  have x : J.row (blk J.store i) >>> 193 = i := Nat.eq_of_beq_eq_true hi
  have y : J.row (blk J.store j) >>> 193 = j := Nat.eq_of_beq_eq_true hj
  rw [← x,e]
  exact y

def owners (J : Joint) (n : Nat) : List Nat := (List.range n).filter (ownB J)

theorem owners_length (n : Nat) : (owners J n).length = census (ownB J) 0 n := by
  rw [owners,← List.countP_eq_length_filter,census_range]

theorem mem_owners {n : Nat} : i ∈ owners J n ↔ i < n ∧ ownB J i = true := by
  rw [owners,List.mem_filter,List.mem_range]

/-- Every in-range row is listed or is the row of some rank below `n`. The proof uses
an exact count of distinct owner rows and disjoint listed rows. -/
theorem cover_rows {n : Nat} (small : ∀ i, i < n → blk J.store i < 392348)
    (up : rising 0 ys = true)
    (far : ∀ y, y ∈ ys → y < 392348 ∧ n ≤ J.row y >>> 193)
    (sum : census (ownB J) 0 n + ys.length = 392348) (hb : b < 392348) :
    b ∈ ys ∨ ∃ i, i < n ∧ blk J.store i = b := by
  have inj : ∀ x ∈ owners J n, ∀ y ∈ owners J n, blk J.store x = blk J.store y → x = y :=
    fun x hx y hy e => owner_inj (mem_owners.mp hx).2 (mem_owners.mp hy).2 e
  have nd : ((owners J n).map (blk J.store) ++ ys).Nodup := by
    refine List.nodup_append.mpr
      ⟨List.Nodup.map_on inj (List.nodup_range.filter _),(rising_spec up).2,?_⟩
    rintro x hx y hy rfl
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨lt,own⟩ := mem_owners.mp mi
    have eq : J.row (blk J.store i) >>> 193 = i := Nat.eq_of_beq_eq_true own
    have le := (far _ hy).2
    rw [eq] at le
    omega
  have sub : ∀ x, x ∈ (owners J n).map (blk J.store) ++ ys → x < 392348 := by
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp h
      exact small i (mem_owners.mp mi).1
    · exact (far x h).1
  have len : ((owners J n).map (blk J.store) ++ ys).length = 392348 := by
    rw [List.length_append,List.length_map,owners_length]
    exact sum
  rcases List.mem_append.mp (fill nd sub len hb) with h | h
  · obtain ⟨i,mi,e⟩ := List.mem_map.mp h
    exact .inr ⟨i,(mem_owners.mp mi).1,e⟩
  · exact .inl h

/-! ### Literal pieces

A production shard is `joinScan J lab a p = some c` for literal `a`, `p` and `c`. -/

def joinScan (J : Joint) (lab : Nat → Bool) (a : Nat) (p : List Run) : Option Nat :=
  planJ (operandsM grid.memo) (withinM grid.memo) J lab a p

theorem joinScan_eq (J : Joint) (lab : Nat → Bool) (a : Nat) (p : List Run) :
    joinScan J lab a p = planJ operands within J lab a p := by
  rw [joinScan,operandsM_eq grid_ok.memo_ok,withinM_eq grid_ok.memo_ok]

structure Piece where
  start : Nat
  plan : List Run
  own : Nat

/-- The pieces meet from `a` to `b`, and their owner counts add up to `N`. -/
def chainJ : Nat → List Piece → Nat → Nat → Bool
  | a, [], b, N => Nat.beq a b && Nat.beq N 0
  | a, x::xs, b, N => Nat.beq x.start a && (Nat.ble x.own N &&
      chainJ (a + extent x.plan) xs b (N - x.own))

theorem chainJ_sound {ps : List Piece} (h : chainJ a ps b N = true) (le : b ≤ 520198)
    (ok : ∀ x, x ∈ ps → joinScan J lab x.start x.plan = some x.own) :
    a ≤ b ∧ (∀ i, a ≤ i → i < b → JoinAt J lab i) ∧
      census (ownB J) 0 a + N = census (ownB J) 0 b := by
  induction ps generalizing a N with
  | nil =>
    rw [chainJ,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨Nat.le_refl _,fun i l u => absurd u (Nat.not_lt.mpr l),Nat.add_zero _⟩
  | cons x xs ih =>
    rw [chainJ,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
    obtain ⟨e,fit,h⟩ := h
    obtain ⟨up,rest,sum⟩ := ih h fun y hy => ok y (List.mem_cons_of_mem _ hy)
    have run := ok x List.mem_cons_self
    rw [joinScan_eq,e] at run
    obtain ⟨⟨_,first⟩,own⟩ := (planJ_iff (by omega) _).mp run
    have add := census_add (ownB J) 0 a (extent x.plan)
    rw [Nat.zero_add,← own] at add
    refine ⟨by omega,fun i l u => ?_,by omega⟩
    by_cases c : i < a + extent x.plan
    · exact first i l c
    · exact rest i (by omega) u

/-- A row that no key uses keeps the original graph row check, on the packed row. The owner field
must not name a rank. -/
def restOK (J : Joint) (p : Mask.Plan) (y : Nat) : Bool :=
  Nat.blt y 392348 && (Nat.ble 520198 (J.row y >>> 193) &&
    Mask.blockOK (packed J.store) p false y)

theorem joined_all (all : ∀ i, i < 520198 → JoinAt J lab i) :
    Small J.store ∧ Copied J ∧ check (tables J.store) = true :=
  ⟨fun i hi => (all i hi).word.1,fun i hi => (all i hi).copy,
    check_words.mpr fun i hi => (all i hi).word⟩

/-- The linked plan and joined receipts with the remaining row checks give the key check and the graph row check with `strict = false`. -/
theorem join_checks {ps : List Piece} (link : Linked p J)
    (meets : chainJ 0 ps 520198 N = true)
    (keys : ∀ x, x ∈ ps → joinScan J p.labc x.start x.plan = some x.own)
    (sum : N + ys.length = 392348) (up : rising 0 ys = true)
    (extra : ys.all (restOK J p) = true) :
    check (tables J.store) = true ∧ Mask.blocksOK (tables J.store) p false = true := by
  obtain ⟨_,at',own⟩ := chainJ_sound meets (Nat.le_refl _) keys
  have all : ∀ i, i < 520198 → JoinAt J p.labc i := fun i hi => at' i (Nat.zero_le _) hi
  obtain ⟨small,cp,graph⟩ := joined_all all
  have zero : census (ownB J) 0 0 = 0 := rfl
  rw [zero,Nat.zero_add] at own
  have spare (y : Nat) (hy : y ∈ ys) : (y < 392348 ∧ 520198 ≤ J.row y >>> 193) ∧
      Mask.blockOK (tables J.store) p false y = true := by
    have h := List.all_eq_true.mp extra y hy
    rw [restOK,Bool.and_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,packed_eq] at h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  refine ⟨graph,Mask.blocks_iff.mpr fun b hb => ?_⟩
  rcases cover_rows small up (fun y hy => (spare y hy).1) (by rw [← own]; exact sum) hb with
    h | ⟨i,hi,rfl⟩
  · exact (spare b h).2
  · exact row_ok link cp small hi (all i hi)

end Graph.Binding.KeyPack
