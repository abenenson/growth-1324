import Growth1324.Upper.Check.Contours.Production.Chunks.ContourWalk

/-! The contour ticket with weaker premises on the packet.

`RealWalk.Supplied` asks for the weight of every record. Here the packet has to agree with a record
on its weight when the directory finds it and the weight is in range, and on its gauge whenever found. Both conditions are tested for each
state of a chunk, so a packet that reads its weights through the directory needs no global test. -/
namespace RealPacket
open Contour Folded.Order ContourParts Word22 RealWalk
open ContourBinding hiding N
open TableCodec (Bank natRow)

variable (t : Table) (F : Bank)

/-- The directory finds state `i` at its own number. -/
def Own (i : ℕ) : Prop := t.slot (addr (read t i).val) = i+1

structure Loose (x : Sharded.Input) : Prop where
  q : ∀ i, i < N → Own t i → 4 * qOf (t.node i) < 3 * Packed.Q →
    (x.data.q (read t i)).val = qOf (t.node i)
  gauge : ∀ i, i < N → Own t i → x.data.gauge (read t i) = gOf (t.node i)
  h : ∀ c : Fin 23714, x.data.h (PayShard.code c) = t.price c.val
  features : ∀ r : Fin 16796, x.data.features (SiteIndex.unrank r) = natRow F 26 r.val

variable {t F} {x : Sharded.Input}

theorem priced_ok (S : Loose t F x) {w : Graph.Word} (hw : w ∈ Graph.codes) {c : ℕ}
    (h : priced w c = true) : GlobalCheck.prices x.data w = t.price c := by
  obtain ⟨d,rfl,n⟩ := code_number hw
  have e : c = d.val := (Nat.eq_of_beq_eq_true h).symm.trans n
  rw [GlobalCheck.prices,S.h,e,Int.toNat_natCast]

theorem due_ok (S : Loose t F x) (s : State) {e : ℕ} (h : due s.val e = true) :
    (oldest s.val).map (GlobalCheck.prices x.data) =
      if e = 0 then none else some (t.price (e-1)) := by
  unfold due at h
  cases o : oldest s.val with
  | none =>
    rw [o] at h
    rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]
    rfl
  | some w =>
    rw [o] at h
    obtain ⟨pos,p⟩ := Bool.and_eq_true_iff.mp h
    have pos : 0 < e := by simpa [Nat.blt_eq] using pos
    rw [ite_eq_right (by omega),Option.map_some,priced_ok S (oldest_member s o).1 p]

/-- The finish of an accepted state is found at its own number as well. -/
theorem own_down {q₀ i : ℕ} (a : Facts (F := F) t q₀ i) : Own t (finOf (t.node i)) := by
  rw [Own,a.down]
  exact a.below

/-- The stored literal is the literal that the packet prescribes. -/
theorem lit_eq (S : Loose t F x) {q₀ i : ℕ} (hi : i < N) (a : Facts (F := F) t q₀ i) :
    lit t F i = expected (GlobalCheck.book x.data) (read t i) := by
  rw [GlobalCheck.book,slim_literal]
  have q := S.q i hi a.here a.small
  have g := S.gauge i hi a.here
  have gc := S.gauge _ a.fin (own_down a)
  rw [a.down] at gc
  have hs := priced_ok S (current_member (read t i)) a.code
  have ho := due_ok S (read t i) a.due
  have row (j : ℕ) (hj : j < 16796) :
      x.data.features (SiteIndex.unrank ⟨j,hj⟩) = natRow F 26 j := S.features ⟨j,hj⟩
  have zero : Contour.finish (read t i) = start ↔ siteOf (t.node i) = 0 := by
    rw [a.closed,← SiteIndex.zero,SiteIndex.rankUnrank]
    exact Fin.ext_iff
  have close : (expected (GlobalCheck.raw x.data) (read t i)).close = (lit t F i).close := by
    change (if Contour.finish (read t i) = start then none else
      some (x.data.features (Contour.finish (read t i)))) = if siteOf (t.node i) = 0 then none else _
    simp only [zero]
    split
    · rfl
    rw [a.closed,row]
  have here : (expected (GlobalCheck.raw x.data) (read t i)).here = (lit t F i).here := by
    by_cases k : kOf (t.node i) = 0
    · have e : read t i = enter (SiteIndex.unrank ⟨rOf (t.node i),a.site⟩) := by
        rw [RealWalk.read,k]
        exact st_site a.site
      rw [e,here_eq]
      change some (x.data.features _) = if kOf (t.node i) = 0 then _ else none
      rw [ite_eq_left k,row]
    · unfold expected
      exact (dite_eq_right (not_boundary _ _ a.site k)).trans (ite_eq_right k).symm
  unfold slimLit
  rw [hs,ho]
  have eta (y : Literal) (u : ℕ) (v : Option ℕ) : { y with hs := u, ho := v } =
    (⟨y.q,y.g,y.gc,u,v,y.close,y.here,y.layout⟩ : Literal) := rfl
  rw [eta,close,here]
  change _ = (⟨(x.data.q (read t i)).val,x.data.gauge (read t i),
    x.data.gauge (enter (Contour.finish (read t i))),_,_,_,_,_⟩ : Literal)
  rw [q,g,gc]
  rfl

/-- Under Loose and the feature bound, an accepted record at an index below N passes the original contour test. -/
theorem test_ok (S : Loose t F x) (small : ∀ j, F.nat j ≤ 2^43) {i : ℕ} (hi : i < N)
    (h : good t (x.data.q (enter start)).val i = true) :
    test (GlobalCheck.book x.data) (dir t) i (frame t F (upOf (t.node i),i)) = true := by
  have a := facts (F := F) h
  have e := lit_eq S hi a
  have fixed : read t i = ao ↔ i = 0 := by
    rw [← fixed_iff,a.up]
    constructor
    · intro s
      have u := a.above
      rw [a.up,s,a.here] at u
      have := a.parent
      omega
    · intro z
      have p : upOf (t.node i) = 0 := by have := a.parent; omega
      rw [p,z]
  have hitUp : hit (dir t) (advance (read t i)) = true := by
    rw [hit,decide_eq_true_eq]
    have r : (dir t).rank (advance (read t i)) = upOf (t.node i) := by
      change t.slot _ - 1 = _
      rw [a.above,Nat.add_sub_cancel]
    rw [r]
    exact ⟨by have := a.parent; change _ < N; omega,a.up.symm⟩
  have hitDown : hit (dir t) (enter (finish (read t i))) = true := by
    rw [hit,decide_eq_true_eq]
    have r : (dir t).rank (enter (finish (read t i))) = finOf (t.node i) := by
      change t.slot _ - 1 = _
      rw [a.below,Nat.add_sub_cancel]
    rw [r]
    exact ⟨a.fin,a.down⟩
  have own : (dir t).rank (read t i) = i := by
    change t.slot _ - 1 = _
    rw [a.here,Nat.add_sub_cancel]
  rw [test,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · unfold edge
    by_cases z : i = 0
    · simp only [frame,z,decide_true,ite_true,decide_eq_true_eq]
      subst z
      exact ⟨fixed.mpr rfl,e⟩
    · simp only [frame,z,decide_false,Bool.false_eq_true,ite_false,decide_eq_true_eq]
      exact ⟨a.up,fun s => z (fixed.mp s),e⟩
  · rw [fits,decide_eq_true_eq]
    change 4 * (x.data.q (read t i)).val < _ ∧
      ∀ row ∈ (expected (GlobalCheck.book x.data) (read t i)).here.toList, _
    rw [S.q i hi a.here a.small,← e]
    refine ⟨a.small,fun row m => ?_⟩
    have m : row ∈ (if kOf (t.node i) = 0 then some (natRow F 26 (rOf (t.node i)))
      else none).toList := m
    split at m
    · rw [Option.toList_some,List.mem_singleton] at m
      subst m
      refine ⟨by rw [natRow,List.length_map,List.length_range],fun v hv => ?_⟩
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
      exact small _
    · simp at m
  · change rowOK (withPrices _ _) (read t i) (lit t F i) (lit t F (upOf (t.node i))) = true
    rw [slim_eq,slimRow,decide_eq_true_eq]
    exact ⟨a.gauge,a.price,a.close,a.opens⟩
  · change entry (dir t) i (read t i) = true
    rw [entry,decide_eq_true_eq]
    exact ⟨own,rfl,hitUp,hitDown⟩

/-- Under Loose and the feature bound, accepted records and a successful in-range index walk give the original run. -/
theorem run_ok (S : Loose t F x) (small : ∀ j, F.nat j ≤ 2^43) {n i : ℕ}
    {k out : List (ℕ × ℕ)} (size : i+n ≤ N) (walk : hop t n i k = some out)
    (all : ∀ j, i ≤ j → j < i+n → good t (x.data.q (enter start)).val j = true) :
    run (GlobalCheck.book x.data) (dir t) n i (frames t F k) = some (frames t F out) := by
  induction n generalizing i k with
  | zero =>
    rw [hop,Option.some.injEq] at walk
    rw [walk]
    rfl
  | succ n ih =>
    cases k with
    | nil => simp [hop] at walk
    | cons a k =>
      rw [hop,strict_eq] at walk
      split at walk
      · next e =>
        obtain ⟨p,j⟩ := a
        dsimp only at e
        obtain ⟨rfl,rfl⟩ := e
        have ok := test_ok S small (show j < N by omega) (all j (by omega) (by omega))
        change (if test _ _ j (frame t F (upOf (t.node j),j)) = true then
          run _ _ n (j+1) (resume (frame t F (upOf (t.node j),j)) (frames t F k)) else none) = _
        rw [ite_eq_left ok,resume_next]
        exact ih (by omega) walk fun i a b => all i (by omega) (by omega)
      · contradiction

/-- One chunk between two cursors that are read from the table. -/
theorem slice_ok (S : Loose t F x) (small : ∀ j, F.nat j ≤ 2^43) {cap i n : ℕ}
    (pos : 0 < n) (le : n ≤ cap) (size : i+n ≤ N) (walk : hop t n i (cut t i) = some (cut t (i+n)))
    (all : ∀ j, i ≤ j → j < i+n → good t (x.data.q (enter start)).val j = true) :
    Slice (GlobalCheck.book x.data) (dir t) cap i n (frames t F (cut t i))
      (frames t F (cut t (i+n))) :=
  slice_iff.mpr ⟨⟨pos,le,size⟩,run_ok S small size walk all⟩

end RealPacket
