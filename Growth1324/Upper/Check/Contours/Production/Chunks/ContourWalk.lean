import Growth1324.Upper.Check.Contours.Production.Chunks.CodeNumbers
import Growth1324.Upper.Check.Production.TableReaders
import Growth1324.Upper.Check.Contours.Rows.StateTree
import Growth1324.Upper.Check.Contours.Cursor.ContourChain

/-! The contour walk over one packed state table.

A record holds `r, k, child, sibling, parent, finish, finish site, price code, expiry code + 1, q, g`.
State `i` is `k` opens after site `r`. The tree, the literals, the directory and every cursor are read
from this table and a separate feature bank, so no cursor is stored. The state table has three accessors, and a test can change
one record of one of them. -/
namespace RealWalk
open Contour Folded.Order ContourBinding ContourParts Word22
open TableCodec (Bank natRow)

def N : ℕ := 23714

structure Table where
  node : ℕ → ℕ
  price : ℕ → ℕ
  slot : ℕ → ℕ

def get (w a n : ℕ) : ℕ := (w >>> a) % 2^n

def rOf (w : ℕ) := get w 0 16
def kOf (w : ℕ) := get w 16 8
def kidOf (w : ℕ) := get w 24 16
def nextOf (w : ℕ) := get w 40 16
def upOf (w : ℕ) := get w 56 16
def finOf (w : ℕ) := get w 72 16
def siteOf (w : ℕ) := get w 88 16
def codeOf (w : ℕ) := get w 104 16
def dueOf (w : ℕ) := get w 120 16
def qOf (w : ℕ) := get w 136 32
def gOf (w : ℕ) := get w 168 40

/-! ## States and their addresses -/

def stk (r k : ℕ) : Stack := O^[k] (SiteIndex.stack (SiteIndex.readIndex 18 9 0 r))

theorem st_val {r : ℕ} (hr : r < 16796) (k : ℕ) : (TableCodec.st r k).val = stk r k := by
  rw [TableCodec.st,dite_eq_left hr,advanceVal]
  rfl

theorem st_site {r : ℕ} (hr : r < 16796) :
    TableCodec.st r 0 = enter (SiteIndex.unrank ⟨r,hr⟩) := by
  rw [TableCodec.st,dite_eq_left hr]
  rfl

/-- Eleven times the last site, plus the opens since then. -/
def addr (s : Stack) : ℕ :=
  match s.getLast? with
  | none => 0
  | some w =>
    let t := (w.reverse.takeWhile id).length
    let v := w.take (w.length - t)
    if v.isEmpty then t+1 else 11 * SiteIndex.index 9 0 v + t

variable (t : Table) (F : Bank)

noncomputable def read (i : ℕ) : State := TableCodec.st (rOf (t.node i)) (kOf (t.node i))

noncomputable def dir : Directory := ⟨N,fun s => t.slot (addr s.val) - 1,read t⟩

/-- The literal reads from the table and shared feature bank, with a fixed layout and optional feature rows. -/
noncomputable def lit (i : ℕ) : Literal :=
  { q := qOf (t.node i), g := gOf (t.node i), gc := gOf (t.node (finOf (t.node i)))
    hs := t.price (codeOf (t.node i))
    ho := if dueOf (t.node i) = 0 then none else some (t.price (dueOf (t.node i) - 1))
    close := if siteOf (t.node i) = 0 then none else some (natRow F 26 (siteOf (t.node i)))
    here := if kOf (t.node i) = 0 then some (natRow F 26 (rOf (t.node i))) else none
    layout := [0,1,2,3,4,5,7] }

/-! ## The test of one state -/

theorem beq_is (a b : ℕ) : (Nat.beq a b = true) = (a = b) :=
  propext ⟨Nat.eq_of_beq_eq_true,fun h => h ▸ Nat.beq_refl a⟩

def priced (w : Graph.Word) (c : ℕ) : Bool := Nat.beq (number (pad w)) c

def due (s : Stack) (e : ℕ) : Bool :=
  match oldest s with
  | none => Nat.beq e 0
  | some w => Nat.blt 0 e && priced w (e-1)

/-- Bit 255 marks a stored record. A read outside the table gives zero, which has no mark. -/
def present (w : ℕ) : Bool := Nat.beq (w >>> 255) 1

/-- `v` and `u` are the records of the parent and of the finish of state `i`. -/
def row (q₀ i w p v f u : ℕ) (s : Stack) : Bool :=
  (present w && present v && present u && Nat.blt 0 (t.price (codeOf v))) &&
  (Nat.blt (rOf w) 16796 && Nat.blt (rOf v) 16796 && Nat.blt (siteOf w) 16796) &&
  (Nat.blt p i || (Nat.beq i 0 && Nat.beq p 0)) && Nat.blt f N &&
  (decide (O s = stk (rOf v) (kOf v)) && decide (C s = stk (siteOf w) 0)) &&
  (Nat.beq (rOf u) (siteOf w) && Nat.beq (kOf u) 0) &&
  (Nat.beq (t.slot (addr s)) (i+1) && Nat.beq (t.slot (addr (O s))) (p+1) &&
    Nat.beq (t.slot (addr (C s))) (f+1)) &&
  (priced (current s) (codeOf w) && due s (dueOf w)) &&
  (Nat.blt (4 * qOf w) (3 * Packed.Q) && Nat.blt 0 (gOf w) && Nat.blt 0 (t.price (codeOf w))) &&
  (s.isEmpty || closeOK (qOf w) (gOf w) (gOf u)) &&
  (if dueOf w = 0 then
      plainOK (qOf w) (gOf w) (t.price (codeOf w)) (gOf v) (t.price (codeOf v))
    else Nat.blt 0 (t.price (dueOf w - 1)) &&
      lapseOK q₀ (qOf w) (gOf w) (t.price (codeOf w)) (gOf v) (t.price (codeOf v))
        (t.price (dueOf w - 1)))

def good (q₀ i : ℕ) : Bool :=
  strict (t.node i) fun w =>
  strict (upOf w) fun p => strict (t.node p) fun v =>
  strict (finOf w) fun f => strict (t.node f) fun u =>
    row t q₀ i w p v f u (stk (rOf w) (kOf w))

theorem good_eq (q₀ i : ℕ) : good t q₀ i =
    row t q₀ i (t.node i) (upOf (t.node i)) (t.node (upOf (t.node i)))
      (finOf (t.node i)) (t.node (finOf (t.node i)))
      (stk (rOf (t.node i)) (kOf (t.node i))) := by
  simp only [good,strict_eq]

/-! ## Cursors from the table -/

/-- A child or sibling must have a larger index. Anything else ends the list. -/
noncomputable def tree (i : ℕ) : Forest :=
  if _h : i < N then
    .cons (read t i) (lit t F i)
      (if _c : i < kidOf (t.node i) then tree (kidOf (t.node i)) else .nil)
      (if _c : i < nextOf (t.node i) then tree (nextOf (t.node i)) else .nil)
  else .nil
termination_by N - i

noncomputable def tail (i c : ℕ) : Forest := if i < c then tree t F c else .nil

theorem tree_eq (i : ℕ) : tree t F i = if i < N then
    .cons (read t i) (lit t F i) (tail t F i (kidOf (t.node i))) (tail t F i (nextOf (t.node i)))
    else .nil := by
  rw [tree]
  simp only [tail,dite_eq_ite]

/-- The pending frame of state `a.2` below state `a.1`. -/
noncomputable def frame (a : ℕ × ℕ) : ContourParts.Frame :=
  ⟨decide (a.2 = 0),read t a.1,lit t F a.1,read t a.2,lit t F a.2,
    tail t F a.2 (kidOf (t.node a.2)),tail t F a.2 (nextOf (t.node a.2))⟩

noncomputable def frames (k : List (ℕ × ℕ)) : ContourParts.Cursor := k.map (frame t F)

def grow (p i c : ℕ) (k : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  strict c fun c => if i < c ∧ c < N then (p,c) :: k else k

theorem push_grow (p i c : ℕ) (k : List (ℕ × ℕ)) :
    ContourParts.push (read t p) (lit t F p) (tail t F i c) (frames t F k) =
      frames t F (grow p i c k) := by
  rw [grow,strict_eq,tail]
  by_cases h : i < c
  · rw [ite_eq_left h,tree_eq]
    by_cases n : c < N
    · rw [ite_eq_left n,ite_eq_left ⟨h,n⟩]
      simp only [ContourParts.push,frames,List.map_cons,frame,show c ≠ 0 by omega,decide_false]
    · rw [ite_eq_right n,ite_eq_right (fun e => n e.2)]
      rfl
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.1)]
    rfl

def next (a : ℕ × ℕ) (k : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  strict (t.node a.2) fun w => grow a.2 a.2 (kidOf w) (grow a.1 a.2 (nextOf w) k)

theorem resume_next (a : ℕ × ℕ) (k : List (ℕ × ℕ)) :
    ContourParts.resume (frame t F a) (frames t F k) = frames t F (next t a k) := by
  rw [next,strict_eq,ContourParts.resume]
  exact (congrArg _ (push_grow t F a.1 a.2 _ k)).trans (push_grow t F a.2 a.2 _ _)

/-- The walk on index pairs. It tests that the head is the stated state below its stored parent. -/
def hop : ℕ → ℕ → List (ℕ × ℕ) → Option (List (ℕ × ℕ))
  | 0, _, k => some k
  | _+1, _, [] => none
  | n+1, i, a :: k => strict i fun i =>
    if a.2 = i ∧ a.1 = upOf (t.node i) then hop n (i+1) (next t a k) else none

/-- Pending siblings collected on at most the given number of steps from a towards its ancestors. -/
def above : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | n+1, a => strict a fun a => if a = 0 then [] else strict (t.node a) fun w =>
    grow (upOf w) a (nextOf w) (above n (upOf w))

/-- For i < N, form a candidate cursor from the parent and up to 24 levels of pending siblings. For i ≥ N return the empty cursor. -/
def cut (i : ℕ) : List (ℕ × ℕ) :=
  if i < N then strict (upOf (t.node i)) fun p => (p,i) :: above t 24 p else []

/-! ## Correctness -/

/-- The packet agrees with the tables. These are the conditions on the packet. -/
structure Supplied (x : Sharded.Input) : Prop where
  q : ∀ i, i < N → (x.data.q (read t i)).val = qOf (t.node i)
  gauge : ∀ i, i < N → x.data.gauge (read t i) = gOf (t.node i)
  h : ∀ c : Fin 23714, x.data.h (PayShard.code c) = t.price c.val
  features : ∀ r : Fin 16796, x.data.features (SiteIndex.unrank r) = natRow F 26 r.val

variable {t F} {x : Sharded.Input}

theorem priced_ok (S : Supplied t F x) {w : Graph.Word} (hw : w ∈ Graph.codes) {c : ℕ}
    (h : priced w c = true) : GlobalCheck.prices x.data w = t.price c := by
  obtain ⟨d,rfl,n⟩ := code_number hw
  have e : c = d.val := (Nat.eq_of_beq_eq_true h).symm.trans n
  rw [GlobalCheck.prices,S.h,e,Int.toNat_natCast]

theorem due_ok (S : Supplied t F x) (s : State) {e : ℕ} (h : due s.val e = true) :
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

theorem not_boundary (r k : ℕ) (hr : r < 16796) (hk : k ≠ 0) :
    ¬ Boundary (TableCodec.st r k).val := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [st_val hr,stk,Function.iterate_succ_apply']
  exact opening _

/-- Everything that one accepted record says about its state. -/
structure Facts (t : Table) (q₀ i : ℕ) : Prop where
  stored : ((present (t.node i) = true ∧ present (t.node (upOf (t.node i))) = true) ∧
    present (t.node (finOf (t.node i))) = true) ∧ 0 < t.price (codeOf (t.node (upOf (t.node i))))
  site : rOf (t.node i) < 16796
  drop : siteOf (t.node i) < 16796
  fin : finOf (t.node i) < N
  parent : upOf (t.node i) < i ∨ i = 0 ∧ upOf (t.node i) = 0
  up : advance (read t i) = read t (upOf (t.node i))
  closed : Contour.finish (read t i) = SiteIndex.unrank ⟨siteOf (t.node i),drop⟩
  down : read t (finOf (t.node i)) = enter (Contour.finish (read t i))
  here : t.slot (addr (read t i).val) = i+1
  above : t.slot (addr (advance (read t i)).val) = upOf (t.node i) + 1
  below : t.slot (addr (enter (Contour.finish (read t i))).val) = finOf (t.node i) + 1
  code : priced (current (read t i).val) (codeOf (t.node i)) = true
  due : RealWalk.due (read t i).val (dueOf (t.node i)) = true
  small : 4 * qOf (t.node i) < 3 * Packed.Q
  gauge : 0 < gOf (t.node i)
  price : 0 < t.price (codeOf (t.node i))
  close : (read t i).val = [] ∨
    closeOK (qOf (t.node i)) (gOf (t.node i)) (gOf (t.node (finOf (t.node i)))) = true
  opens : branch q₀ (lit t F i) (lit t F (upOf (t.node i))) = true

theorem facts {q₀ i : ℕ} (h : good t q₀ i = true) : Facts (F := F) t q₀ i := by
  rw [good_eq] at h
  simp only [row,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,beq_is,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m,⟨⟨a,b⟩,c⟩⟩,p⟩,f⟩,⟨o,z⟩⟩,⟨r,k⟩⟩,⟨⟨s1,s2⟩,s3⟩⟩,⟨c1,c2⟩⟩,⟨⟨q,g⟩,hp⟩⟩,cl⟩,op⟩ := h
  have val : (read t i).val = stk (rOf (t.node i)) (kOf (t.node i)) := st_val a _
  have up : advance (read t i) = read t (upOf (t.node i)) := by
    apply Subtype.ext
    change O (read t i).val = _
    rw [val,o]
    exact (st_val b _).symm
  have fin : finish (read t i) = SiteIndex.unrank ⟨siteOf (t.node i),c⟩ := by
    apply Subtype.ext
    change C (read t i).val = _
    rw [val,z]
    rfl
  have va : (advance (read t i)).val = O (stk (rOf (t.node i)) (kOf (t.node i))) :=
    congrArg O val
  have vf : (enter (finish (read t i))).val = C (stk (rOf (t.node i)) (kOf (t.node i))) :=
    congrArg C val
  refine ⟨m,a,c,f,p,up,fin,?_,?_,?_,?_,?_,?_,q,g,hp,?_,?_⟩
  · rw [fin,read,r,k]
    exact st_site c
  · rw [val]; exact s1
  · rw [va]; exact s2
  · rw [vf]; exact s3
  · rw [val]; exact c1
  · rw [val]; exact c2
  · rw [val]
    exact cl.imp_left List.isEmpty_iff.mp
  by_cases e : dueOf (t.node i) = 0
  · rw [ite_eq_left e] at op
    simp only [branch,lit,ite_eq_left e]
    exact op
  rw [ite_eq_right e] at op
  simp only [branch,lit,ite_eq_right e,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by simpa [Nat.blt_eq] using (Bool.and_eq_true_iff.mp op).1,(Bool.and_eq_true_iff.mp op).2⟩

/-- The stored literal is the literal that the packet prescribes. -/
theorem lit_eq (S : Supplied t F x) {q₀ i : ℕ} (hi : i < N) (a : Facts (F := F) t q₀ i) :
    lit t F i = expected (GlobalCheck.book x.data) (read t i) := by
  rw [GlobalCheck.book,slim_literal]
  have q := S.q i hi
  have g := S.gauge i hi
  have gc := S.gauge _ a.fin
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
        rw [read,k]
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

/-- For a supplied packet with features at most 2^43, an accepted record at an index below N passes the original contour test. -/
theorem test_ok (S : Supplied t F x) (small : ∀ j, F.nat j ≤ 2^43) {i : ℕ} (hi : i < N)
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
    rw [S.q i hi,← e]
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

/-- With Supplied and the feature bound, accepted records and a successful in-range index walk give the original run. -/
theorem run_ok (S : Supplied t F x) (small : ∀ j, F.nat j ≤ 2^43) {n i : ℕ}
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

/-- The original ticket, between two cursors read from the table. -/
theorem ticket_ok (S : Supplied t F x) (small : ∀ j, F.nat j ≤ 2^43) {cap i n : ℕ}
    (pos : 0 < n) (le : n ≤ cap) (size : i+n ≤ N) (walk : hop t n i (cut t i) = some (cut t (i+n)))
    (all : ∀ j, i ≤ j → j < i+n → good t (x.data.q (enter start)).val j = true) :
    Ticket x (dir t) cap i n (frames t F (cut t i)) (frames t F (cut t (i+n))) := by
  refine ⟨?_⟩
  have whole : (0 < n ∧ n ≤ cap ∧ i+n ≤ (dir t).size) := ⟨pos,le,size⟩
  rw [chunk,ite_eq_left whole]
  exact run_ok S small size walk all

end RealWalk
