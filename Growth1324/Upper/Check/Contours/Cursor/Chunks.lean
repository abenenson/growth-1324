import Growth1324.Upper.Check.Contours.Cursor.TokenCursor

namespace ContourParts
open Folded.Order

/-- One step consumes exactly one row. Exhausting the cursor early is an error. -/
def run (B : Book) (d : Directory) : ℕ → ℕ → Cursor → Option Cursor
  | 0, _, k => some k
  | _+1, _, [] => none
  | n+1, i, a :: k =>
    if test B d i a then run B d n (i+1) (resume a k) else none

def chunk (B : Book) (d : Directory) (cap i n : ℕ) (k : Cursor) : Option Cursor :=
  if 0 < n ∧ n ≤ cap ∧ i+n ≤ d.size then run B d n i k else none

/-- The exact output cursor is an index. No comparison of remaining trees is executed. -/
structure Slice (B : Book) (d : Directory) (cap i n : ℕ) (k out : Cursor) : Prop where
  verified : chunk B d cap i n k = some out

inductive Chain (B : Book) (d : Directory) (cap : ℕ) : ℕ → Cursor → List ℕ → Prop where
  | done : Chain B d cap d.size [] []
  | link {i n k out ns} : Slice B d cap i n k out → Chain B d cap (i+n) out ns →
      Chain B d cap i k (n :: ns)

variable {B : Book} {d : Directory} {cap i n : ℕ} {k out : Cursor} {ns : List ℕ}

theorem slice_iff :
    Slice B d cap i n k out ↔
      (0 < n ∧ n ≤ cap ∧ i+n ≤ d.size) ∧ run B d n i k = some out := by
  refine Iff.trans (b := chunk B d cap i n k = some out) ⟨Slice.verified,Slice.mk⟩ ?_
  unfold chunk
  split <;> simp_all

theorem run_split (ok : run B d n i k = some out) :
    ∃ part : List Triple, part.length = n ∧ stream k = part ++ stream out ∧
      ∀ z ∈ part, ContourBinding.rowOK B z.1 z.2.1 z.2.2 = true := by
  induction n generalizing i k with
  | zero =>
    rw [run,Option.some.injEq] at ok
    exact ⟨[],rfl,by rw [ok,List.nil_append],by simp⟩
  | succ n ih =>
    cases k with
    | nil => simp [run] at ok
    | cons a t =>
      rw [run] at ok
      split at ok
      · next h =>
        obtain ⟨part,len,eq,all⟩ := ih ok
        refine ⟨(a.state,a.lit,a.up) :: part,by rw [List.length_cons,len],?_,?_⟩
        · rw [stream_step,eq,List.cons_append]
        exact List.forall_mem_cons.mpr ⟨(Bool.and_eq_true_iff.mp
          (Bool.and_eq_true_iff.mp h).1).2,all⟩
      contradiction

theorem run_sound (ok : run B d n i k = some out)
    (tail : Remaining B d (i+n) out) : Remaining B d i k := by
  induction n generalizing i k with
  | zero =>
    rw [run,Option.some.injEq] at ok
    rw [ok]
    exact tail
  | succ n ih =>
    cases k with
    | nil => simp [run] at ok
    | cons a t =>
      rw [run] at ok
      split at ok
      · next h =>
        rw [Nat.add_comm n 1,← Nat.add_assoc] at tail
        exact (remaining_step ..).mpr ⟨h,ih ok tail⟩
      contradiction

theorem run_complete (h : Remaining B d i k) (bound : i+n ≤ d.size) :
    ∃ rest, run B d n i k = some rest ∧ Remaining B d (i+n) rest := by
  induction n generalizing i k with
  | zero => exact ⟨k,rfl,h⟩
  | succ n ih =>
    cases k with
    | nil =>
      have e := h.2.2.2.2
      simp only [states,List.length_nil,Nat.add_zero] at e
      omega
    | cons a t =>
      obtain ⟨first,later⟩ := (remaining_step ..).mp h
      rw [show i + (n+1) = i+1+n by omega] at bound ⊢
      rw [run,ite_eq_left first]
      exact ih later bound

theorem chain_sound (c : Chain B d cap i k ns) :
    Remaining B d i k ∧ i + ns.sum = d.size ∧ ∀ n ∈ ns, 0 < n ∧ n ≤ cap := by
  induction c with
  | done => simp [Remaining,Shape,states,stream,Indexed]
  | @link i n k out ns sl _ ih =>
    obtain ⟨⟨pos,le,_⟩,ok⟩ := slice_iff.mp sl
    exact ⟨run_sound ok ih.1,by rw [List.sum_cons,← Nat.add_assoc,ih.2.1],
      List.forall_mem_cons.mpr ⟨⟨pos,le⟩,ih.2.2⟩⟩

theorem chain_complete (h : Remaining B d i k) (size : i + ns.sum = d.size)
    (bounds : ∀ n ∈ ns, 0 < n ∧ n ≤ cap) : Chain B d cap i k ns := by
  induction ns generalizing i k with
  | nil =>
    have e := h.2.2.2.2
    rw [List.sum_nil,Nat.add_zero] at size
    cases k with
    | nil => rw [size]; exact .done
    | cons a t =>
      rw [states_step,List.length_cons] at e
      omega
  | cons n ns ih =>
    rw [List.sum_cons,← Nat.add_assoc] at size
    have bound : i + n ≤ d.size := by omega
    obtain ⟨⟨pos,le⟩,rest⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨out,ok,tail⟩ := run_complete h bound
    exact .link (slice_iff.mpr ⟨⟨pos,le,bound⟩,ok⟩) (ih tail size rest)

structure Receipts (B : Book) (T : Tree) (d : Directory) (cap : ℕ) (ns : List ℕ) : Prop where
  base : header B d = true
  chain : Chain B d cap 0 (beginTree T) ns

variable {T : Tree}

theorem sound (r : Receipts B T d cap ns) : ContourBinding.accept B T = true := by
  exact (initial_iff B T).mp ⟨d,r.base,(chain_sound r.chain).1⟩

theorem planned_iff (B : Book) (T : Tree) (cap : ℕ) (ns : List ℕ) :
    (∃ d, Receipts B T d cap ns) ↔ ContourBinding.accept B T = true ∧
      ns.sum = (order T).length ∧ ∀ n ∈ ns, 0 < n ∧ n ≤ cap := by
  constructor
  · rintro ⟨d,r⟩
    obtain ⟨h,size,bounds⟩ := chain_sound r.chain
    have len := h.2.2.2.2
    rw [begin_states,Nat.zero_add] at len
    rw [Nat.zero_add] at size
    exact ⟨sound r,size.trans len.symm,bounds⟩
  rintro ⟨ok,len,bounds⟩
  obtain ⟨d,h,rest⟩ := (initial_iff B T).mpr ok
  refine ⟨d,h,chain_complete rest ?_ bounds⟩
  rw [len,← begin_states]
  exact rest.2.2.2.2

theorem receipts_iff (B : Book) (T : Tree) {cap : ℕ} (pos : 0 < cap) :
    (∃ ns d, Receipts B T d cap ns) ↔ ContourBinding.accept B T = true := by
  constructor
  · rintro ⟨_,_,r⟩
    exact sound r
  intro ok
  refine ⟨List.replicate (order T).length 1,(planned_iff ..).mpr ⟨ok,?_,?_⟩⟩
  · simp [List.sum_replicate]
  intro n hn
  have eq := (List.mem_replicate.mp hn).2
  subst n
  exact ⟨Nat.zero_lt_one,pos⟩

end ContourParts
