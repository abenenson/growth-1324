import Growth1324.Upper.Check.Contours.Cursor.ContourChain
import Tests.Upper.Rounding.ContourRows
import Tests.Support.Shared.Refuses

namespace ContourPartTests
open Contour Folded.Order ContourParts

variable {B : Book} {T : Tree} {d : Directory} {cap i n : ℕ}
  {k out : Cursor} {ns : List ℕ}

theorem parts (h : Chain B d cap i k ns) :
    ∃ ps : List (List Triple), ps.map List.length = ns ∧ ps.flatten = stream k ∧
      ∀ p ∈ ps, ∀ z ∈ p, ContourBinding.rowOK B z.1 z.2.1 z.2.2 = true := by
  induction h with
  | done => exact ⟨[],rfl,rfl,by simp⟩
  | link a _ ih =>
    obtain ⟨p,len,split,rows⟩ := run_split (slice_iff.mp a).2
    obtain ⟨ps,lens,eq,rest⟩ := ih
    exact ⟨p :: ps,by rw [List.map_cons,len,lens],by rw [List.flatten_cons,eq,split],
      List.forall_mem_cons.mpr ⟨rows,rest⟩⟩

theorem partition (r : Receipts B T d cap ns) :
    ∃ ps : List (List Triple), ps.map List.length = ns ∧ ps.flatten = passed T ∧
      (ps.flatten.map Prod.fst).Nodup ∧
      ∀ p ∈ ps, ∀ z ∈ p, z.2.2 = expected B (advance z.1) ∧
        ContourBinding.rowOK B z.1 z.2.1 z.2.2 = true := by
  obtain ⟨ps,len,eq,rows⟩ := parts r.chain
  rw [begin_stream] at eq
  have ok := (ContourBinding.accepted (sound r)).1
  refine ⟨ps,len,eq,?_,fun p hp z hz => ?_⟩
  · rw [eq,passed,trace_order]
    exact unique ok
  have mem : z ∈ passed T := eq ▸ (show z ∈ ps.flatten from List.mem_flatten.mpr ⟨p,hp,hz⟩)
  exact ⟨((passed_iff ok _ _ _).mp mem).2,rows p hp z hz⟩

theorem gap (short : ns.sum < (order T).length) : ¬ Receipts B T d cap ns := by
  intro r
  exact short.ne ((planned_iff ..).mp ⟨d,r⟩).2.1

theorem extra (long : (order T).length < ns.sum) : ¬ Receipts B T d cap ns := by
  intro r
  exact long.ne ((planned_iff ..).mp ⟨d,r⟩).2.1.symm

theorem duplicate (s : State) (l t : List State)
    (pos : order T = l ++ s :: t) (again : s ∈ t) : ¬ Receipts B T d cap ns := by
  intro r
  have nd := unique (ContourBinding.accepted (sound r)).1
  rw [pos] at nd
  exact (List.nodup_cons.mp nd.of_append_right).1 again

theorem missing (s : State) (absent : s ∉ order T) : ¬ Receipts B T d cap ns := by
  exact fun h => absent (cover (ContourBinding.accepted (sound h)).1 s)

theorem empty_plan : ¬ Receipts B T d cap [] := by
  apply gap
  simp [order]

theorem root_only (x : Literal) : ¬ Receipts B ⟨ao,x,.nil⟩ d cap ns := by
  exact fun h => ContourBinding.root_only x (sound h)

theorem empty_cursor : ¬ Slice B d cap i n [] out := by
  intro h
  obtain ⟨⟨pos,_,_⟩,ok⟩ := slice_iff.mp h
  cases n with
  | zero => exact (Nat.lt_irrefl 0) pos
  | succ => simp [run] at ok

theorem no_zero : ¬ Slice B d cap i 0 k out := by
  exact fun h => Nat.lt_irrefl 0 (slice_iff.mp h).1.1

theorem over_cap (bad : cap < n) : ¬ Slice B d cap i n k out := by
  exact fun h => Nat.not_le.mpr bad (slice_iff.mp h).1.2.1

theorem singleton (a : Frame) :
    Slice B d cap i 1 (a :: k) out ↔
      (1 ≤ cap ∧ i+1 ≤ d.size) ∧ test B d i a = true ∧ resume a k = out := by
  rw [slice_iff,run]
  split <;> simp_all [run]

theorem leaf (p s : State) (u x : Literal) (room : i+1 ≤ d.size)
    (ok : test B d i ⟨false,p,u,s,x,.nil,.nil⟩ = true) :
    Slice B d 1 i 1 (⟨false,p,u,s,x,.nil,.nil⟩ :: k) k := by
  exact (singleton _).mpr ⟨⟨le_rfl,room⟩,ok,rfl⟩

theorem child_then_sibling (p s t v : State) (u x y z : Literal) :
    let a : Frame := ⟨false,p,u,s,x,.cons t y .nil .nil,.cons v z .nil .nil⟩
    let b : Frame := ⟨false,s,x,t,y,.nil,.nil⟩
    let c : Frame := ⟨false,p,u,v,z,.nil,.nil⟩
    resume a k = b :: c :: k ∧ resume b (c :: k) = c :: k ∧ resume c k = k := by
  exact ⟨rfl,rfl,rfl⟩

theorem stale_output (a b : Frame) (tail rest : Cursor) (bad : a.up ≠ b.up)
    (good : Slice B d cap i n k (a :: tail)) : ¬ Slice B d cap i n k (b :: rest) := by
  intro wrong
  have eq := Option.some.inj (good.verified.symm.trans wrong.verified)
  exact bad (congrArg Frame.up (List.cons.inj eq).1)

theorem stale_boundary (a : Frame) (wrong : a.up ≠ expected B (advance a.state))
    (first : Slice B d cap 0 n (beginTree T) (a :: k)) (base : header B d = true) :
    ¬ Chain B d cap (0+n) (a :: k) ns := by
  intro later
  have ok := sound (show Receipts B T d cap (n :: ns) from ⟨base,.link first later⟩)
  obtain ⟨p,_,eq,_⟩ := run_split (slice_iff.mp first).2
  rw [begin_stream,stream_step] at eq
  apply wrong
  refine ((passed_iff (ContourBinding.accepted ok).1 a.state a.lit a.up).mp ?_).2
  rw [eq]
  exact List.mem_append.mpr (.inr List.mem_cons_self)

theorem wrong_parent (p s : State) (u x : Literal) (c t : Forest)
    (bad : advance s ≠ p) :
    test B d i ⟨false,p,u,s,x,c,t⟩ ≠ true := by
  simp [test,edge,bad]

theorem wrong_rank (a : Frame) (bad : d.rank a.state ≠ i) :
    test B d i a ≠ true := by
  simp [test,entry,bad]

theorem wrong_read (a : Frame) (bad : d.read i ≠ a.state) :
    test B d i a ≠ true := by
  simp [test,entry,bad]

theorem missing_close (a : Frame) (bad : hit d (enter (finish a.state)) = false) :
    test B d i a ≠ true := by
  simp [test,entry,bad]

theorem no_start (bad : hit d (enter start) = false) : ¬ Receipts B T d cap ns := by
  exact fun r => Bool.false_ne_true (bad.symm.trans (Bool.and_eq_true_iff.mp r.base).2)

theorem bad_format (s : State) (bad : fits B s ≠ true) : ¬ Receipts B T d cap ns := by
  intro r
  have all := (chain_sound r.chain).1.2.1
  rw [begin_states] at all
  exact bad (all s (cover (ContourBinding.accepted (sound r)).1 s))

variable (x y : Sharded.Input)

theorem from_two (mid : Cursor) (m : ℕ) (base : header (GlobalCheck.book x.data) d = true)
    (first : chunk (GlobalCheck.book x.data) d cap 0 n (beginTree x.data.tree) = some mid)
    (last : chunk (GlobalCheck.book x.data) d cap (0+n) m mid = some [])
    (endAt : 0+n+m = d.size) : PacketReceipts x d cap [n,m] := by
  refine ⟨base,.join ⟨first⟩ (.join ⟨last⟩ ?_)⟩
  rw [endAt]
  exact .finish

theorem wrong_packet (here : PacketReceipts x d cap ns) (_other : PacketReceipts y d cap ns) :
    ContourBinding.accept (GlobalCheck.book x.data) x.data.tree = true := by
  refuses exact contour x _other
  exact contour x here

theorem wrong_ticket (here : Ticket x d cap i n k out) (_other : Ticket y d cap i n k out)
    (tail : Batch x d cap (i+n) out ns) : Batch x d cap i k (n :: ns) := by
  refuses exact Batch.join _other tail
  exact .join here tail

theorem skip_index (here : Ticket x d cap i n k out)
    (_skip : Batch x d cap (i+n+1) out ns) (tail : Batch x d cap (i+n) out ns) :
    Batch x d cap i k (n :: ns) := by
  refuses exact Batch.join here _skip
  exact .join here tail

theorem replay (here : Ticket x d cap i n k out)
    (_again : Batch x d cap i out ns) (tail : Batch x d cap (i+n) out ns) :
    Batch x d cap i k (n :: ns) := by
  refuses exact Batch.join here _again
  exact .join here tail

end ContourPartTests
