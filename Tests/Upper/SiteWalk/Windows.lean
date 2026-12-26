import Growth1324.Upper.Check.SiteWalk.WindowJoin
import Tests.Support.Shared.Refuses

/-! Symbolic rejection controls. Local validity alone need not imply that a
cursor is reachable. The chain binds even the unvisited tail of every stack. -/
namespace WordTests
open TierWalk Sharded GlobalCheck Folded.Order Contour

variable {x y : Input} {t : Bool} {N cap j : ℕ} {k out other : Cursor}

theorem typed_ticket (ok : Ticket x t N cap j k out)
    (_tier : Ticket x (!t) N cap j k out)
    (_packet : Ticket y t N cap j k out)
    (_wrongSize : Ticket x t (N+1) cap j k out)
    (_width : Ticket x t N (cap+1) j k out)
    (_ordinal : Ticket x t N cap (j+1) k out)
    (_in : Ticket x t N cap j other out)
    (_out : Ticket x t N cap j k other) : Ticket x t N cap j k out := by
  refuses exact _tier
  refuses exact _packet
  refuses exact _wrongSize
  refuses exact _width
  refuses exact _ordinal
  refuses exact _in
  refuses exact _out
  exact ok

theorem typed_join (a : Ticket x t N cap j k out)
    (b : Chain x t N cap (j+1) out) (_gap : Chain x t N cap (j+2) out)
    (_stale : Chain x t N cap (j+1) other) (_wrong : Chain x (!t) N cap (j+1) out) :
    Chain x t N cap j k := by
  refuses exact .link a _gap
  refuses exact .link a _stale
  refuses exact .link a _wrong
  exact .link a b

theorem typed_pair {i l : ℕ} {a b c : Cursor} (p : Group x t N cap i a j b)
    (q : Group x t N cap j b l c) (_missing : Group x t N cap (j+1) b l c)
    (_changed : Group x t N cap j other l c) : Group x t N cap i a l c := by
  refuses exact .pair p _missing
  refuses exact .pair p _changed
  exact .pair p q

theorem missing : ¬ Ticket x t N cap j [] out := by
  intro h
  have pos := (progress h).1
  have r := (ticket_iff.mp h).2
  cases e : span N cap j with
  | zero => omega
  | succ n => simp [e,run] at r

theorem zero_cap : ¬ Ticket x t N 0 j k out := by
  exact fun h => (Nat.lt_irrefl 0) (ticket_iff.mp h).1.1

theorem after_end (le : N ≤ j*cap) : ¬ Ticket x t N cap j k out := by
  exact fun h => (not_lt_of_ge le) (ticket_iff.mp h).1.2

theorem no_early_exit (lt : j*cap < N) : ¬ Chain x t N cap j [] := by
  intro h
  cases h with
  | done le => exact (not_lt_of_ge le) lt
  | link a _ => exact missing a

theorem no_leftover (le : N ≤ j*cap) (a : Frame) : ¬ Chain x t N cap j (a :: k) := by
  intro h
  have eq := chain_sound h
  rw [Nat.sub_eq_zero_of_le le,run] at eq
  cases Option.some.inj eq

theorem missing_ticket (h : j*cap < N) (absent : ∀ a b, ¬ Ticket x t N cap j a b) :
    ¬ Chain x t N cap 0 (startStack x t) := by
  intro all
  obtain ⟨a,b,_,hit,_⟩ := locate all (Nat.zero_le _) h
  exact absent a b hit

theorem stale_input (ok : Joined x t N cap j k out) (bad : k ≠ other) (b : Cursor) :
    ¬ Joined x t N cap j other b := by
  exact fun h => bad (unique_cut ok h).1

theorem wrong_output (ok : Ticket x t N cap j k out) (bad : out ≠ other) :
    ¬ Ticket x t N cap j k other := by
  exact fun h => bad (Option.some.inj (ok.result.symm.trans h.result))

theorem stale_tail (a : Frame) (ok : Ticket x t N cap j k (a :: out)) (bad : out ≠ other) :
    ¬ Ticket x t N cap j k (a :: other) := by
  exact wrong_output ok (fun eq => bad (List.cons.inj eq).2)

theorem stale_word (a : Frame) (v : ℕ) (ok : Ticket x t N cap j k (a :: out))
    (bad : a.up ≠ v) : ¬ Ticket x t N cap j k ({a with up := v} :: out) := by
  exact wrong_output ok (fun eq => bad (congrArg Frame.up (List.cons.inj eq).1))

theorem wrong_root (v : ℕ) (bad : (x.data.tiers t).pack.root ≠ v) :
    ¬ Joined x t N cap 0 (TierWalk.initial x.data.tree v) out := by
  intro h
  have eq := h.1
  rw [Nat.zero_mul,run,Option.some.injEq,startStack,TierWalk.initial,TierWalk.initial] at eq
  exact bad (congrArg Frame.up (List.cons.inj eq).1)

theorem mismatched_site (s : Fin x.data.n) (v : ℕ) (bad : v ≠ (x.data.tiers t).word s)
    (hit : (Scan.init x.data.e s,v) ∈ (stream (update x t) k).take (span N cap j)) :
    ¬ Ticket x t N cap j k out := by
  intro h
  obtain ⟨l,len,eq,all⟩ := split_run (ticket_iff.mp h).2
  rw [eq,← len,List.take_left] at hit
  have ok := all _ hit
  simp only [test,checkState,Bool.and_eq_true] at ok
  exact bad ((Fused.atSite_iff _ _ _ _).mp ok.1 s rfl)

theorem stale_close (s : State) (v : ℕ)
    (hit : (s,v) ∈ (stream (update x t) k).take (span N cap j))
    (fail : Fused.stateOK x.data.e (book x.data) (x.data.tiers t) s ≠ true) :
    ¬ Ticket x t N cap j k out := by
  intro h
  obtain ⟨l,len,eq,all⟩ := split_run (ticket_iff.mp h).2
  rw [eq,← len,List.take_left] at hit
  have ok := all _ hit
  simp only [test,checkState,Bool.and_eq_true] at ok
  exact fail ok.2

theorem final_partial (lo : j*cap < N) (hi : N < (j+1)*cap) :
    0 < span N cap j ∧ span N cap j < cap ∧
    (Chain x t N cap j k ↔ Ticket x t N cap j k []) ∧
    (Ticket x t N cap j k [] ↔ run (update x t) (test x t) (N - j*cap) k = some []) := by
  rw [Nat.add_one_mul] at hi
  have len : span N cap j = N - j*cap := by unfold span; omega
  refine ⟨by omega,by omega,?_,?_⟩
  · constructor
    · intro h
      exact ticket_iff.mpr ⟨⟨by omega,lo⟩,by rw [len]; exact chain_sound h⟩
    exact fun a => .link a (.done (by rw [Nat.add_one_mul]; omega))
  rw [ticket_iff,len,and_iff_right (show 0 < cap ∧ j*cap < N from ⟨by omega,lo⟩)]

theorem no_padding (lo : j*cap < N) (hi : N < (j+1)*cap)
    (h : Chain x t N cap j k) :
    run (update x t) (test x t) cap k = none := by
  rw [Nat.add_one_mul] at hi
  obtain ⟨n,hn⟩ : ∃ n, cap = (N - j*cap) + (n+1) := ⟨cap - (N - j*cap) - 1,by omega⟩
  conv_lhs => arg 3; rw [hn]
  rw [run_add,chain_sound h,Option.bind_some,run]

theorem exact_full (eq : N = (j+1)*cap) :
    span N cap j = cap ∧ ¬ Ticket x t N cap (j+1) k out := by
  exact ⟨by rw [span,eq,Nat.add_one_mul]; omega,after_end eq.le⟩

theorem deep_sibling {f : Update} {p : Test} {i n : ℕ} (u v w : ℕ)
    (c : Forest) (s : State) (a : Literal) (d e : Forest) (tail : Cursor)
    (ok : Fused.walkAll f p v c = true) (split : i+n = (keys c).length)
    (cut : run f p i (push v c (push u (.cons s a d e) tail)) = some k) (diff : u ≠ w) :
    run f p n k ≠ some (push w (.cons s a d e) tail) := by
  rw [deep_return v u c (.cons s a d e) tail ok split cut]
  intro eq
  exact diff (congrArg Frame.up (List.cons.inj (Option.some.inj eq)).1)

variable {c c' : Hoist.Cache x} {d : ContourParts.Directory} {cc : ℕ} {ns : List ℕ}

theorem same_packet (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (ok : Receipts x c d cap) (_other : ContourParts.PacketReceipts y d cc ns)
    (_cache : Receipts x c' d cap) : Hoist.tiers x c = true := by
  refuses exact (hoist_iff x c _other pos).mp ok
  refuses exact (hoist_iff x c r pos).mp _cache
  exact (hoist_iff x c r pos).mp ok

theorem both_required (absent : ¬ Chain x t d.size cap 0 (startStack x t)) :
    ¬ Receipts x c d cap := by
  exact fun h => absent (h.walks t)

theorem typed_endpoint (r : ContourParts.PacketReceipts x d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts x c) (tier : Receipts x c d cap)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  exact TierWalk.endpoint x c r pos h tier pay seed keys masks rows copies tags

end WordTests
