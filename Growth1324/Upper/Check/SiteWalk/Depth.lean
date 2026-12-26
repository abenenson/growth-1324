import Growth1324.Upper.Check.SiteWalk.WindowJoin

/-! A pending sibling uses one slot at its ancestor's level. Validity of
the existing contour bounds all reachable stacks independently of width. -/
namespace TierWalk
open Function Contour Folded.Order GlobalCheck Sharded

/-- Invariant after consuming the root. Each deferred level forces a
further non-root ancestor at the head of the stack. -/
def Safe (B : Book) : Cursor → Prop
  | [] => True
  | a :: k =>
    valid B a.state a.children = true ∧ valid B (advance a.state) a.siblings = true ∧
    (∀ m ≤ k.length, advance^[m] a.state ≠ ao) ∧ Safe B k

variable {B : Book} {T : Tree} {k out : Cursor} {f : Update} {p : Test} {n : ℕ}

theorem push_size (u : ℕ) (F : Forest) (k : Cursor) :
    (TierWalk.push u F k).length ≤ k.length + 1 := by
  cases F <;> simp [TierWalk.push]

theorem safe_push (u : ℕ) {s : State} {F : Forest} (h : valid B s F = true)
    (tail : Safe B k) (depth : ∀ m < k.length, advance^[m] s ≠ ao) :
    Safe B (TierWalk.push u F k) := by
  cases F with
  | nil => exact tail
  | cons a x c t =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨parent,ne,_⟩,hc⟩,ht⟩ := h
    rw [TierWalk.push,Safe]
    refine ⟨hc,by rw [parent]; exact ht,?_,tail⟩
    intro m le
    cases m with
    | zero => exact ne
    | succ m =>
      rw [iterate_succ_apply,parent]
      exact depth m le

theorem safe_step {a : Frame} (ok : Safe B (a :: k)) (v : ℕ) :
    Safe B (resume a v k) := by
  rw [Safe] at ok
  obtain ⟨hc,ht,depth,tail⟩ := ok
  have ret := safe_push a.up ht tail (fun m lt => by
    rw [← iterate_succ_apply]
    exact depth (m+1) lt)
  apply safe_push v hc ret
  have size := push_size a.up a.siblings k
  exact fun m lt => depth m (by omega)

theorem safe_run (safe : Safe B k) (ok : run f p n k = some out) : Safe B out := by
  induction n generalizing k with
  | zero =>
    rw [run,Option.some.injEq] at ok
    exact ok ▸ safe
  | succ n ih =>
    cases k with
    | nil => simp [run] at ok
    | cons a k =>
      simp only [run] at ok
      split at ok
      · exact ih (safe_step safe _) ok
      contradiction

theorem stack_size (safe : Safe B k) : k.length ≤ 10 := by
  cases k with
  | nil => simp
  | cons a k =>
    rw [Safe] at safe
    have bound : ¬ 10 ≤ k.length :=
      fun h => safe.2.2.1 10 h ((fixed_iff _).mp (stable a.state))
    rw [List.length_cons]
    omega

theorem prefix_bound (h : check B T = true) (seed : ℕ)
    (ok : run f p n (TierWalk.initial T seed) = some out) : out.length ≤ 10 := by
  cases n with
  | zero =>
    rw [run,Option.some.injEq] at ok
    rw [← ok]
    simp [TierWalk.initial]
  | succ n =>
    have first : Safe B (TierWalk.push seed T.forest []) :=
      safe_push _ (unpack h).2.1 (by trivial) (by simp)
    simp only [TierWalk.initial,run,value,↓reduceIte] at ok
    split at ok
    · exact stack_size (safe_run first ok)
    contradiction

theorem boundary_bound {x : Input} {t : Bool} {d : ContourParts.Directory}
    {cc cap j : ℕ} {ns : List ℕ} (r : ContourParts.PacketReceipts x d cc ns)
    (h : Joined x t d.size cap j k out) : k.length ≤ 10 ∧ out.length ≤ 10 := by
  have validTree := Fused.validated x r
  have combined : run (update x t) (test x t) (j*cap + span d.size cap j)
      (startStack x t) = some out := by
    rw [run_add,h.1,Option.bind_some]
    exact (ticket_iff.mp h.2).2
  exact ⟨prefix_bound validTree _ h.1,prefix_bound validTree _ combined⟩

end TierWalk
