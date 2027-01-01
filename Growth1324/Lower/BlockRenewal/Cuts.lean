module

public import Growth1324.Lower.BlockRenewal.Runs

@[expose] public section

/-! Use tree ends on both sides for the weight, but Y block ends for
renewal. Both tests pull back through the very same expansion. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps Finset
noncomputable section

abbrev Ends := Bool → ℕ → Prop
def both (E : Ends) (u : Bits) := E true (u.count true) ∧ E false (u.count false)

/-- Between equal adjacent letters the corresponding tree must finish.
Thus every X away from a root follows Y, and every Y away from a root
precedes X. The first X and last Y of the row are roots. -/
def Marked (E : Ends) (s : Bits) : Prop :=
  ∀ (u : Bits) b v, s = u ++ b :: b :: v → E b ((u ++ [b]).count b)

structure Track (d : Runs) (S L : Ends) : Prop where
  aligned : ∀ p, p <+: d → ∀ b, S b ((bits p).count b) ↔ L b ((expand p).count b)
  interior : ∀ p b n, p ++ [(b,n)] <+: d → ∀ j, 0 < j → j ≤ n →
    ¬ L b ((expand p).count b + j)

variable {d e p : Runs} {S T L : Ends} {b : Bool} {n m : ℕ}

theorem track_groups (g : Bool → Groups) (h : ∀ b, side b d = (g b).flatten)
    (s : ∀ b, S b = small (g b)) (l : ∀ b, L b = large (g b)) : Track d S L := by
  constructor
  · rintro p ⟨t, rfl⟩ b
    rw [s, l, bits_count, expand_count]
    apply end_iff
    rw [← h, side_append]
    exact List.prefix_append _ _
  · rintro p b n ⟨t, rfl⟩ j hj jn
    rw [l, expand_count]
    apply no_inside (x := side b p) (n := n) _ (by omega) (by omega)
    rw [← h, side_append, side_append, show side b [(b,n)] = [n] by simp [side]]
    exact List.prefix_append _ _

theorem Track.before (t : Track d S L) (h : p <+: d) : Track p S L :=
  ⟨fun q a => t.aligned q (a.trans h), fun q b n a => t.interior q b n (a.trans h)⟩

theorem Track.cut (t : Track d S L) (h : p <+: d) : both S (bits p) ↔ both L (expand p) :=
  and_congr (t.aligned p h true) (t.aligned p h false)

theorem both.atSide {s : Bits} (h : both L s) (b : Bool) : L b (s.count b) := by
  cases b
  · exact h.2
  · exact h.1

theorem expand_last (p : Runs) (b : Bool) (n : ℕ) :
    expand (p ++ [(b,n)]) = expand p ++ List.replicate (n+1) b := by
  rw [expand_append]
  simp [expand]

theorem Track.middle (t : Track (p ++ [(b,n)]) S L) {j : ℕ} (hj : 0 < j) (le : j ≤ n) :
    ¬ both L ((expand (p ++ [(b,n)])).take ((expand p).length + j)) := by
  intro h
  have a := h.atSide b
  rw [expand_last, List.take_length_add_append, List.count_append, List.take_replicate,
    Nat.min_eq_left (by omega), List.count_replicate_self] at a
  exact t.interior p b n List.prefix_rfl j hj le a

theorem expand_nil (h : expand d = []) : d = [] := by
  cases d with
  | nil => rfl
  | cons r d => simp [expand, List.replicate_succ] at h

/-- Every physical cut comes from a projected cut. -/
theorem Track.reflect (t : Track d S L) {u : Bits} (pre : u <+: expand d) (cut : both L u) :
    ∃ p, p <+: d ∧ expand p = u ∧ both S (bits p) := by
  induction d using List.reverseRecOn with
  | nil =>
    obtain rfl := List.eq_nil_of_prefix_nil pre
    exact ⟨[], List.prefix_rfl, rfl, (t.cut List.prefix_rfl).mpr cut⟩
  | append_singleton p r ih =>
    obtain ⟨b,n⟩ := r
    have a : p <+: p ++ [(b,n)] := List.prefix_append _ _
    by_cases he : u = expand (p ++ [(b,n)])
    · subst u
      exact ⟨_, List.prefix_rfl, rfl, (t.cut List.prefix_rfl).mpr cut⟩
    have hp : expand p <+: expand (p ++ [(b,n)]) := ⟨_, (expand_last _ _ _).symm⟩
    rcases compare_prefix pre hp with h | h
    · obtain ⟨q, hq, e, c⟩ := ih (t.before a) h
      exact ⟨q, hq.trans a, e, c⟩
    · by_cases e : u = expand p
      · subst u
        exact ⟨p, a, rfl, (t.cut a).mpr cut⟩
      have lo := h.length_le
      have hi := pre.length_le
      have ne := mt (prefix_length_eq pre List.prefix_rfl) he
      have ne' := mt (prefix_length_eq pre hp) e
      rw [expand_last, List.length_append, List.length_replicate] at hi ne
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lo
      exfalso
      apply t.middle (j := j) (by omega) (by omega)
      rw [← hj, ← List.prefix_iff_eq_take.mp pre]
      exact cut

def cuts (E : Ends) (s : Bits) := tally (fun i => both E (s.take i)) s.length

theorem cuts_run (E : Ends) (s : Bits) (b : Bool) (n : ℕ)
    (h : ∀ j, 0 < j → j ≤ n → ¬ both E ((s ++ List.replicate (n+1) b).take (s.length+j))) :
    cuts E (s ++ List.replicate (n+1) b) =
      cuts E s + tick (both E (s ++ List.replicate (n+1) b)) := by
  unfold cuts tally
  rw [List.length_append, List.length_replicate, sum_range_add, sum_range_succ]
  have z : (∑ i ∈ range n, tick (both E
      ((s ++ List.replicate (n+1) b).take (s.length+i+1)))) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [Nat.add_assoc]
    simp [tick, h _ (by omega) (mem_range.mp hi)]
  rw [z, zero_add]
  simp only [Nat.add_assoc,
    show s.length + (n+1) = (s ++ List.replicate (n+1) b).length by simp, List.take_length]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [List.take_append_of_le_length (mem_range.mp hi)]

theorem Track.cuts_eq (t : Track d S L) : cuts S (bits d) = cuts L (expand d) := by
  induction d using List.reverseRecOn with
  | nil => rfl
  | append_singleton p r ih =>
    obtain ⟨b,n⟩ := r
    have a := ih (t.before (List.prefix_append _ _))
    have c := t.cut List.prefix_rfl
    have mid := @Track.middle p S L b n t
    rw [bits_append, show bits [(b,n)] = List.replicate (0+1) b from rfl, expand_last] at c ⊢
    simp only [expand_last] at mid
    rw [cuts_run S _ _ _ (by intros; omega), cuts_run L _ _ _ (fun _ => mid), a, c]

theorem expand_cons (b : Bool) (n : ℕ) (d : Runs) :
    expand ((b,n) :: d) = b :: (List.replicate n b ++ expand d) := by
  simp [expand, List.replicate_succ]

theorem expand_head {v : Bits} (h : expand d = b :: v) :
    ∃ n e, d = (b,n) :: e := by
  cases d with
  | nil => cases h
  | cons r e =>
    obtain ⟨a,n⟩ := r
    rw [expand_cons] at h
    exact ⟨n,e,by rw [(List.cons.inj h).1]⟩

theorem run_le (a : Track (p ++ (b,n) :: d) S L) (c : Track (p ++ (b,m) :: e) T L)
    (h : Marked S (bits (p ++ (b,n) :: d)))
    (eq : expand ((b,n) :: d) = expand ((b,m) :: e)) : m ≤ n := by
  by_contra! lt
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le lt
  rw [expand_cons, expand_cons] at eq
  have he := (List.cons.inj eq).2
  rw [show m = n + (k+1) by omega, List.replicate_add, List.append_assoc,
    List.replicate_succ, List.cons_append] at he
  obtain ⟨j,t,rfl⟩ := expand_head (List.append_cancel_left he)
  have pre : p ++ [(b,n)] <+: p ++ (b,n) :: (b,j) :: t :=
    ⟨(b,j) :: t, by simp⟩
  have hb := (a.aligned _ pre b).mp (by
    rw [bits_append]
    exact h (bits p) b (bits t) (bits_append _ _))
  rw [expand_last, List.count_append, List.count_replicate_self] at hb
  exact c.interior p b m ⟨e, by simp⟩ (n+1) (by omega) lt hb

theorem recover_aux (a : Track (p ++ d) S L) (c : Track (p ++ e) T L)
    (h : Marked S (bits (p ++ d))) (g : Marked T (bits (p ++ e)))
    (eq : expand d = expand e) : d = e := by
  induction d generalizing e p with
  | nil => exact (expand_nil eq.symm).symm
  | cons r d ih =>
    obtain ⟨b,n⟩ := r
    obtain ⟨m,e,rfl⟩ := expand_head (eq.symm.trans (expand_cons _ _ _))
    obtain rfl := le_antisymm (run_le c a g eq.symm) (run_le a c h eq)
    rw [expand_cons, expand_cons] at eq
    have recEq := List.append_cancel_left (List.cons.inj eq).2
    have aux := ih (p := p ++ [(b,n)]) (e := e)
    simp only [List.append_assoc, List.singleton_append] at aux
    rw [aux a c h g recEq]

/-- The contact convention makes expansion injective even if neither
projected order nor the number of retained vertices is known beforehand. -/
theorem recover (a : Track d S L) (c : Track e T L) (h : Marked S (bits d))
    (g : Marked T (bits e)) (eq : expand d = expand e) : d = e :=
  recover_aux (p := []) a c h g eq

end
end Growth1324.Lower.BlockRenewal
