module
prelude
public import Growth1324.Upper.Keys.Ranks.RankShape

@[expose] public section
namespace Graph

variable {k t : Key} {s a : Nat} {r : Fin 8}

theorem layout_link {w : Window} (h : w.base < 8) (start : Nat)
    (e : w.atReserve r = .go t s) :
    let v := layout start w
    0 < v.width ∧ v.width ≤ 8 ∧
      start + within t = v.base + v.off r ∧ s = v.entr r := by
  cases w with
  | finish => cases e
  | fixed t =>
    cases e
    simp [layout,Win.off,Win.entr]
  | entry t b =>
    cases e
    simp [layout,Win.off,Win.entr]
  | digit l x y st b =>
    cases e
    change b < 8 at h
    simp only [layout,Win.off,Win.entr]
    rw [low_digit,low_digit l x y st b]
    exact ⟨by omega,by omega,by omega,trivial⟩

theorem layout_finish {w : Window} {l : Nat} (start : Nat)
    (e : w.atReserve r = .done l) : layout start w = ⟨0,0,none⟩ := by
  cases w <;> cases e
  rfl

theorem next_window (h : Valid k) (e : stop k r.val = .go t s) :
    let v := win (rank k)
    0 < v.width ∧ v.width ≤ 8 ∧ rank t = v.base + v.off r ∧ s = v.entr r := by
  have hl := (next_valid h r e).2.2.1
  have hw := (window_stop k r).trans e
  rw [win_rank h,rank,hl]
  exact layout_link (window_bound h).1 _ hw

theorem next_rank (h : Valid k) (e : stop k r.val = .go t s) :
    rank t = (win (rank k)).base + (win (rank k)).off r ∧ s = (win (rank k)).entr r := by
  exact (next_window h e).2.2

theorem finish_window (h : Valid k) {l : Nat} (e : stop k r.val = .done l) :
    win (rank k) = ⟨0,0,none⟩ := by
  rw [win_rank h]
  exact layout_finish _ ((window_stop k r).trans e)

theorem terminal_window (h : Valid k) (r : Fin 8) :
    (win (rank k)).width = 0 ↔ stop k r.val = .done k.label := by
  constructor
  · intro hz
    cases e : stop k r.val with
    | done l => rw [((terminal h r).mp e).1]
    | go t s => exact False.elim (Nat.ne_of_gt (next_window h e).1 hz)
  · intro e
    rw [finish_window h e]

theorem window_width (h : Valid k) : (win (rank k)).width ≤ 8 := by
  cases e : stop k (0 : Fin 8).val with
  | done l => rw [finish_window h e]; exact Nat.zero_le _
  | go t s => exact (next_window h e).2.1

/-- Every position is attained by choosing its own offset. This also
checks the inverse, terminal tag, entrance, and strict size descent. -/
theorem slot_spec (h : Valid k) {i : Nat} (hi : i < (win (rank k)).width) :
    let v := win (rank k)
    let b := v.base+i
    let q : Fin 8 := ⟨i,Nat.lt_of_lt_of_le hi (window_width h)⟩
    b < 520198 ∧ Valid (unrank b) ∧ rank (unrank b) = b ∧
      stop k i = .go (unrank b) (v.entr q) ∧ v.entr q < 8 ∧
      (unrank b).label = k.label ∧ size (unrank b) + 1 = size k := by
  let q : Fin 8 := ⟨i,Nat.lt_of_lt_of_le hi (window_width h)⟩
  cases e : stop k q.val with
  | done l =>
    rw [finish_window h e] at hi
    exact False.elim (Nat.not_lt_zero _ hi)
  | go t s =>
    obtain ⟨ht,hs,hl,_⟩ := next_valid h q e
    obtain ⟨hr,he⟩ := next_rank h e
    have off : (win (rank k)).off q = i :=
      Nat.min_eq_right (show i ≤ (win (rank k)).width - 1 by omega)
    rw [off] at hr
    have inv := unrank_rank ht
    rw [hr] at inv
    have hd := next_size h q e
    have lt := rank_lt ht
    rw [hr] at lt
    dsimp only
    rw [inv]
    exact ⟨lt,ht,hr,by rw [he],he ▸ hs,hl,hd⟩
/-- For a valid key, the ranks reached by nonterminal choices are exactly the window from `base` up to but excluding `base + width`. -/
theorem window_exact (h : Valid k) (a : Nat) :
    (∃ r : Fin 8, ∃ t s, stop k r.val = .go t s ∧ rank t = a) ↔
      (win (rank k)).base ≤ a ∧ a < (win (rank k)).base + (win (rank k)).width := by
  constructor
  · rintro ⟨r,t,s,e,rfl⟩
    obtain ⟨hp,_,hr,_⟩ := next_window h e
    rw [hr,Win.off]
    omega
  · rintro ⟨le,lt⟩
    let i := a - (win (rank k)).base
    have hi : i < (win (rank k)).width := by unfold i; omega
    obtain ⟨_,_,hr,e,_⟩ := slot_spec h hi
    exact ⟨⟨i,Nat.lt_of_lt_of_le hi (window_width h)⟩,_,_,e,hr.trans (Nat.add_sub_of_le le)⟩

theorem window_range (h : Valid k) :
    (win (rank k)).base + (win (rank k)).width ≤ 520198 := by
  by_cases hz : (win (rank k)).width = 0
  · have e := (terminal_window h 0).mp hz
    rw [finish_window h e]
    exact Nat.zero_le _
  · have lt := (slot_spec h (i := (win (rank k)).width - 1) (by omega)).1
    omega

theorem indexed_window (ha : a < 520198) :
    (win a).width ≤ 8 ∧ (win a).base + (win a).width ≤ 520198 ∧
    ∀ b, ((win a).base ≤ b ∧ b < (win a).base + (win a).width) ↔
      ∃ r : Fin 8, ∃ t s, stop (unrank a) r.val = .go t s ∧ rank t = b := by
  obtain ⟨h,e⟩ := rank_unrank ha
  have width := window_width h
  have bound := window_range h
  have exactness := window_exact h
  rw [e] at width bound exactness
  exact ⟨width,bound,fun b => (exactness b).symm⟩

end Graph
