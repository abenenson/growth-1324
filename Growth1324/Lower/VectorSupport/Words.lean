module

public import Growth1324.Lower.EndpointTransfer

@[expose] public section

/-! A single projected Y block against a flat X row. At each nonroot
close insert a positive number of singleton X trees. The price counts
tree ends, whereas the test for renewal sees only the entire block. -/
namespace Growth1324.Lower.VectorSupport
open Growth1324.Forest.Trace TreeGaps BlockRenewal
noncomputable section
variable {D : Library}

/-- Number of nonroot closes. -/
def extra (D : Library) (J : List D.shape) := vertices D J - J.length

theorem length_bound (D : Library) (J : List D.shape) : J.length ≤ vertices D J := by
  induction J with
  | nil => exact le_rfl
  | cons d J ih =>
    change J.length + 1 ≤ D.order d + vertices D J
    have := D.pos d
    omega

def burst (l : ℕ) : ℕ → Bits
  | 0 => []
  | n+1 => (burst l n ++ [false]) ++ List.replicate l true

/-- Each tree ends in a root close with no following X. -/
def word (D : Library) (l : ℕ) (J : List D.shape) : Bits :=
  J.flatMap fun d => burst l (D.order d - 1) ++ [false]

private theorem burst_counts (l n : ℕ) :
    (burst l n).count false = n ∧ (burst l n).count true = n*l := by
  induction n with
  | zero => simp [burst]
  | succ n ih => simp [burst, ih.1, ih.2, Nat.succ_mul, List.count_replicate]

theorem word_counts (D : Library) (l : ℕ) (J : List D.shape) :
    (word D l J).count false = vertices D J ∧
    (word D l J).count true = extra D J * l := by
  induction J with
  | nil => simp [word, vertices, extra]
  | cons d J ih =>
    have e : extra D (d :: J) = D.order d - 1 + extra D J := by
      unfold extra
      change D.order d + vertices D J - (J.length + 1) = _
      have := D.pos d
      have := length_bound D J
      omega
    change ((burst l (D.order d - 1) ++ [false]) ++ word D l J).count false = _ ∧
      ((burst l (D.order d - 1) ++ [false]) ++ word D l J).count true = _
    rw [e, Nat.add_mul]
    have := D.pos d
    simp [ih.1, ih.2, (burst_counts l (D.order d - 1)).1,
      (burst_counts l (D.order d - 1)).2, vertices]
    omega

private theorem vertices_append (D : Library) (a b : List D.shape) :
    vertices D (a ++ b) = vertices D a + vertices D b := by simp [vertices]

private theorem mono_vertices {a b : List D.shape} (h : a <+: b) :
    vertices D a ≤ vertices D b := by
  obtain ⟨t,rfl⟩ := h
  rw [vertices_append]
  omega

private theorem inside {a J : List D.shape} {d : D.shape}
    (h : a ++ [d] <+: J) {i : ℕ} (lo : vertices D a < i)
    (hi : i < vertices D a + D.order d) : ¬ AtEnd D.order J i := by
  rintro ⟨b,hb,rfl⟩
  change vertices D a < vertices D b at lo
  change vertices D b < _ at hi
  have ha := (List.prefix_append a [d]).trans h
  rcases compare_prefix ha hb with e | e
  · rcases compare_prefix h hb with g | g
    · have := mono_vertices (D := D) g
      rw [vertices_append, show vertices D [d] = D.order d by simp [vertices]] at this
      omega
    · have el := e.length_le
      have gl := g.length_le
      simp only [List.length_append, List.length_cons, List.length_nil] at gl
      by_cases he : a.length = b.length
      · exact lo.ne (congrArg (vertices D) (prefix_length_eq ha hb he))
      · have eq := prefix_length_eq h hb (by simp; omega)
        rw [← eq, vertices_append] at hi
        simp [vertices] at hi
  · exact lo.not_ge (mono_vertices e)

private theorem snoc_eq {s t : Bits} {b c : Bool} (h : s ++ [b] = t ++ [c]) :
    b = c ∧ s = t := by
  simpa using congrArg List.reverse h

private def Contacts (Y : ℕ → Prop) (s : Bits) :=
  ∀ u v : Bits, s = u ++ false :: false :: v → Y ((u ++ [false]).count false)

private def Ready (Y : ℕ → Prop) (s : Bits) :=
  Contacts Y s ∧ (Y (s.count false) ∨ ∃ t : Bits, s = t ++ [true])

private theorem extend {Y : ℕ → Prop} {s : Bits} (h : Contacts Y s) (b : Bool)
    (ok : b = false → ∀ t : Bits, s = t ++ [false] → Y (s.count false)) :
    Contacts Y (s ++ [b]) := by
  intro u v e
  cases v using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl, eq⟩ := snoc_eq (t := u ++ [false]) (c := false) (by simpa using e)
    rw [← eq]
    exact ok rfl u eq
  | append_singleton v a =>
    exact h u v (snoc_eq (b := b) (c := a) (s := s)
      (t := u ++ false :: false :: v) (by simpa using e)).2

private theorem closeY {Y : ℕ → Prop} {s : Bits} (h : Ready Y s) :
    Contacts Y (s ++ [false]) := by
  apply extend h.1
  intro _ t ht
  rcases h.2 with y | ⟨v,hv⟩
  · exact y
  · exact Bool.noConfusion (snoc_eq (ht.symm.trans hv)).1

private theorem xrun {Y : ℕ → Prop} {s : Bits} (h : Contacts Y s) {l : ℕ} (hl : 0 < l) :
    Ready Y (s ++ List.replicate l true) := by
  have aux (n : ℕ) : Contacts Y (s ++ List.replicate n true) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [List.replicate_add, ← List.append_assoc]
      exact extend ih true (by simp)
  refine ⟨aux _, Or.inr ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  exact ⟨s ++ List.replicate k true, by
    rw [Nat.succ_eq_add_one, List.replicate_add, List.append_assoc]; rfl⟩

private theorem burst_ready {Y : ℕ → Prop} {s : Bits} (h : Ready Y s)
    {l : ℕ} (hl : 0 < l) (n : ℕ) : Ready Y (s ++ burst l n) := by
  induction n with
  | zero => simpa [burst]
  | succ n ih =>
    rw [burst, ← List.append_assoc, ← List.append_assoc]
    exact xrun (closeY ih) hl

private theorem cuts_snoc (E : Ends) (s : Bits) (b : Bool) :
    cuts E (s ++ [b]) = cuts E s + tick (both E (s ++ [b])) :=
  cuts_run E s b 0 (by intros; omega)

private theorem burst_cuts {a J : List D.shape} {d : D.shape}
    (h : a ++ [d] <+: J) (x : List D.shape) (l n : ℕ) (hn : n < D.order d) :
    cuts (treeEnds D x J) (word D l a ++ burst l n) =
      cuts (treeEnds D x J) (word D l a) := by
  induction n with
  | zero => simp [burst]
  | succ n ih =>
    let s := word D l a ++ burst l n
    have no (k : ℕ) : ¬ both (treeEnds D x J) ((s ++ [false]) ++ List.replicate k true) := by
      intro hb
      have hy : AtEnd D.order J (((s ++ [false]) ++ List.replicate k true).count false) := hb.2
      simp [s, (word_counts D l a).1, (burst_counts l n).1, List.count_replicate] at hy
      exact inside h (by omega) (by omega) hy
    have eq (k : ℕ) : cuts (treeEnds D x J) ((s ++ [false]) ++ List.replicate k true) =
        cuts (treeEnds D x J) s := by
      induction k with
      | zero =>
        have hb := no 0
        simp only [List.replicate_zero, List.append_nil] at hb ⊢
        rw [cuts_snoc]
        simp [tick, hb]
      | succ k hk =>
        have hb := no (k+1)
        rw [List.replicate_add, ← List.append_assoc, List.replicate_one] at hb ⊢
        rw [cuts_snoc, hk]
        rw [tick, ite_eq_right hb, Nat.add_zero]
    rw [burst, ← List.append_assoc, ← List.append_assoc]
    exact (eq l).trans (ih (by omega))

private theorem flat_end {j : Fin D.m} {i : ℕ} (hi : i ≤ j.val + 1) :
    AtEnd D.order (flat j).val i := by
  refine ⟨List.replicate i D.single, ?_, by simp [D.one]⟩
  exact ⟨List.replicate (j.val + 1 - i) D.single, by
    rw [← List.replicate_add, Nat.add_sub_of_le hi]; rfl⟩

private theorem word_ok {J a : List D.shape} {l : ℕ} (hl : 0 < l)
    (ha : a <+: J) {j : Fin D.m} (hj : (word D l J).count true = j.val + 1) :
    Ready (AtEnd D.order J) (word D l a) ∧
    cuts (treeEnds D (flat j).val J) (word D l a) = a.length := by
  induction a using List.reverseRecOn with
  | nil =>
    exact ⟨⟨by simp [Contacts, word], Or.inl ⟨[], List.nil_prefix, rfl⟩⟩,
      by simp [word, cuts, tally]⟩
  | append_singleton a d ih =>
    obtain ⟨r,c⟩ := ih ((List.prefix_append a [d]).trans ha)
    have endY : AtEnd D.order J ((word D l (a ++ [d])).count false) :=
      ⟨_, ha, (word_counts D l _).1⟩
    have endX : AtEnd D.order (flat j).val ((word D l (a ++ [d])).count true) := by
      apply flat_end
      obtain ⟨v,rfl⟩ := ha
      rw [← hj]
      simp only [word, List.flatMap_append, List.count_append]
      omega
    have hw : word D l (a ++ [d]) =
        (word D l a ++ burst l (D.order d - 1)) ++ [false] := by simp [word]
    refine ⟨⟨hw.symm ▸ closeY (burst_ready r hl (D.order d - 1)), Or.inl endY⟩, ?_⟩
    have e : both (treeEnds D (flat j).val J) (word D l (a ++ [d])) := ⟨endX,endY⟩
    rw [hw] at e ⊢
    rw [cuts_snoc, burst_cuts ha _ _ _ (by have := D.pos d; omega), c]
    rw [tick, ite_eq_left e]
    simp

private theorem starts (D : Library) (l : ℕ) (J : Index D) :
    ∃ t : Bits, word D l J.val = false :: t := by
  have aux (n : ℕ) : ∀ t : Bits, ∃ u : Bits, burst l n ++ false :: t = false :: u := by
    induction n with
    | zero => intro t; exact ⟨t,rfl⟩
    | succ n ih =>
      intro t
      rw [burst, List.append_assoc, List.append_assoc]
      exact ih _
  obtain ⟨_ | ⟨d,a⟩,h⟩ := J
  · exact False.elim (h.1 rfl)
  change ∃ t, (burst l (D.order d - 1) ++ [false]) ++ word D l a = false :: t
  rw [List.append_assoc]
  exact aux _ _

private theorem endsY (D : Library) (l : ℕ) (J : Index D) :
    ∃ t : Bits, word D l J.val = t ++ [false] := by
  obtain ⟨a,h⟩ := J
  cases a using List.reverseRecOn with
  | nil => exact False.elim (h.1 rfl)
  | append_singleton a d =>
    exact ⟨word D l a ++ burst l (D.order d - 1), by simp [word]⟩

private theorem simple_word (D : Library) (l : ℕ) (J I : Index D) :
    Simple (blockEnds I [J]) (word D l J.val) := by
  rintro u ⟨v,e⟩ h
  have y : AtEnd (fun i : Index D => vertices D i.val) [J] (u.count false) := h.2
  obtain ⟨_ | ⟨a,t⟩,ht,hy⟩ := y
  · left
    obtain ⟨s,hs⟩ := starts D l J
    cases u with
    | nil => rfl
    | cons b u =>
      obtain ⟨rfl,_⟩ := List.cons.inj (e.trans hs)
      simp at hy
  · right
    obtain ⟨w,hw⟩ := ht
    obtain ⟨ea,h0⟩ := List.cons.inj hw
    subst a
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hy
    have z := (word_counts D l J.val).1
    rw [← e, List.count_append] at z
    cases v using List.reverseRecOn with
    | nil => simpa using e
    | append_singleton v b =>
      obtain ⟨s,hs⟩ := endsY D l J
      rw [← List.append_assoc] at e
      obtain ⟨rfl,_⟩ := snoc_eq (e.trans hs)
      simp [List.count_append, hy] at z

/-- The only shape-dependent test for the word is the restricted language.
Counts, required contacts, primitivity and the exact price follow here. -/
theorem block_word {Q : Test D} {J : Index D} {j : Fin D.m} {l : ℕ} (hl : 0 < l)
    (hj : extra D J.val * l = j.val + 1)
    (hq : Q (flat j) [J] (word D l J.val)) (p : ℝ) :
    IsPrimitive Q (flat j) [J] (word D l J.val) ∧
    projectedV D p (flat j).val (shapes [J]) (word D l J.val) = (1-p)^(j.val+1) := by
  have h := (word_counts D l J.val).2.trans hj
  obtain ⟨r,c⟩ := word_ok hl List.prefix_rfl h
  have hs : shapes [J] = J.val := by simp [shapes]
  constructor
  · refine ⟨by simpa [flat, vertices, D.one] using h,
      by rw [hs]; exact (word_counts D l _).1, ?_, simple_word D l J _, hq⟩
    rw [hs]
    intro u b v e
    cases b with
    | false => exact r.1 u v e
    | true =>
      apply flat_end
      rw [e, List.count_append] at h
      simp at h
      simp
      omega
  · rw [hs, projectedV, c, Nat.add_sub_cancel]
    simp [flat]

/-- The first primitive has one X root and no Y blocks. -/
theorem lone_word {Q : Test D} {j : Fin D.m} (hj : j.val = 0)
    (hq : Q (flat j) [] [true]) (p : ℝ) :
    IsPrimitive Q (flat j) [] [true] ∧
    projectedV D p (flat j).val (shapes []) [true] = 1 := by
  constructor
  · refine ⟨by simp [flat, vertices, D.one, hj], rfl, ?_, ?_, hq⟩
    · intro u b v e
      have := congrArg List.length e
      simp at this
      omega
    · rintro (_ | ⟨a,t⟩) ⟨v,e⟩ _
      · exact Or.inl rfl
      · obtain ⟨rfl,h⟩ := List.cons.inj e
        exact Or.inr (by rw [(List.append_eq_nil_iff.mp h).1])
  · have he : both (treeEnds D (flat j).val (shapes [])) [true] :=
      ⟨flat_end (j := j) (by simp), ⟨[], List.prefix_rfl, rfl⟩⟩
    have hc : cuts (treeEnds D (flat j).val (shapes [])) [true] = 1 := by
      simp [cuts, tally, tick, he]
    rw [projectedV, hc]
    simp [flat, hj, shapes]

end
end Growth1324.Lower.VectorSupport
