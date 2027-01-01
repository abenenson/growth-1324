module

public import Growth1324.Forest.Cuts.Bars

@[expose] public section

/-! # Encoding one edge of the path

A triple passing the partial test gives a row prefix and a shuffle with bars.
The second row's unmatched close count and its cleaned close marks suffice
with this encoding to recover the original shuffle and the two facing mark lists.
-/

namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {z z' : Triple} {d e : Tape} {w u p q : Bits}

theorem Legal.tail {a : Bool × Mark} (h : Legal (a :: d)) : Legal d := by
  intro l m r x y eq
  exact h (a :: l) m r x y (by rw [eq]; rfl)

theorem Legal.no_close (h : Legal ((true,none) :: d)) : (side false d).count none = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro mem
  obtain ⟨l, r, eq⟩ := List.append_of_mem mem
  obtain ⟨l', r', eq, _, _⟩ := split_side eq
  exact h [] l' r' none none (by rw [eq]; rfl) ⟨trivial, trivial⟩

/-- Consume the initial quota of bars as right closes, in order. -/
def restore : Nat → Tape → Tape
  | _, [] => []
  | k, (x,some v) :: t => (x,some v) :: restore k t
  | 0, (_,none) :: t => (true,none) :: restore 0 t
  | k+1, (_,none) :: t => (false,none) :: restore k t

theorem Legal.restore_bars (h : Legal d) :
    restore ((side false d).count none) (bars d) = d := by
  induction d with
  | nil => rfl
  | cons a d ih =>
    have r := ih h.tail
    obtain ⟨x, a⟩ := a
    cases a with
    | some v => cases x <;> simp [bars, bar, restore, show restore _ (d.map bar) = d from r]
    | none =>
      cases x
      · simp [bars, bar, restore, show restore _ (d.map bar) = d from r]
      · rw [h.no_close] at r
        simp [bars, bar, restore, h.no_close, show restore 0 (d.map bar) = d from r]

theorem tape_unique (sh : bits d = bits e) (a : side true d = side true e)
    (b : side false d = side false e) : d = e := by
  induction d generalizing e with
  | nil => cases e <;> simp_all [bits]
  | cons x d ih =>
    obtain ⟨x, u⟩ := x
    cases e with
    | nil => simp [bits] at sh
    | cons y e =>
      obtain ⟨y,v⟩ := y
      rw [bits_cons, bits_cons] at sh
      obtain ⟨rfl, he⟩ := List.cons.inj sh
      cases x
      · simp at a b
        rw [b.1, ih he a b.2]
      · simp at a b
        rw [a.1, ih he a.2 b]

theorem binary_length (w : Bits) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp <;> omega

structure Counts where
  f : Nat
  c : Nat
  o : Nat
  deriving DecidableEq

def Counts.weight (s : Counts) := 2*s.f + s.c + s.o

/-- By marks_iff the kept entries count matched opens (one per pair),
and the two counts of none count precisely the respective free endpoints. -/
noncomputable def counts (w : Bits) : Counts :=
  ⟨(clean (marks true w)).length, (marks false w).count none, (marks true w).count none⟩

theorem count_spec (w : Bits) :
    w.count true = (counts w).f + (counts w).o ∧
    w.count false = (counts w).f + (counts w).c ∧
    w.length = (counts w).weight := by
  have a := clean_length (marks true w)
  have b := clean_length (marks false w)
  rw [marks_length] at a b
  have c := (row w).pairs
  have := binary_length w
  simp only [counts, Counts.weight]
  omega

@[simp] theorem counts_nil : counts [] = ⟨0,0,0⟩ := rfl

def Step (z : Triple) (p w : Bits) : Prop :=
  ∃ d, Reads z d ∧ Legal d ∧ marks true p = side true (bars d) ∧
    marks false p = clean (marks false z.first) ∧ w = bits (bars d)

theorem step_exists (h : PartialTest z) : ∃ p w, Step z p w := by
  obtain ⟨d, hd⟩ := reads_exists h.1
  have ok := hd.test.mp h
  obtain ⟨p, hp⟩ := (row z.first).rebuild (hd.gaps ok) (by rw [hd.op, (bars_counts d).1])
  exact ⟨p, _, d, hd, ok, hp.spec.1, hp.spec.2, rfl⟩

theorem Step.closes (h : Step z p w) : marks false p = clean (marks false z.first) := by
  obtain ⟨_, _, _, _, b, _⟩ := h
  exact b

theorem Step.test (h : Step z p w) (a : marks false q = clean (marks false z.second)) :
    PartialTest ⟨p,q,w⟩ := by
  obtain ⟨d, hd, ok, op, _, rfl⟩ := h
  have g : Reads ⟨p,q,bits (bars d)⟩ (bars d) :=
    ⟨rfl, op, by rw [show (Triple.mk p q _).second = q from rfl, a, hd.cl, (bars_counts d).2.1]⟩
  exact g.test.mpr (hd.legal_bars ok)

theorem Step.prefix (h : Step z p w) : Prefix p ∧ ∀ j, ¬ UnmatchedClose p j := by
  have e : none ∉ marks false p := by rw [h.closes]; simp
  exact ⟨prefix_of_plain e, fun j un => un.2 (plain_iff.mp e j un.1)⟩

theorem Step.profile (h : Step z p w) :
    Cuts.counts p = ⟨(Cuts.counts z.first).f, 0,
      (Cuts.counts z.first).o + (Cuts.counts z.second).c⟩ := by
  obtain ⟨d, hd, _, op, cl, _⟩ := h
  simp only [Cuts.counts, op, cl, hd.op, hd.cl, (bars_counts d).1, (bars_counts d).2.2]
  rw [List.count_eq_zero_of_not_mem (plain_clean _)]

theorem Step.lengths (h : Step z p w) :
    p.length = 2 * (counts z.first).f + ((counts z.first).o + (counts z.second).c) ∧
    w.length = (counts z.first).f + ((counts z.first).o + (counts z.second).c) +
      (counts z.second).f := by
  have lp := (count_spec p).2.2
  rw [h.profile, Counts.weight] at lp
  obtain ⟨d, hd, _, _, _, rfl⟩ := h
  have e : (bits (bars d)).length = z.shuffle.length := by simp [hd.sh, bars]
  rw [e, binary_length z.shuffle, ← hd.agree.1, ← hd.agree.2,
    (count_spec z.first).1, (count_spec z.second).2.1]
  dsimp at lp
  omega

theorem Step.recover (h : Step z p w) (g : Step z' p w)
    (c : (counts z.second).c = (counts z'.second).c)
    (r : clean (marks false z.second) = clean (marks false z'.second)) :
    z.shuffle = z'.shuffle ∧ marks true z.first = marks true z'.first ∧
      marks false z.second = marks false z'.second := by
  obtain ⟨d, hd, od, ad, _, wd⟩ := h
  obtain ⟨e, he, oe, ae, _, we⟩ := g
  have eq := tape_unique (wd.symm.trans we) (ad.symm.trans ae)
    (by rw [(bars_counts d).2.1, (bars_counts e).2.1, ← hd.cl, ← he.cl, r])
  change (marks false z.second).count none = (marks false z'.second).count none at c
  rw [hd.cl, he.cl] at c
  have same : d = e := by
    have a := od.restore_bars
    rw [eq, c, oe.restore_bars] at a
    exact a.symm
  rw [hd.sh, he.sh, hd.op, he.op, hd.cl, he.cl, same]
  exact ⟨rfl, rfl, rfl⟩

end Growth1324.Forest.Cuts
