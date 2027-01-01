module

public import Growth1324.Lower.BlockRenewal.Lift

@[expose] public section

/-! A board remembers a physical shuffle and the fixed split of the
destination, with no source cuts recorded. -/
namespace Growth1324.Lower.BlockRenewal
open Growth1324.Forest.Trace TreeGaps DecoratedStacks
noncomputable section
variable {D : Library}

theorem glue_append (l k : List (Block D)) : glue (l ++ k) = glue l ++ glue k := by
  simp [glue]

theorem glue_size (l : List (Block D)) :
    size (glue l) = (l.map (fun i => size i.val)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change size (a.val ++ glue l) = _
    rw [size_append, ih, List.map_cons, List.sum_cons]

theorem glue_nil {l : List (Block D)} (e : glue l = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l => exact (a.property.1 (List.append_eq_nil_iff.mp e).1).elim

theorem glue_pre {l k t : List (Block D)} (h : l <+: t) (g : k <+: t)
    (a : size (glue l) ≤ size (glue k)) : l <+: k := by
  rcases compare_prefix h g with e | ⟨w,rfl⟩
  · exact e
  · rw [glue_append, size_append] at a
    rw [glue_nil (size_zero (show size (glue w) = 0 by omega)), List.append_nil]

def Simple (E : Ends) (s : Bits) := ∀ u, u <+: s → both E u → u = [] ∨ u = s

theorem Track.simple {d : Runs} {S L : Ends} (h : Track d S L)
    (s : Simple S (bits d)) : Simple L (expand d) := by
  intro u pre cut
  obtain ⟨p,hp,rfl,c⟩ := h.reflect pre cut
  have pb : bits p <+: bits d := by
    obtain ⟨t,rfl⟩ := hp
    exact ⟨_, (bits_append _ _).symm⟩
  rcases s _ pb c with e | e
  · have : p = [] := by simpa [bits] using e
    exact Or.inl (by rw [this]; rfl)
  · have := prefix_length_eq hp List.prefix_rfl (by simpa [bits] using congrArg List.length e)
    exact Or.inr (congrArg expand this)

structure Board (D : Library) where
  x : Forest
  y : List (Block D)
  s : Bits

namespace Board
variable {a b c d : Board D}
def empty (D : Library) : Board D := ⟨[],[],[]⟩
def cat (a b : Board D) : Board D := ⟨a.x ++ b.x, a.y ++ b.y, a.s ++ b.s⟩
def joined (a : Board D) := Join a.x (glue a.y) a.s
def legal (a : Board D) := Legal a.x (glue a.y) a.s
def atomic (a : Board D) := a.joined ∧ a.s ≠ [] ∧ Simple (fixed a.x a.y) a.s

theorem ext (x : a.x = b.x) (y : a.y = b.y) (s : a.s = b.s) : a = b := by
  cases a
  cases b
  congr

theorem cat_legal (ha : a.legal) (hb : b.legal) : (a.cat b).legal := by
  simp only [legal, cat, glue_append]
  exact (legal_append_iff (join_iff.mpr ha.1) (join_iff.mpr hb.1)).mpr ⟨ha,hb⟩

theorem cat_V (ha : a.joined) (b : Board D) (hb : b.joined) {r : ℝ} (hr : r < 1) :
    V r (a.cat b).x (glue (a.cat b).y) (a.cat b).s =
      V r a.x (glue a.y) a.s * V r b.x (glue b.y) b.s := by
  simp only [cat, glue_append]
  have h : Split (a.x ++ b.x) (glue a.y ++ glue b.y) (a.s ++ b.s) a.s.length
      ⟨a.x,b.x,glue a.y,glue b.y,a.s,b.s⟩ := ⟨rfl,rfl,rfl,rfl,ha,hb⟩
  exact h.weight_mul (w_pos hr)

theorem first (ha : a.atomic) (hb : b.atomic) (h : a.cat c = b.cat d)
    (pre : a.s <+: b.s) : a = b := by
  have hx : a.x ++ c.x = b.x ++ d.x := congrArg Board.x h
  have hy : a.y ++ c.y = b.y ++ d.y := congrArg Board.y h
  have le (i : Bool) : a.s.count i ≤ b.s.count i := by
    obtain ⟨u,e⟩ := pre
    rw [← e, List.count_append]
    omega
  have px : a.x <+: b.x := by
    obtain ⟨u,e,_⟩ := split_le hx (by rw [← ha.1.1, ← hb.1.1]; exact le true)
    exact ⟨u,e.symm⟩
  have py := glue_pre (List.prefix_append a.y c.y)
    (show b.y <+: a.y ++ c.y from ⟨_,hy.symm⟩) (by rw [← ha.1.2, ← hb.1.2]; exact le false)
  have cut : both (fixed b.x b.y) a.s := by
    obtain ⟨u,hu⟩ := px
    exact ⟨⟨a.x,u,hu.symm,ha.1.1⟩, ⟨a.y,py,ha.1.2.trans (glue_size _)⟩⟩
  have eq := (hb.2.2 _ pre cut).resolve_left ha.2.1
  have ex := (split_eq hx (by rw [← ha.1.1, ← hb.1.1, eq])).1
  have py' := glue_pre (List.prefix_append b.y d.y)
    (show a.y <+: b.y ++ d.y from ⟨_,hy⟩) (by rw [← ha.1.2, ← hb.1.2, eq])
  exact ext ex (prefix_length_eq py List.prefix_rfl (le_antisymm py.length_le py'.length_le)) eq

theorem peel (ha : a.atomic) (hb : b.atomic) (h : a.cat c = b.cat d) : a = b ∧ c = d := by
  have eq : a.s ++ c.s = b.s ++ d.s := congrArg Board.s h
  have e : a = b := by
    rcases compare_prefix (List.prefix_append a.s c.s)
      (show b.s <+: a.s ++ c.s from ⟨_,eq.symm⟩) with p | p
    · exact first ha hb h p
    · exact (first hb ha h.symm p).symm
  subst b
  exact ⟨rfl, ext (List.append_cancel_left (congrArg Board.x h))
    (List.append_cancel_left (congrArg Board.y h)) (List.append_cancel_left eq)⟩

def blank (F : Block D) : Board D := ⟨[], [F], (initial F.val).val⟩

theorem blank_legal (F : Block D) : (blank F).legal := by
  simpa [legal, blank, glue] using (initial F.val).property

theorem blank_atomic (F : Block D) : (blank F).atomic := by
  have j := join_iff.mpr (blank_legal F).1
  have n : size F.val ≠ 0 := fun h => F.property.1 (size_zero h)
  refine ⟨j, by simp [blank, initial, n], ?_⟩
  intro u pre cut
  obtain ⟨p,h,e⟩ := cut.2
  change p <+: [F] at h
  have hf : u.count false = 0 ∨ u.count false = size F.val := by
    rw [List.prefix_iff_eq_take.mp h] at e
    cases hl : p.length with
    | zero => exact Or.inl (by simpa [hl] using e)
    | succ k => exact Or.inr (by simpa [hl] using e)
  obtain ⟨t,eq⟩ := pre
  have a := j.1
  have b := j.2
  rw [← eq, List.count_append, show size (blank F).x = 0 from rfl] at a
  rw [← eq, List.count_append, show glue (blank F).y = F.val by simp [blank, glue]] at b
  have := Growth1324.Forest.Cuts.binary_length u
  have := Growth1324.Forest.Cuts.binary_length t
  rcases hf with h | h
  · exact Or.inl (List.length_eq_zero_iff.mp (by omega))
  · rw [← eq, List.length_eq_zero_iff.mp (show t.length = 0 by omega), List.append_nil]
    exact Or.inr rfl

end Board
end
end Growth1324.Lower.BlockRenewal
