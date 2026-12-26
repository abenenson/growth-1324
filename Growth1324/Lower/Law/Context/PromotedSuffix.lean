module

public import Growth1324.Lower.Law.SiblingLabels
public import Mathlib.Data.List.Forall2

/-! # Information retained by a promoted suffix

Each entry of the path is a root flag and the forest of already visited
siblings of the next vertex. The end gap is handled separately.
-/
@[expose] public section
namespace Domino.Motif
open Forest Checker.Direct.Cuts

inductive Promotes : Forest → Forest → Prop
  | refl (f : Forest) : Promotes f f
  | step {f g : Forest} (h : Promotes f g) : Promotes f (promote g)

theorem Promotes.trans {f g k : Forest} (h : Promotes f g) (u : Promotes g k) :
    Promotes f k := by
  induction u with
  | refl => exact h
  | step _ ih => exact .step ih

theorem Promotes.le {f g : Forest} (h : Promotes f g) : nodes g ≤ nodes f := by
  induction h with
  | refl => exact le_rfl
  | @step g _ ih =>
    by_cases e : g = .nil
    · simp [e,promote,nodes]
    exact (promote_lt e).le.trans ih

namespace Context

abbrev Entry := Bool × Forest

def scan (root : Bool) (prev : Forest) : Forest → List Entry
  | .nil => []
  | .node c f => (root,prev) ::
      (scan false .nil c ++ scan root (prev.join (.node c .nil)) f)

def trace := scan true .nil
def gaps (f : Forest) := (trace f).map Prod.snd

/-- At a retained nonroot both the flag and the sibling forest are exact. -/
def Matches (small large : Entry) : Prop :=
  Promotes large.2 small.2 ∧ (small.1 = false → large = small)

theorem scan_length (b : Bool) (a f : Forest) : (scan b a f).length = nodes f := by
  induction f generalizing b a with
  | nil => rfl
  | node c f hc hf => simp only [scan,List.length_cons,List.length_append,hc,hf,nodes]

theorem scan_join (b : Bool) (a f g : Forest) :
    scan b a (f.join g) = scan b a f ++ scan b (a.join f) g := by
  induction f generalizing a with
  | nil => simp [join,scan]
  | node c f _ ih => simp [join,scan,ih,join_assoc]

private theorem combine {v w x y : List Entry} (a : List.Forall₂ Matches v w)
    (b : List.Forall₂ Matches x y) : List.Forall₂ Matches (v++x) (w++y) := by
  induction a with
  | nil => exact b
  | cons t _ ih => exact .cons t ih

private theorem identical (l : List Entry) : List.Forall₂ Matches l l :=
  List.forall₂_same.mpr fun _ _ ↦ ⟨.refl _,fun _ ↦ rfl⟩

private theorem compose {v w x : List Entry} (a : List.Forall₂ Matches v w)
    (b : List.Forall₂ Matches w x) : List.Forall₂ Matches v x := by
  refine List.forall₂_of_length_eq_of_get (a.length_eq.trans b.length_eq) fun i hv hx ↦ ?_
  have hw : i < w.length := a.length_eq ▸ hv
  have p := a.get hv hw
  have q := b.get hw hx
  exact ⟨q.1.trans p.1,fun h ↦ (q.2 (by rw [p.2 h]; exact h)).trans (p.2 h)⟩

private theorem top (b : Bool) (f : Forest) :
    List.Forall₂ Matches (trace f) (scan b .nil f) := by
  have aux (a : Forest) : List.Forall₂ Matches (scan true a f) (scan b a f) := by
    induction f generalizing a with
    | nil => exact .nil
    | node c g _ ih =>
      exact .cons ⟨.refl _,by simp⟩ (combine (identical _) (ih _))
  exact aux .nil

private theorem shifted (c p f : Forest) :
    List.Forall₂ Matches (scan true (c.join p) f) (scan true (.node c p) f) := by
  induction f generalizing p with
  | nil => exact .nil
  | node a f _ ih =>
    rw [scan,scan,join_assoc,join]
    exact .cons ⟨.step (.refl (.node c p)),by simp⟩ (combine (identical _) (ih _))

theorem drop_root (c f : Forest) :
    List.Forall₂ Matches (trace (promote (.node c f))) ((trace (.node c f)).drop 1) := by
  simp only [trace,scan,promote,scan_join,join,List.drop_succ_cons,List.drop_zero]
  exact combine (top false c) (by simpa using shifted c .nil f)

/-- A whole promoted suffix of any depth, in its actual order. -/
theorem retained {f g : Forest} (h : Promotes f g) :
    List.Forall₂ Matches (trace g) ((trace f).drop (nodes f-nodes g)) := by
  induction h with
  | refl => rw [Nat.sub_self,List.drop_zero]; exact identical _
  | @step g h ih =>
    cases g with
    | nil => exact ih
    | node c p =>
      have e := h.le
      have hh := compose (drop_root c p) (List.forall₂_drop 1 ih)
      rw [List.drop_drop] at hh
      have d : nodes f - nodes (.node c p) + 1 = nodes f - nodes (promote (.node c p)) := by
        simp only [nodes,promote,nodes_join] at e ⊢
        omega
      rwa [d] at hh

/-- At a retained root the actual preceding siblings promote to the
description. At a nonroot the actual siblings agree exactly. -/
theorem entry {f g : Forest} (h : Promotes f g) {i : ℕ} (hi : i < nodes g) :
    ∃ small large : Entry, (trace g)[i]? = some small ∧
      (trace f)[nodes f - nodes g + i]? = some large ∧
      Promotes large.2 small.2 ∧ (small.1 = false → large = small) := by
  have a : i < (trace g).length := by simpa [trace,scan_length]
  have b : i < ((trace f).drop (nodes f-nodes g)).length := (retained h).length_eq ▸ a
  refine ⟨_,_,List.getElem?_eq_getElem a,?_,(retained h).get a b⟩
  rw [← List.getElem?_drop]
  exact List.getElem?_eq_getElem b

/-- The two root flags can be forgotten without changing any gap. -/
theorem forget (a f : Forest) (b : Bool) :
    (scan b a f).map Prod.snd = (scan true a f).map Prod.snd := by
  induction f generalizing a with
  | nil => rfl
  | node c f _ ih => simp [scan,ih]

theorem gap_length (f : Forest) : (gaps f).length = nodes f := by
  rw [gaps,List.length_map,trace,scan_length]

/-- The vertices of the next sibling prefix are exactly those
following the current completed sibling forest in its traversal. -/
theorem gaps_join (p f : Forest) :
    gaps (p.join f) = gaps p ++ (scan true p f).map Prod.snd := by
  rw [gaps,trace,scan_join,List.map_append]
  rfl

theorem gaps_node (c f : Forest) :
    gaps (.node c f) = .nil :: (gaps c ++ (scan true (.node c .nil) f).map Prod.snd) := by
  rw [gaps,trace,scan,List.map_cons,List.map_append,forget _ c]
  rfl

/-- A gap is justified by a completed segment immediately before it. -/
def Valid (past : List Forest) : List Forest → Prop
  | [] => True
  | g :: gs => (∃ u, past = u ++ gaps g) ∧ Valid (past ++ [g]) gs

theorem valid_append (p l r : List Forest) :
    Valid p (l++r) ↔ Valid p l ∧ Valid (p++l) r := by
  induction l generalizing p with
  | nil => simp [Valid]
  | cons a l ih => simp only [List.cons_append,Valid,ih,List.append_assoc,
      List.nil_append,and_assoc]

theorem valid_scan (p : List Forest) (a f : Forest) :
    Valid (p ++ gaps a) ((scan true a f).map Prod.snd) := by
  induction f generalizing p a with
  | nil => trivial
  | node c f hc hf =>
    rw [scan,List.map_cons,Valid,List.map_append,valid_append,forget _ c]
    refine ⟨⟨p,rfl⟩,?_,?_⟩
    · simpa only [gaps,trace,scan,List.map_nil,List.append_nil] using
        hc (p ++ gaps a ++ [a]) .nil
    · have eq : gaps (a.join (.node c .nil)) = gaps a ++ [a] ++ gaps c := by
        rw [gaps_join,scan,List.map_cons,List.map_append,forget _ c]
        simp only [scan,List.map_nil,List.append_nil,List.append_assoc,List.singleton_append]
        rfl
      have step := hf p (a.join (.node c .nil))
      rw [eq] at step
      simpa only [List.append_assoc,gaps,trace] using step

/-- The end gap is the entire list. It has the same justification as
every internal gap, including the first with empty history. -/
theorem valid (f : Forest) : Valid [] (gaps f ++ [f]) := by
  rw [valid_append]
  exact ⟨valid_scan [] .nil f,⟨⟨[],rfl⟩,trivial⟩⟩

theorem Valid.at_gap {p l : List Forest} (h : Valid p l) {i : ℕ} {g : Forest}
    (hi : l[i]? = some g) : ∃ u, p ++ l.take i = u ++ gaps g := by
  induction l generalizing p i with
  | nil => simp at hi
  | cons a l ih =>
    rw [Valid] at h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hi
      subst a
      simpa using h.1
    | succ i =>
      simpa only [List.append_assoc,List.singleton_append,List.take_succ_cons] using
        ih h.2 (i := i) (by simpa using hi)

/-- The gap list used for reconstruction is part of the true traversal. -/
theorem contained (f : Forest) {i : ℕ} {g : Forest}
    (hi : (gaps f ++ [f])[i]? = some g) :
    ∃ u, u.length + nodes g = i ∧ (gaps f ++ [f]).take i = u ++ gaps g := by
  obtain ⟨u,hu⟩ := (valid f).at_gap hi
  rw [List.nil_append] at hu
  refine ⟨u,?_,hu⟩
  have h := congrArg List.length hu
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hi
  rw [List.length_take,min_eq_left hlt.le,List.length_append,gap_length] at h
  exact h.symm

end Context
end Domino.Motif
