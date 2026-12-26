module

public import Mathlib.Data.List.Basic

/-! # Forest traversals, encoding and inversion

A node holds a child forest and its remaining siblings. The second traversal
reverses all sibling lists, including the list of roots.
-/
@[expose] public section
namespace Domino

inductive Forest
  | nil
  | node (child rest : Forest)
  deriving DecidableEq

namespace Forest

def join : Forest → Forest → Forest
  | nil, g => g
  | node c r, g => node c (r.join g)

/-- Reverse each sibling list. -/
def mirror : Forest → Forest
  | nil => nil
  | node c r => r.mirror.join (node c.mirror nil)

/-- Contour with true for a vertex entrance. -/
def path : Forest → List Bool
  | nil => []
  | node c r => true :: (c.path ++ false :: r.path)

/-- Parser for an arbitrary continuation of completed forests.
A close starts a child list. An open returns that list to its parent. -/
def parseStep : Bool → List Forest → List Forest
  | false, s => nil :: s
  | true, c :: r :: s => node c r :: s
  | true, _ => []

def parse (w : List Bool) := (w.foldr parseStep [nil]).headD nil

end Forest


namespace Forest

@[simp] theorem join_nil (f : Forest) : f.join nil = f := by
  induction f <;> simp_all [join]

theorem join_assoc (a b c : Forest) : (a.join b).join c = a.join (b.join c) := by
  induction a <;> simp_all [join]

@[simp] theorem mirror_join (f g : Forest) : (f.join g).mirror = g.mirror.join f.mirror := by
  induction f <;> simp_all [join, mirror, join_assoc]

@[simp] theorem mirror_mirror (f : Forest) : f.mirror.mirror = f := by
  induction f <;> simp_all [mirror,join]

@[simp] theorem path_join (f g : Forest) : (f.join g).path = f.path ++ g.path := by
  induction f <;> simp_all [path,join]

/-- Mirror reverses the contour and interchanges opens and closes. -/
theorem path_mirror (f : Forest) : f.mirror.path = f.path.reverse.map (!·) := by
  induction f <;> simp_all [path,mirror]

theorem fold_path (f : Forest) (s : List Forest) :
    f.path.foldr parseStep (nil :: s) = f :: s := by
  induction f generalizing s with
  | nil => rfl
  | node c r ih ir =>
    simp only [path, List.foldr_cons, List.foldr_append, ir]
    rw [show parseStep false (r :: s) = nil :: r :: s from rfl, ih]
    rfl

@[simp] theorem parse_path (f : Forest) : parse f.path = f := by
  simp [parse, fold_path]

end Forest
end Domino

end

/-! # Forest traversals, encoding and inversion

A node holds a child forest and its remaining siblings. The second traversal
reverses all sibling lists, including the list of roots.
-/
@[expose] public section
namespace StanleyWilf

inductive Forest
  | nil
  | node (child rest : Forest)
  deriving DecidableEq

namespace Forest

def join : Forest → Forest → Forest
  | nil, g => g
  | node c r, g => node c (r.join g)

/-- Reverse each sibling list. -/
def mirror : Forest → Forest
  | nil => nil
  | node c r => r.mirror.join (node c.mirror nil)

/-- Contour with true for a vertex entrance. -/
def path : Forest → List Bool
  | nil => []
  | node c r => true :: (c.path ++ false :: r.path)

/-- One blue vertex writes an entrance followed by its delayed exits. -/
def expand (x : ℕ) : List Bool := true :: List.replicate x false

/-- The last leaf also closes k external ancestors. -/
def word : Forest → ℕ → List ℕ
  | nil, _ => []
  | node c r, k =>
    let j := if r = nil then k+1 else 1
    (if c = nil then j else 0) :: (c.word j ++ r.word k)

/-- Parser for an arbitrary continuation of completed forests.
A close starts a child list. An open returns that list to its parent. -/
def parseStep : Bool → List Forest → List Forest
  | false, s => nil :: s
  | true, c :: r :: s => node c r :: s
  | true, _ => []

def parse (w : List Bool) := (w.foldr parseStep [nil]).headD nil

end Forest


namespace Forest

@[simp] theorem join_nil (f : Forest) : f.join nil = f := by
  induction f <;> simp_all [join]

theorem join_assoc (a b c : Forest) : (a.join b).join c = a.join (b.join c) := by
  induction a <;> simp_all [join]

@[simp] theorem mirror_join (f g : Forest) : (f.join g).mirror = g.mirror.join f.mirror := by
  induction f <;> simp_all [join, mirror, join_assoc]

@[simp] theorem mirror_mirror (f : Forest) : f.mirror.mirror = f := by
  induction f <;> simp_all [mirror,join]

@[simp] theorem path_join (f g : Forest) : (f.join g).path = f.path ++ g.path := by
  induction f <;> simp_all [path,join]

/-- Mirror reverses the contour and interchanges opens and closes. -/
theorem path_mirror (f : Forest) : f.mirror.path = f.path.reverse.map (!·) := by
  induction f <;> simp_all [path,mirror]

theorem fold_path (f : Forest) (s : List Forest) :
    f.path.foldr parseStep (nil :: s) = f :: s := by
  induction f generalizing s with
  | nil => rfl
  | node c r ih ir =>
    simp only [path, List.foldr_cons, List.foldr_append, ir]
    rw [show parseStep false (r :: s) = nil :: r :: s from rfl, ih]
    rfl

@[simp] theorem parse_path (f : Forest) : parse f.path = f := by
  simp [parse, fold_path]

theorem expand_word (f : Forest) (k : ℕ) :
    (f.word k).flatMap expand = f.path ++
      (if f = nil then [] else List.replicate k false) := by
  induction f generalizing k with
  | nil => simp [word,path]
  | node c r ic ir =>
    by_cases hc : c = nil <;> by_cases hr : r = nil <;>
      simp [word, path, hc, hr, expand, ic, ir, List.replicate_succ]

@[simp] theorem recover (f : Forest) : parse ((f.word 0).flatMap expand) = f := by
  simp [expand_word]

theorem word_injective : Function.Injective (fun f : Forest ↦ f.word 0) := by
  intro f g e
  simpa using congrArg (fun w ↦ parse (w.flatMap expand)) e

/-- A run of a internal vertices and a leaf with k extra closes. -/
def runs (p : List (ℕ × ℕ)) : List ℕ :=
  p.flatMap fun x ↦ List.replicate x.1 0 ++ [x.2+1]

/-- Mirror exchanges first and last leaves at each vertex. -/
def swap (p : List (ℕ × ℕ)) := p.reverse.map Prod.swap

theorem runs_append (u v : List (ℕ × ℕ)) : runs (u ++ v) = runs u ++ runs v := by
  simp [runs]

theorem has_runs (f : Forest) (k : ℕ) : ∃ p, f.word k = runs p := by
  induction f generalizing k with
  | nil => exact ⟨[],rfl⟩
  | node c r ic ir =>
    obtain ⟨v,hv⟩ := ir k
    let j := if r = nil then k+1 else 1
    have hj : 0 < j := by unfold j; split <;> omega
    by_cases h : c = nil
    · refine ⟨[(0,j-1)] ++ v, ?_⟩
      rw [runs_append, ← hv]
      simp [word,h,runs,Nat.sub_add_cancel hj,j]
    · obtain ⟨u,hu⟩ := ic j
      cases u with
      | nil =>
        cases c <;> simp [word,runs] at h hu
      | cons x xs =>
        refine ⟨((x.1+1,x.2)::xs) ++ v, ?_⟩
        rw [runs_append, ← hv]
        simp only [word,h,↓reduceIte]
        change 0 :: (c.word j ++ _) = _
        rw [hu]
        simp [runs,List.replicate_succ]

end Forest


namespace Forest

private def decodeStep (b : Bool) (l : List ℕ) :=
  if b then 0 :: l else (l.headD 0 + 1) :: l.tail

private theorem closes (x : ℕ) (l : List ℕ) :
    (List.replicate x false).foldr decodeStep (0 :: l) = x :: l := by
  induction x <;> simp_all [List.replicate_succ,decodeStep]

private theorem decode (w : List ℕ) : (w.flatMap expand).foldr decodeStep [0] = 0 :: w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.flatMap_cons,List.foldr_append,ih,expand,List.foldr_cons,closes]
    rfl

private theorem expand_run (a k : ℕ) :
    (runs [(a,k)]).flatMap expand =
      List.replicate (a+1) true ++ List.replicate (k+1) false := by
  induction a with
  | zero => simp [runs,expand]
  | succ a ih =>
    change (0 :: runs [(a,k)]).flatMap expand = _
    rw [List.flatMap_cons,ih,List.replicate_succ (n := a+1)]
    rfl

theorem swap_path (p : List (ℕ × ℕ)) :
    (runs (swap p)).flatMap expand = ((runs p).flatMap expand).reverse.map (!·) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    obtain ⟨a,k⟩ := x
    rw [show swap ((a,k)::p) = swap p ++ [(k,a)] by simp [swap],
      runs_append, List.flatMap_append, ih, expand_run,
      show runs ((a,k)::p) = runs [(a,k)] ++ runs p by simp [runs],
      List.flatMap_append, expand_run]
    simp

/-- Inversion swaps the two multiplicities at every leaf and reverses the list. -/
theorem mirror_runs {f : Forest} {p : List (ℕ × ℕ)} (h : f.word 0 = runs p) :
    f.mirror.word 0 = runs (swap p) := by
  have e : (f.mirror.word 0).flatMap expand = (runs (swap p)).flatMap expand := by
    rw [swap_path, ← h]
    simp [expand_word, path_mirror]
  simpa [decode] using congrArg (fun w ↦ w.foldr decodeStep [0]) e

end Forest

end StanleyWilf
