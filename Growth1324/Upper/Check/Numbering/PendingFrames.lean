import Growth1324.Upper.Check.Numbering.BallotPrefixes
import Growth1324.Upper.Reader.SuffixCode

/-! Recover the actual pending frames from right to left. The first component
counts closes still needing a match. The second lists the unmatched opens'
tails from oldest to youngest. -/
open Contour Sites
namespace SiteIndex

def step (b : Bool) (w : Word) : ℕ × Stack → ℕ × Stack
  | (d, xs) =>
    if b then (d-1, if d = 0 then w :: xs else xs) else (d+1,xs)

def collect : Word → ℕ × Stack
  | [] => (0,[])
  | b :: w => step b w (collect w)

theorem debt (b : Bool) (w : Word) :
    (collect (b :: w)).1 = if b then (collect w).1 - 1 else (collect w).1 + 1 := by
  rw [collect]
  cases collect w
  cases b <;> rfl

theorem tails {u w : Word} (m : u ∈ (collect w).2) :
    u.length < w.length ∧ size u ≤ size w := by
  induction w with
  | nil => simp [collect] at m
  | cons b w ih =>
    have alt : u = w ∨ u ∈ (collect w).2 := by
      rw [collect] at m
      cases e : collect w with
      | mk d xs =>
        rw [e] at m
        cases b <;> cases d <;> simp [step] at m ⊢ <;> tauto
    rcases alt with rfl | h
    · cases b <;> simp [size]
    have k := ih h
    cases b <;> simp [size] at k ⊢ <;> omega

theorem action (w : Word) (s : Stack) :
    readWord s w = (collect w).2.reverse ++
      (s.drop (collect w).1).map (fun u => u ++ w) := by
  induction w generalizing s with
  | nil => simp [readWord,collect]
  | cons b w ih =>
    change readWord (next s b) w = _
    rw [ih,collect]
    cases collect w with
    | mk d xs =>
      cases b with
      | false =>
        simp [next,pop,grow,step,← List.map_drop,List.drop_tail,List.map_map,Function.comp_def]
      | true =>
        cases d <;>
          simp [next,push,grow,step,← List.map_drop,List.map_map,Function.comp_def]

theorem pathIff (a h : ℕ) (w : Word) :
    Path a h w ↔ (collect w).1 ≤ h ∧ size w ≤ a ∧
      (w = [] ∨ w.getLast? = some false) := by
  constructor
  · intro p
    induction p with
    | stop => simp [collect,size]
    | @shut a h w _ ih =>
      rw [debt]
      have endw := ih.2.2
      cases w <;> simp [size] at ih endw ⊢ <;> grind
    | @rise a h w ne _ ih =>
      rw [debt]
      obtain ⟨d,k,last⟩ := ih
      have l := last.resolve_left ne
      cases w with
      | nil => contradiction
      | cons => simp [size,l] at k ⊢; omega
  induction w generalizing a h with
  | nil => exact fun _ => .stop
  | cons b w ih =>
    rintro ⟨d,k,last⟩
    rw [debt] at d
    cases b with
    | false =>
      cases h with
      | zero => simp at d
      | succ h =>
        apply Path.shut
        apply ih
        refine ⟨by simpa using d,by simpa [size] using k,?_⟩
        cases w <;> simp at last ⊢; assumption
    | true =>
      simp [size] at k
      have ne : w ≠ [] := by rintro rfl; simp at last
      cases a with
      | zero => omega
      | succ a =>
        apply Path.rise ne
        apply ih
        simp only [ite_true] at d
        refine ⟨by omega,by unfold size; omega,Or.inr ?_⟩
        cases w <;> simp at last ⊢; assumption

/-- An attempted close at depth zero loses the distinguished opening.
No later suffix can masquerade as its entire frame. -/
theorem retained {w : Word} {xs : Stack} (e : readWord [[]] w = xs ++ [w]) :
    (collect w).1 = 0 := by
  rw [action] at e
  cases h : (collect w).1 with
  | zero => rfl
  | succ d =>
    rw [h] at e
    have m : w ∈ (collect w).2 := by
      have t : (collect w).2.reverse = xs ++ [w] := by simpa using e
      rw [← List.mem_reverse,t]
      simp
    exact False.elim (Nat.lt_irrefl _ (tails m).1)

def word (i : Site) := i.val.getLast?.getD []

theorem valid (i : Site) : Path 9 0 (word i) := by
  obtain ⟨s,r,b⟩ := i
  cases s using List.reverseRecOn with
  | nil => exact .stop
  | append_singleton xs w =>
    have e := (Sites.decode r).1
    rw [show suffix (xs ++ [w]) = true :: w by simp [suffix]] at e
    have k : size w < 10 := by
      have m : w ∈ xs ++ [w] := by simp
      obtain ⟨s,_,_,eq⟩ := represent r
      rw [← eq] at m
      exact of_decide_eq_true (List.mem_filter.mp m).2
    simp only [word,List.getLast?_concat,Option.getD_some]
    exact (pathIff _ _ _).mpr ⟨(retained e).le,by omega,Or.inr (b _ (by simp))⟩

theorem reachRead (s : Stack) (g : Good s) (r : Reach (keep s)) (w : Word) :
    Reach (keep (readWord s w)) := by
  induction w generalizing s with
  | nil => exact r
  | cons b w ih =>
    cases b with
    | false => exact ih (pop s) (goodPop g) (by rw [projectClose g.1]; exact .down r)
    | true => exact ih (push s) (goodPush g) (by rw [projectOpen]; exact .up r)

def stack (w : Word) : Stack :=
  if w.isEmpty then [] else (w :: (collect w).2).reverse

theorem stackEq {w : Word} (p : Path 9 0 w) (ne : w ≠ []) :
    stack w = readWord [[]] w := by
  have d := Nat.eq_zero_of_le_zero ((pathIff _ _ _).mp p).1
  rw [action,d]
  simp [stack,ne]

theorem materialize {w : Word} (p : Path 9 0 w) :
    Reach (stack w) ∧ Boundary (stack w) := by
  by_cases ne : w = []
  · subst w
    exact ⟨.nil,emptyBoundary⟩
  obtain ⟨_,k,endw⟩ := (pathIff _ _ _).mp p
  have fixed : keep (stack w) = stack w := by
    apply List.filter_eq_self.mpr
    intro u m
    simp [stack,ne] at m
    apply decide_eq_true
    rcases m with m | rfl
    · have := (tails m).2
      omega
    omega
  have r : Reach (stack w) := by
    rw [← fixed,stackEq p ne]
    exact reachRead [[]] (goodPush goodEmpty) (.up .nil) w
  refine ⟨r,(Encoding.boundaryIff r).mpr (Or.inr ?_)⟩
  have l := endw.resolve_left ne
  simp [stack,ne,suffix]
  cases w <;> simp at l ⊢; assumption

def site (w : Word) (p : Path 9 0 w) : Site := ⟨stack w,materialize p⟩

theorem wordSite {w} (p : Path 9 0 w) : word (site w p) = w := by
  by_cases e : w = []
  · subst w; rfl
  simp [word,site,stack,e]

theorem siteWord (i : Site) : site (word i) (valid i) = i := by
  apply Subtype.ext
  obtain ⟨s,r,b⟩ := i
  cases s using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs w =>
    have ne : w ≠ [] := by
      have := b w (by simp)
      rintro rfl
      contradiction
    have e := (Sites.decode r).1
    rw [show suffix (xs ++ [w]) = true :: w by simp [suffix]] at e
    have p := valid (⟨xs ++ [w],r,b⟩ : Site)
    simp only [site,word,List.getLast?_concat,Option.getD_some] at p ⊢
    exact (stackEq p ne).trans e

end SiteIndex
