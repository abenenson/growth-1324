import Growth1324.Upper.Interleavings.PendingForests

open Placement Frames Contour Floor
namespace Crossing

/-- Zero-based preorder indices. Between the two openings the path never
closes the first one. This definition only reads the input contour. -/
def Above (f : Word) (i j : ℕ) :=
  ∃ p x q n, f = p ++ true :: (x ++ true :: q) ∧ Depth x n ∧
    i = p.count true ∧ j = p.count true + 1 + x.count true

/-- The earlier postorder index belongs to the complete child forest of
the later one. No reference to the placement or the scan state. -/
def Below (g : Word) (i j : ℕ) :=
  ∃ p x q, g = p ++ true :: (x ++ false :: q) ∧ Complete x ∧
    p.count false ≤ i ∧ i < j ∧ j = p.count false + x.count false

/-- The distinguished letters are a freezing U and a later V. Select
a V before that U and a U after that V, by their within-layer indices. -/
def Cross (f g s : Word) :=
  ∃ a b c i j, s = a ++ true :: (b ++ false :: c) ∧
    i < a.count false ∧ a.count true + 1 + b.count true ≤ j ∧ j < s.count true ∧
    Below g i (a.count false + b.count false) ∧ Above f (a.count true) j

def Legal (f g : StanleyWilf.Forest) (s : Word) :=
  Ordered f g s ∧ ¬ Cross f.mirror.path g.mirror.path s

theorem inputAppend (a b : History) : input (a ++ b) = input a ++ input b :=
  List.flatMap_append

theorem outputAppend (a b : History) : output (a ++ b) = output a ++ output b :=
  List.flatMap_append

theorem sourceAppend (a b : History) : source (a ++ b) = source a ++ source b :=
  List.flatMap_append

theorem shapes (a b c : History) :
    let h := a ++ .stop :: (b ++ .emit 0 :: c)
    input h = input a ++ true :: (input b ++ input c) ∧
    output h = output a ++ (output b ++ false :: output c) ∧
    source h = source a ++ true :: (source b ++ false :: source c) := by
  simp only [input, output, source,List.flatMap_append,List.flatMap_cons]
  exact ⟨rfl,rfl,rfl⟩

theorem finished {w} (a : Depth w 0) : Complete w := by
  cases a with
  | base h => exact h

/-- The V just before the freeze in postorder and the first U after the
offending close in preorder provide the two missing crossing letters. -/
theorem violation {a b c : History} {n}
    (d : Depth (output a) n) (u : Complete (input b)) (v : Complete (output b))
    (next : (input c).head? = some true)
    (full : Complete (output (a ++ .stop :: (b ++ .emit 0 :: c)))) :
    let h := a ++ .stop :: (b ++ .emit 0 :: c)
    Cross (input h) (output h) (source h) := by
  obtain ⟨fi,go,so⟩ := shapes a b c
  rw [go,← List.append_assoc] at full
  cases n with
  | zero => exact (noBare full (cat (finished d) v)).elim
  | succ n =>
    obtain ⟨p,x,e,t,pos⟩ := earlier d
    obtain ⟨q,hq⟩ : ∃ q, input c = true :: q := by
      cases k : input c with
      | nil => simp [k] at next
      | cons l q =>
        rw [k] at next
        exact ⟨q,by rw [Option.some.inj next]⟩
    obtain ⟨ai,ao⟩ := counts a
    obtain ⟨bi,bo⟩ := counts b
    have ci := (counts c).1
    rw [e] at ao
    rw [hq] at ci
    simp only [List.count_cons_self] at ci
    simp at ao
    dsimp only
    refine ⟨source a,source b,source c,(source a).count false - 1,
      (source a).count true + 1 + (source b).count true,so,by omega,le_rfl,?_,?_,?_⟩
    · rw [so]
      simp
      omega
    · refine ⟨p,x ++ output b,output c,?_,cat t v,by omega,by omega,?_⟩
      · rw [go,e]
        simp
      rw [List.count_append]
      omega
    · refine ⟨input a,input b,q,0,?_,.base u,ai,?_⟩
      · rw [fi,hq]
      rw [ai,bi]

end Crossing
