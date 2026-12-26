import Growth1324.Upper.Prices.ContinuationRows

open StanleyWilf RootCut ReturnLaw Scan Signed.Gap.RealGap
open Graph.Binding Graph.Binding.Mask
open Contour (Site Word)
noncomputable section
namespace RootBinding

variable {n : ℕ}

/-- Index zero always pays the unit. Index one belongs to the empty crossing suffix. -/
def terminal (L : ℕ → Fin n → ℚ) (l : ℕ) (i : Fin n) : ℝ :=
  if l = 0 then 1 else (L l i : ℝ)

def label (L : ℕ → Fin n → ℚ) (u : Word) : Fin n → ℝ :=
  terminal L (Graph.tag (bits u))

/-- Decode the actual guarded root address. Invalid reads use zero and
are excluded for forest codes when verify succeeds. -/
def lookup (out : ℕ → ℕ → Fin n → ℚ) (i : Fin n) : Option ℤ → ℚ
  | none => 0
  | some x => if x = 0 then 1 else if 0 < x then
      out ((x.toNat - 1)/8) ((x.toNat - 1)%8) i else 0

def entry (d : Tables) (out : ℕ → ℕ → Fin n → ℚ) (w : Word) (i : Fin n) :=
  lookup out i (readRoot d (bits w))

def D (d : Tables) (out : ℕ → ℕ → Fin n → ℚ) (w : Word) := liftPay (entry d out w)

theorem decode (out : ℕ → ℕ → Fin n → ℚ) (i : Fin n) (c : ℕ) :
    lookup out i (some (jump c 0)) = out c 0 i := by
  have pos : 0 < jump c 0 := by unfold jump; omega
  obtain ⟨div,rem⟩ := Graph.decode c 0 (by decide)
  rw [lookup,ite_eq_right pos.ne',ite_eq_left pos,jump,Int.toNat_natCast,div,rem]

theorem empty (d : Tables) (out : ℕ → ℕ → Fin n → ℚ) (i : Fin n) :
    D d out (key .nil) i = 1 := by
  change ((1 : ℚ) : ℝ) = 1
  exact Rat.cast_one

theorem bang (L : ℕ → Fin n → ℚ) (i : Fin n) : label L [] i = (L 1 i : ℝ) := by
  rfl

theorem index {c : Forest} {u : Word} (m : RootStep.Matches c u) :
    ([] :: Graph.letters)[Graph.tag (bits u) - 1]? = some (bits u) := by
  exact Graph.tag_lookup (legal m)

variable (e : Site ≃ Fin n) (b : Bias) {α : ℚ} (L : ℕ → Fin n → ℚ)

theorem shortValue (f : Forest) (i : Fin n) :
    sol e b α (terminal L) (Graph.shortKey (pack f)) 0 i = survive e b α f 0 i := by
  simp only [sol,Graph.shortKey,left]
  rfl

theorem longValue (p : Forest) (u : Word) (i : Fin n) :
    sol e b α (terminal L) (Graph.longKey (pack p) (bits u)) 0 i =
      eval e b α (p.join (.node .nil .nil)) (fun j ↦ label L u j.2) (0,i) := by
  simp only [sol,Graph.longKey,cross]
  rfl

variable {d : Tables} {p : Plan} {strict : Bool}
    (ha : 0 < α) (hb : α ≤ 1) (V : verify d p strict = true)
    (R : Rows e b α d p (terminal L))
include ha hb V R

theorem bound {w : Word} {k : Graph.Key}
    (hk : Graph.rootKey (bits w) = some k) (i : Fin n) :
    sol e b α (terminal L) k 0 i ≤ D d R.out w i := by
  obtain ⟨addr,le⟩ := root_bound V (analysis e b ha hb R) hk
  rw [D,liftPay,entry,addr,decode]
  exact le i

theorem shortBlock : RootStep.ShortBlock e b (D d R.out) α := by
  intro f h i
  by_cases he : f = .nil
  · subst f
    rw [empty]
    exact le_rfl
  rw [← shortValue e b L]
  exact bound e b L ha hb V R (short he h) i

theorem longBlock : RootStep.LongBlock e b (D d R.out) (label L) α := by
  intro q c t u h w m i
  rw [← longValue e b L]
  exact bound e b L ha hb V R (long h w m) i

end RootBinding
