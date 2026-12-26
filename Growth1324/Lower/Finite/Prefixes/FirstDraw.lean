module

public import Growth1324.Lower.Finite.Prefixes.FactorFour

/-! # A nonempty piece permits a positive first draw

The last vertex of a whole profile clips to the singleton code. One
positive representative on that code suffices. The coin law has total
mass one even at the endpoints of a rounding interval.
-/
@[expose] public section
namespace Domino.Motif.Frozen
open Finset Real Forest Column Transport Transport.Gibbs Transport.Gibbs.Network
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {κ : Type} [Fintype κ] {g N : ℕ} {r : ℝ} {B : Prices κ} {M : Code → κ → ℝ}

theorem last_code (p : Code) (h : Whole p) (hp : 0 < p.length) :
    Jump.suffix p (p.length-1) = [1] := by
  unfold Jump.suffix
  have e : (part p (p.length-1) p.length).length = 1 := by rw [length_part]; omega
  refine Context.ext_width e fun i hi ↦ ?_
  rw [e] at hi
  by_cases t : i = 0
  · subst i; rfl
  rw [show i = 1 by omega,width_part _ _ _ _ (by omega),
    show p.length-1+1 = p.length by omega,h.2,min_eq_right hp]
  rfl

theorem positive_draw {d : Network N κ} (h : d.Tests) (j : Gap N)
    (a : Gibbs.Mark N κ) (ha : 0 < d.M j a) : ∃ b, 0 < d.prob j b := by
  let u := coin (d.diff j a)
  have pos : ∃ b, 0 < u.weight b := by
    by_contra! bad
    have le := sum_nonpos (s := univ) (fun i _ ↦ bad i)
    rw [u.mass] at le
    exact one_pos.not_ge le
  obtain ⟨b,hb⟩ := pos
  refine ⟨(a,b),div_pos (mul_pos ?_ hb) (h.pos _)⟩
  exact mul_pos (mul_pos (d.positive _) ha) (exp_pos _)

variable {m : Menu} (t : Frozen m)

def prefixZ (f : Forest) (j : ℕ) :=
  exp (t.scanLog initial.advance (((Context.gaps f ++ [f]).drop 1).take j))

theorem prefixZ_pos (f : Forest) (j : ℕ) : 0 < t.prefixZ f j := exp_pos _

theorem prefixZ_end (f : Forest) : log (t.prefixZ f (nodes f)) = t.finalLog f := by
  rw [prefixZ,log_exp,List.take_of_length_le]
  · rfl
  simp [Context.gap_length]

variable (hr : SmallRoot g r) (rows : ∀ p, B.Row (Cuts.rate g) (den g r) p (M p))
  (X : κ → ℝ) (hx : ∀ i, X i ∈ scores)

def network (f : Forest) :=
  sampler hr rows (Context.code f) (t.prefixZ f) (t.prefixZ_pos f) X hx

theorem live (first : ∃ i, 0 < M [1] i) (f : Forest) (hf : 0 < nodes f)
    (h : (t.network hr rows X hx f).Tests) :
    0 < (Sample.read h (Fin.last _)).w.mean := by
  obtain ⟨i,hi⟩ := first
  let p := Context.code f
  have hp : 0 < p.length := by rwa [Context.code_length]
  let j : Gap p.length := ⟨p.length-1,by omega⟩
  refine Sample.read_active h _ (positive_draw h _ (j,i) ?_)
  change 0 < if j.val < p.length then M (Jump.suffix (p.take p.length) j.val) i else 0
  rw [ite_eq_left (show j.val < p.length by change p.length-1 < p.length; omega),
    List.take_length,last_code p (Context.code_whole _) hp]
  exact hi

end
end Domino.Motif.Frozen
