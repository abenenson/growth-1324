import Growth1324.Upper.Check.Guards.PaymentTest

open Graph.Binding.Mask PayCheck FreeRound
namespace Assembly

structure CopiesInt where
  dest : ℕ → ℕ → Option Vec
  label : ℕ → Option Vec

variable {n : ℕ} (b : Book n) (p : Plan) (u : CopiesInt)

def value (v : Option Vec) (i : Fin n) :=
  ExactGap.val (dot (v.getD (fun _ => 0)) (b.φ i))

def decodedData := data b (fun c s => value b (u.dest c s)) (fun l => value b (u.label l))

/-- The fallback value cannot justify a missing row, even when it would be large enough. -/
def covers (v : Vec) : Option Vec → Bool
  | none => false
  | some w => every fun i => decide (dot v (b.φ i) ≤ dot w (b.φ i))

def targetOK (t s : ℕ) :=
  if Used p t s ∧ p.coarse t = false ∧ p.usc t < 256 ∧ (p.usc t).testBit s = true
  then covers b (b.out t s) (u.dest t s) else true

def tagOK (l : ℕ) :=
  if 0 < l ∧ l ≤ 6918 ∧ p.labc l = true then covers b (b.label l) (u.label l) else true

def copyOK :=
  decide ((∀ t : Fin 392348, ∀ s : Fin 8, targetOK b p u t s = true) ∧
    ∀ l : Fin 6919, tagOK b p u l = true)

theorem value_bound {v : Vec} {w : Option Vec} (h : covers b v w = true) (i : Fin n) :
    ExactGap.val (dot v (b.φ i)) ≤ value b w i := by
  cases w with
  | none => contradiction
  | some w =>
    have bound := of_decide_eq_true (all_sites.mp h i)
    change ExactGap.val _ ≤ ExactGap.val (dot w (b.φ i))
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (sq_nonneg _)
/-- Passing the copy test gives the required inequalities for decoded destination and label copies. -/
theorem copies (h : copyOK b p u = true) : RootBinding.Copies p (decodedData b u) := by
  unfold copyOK at h
  obtain ⟨targets,labels⟩ := of_decide_eq_true h
  constructor
  · intro t s used fine hm bit
    have ok : targetOK b p u t s = true := targets ⟨t,used.1⟩ ⟨s,used.2.1⟩
    rw [targetOK,ite_eq_left ⟨used,fine,hm,bit⟩] at ok
    exact value_bound b ok
  intro l lo hi bit
  have ok : tagOK b p u l = true := labels ⟨l,Nat.lt_succ_of_le hi⟩
  rw [tagOK,ite_eq_left ⟨lo,hi,bit⟩] at ok
  exact value_bound b ok

end Assembly
