import Growth1324.Upper.Check.Receipts.OneSource

/-! Literal comparisons use signed products. In particular a smaller target
exponent requires an exact multiple, even for a negative numerator. -/
namespace Unified
open CopyZ

structure Literal where
  exponent : ℕ
  numerator : ℤ

def denotes (x : Literal) := value x.exponent x.numerator

def matchesAt (x : Literal) (s : ℕ) (y : ℤ) : Bool :=
  decide (x.numerator * 2^s = y * 2^x.exponent)

theorem matches_iff (x : Literal) (s : ℕ) (y : ℤ) :
    matchesAt x s y = true ↔ denotes x = value s y := by
  rw [matchesAt,decide_eq_true_eq,denotes,value,value,
    div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem fixed (s : ℕ) (x y : ℤ) : matchesAt ⟨s,x⟩ s y = true ↔ x = y := by
  rw [matches_iff]
  change value s x = value s y ↔ _
  rw [value,value,div_left_inj₀ (by positivity),Int.cast_inj]

theorem rescale (x : Literal) (s : ℕ) (h : x.exponent ≤ s) (y : ℤ) :
    matchesAt x s y = true ↔ x.numerator * 2^(s-x.exponent) = y := by
  rw [matchesAt,decide_eq_true_eq]
  conv_rhs => rw [← mul_left_inj' (show (2:ℤ)^x.exponent ≠ 0 by positivity)]
  rw [mul_assoc x.numerator,← pow_add,Nat.sub_add_cancel h]

theorem lower (x : Literal) (s : ℕ) (h : s ≤ x.exponent) (y : ℤ) :
    matchesAt x s y = true ↔ x.numerator = y * 2^(x.exponent-s) := by
  have eq : matchesAt x s y = true ↔ matchesAt ⟨s,y⟩ x.exponent x.numerator = true := by
    simp only [matchesAt,decide_eq_true_eq]
    exact eq_comm
  exact eq.trans (Iff.trans (rescale _ _ h _) eq_comm)

def scales {D : Assembly.Tier 16796} (u : Side D) :=
  BlockZ.aligned D (data u) && ReadZ.aligned D (data u) u.readLayout

theorem scales_iff {D : Assembly.Tier 16796} (u : Side D) :
    scales u = true ↔ (u.g + (10+D.t) = 40+(u.r+1) ∧ u.e + u.a = 40+(u.r+1)) ∧
      (u.r+1 = 40+u.readLayout.h ∧ u.readLayout.f + u.a = u.r+1) := by
  rw [scales,Bool.and_eq_true,BlockZ.aligned,ReadZ.aligned,decide_eq_true_eq,decide_eq_true_eq]
  rfl

theorem guarded (p : Packet) (t : Bool)
    (ok : ReadZ.shared (blocks p) (reads p) t = true) : scales (p.side t) = true := by
  obtain ⟨w,r⟩ := Bool.and_eq_true_iff.mp ok
  exact Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).1).1,
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1).1⟩

theorem common (p : Packet) (t : Bool)
    (ok : ReadZ.shared (blocks p) (reads p) t = true) :
    let u := p.side t
    u.e = 40+u.readLayout.f ∧ u.r = 39+u.readLayout.h ∧
      u.g + (p.decks t).t = 70+u.readLayout.h := by
  obtain ⟨⟨hg,he⟩,hr,hf⟩ := (scales_iff _).mp (guarded p t ok)
  change (p.side t).g + (10+(p.decks t).t) = 40+((p.side t).r+1) at hg
  dsimp only
  omega

theorem copyScales {m : ℕ} (D : Layout m) :
    40 + nr D = max (40+D.h) D.g ∧ 40 + fr D = max 40 (D.g+D.e) := by
  unfold nr fr
  omega

end Unified
