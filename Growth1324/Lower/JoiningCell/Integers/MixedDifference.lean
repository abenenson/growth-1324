module

public import Growth1324.Lower.JoiningCell.Integers.TriangularTable

/-! # Rounding the mixed connector difference

Truncate differences at zero, as justified for nonnegative first and
mixed differences. The formulas use the same scale as the table entries.
-/
@[expose] public section
namespace Domino.Checker.Direct
noncomputable section

def Values.alpha (w : Values) (g : ℕ) (r : ℝ) (p : Code) :=
  w.total p [] * unit / divisor g r false

def Values.delta (w : Values) (g : ℕ) (r : ℝ) (p : Code) :=
  max 0 (w.alpha g r p - if p.isEmpty then 0 else w.alpha g r (tail p))

def Values.cross (w : Values) (p q : Code) :=
  w.total p q + (if p.isEmpty || q.isEmpty then 0 else w.total (tail p) (tail q))
    - (if p.isEmpty then 0 else w.total (tail p) q)
    - (if q.isEmpty then 0 else w.total p (tail q))

def Values.mixed (w : Values) (g : ℕ) (r : ℝ) (p q : Code) :=
  max 0 (w.cross p q) * unit / divisor g r false +
    w.delta g r p * w.delta g r q / unit

theorem floor_prod {a b d : ℕ} {x y z : ℝ} (ha : a ≤ x) (hb : b ≤ y)
    (hc : 0 < z) (hd : z ≤ d) : (↑(a*b/d : ℕ) : ℝ) ≤ x*y/z := by
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_mul]
  have := (Nat.cast_nonneg _).trans ha
  have := (Nat.cast_nonneg _).trans hb
  exact div_le_div₀ (by positivity) (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)) hc hd

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

private theorem sub_le {a b : ℕ} {x y : ℝ} (ha : a ≤ x) (hb : y ≤ b) :
    (↑(a-b : ℕ) : ℝ) ≤ max 0 (x-y) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
    exact le_max_of_le_right (sub_le_sub ha hb)
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    exact le_max_left _ _

structure Model (h : Params) (db : Cache) (w : Values) (r : ℝ) : Prop where
  law : Recurrence w h.g r
  valid : h.Valid r
  safe : Safe w db

namespace Model
variable {h : Params} {db : Cache} {w : Values} {r : ℝ}
  {p q : Code} {v : ℕ} (m : Model h db w r)
include m

theorem alpha_ok {b : Box} (he : alpha h db p = some b) :
    b.Holds (w.alpha h.g r p) := by
  simp [alpha,Option.bind_eq_some_iff] at he
  obtain ⟨x,hx,rfl⟩ := he
  have hd := m.valid.den false
  exact ((m.safe.read_ok m.law hx).1.mul (show Box.Holds ⟨unit,unit⟩ unit from
    ⟨le_rfl,le_rfl⟩)).quot hd.1 hd.2

theorem delta_ok (he : delta h db p = some v) : (v:ℝ) ≤ w.delta h.g r p := by
  simp only [delta,bind,Option.bind_eq_some_iff] at he
  obtain ⟨x,hx,he⟩ := he
  unfold Values.delta
  split
  · rename_i hp
    simp [hp] at he
    subst v
    rw [sub_zero]
    exact le_max_of_le_right (m.alpha_ok hx).1
  · rename_i hp
    simp [hp,Option.bind_eq_some_iff] at he
    obtain ⟨y,hy,rfl⟩ := he
    exact sub_le (m.alpha_ok hx).1 (m.alpha_ok hy).2

omit m in
private theorem regroup (h : Params) (db : Cache) (p q : Code) :
    mixed h db p q = (do
      let x ← read db p q
      let y ← (if p.isEmpty then some 0 else do pure (← read db (tail p) q).total.hi)
      let z ← (if q.isEmpty then some 0 else do pure (← read db p (tail q)).total.hi)
      let t ← (if p.isEmpty || q.isEmpty then some 0 else do
        pure (← read db (tail p) (tail q)).total.lo)
      let l ← delta h db p
      let s ← delta h db q
      return (x.total.lo+t-y-z)*unit/(h.den false).hi + l*s/unit) := by
  unfold mixed
  cases p.isEmpty <;> cases q.isEmpty <;> simp [Option.bind_assoc]
/-- Under the model assumptions, a successful integer mixed difference is a lower bound for the scaled real interaction. -/
theorem mixed_ok (he : mixed h db p q = some v) : (v:ℝ) ≤ w.mixed h.g r p q := by
  simp only [regroup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨x,hx,y,hy,z,hz,t,ht,l,hl,s,hs,rfl⟩ := he
  have lower : (t:ℝ) ≤ (if p.isEmpty || q.isEmpty then 0 else w.total (tail p) (tail q)) := by
    split <;> rename_i hc
    · rw [ite_eq_left hc] at ht
      cases ht
      simp
    · rw [ite_eq_right hc] at ht
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at ht
      obtain ⟨u,hu,rfl⟩ := ht
      exact (m.safe.read_ok m.law hu).1.1
  have upper (a b : Code) (k : Bool) (n : ℕ)
      (e : (if k then some 0 else do pure (← read db a b).total.hi) = some n) :
      (if k then 0 else w.total a b) ≤ (n:ℝ) := by
    cases k
    · simp [Option.bind_eq_some_iff] at e
      obtain ⟨u,hu,rfl⟩ := e
      exact (m.safe.read_ok m.law hu).1.2
    · cases e
      simp
  rw [Nat.cast_add,Values.mixed]
  refine add_le_add ?_ (floor_prod (m.delta_ok hl) (m.delta_ok hs) unit_pos le_rfl)
  have hd := m.valid.den false
  have hp : (0:ℝ) < (h.den false).lo := by exact_mod_cast hd.2
  refine floor_prod ?_ le_rfl (hp.trans_le hd.1.1) hd.1.2
  rw [Nat.sub_sub, Values.cross,sub_sub]
  apply sub_le
  · rw [Nat.cast_add]
    exact add_le_add (m.safe.read_ok m.law hx).1.1 lower
  · rw [Nat.cast_add]
    exact add_le_add (upper _ _ _ _ hy) (upper _ _ _ _ hz)

end Model
end
end Domino.Checker.Direct
