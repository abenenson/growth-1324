module

public import Growth1324.Forest.Entropy

@[expose] public section

/-! Entropy of finite observations. The target need not be a finite type.
The logarithm always sees the total mass of an observation's fiber. -/
noncomputable section
namespace Growth1324.Forest.ReflectedEdge
open Entropy Finset Real
open scoped Classical

structure Dist (Ω : Type) [Fintype Ω] where
  mass : Ω → ℝ
  pos : ∀ w, 0 < mass w
  total : ∑ w, mass w = 1

variable {Ω Λ A B C : Type} [Fintype Ω] [Fintype Λ]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Dist Ω where
  mass _ := (Fintype.card Ω : ℝ)⁻¹
  pos _ := by positivity
  total := by simp [Fintype.card_ne_zero]

def Dist.prod (p : Dist Ω) (q : Dist Λ) : Dist (Ω × Λ) where
  mass w := p.mass w.1 * q.mass w.2
  pos w := mul_pos (p.pos _) (q.pos _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, q.total, mul_one, p.total]

def avg (p : Dist Ω) (f : Ω → ℝ) := ∑ w, p.mass w * f w

def info (p : Dist Ω) (f : Ω → A) := -avg p (fun w => log (push f p.mass (f w)))

theorem avg_prod (p : Dist Ω) (q : Dist Λ) (f : Ω × Λ → ℝ) :
    avg (p.prod q) f = avg p (fun x => avg q (fun y => f (x,y))) := by
  simp only [avg, Dist.prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem avg_const (p : Dist Ω) (a : ℝ) : avg p (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

theorem info_congr (p : Dist Ω) {f : Ω → A} {g : Ω → B}
    (h : ∀ x y, f x = f y ↔ g x = g y) : info p f = info p g := by
  simp only [info, avg, push, h]

theorem info_const (p : Dist Ω) (a : A) : info p (fun _ => a) = 0 := by
  simp [info, avg, push, p.total]

theorem info_injective (p : Dist Ω) {f : Ω → A} (h : Function.Injective f) :
    info p f = H p.mass := by
  simp [info, avg, push, h.eq_iff, H_eq]

theorem info_uniform [Nonempty Ω] {f : Ω → A} (h : Function.Injective f) :
    info (uniform Ω) f = log (Fintype.card Ω) := by
  rw [info_injective _ h, H_eq, ← avg, show
    (fun w => log ((uniform Ω).mass w)) = (fun _ : Ω => log (Fintype.card Ω : ℝ)⁻¹) from rfl,
    avg_const, log_inv, neg_neg]

theorem push_prod (p : Dist Ω) (q : Dist Λ) (f : Ω → A) (g : Λ → B) (a : A) (b : B) :
    push (fun w : Ω × Λ => (f w.1, g w.2)) (p.prod q).mass (a,b) =
      push f p.mass a * push g q.mass b := by
  simp only [push, Dist.prod, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

theorem info_prod (p : Dist Ω) (q : Dist Λ) (f : Ω → A) (g : Λ → B) :
    info (p.prod q) (fun w => (f w.1, g w.2)) = info p f + info q g := by
  have nz (x : Ω) := ((p.pos x).trans_le (le_push f (fun i => (p.pos i).le) x)).ne'
  have mz (y : Λ) := ((q.pos y).trans_le (le_push g (fun i => (q.pos i).le) y)).ne'
  simp only [info, avg, Fintype.sum_prod_type, push_prod, log_mul (nz _) (mz _)]
  change -(∑ x, ∑ y, p.mass x * q.mass y *
    (log (push f p.mass (f x)) + log (push g q.mass (g y)))) = _
  simp only [mul_add, sum_add_distrib, ← sum_mul, ← mul_sum, q.total, mul_one]
  rw [sum_comm (f := fun x y => p.mass x * q.mass y * log (push g q.mass (g y)))]
  simp only [← sum_mul, p.total, one_mul, neg_add]

theorem info_eq [Fintype A] (p : Dist Ω) (f : Ω → A) :
    info p f = H (push f p.mass) := by
  rw [H_eq, sum_push f p.mass (fun a => log (push f p.mass a))]
  rfl

theorem info_same (p : Dist Ω) (f g : Ω → A)
    (h : ∀ F : A → ℝ, avg p (fun w => F (f w)) = avg p (fun w => F (g w))) :
    info p f = info p g := by
  have eq : push f p.mass = push g p.mass := by
    funext a
    simpa [avg, push, mul_ite] using h (fun x => if x = a then 1 else 0)
  unfold info
  rw [eq, h (fun x => log (push g p.mass x))]

def table (p : Dist Ω) (f : Ω → A) (g : Ω → B) (a : A) (b : B) :=
  push (fun x => (f x, g x)) p.mass (a,b)

theorem table_left [Fintype B] (p : Dist Ω) (f : Ω → A) (g : Ω → B) (a : A) :
    ∑ b, table p f g a b = push f p.mass a := by
  unfold table push
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : f x = a <;> simp [e]

theorem info_cond [Fintype A] [Fintype B] (p : Dist Ω) (f : Ω → A) (g : Ω → B) :
    info p (fun w => (f w, g w)) = info p f + cond (table p f g) := by
  have c := chain_rule (table p f g)
  simp only [table_left, joint_eq] at c
  rw [info_eq, info_eq p f]
  exact c

theorem info_drop [Fintype A] [Fintype B] [Fintype C] (p : Dist Ω)
    (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    info p (fun w => ((f w, g w), h w)) + info p f ≤
      info p (fun w => (f w, g w)) + info p (fun w => (f w, h w)) := by
  let r := fun a b c => table p (fun w => (f w, g w)) h (a,b) c
  have pos : ∀ a b c, 0 ≤ r a b c :=
    fun _ _ _ => push_nonneg _ (fun i => (p.pos i).le) _
  have marg : (fun a c => ∑ b, r a b c) = table p f h := by
    funext a c
    simp only [r, table, push, Prod.mk.injEq]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    by_cases e : f w = a <;> by_cases d : h w = c <;> simp [e, d]
  have le := cond_drop pos
  rw [marg] at le
  rw [info_cond p (fun w => (f w, g w)) h, info_cond p f h, add_assoc,
    add_comm (Entropy.cond _) (info p f)]
  exact add_le_add le_rfl (add_le_add le_rfl le)

/-- A finite code used only to apply conditioning to arbitrary target types. -/
def code (f : Ω → A) (x : Ω) : Ω := Classical.choose (show ∃ y, f y = f x from ⟨x, rfl⟩)

omit [Fintype Ω] in
theorem code_eq (f : Ω → A) (x y : Ω) : code f x = code f y ↔ f x = f y := by
  have e (w : Ω) : f (code f w) = f w :=
    Classical.choose_spec (show ∃ v, f v = f w from ⟨w, rfl⟩)
  constructor
  · intro h
    exact (e x).symm.trans ((congrArg f h).trans (e y))
  · intro h
    unfold code
    congr 1
    rw [h]

theorem overlap (p : Dist Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C)
    (gf : ∀ x y, g x = g y → f x = f y) (hf : ∀ x y, h x = h y → f x = f y) :
    info p (fun w => (g w, h w)) + info p f ≤ info p g + info p h := by
  have eq (x y : Ω) : (code f x, code g x) = (code f y, code g y) ↔ g x = g y := by
    simp only [Prod.mk.injEq, code_eq, and_iff_right_of_imp (gf x y)]
  have a := info_drop p (code f) (code g) (code h)
  rw [info_congr p (g := fun w => (g w, h w))
        (f := fun w => ((code f w, code g w), code h w)) (by
          intro x y
          rw [Prod.mk.injEq, eq, code_eq, Prod.mk.injEq]),
      info_congr p (code_eq f), info_congr p eq,
      info_congr p (g := h) (f := fun w => (code f w, code h w)) (by
        intro x y
        simp only [Prod.mk.injEq, code_eq, and_iff_right_of_imp (hf x y)])] at a
  exact a

end Growth1324.Forest.ReflectedEdge
