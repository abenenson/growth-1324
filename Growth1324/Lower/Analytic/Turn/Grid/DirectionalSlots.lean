module

public import Growth1324.Lower.Analytic.Turn.Grid.DecimalGrid
public import Growth1324.Lower.Analytic.Turn.Station.SecondPartials

/-! # Two independent directional slots and their analytic meaning -/
@[expose] public section
namespace Domino.Motif.Eight.Pilot
open Saddle Station
set_option maxHeartbeats 400000
set_option maxRecDepth 2048


open Filter Topology

/-- One level stores the value and the two derivatives in marker and value order. -/
structure Jet (A : Type) where
  v : A
  s : A
  z : A
  deriving DecidableEq

deriving instance DecidableEq for Grid

variable {A : Type}
instance [Add A] : Add (Jet A) := ⟨fun x y ↦ ⟨x.v+y.v,x.s+y.s,x.z+y.z⟩⟩
instance [Neg A] : Neg (Jet A) := ⟨fun x ↦ ⟨-x.v,-x.s,-x.z⟩⟩
instance [Add A] [Neg A] : Sub (Jet A) := ⟨fun x y ↦ x + -y⟩
instance [Mul A] [Add A] : Mul (Jet A) :=
  ⟨fun x y ↦ ⟨x.v*y.v,x.s*y.v+x.v*y.s,x.z*y.v+x.v*y.z⟩⟩
instance [Div A] [Mul A] [Add A] [Neg A] : Div (Jet A) :=
  ⟨fun x y ↦
    let q := x.v/y.v
    ⟨q,(x.s + -(q*y.s))/y.v,(x.z + -(q*y.z))/y.v⟩⟩

def away (x : Grid) := decide (0 < x.lo ∨ x.hi < 0)

abbrev Fn := Point → ℝ

/-- For each related pair, `read` certifies analyticity and a valid enclosure in the raw grid cell. -/
structure Model (A : Type) [Add A] [Neg A] [Mul A] [Div A] (p : Point) where
  raw : A → Grid
  R : A → Fn → Prop
  read : ∀ {a f}, R a f → AnalyticAt ℝ f p ∧ (raw a).ok = true ∧ (raw a).Holds (f p)
  transfer : ∀ {a f g}, R a f → f =ᶠ[𝓝 p] g → R a g
  plus : ∀ {a b f g}, R a f → R b g → R (a+b) (fun x ↦ f x + g x)
  neg : ∀ {a f}, R a f → R (-a) (fun x ↦ -f x)
  times : ∀ {a b f g}, R a f → R b g → R (a*b) (fun x ↦ f x * g x)
  quot : ∀ {a b f g}, R a f → R b g → away (raw b) = true → R (a/b) (fun x ↦ f x / g x)

variable {p : Point} {f g : Fn}

theorem valid_div {a b : Grid} (x : a.ok = true) (y : b.ok = true)
    (d : away b = true) : (a/b).ok = true := by
  change (if b.hi < 0 then Grid.positiveDiv (-a) (-b) else Grid.positiveDiv a b).ok = true
  have e : 0 < b.lo ∨ b.hi < 0 := of_decide_eq_true d
  split
  · next h =>
      change (a.ok && b.ok && decide (0 < -b.hi)) = true
      simp [x,y,h]
  next h => simp [Grid.positiveDiv,x,y,e.resolve_right h]

noncomputable def scalar (p : Point) : Model Grid p where
  raw := id
  R a f := AnalyticAt ℝ f p ∧ a.ok = true ∧ a.Holds (f p)
  read := id
  transfer := by
    intro a f g h e
    exact ⟨h.1.congr e,h.2.1,e.eq_of_nhds ▸ h.2.2⟩
  plus := by
    intro a b f g h k
    exact ⟨h.1.add k.1,Bool.and_eq_true_iff.mpr ⟨h.2.1,k.2.1⟩,h.2.2.add k.2.2⟩
  neg := by
    intro a f h
    exact ⟨h.1.neg,h.2.1,h.2.2.neg⟩
  times := by
    intro a b f g h k
    exact ⟨h.1.mul k.1,Bool.and_eq_true_iff.mpr ⟨h.2.1,k.2.1⟩,h.2.2.mul k.2.2⟩
  quot := by
    intro a b f g h k d
    have e := valid_div h.2.1 k.2.1 d
    exact ⟨h.1.div k.1 (k.2.2.ne (of_decide_eq_true d)),e,h.2.2.divide k.2.2 e⟩

variable [Add A] [Neg A] [Mul A] [Div A] (m : Model A p)
variable {a b c d : A} {i : Bool}

theorem Model.prodSlot (u : m.R a f) (v : m.R b g)
    (e : m.R c (part i f)) (j : m.R d (part i g)) :
    m.R (c*b+a*d) (part i (fun x ↦ f x * g x)) := by
  apply m.transfer (m.plus (m.times e v) (m.times u j))
  filter_upwards [(m.read u).1.eventually_analyticAt,
    (m.read v).1.eventually_analyticAt] with x r s
  unfold part
  rw [fderiv_fun_mul r.differentiableAt s.differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

theorem Model.divSlot (u : m.R a f) (v : m.R b g)
    (e : m.R c (part i f)) (j : m.R d (part i g)) (k : away (m.raw b) = true) :
    m.R ((c + -(a/b*d))/b) (part i (fun x ↦ f x / g x)) := by
  have q := m.quot u v k
  apply m.transfer (m.quot (m.plus e (m.neg (m.times q j))) v k)
  have nz := (m.read v).2.2.ne (of_decide_eq_true k)
  filter_upwards [(m.read q).1.eventually_analyticAt,(m.read v).1.eventually_analyticAt,
    ((m.read v).1.continuousAt.eventually_ne nz).eventually_nhds] with x r s w
  have h : ∀ᶠ y in 𝓝 x, g y ≠ 0 := w
  have id : f =ᶠ[𝓝 x] (fun y ↦ (f y/g y)*g y) := by
    filter_upwards [h] with y hy using (div_mul_cancel₀ _ hy).symm
  unfold part
  rw [id.fderiv_eq,fderiv_fun_mul r.differentiableAt s.differentiableAt]
  simp only [add_apply,smul_apply,smul_eq_mul]
  rw [div_eq_iff h.self_of_nhds]
  ring

theorem part_congr (i : Bool) (e : f =ᶠ[𝓝 p] g) : part i f =ᶠ[𝓝 p] part i g := by
  filter_upwards [e.eventually_nhds] with x hx
  unfold part
  rw [(show f =ᶠ[𝓝 x] g from hx).fderiv_eq]

theorem Model.addSlot (u : m.R a f) (v : m.R b g)
    (e : m.R c (part i f)) (j : m.R d (part i g)) :
    m.R (c+d) (part i (fun x ↦ f x + g x)) := by
  apply m.transfer (m.plus e j)
  filter_upwards [(m.read u).1.eventually_analyticAt,
    (m.read v).1.eventually_analyticAt] with x r s
  unfold part
  rw [fderiv_fun_add r.differentiableAt s.differentiableAt]
  rfl

theorem Model.negSlot (e : m.R c (part i f)) :
    m.R (-c) (part i (fun x ↦ -f x)) := by
  apply m.transfer (m.neg e)
  filter_upwards with x
  unfold part
  rw [fderiv_fun_neg]
  rfl

noncomputable def Model.jet : Model (Jet A) p where
  raw a := m.raw a.v
  R a f := m.R a.v f ∧ m.R a.s (part true f) ∧ m.R a.z (part false f)
  read h := m.read h.1
  transfer h e := ⟨m.transfer h.1 e,m.transfer h.2.1 (part_congr true e),
    m.transfer h.2.2 (part_congr false e)⟩
  plus h k := ⟨m.plus h.1 k.1,m.addSlot h.1 k.1 h.2.1 k.2.1,m.addSlot h.1 k.1 h.2.2 k.2.2⟩
  neg h := ⟨m.neg h.1,m.negSlot h.2.1,m.negSlot h.2.2⟩
  times h k := ⟨m.times h.1 k.1,m.prodSlot h.1 k.1 h.2.1 k.2.1,m.prodSlot h.1 k.1 h.2.2 k.2.2⟩
  quot h k e := ⟨m.quot h.1 k.1 e,m.divSlot h.1 k.1 h.2.1 k.2.1 e,
    m.divSlot h.1 k.1 h.2.2 k.2.2 e⟩

end Domino.Motif.Eight.Pilot
