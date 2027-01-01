module

public import Growth1324.Lower.TreeCoefficients.Prefix

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Growth1324.Forest.Trace
noncomputable section

/-- Both masks are on the same forest. Equal readings do not identify draws. -/
structure Draw where
  forest : Forest
  left : Bits
  right : Bits
  hl : left.length = size forest
  hr : right.length = size forest

namespace Draw

def empty : Draw := ⟨[], [], [], rfl, rfl⟩
def cons (x y : Bool) (J H : Draw) : Draw where
  forest := node J.forest :: H.forest
  left := (x :: J.left) ++ H.left
  right := J.right ++ [y] ++ H.right
  hl := by rw [List.length_append, List.length_cons, J.hl, H.hl, size_node]
  hr := by rw [List.length_append, List.length_append, J.hr, H.hr, size_node]; rfl

def X (d : Draw) := projectX d.forest d.left
def Y (d : Draw) := projectY d.forest d.right
def parts (d : Draw) := splitX d.forest d.left

theorem read (d : Draw) : d.X = d.parts.1 ++ d.parts.2 := split_project d.hl

theorem cons_read (x y : Bool) (J H : Draw) :
    (cons x y J H).parts = nextX x J.X H.parts ∧
    (cons x y J H).Y = nextY y J.Y H.Y :=
  ⟨split_cons x J.hl _ _, projectY_cons y J.hr H.hr⟩

theorem ext {p q : Draw} (h : p.forest = q.forest)
    (l : p.left = q.left) (r : p.right = q.right) : p = q := by
  cases p; cases q; simp_all

abbrev Split := Bool × Bool × Draw × Draw

def join (s : Split) := cons s.1 s.2.1 s.2.2.1 s.2.2.2

theorem join_inj : Function.Injective join := by
  rintro ⟨x,y,J,H⟩ ⟨u,v,K,R⟩ h
  have f : node J.forest :: H.forest = node K.forest :: R.forest := congrArg forest h
  have l : (x :: J.left) ++ H.left = (u :: K.left) ++ R.left := congrArg left h
  have r : J.right ++ [y] ++ H.right = K.right ++ [v] ++ R.right := congrArg right h
  obtain ⟨a,b⟩ := List.cons.inj f
  have c := node_inj a
  obtain ⟨l₀,l₂⟩ := List.append_inj l (by simp [J.hl, K.hl, c])
  obtain ⟨rfl,l₁⟩ := List.cons.inj l₀
  rw [List.append_assoc, List.append_assoc] at r
  obtain ⟨r₁,r₂⟩ := List.append_inj r (by rw [J.hr, K.hr, c])
  obtain ⟨rfl,r₃⟩ := List.cons.inj r₂
  rw [ext c l₁ r₁, ext b l₂ r₃]

theorem bits_split {l : Bits} {n m : ℕ} (h : l.length = n + m) :
    ∃ b c : Bits, b.length = n ∧ c.length = m ∧ l = b ++ c := by
  exact ⟨l.take n, l.drop n, by rw [List.length_take]; omega,
    by rw [List.length_drop]; omega, (List.take_append_drop n l).symm⟩

theorem cases_draw (d : Draw) : d = empty ∨ ∃ s, join s = d := by
  obtain ⟨F,l,r,hl,hr⟩ := d
  cases F with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    obtain rfl := List.length_eq_zero_iff.mp hr
    exact Or.inl rfl
  | cons a H =>
    obtain ⟨J,rfl⟩ := children a
    rw [size_node] at hl hr
    obtain ⟨b,c,hb,hc,rfl⟩ := bits_split hl
    obtain ⟨u,w,hu,hw,rfl⟩ := bits_split hr
    obtain ⟨v,z,hv,hz,rfl⟩ := bits_split hu
    cases b with
    | nil => simp at hb
    | cons x b =>
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hz
      exact Or.inr ⟨(x,y,⟨J,b,v,Nat.succ.inj hb,hv⟩,⟨H,c,w,hc,hw⟩),rfl⟩

def assemble : Option Split → Draw
  | none => empty
  | some s => join s

def decomp : Option Split ≃ Draw := Equiv.ofBijective assemble (by
  constructor
  · rintro (_|s) (_|t) h
    · rfl
    · have he := congrArg forest h
      simp [assemble, empty, join, cons] at he
    · have he := congrArg forest h
      simp [assemble, empty, join, cons] at he
    · exact congrArg some (join_inj h)
  · intro d
    rcases cases_draw d with rfl | ⟨s,rfl⟩
    · exact ⟨none,rfl⟩
    · exact ⟨some s,rfl⟩)

end Draw
end
end Growth1324.Lower.TreeCoefficients
