import Growth1324.Upper.Prices.Letters.NextLetter

open Contour StanleyWilf RootCut RootStep
noncomputable section
namespace Charge

/-- Append the oldest retained opening, with its closed children before the
next pending child. The scalar counts only fully closed subtrees. -/
inductive View (v : Word → ℝ) : Stack → ℝ → Prop
  | nil : View v [] 1
  | older {s l} (f : Forest) : View v s l →
      View v (s ++ [f.path ++ suffix s]) (price v f * l)

variable {v : Word → ℝ} {s : Stack} {l : ℝ}

theorem splitLast {a : Stack} {w : Word} (t : View v (a ++ [w]) l) :
    ∃ f : Forest, ∃ k, View v a k ∧ w = f.path ++ suffix a ∧ l = price v f * k := by
  generalize e : a ++ [w] = s at t
  cases t with
  | nil => simp at e
  | older f u =>
    obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
    exact ⟨f,_,u,rfl,rfl⟩

theorem emptyPaid (t : View v [] l) : l = 1 := by
  generalize e : ([] : Stack) = s at t
  cases t with
  | nil => rfl
  | older => simp at e

theorem unique (t : View v s l) {k} (u : View v s k) : l = k := by
  induction t generalizing k with
  | nil => exact (emptyPaid u).symm
  | @older a l f t ih =>
    obtain ⟨g,m,z,w,rfl⟩ := splitLast u
    have eq : f = g := by simpa using congrArg Forest.parse ((List.append_left_inj _).mp w)
    rw [eq,ih z]

open scoped Classical in
def paid (v : Word → ℝ) (s : Stack) :=
  if h : ∃ l, View v s l then h.choose else 0

theorem exactPaid (t : View v s l) : paid v s = l := by
  have a : ∃ k, View v s k := ⟨l,t⟩
  rw [paid,dite_eq_left a]
  exact unique a.choose_spec t

def Small (s : Stack) := ∀ w ∈ s, size w < 10

theorem bounded (h : Reach s) : Small s := by
  obtain ⟨u,_,_,rfl⟩ := Sites.represent h
  exact fun _ hw => of_decide_eq_true (List.mem_filter.mp hw).2

theorem pushSuffix (s : Stack) : suffix (push s) = suffix s ++ [true] := by
  cases s using List.reverseRecOn with
  | nil => rfl
  | append_singleton a w =>
    rw [show push (a ++ [w]) = push a ++ [w ++ [true]] by simp [push,grow]]
    simp only [suffix,List.getLast?_concat]
    rfl

theorem pushed (t : View v s l) : View v (push s) l := by
  induction t with
  | nil =>
    simpa [price,suffix,Forest.path,push,grow] using (View.older .nil (View.nil (v := v)))
  | @older a l f t ih =>
    have eq : push (a ++ [f.path ++ suffix a]) = push a ++ [f.path ++ suffix (push a)] := by
      rw [pushSuffix]
      simp [push,grow]
    rw [eq]
    exact .older f ih

theorem closeSuffix (h : 2 ≤ s.length) : suffix (C s) = suffix s ++ [false] := by
  cases s using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a w =>
    cases a with
    | nil => contradiction
    | cons x xs =>
      rw [show C ((x::xs) ++ [w]) = C (x::xs) ++ [w ++ [false]] by simp [C,pop,grow]]
      simp only [suffix,List.getLast?_concat]
      rfl

theorem singleton {w : Word} (t : View v [w] l) :
    ∃ f : Forest, w = f.path ∧ l = price v f := by
  obtain ⟨f,k,u,h,rfl⟩ := splitLast (a := []) t
  exact ⟨f,by simpa [suffix] using h,by rw [emptyPaid u,mul_one]⟩

theorem closedPart (t : View v s l) (b : Small s) (h : 2 ≤ s.length) :
    View v (C s) (toll v s false * l) := by
  induction t with
  | nil => contradiction
  | @older a k p t ih =>
    have ba : Small a := fun w hw => b w (List.mem_append_left _ hw)
    cases a with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil =>
        obtain ⟨f,rfl,rfl⟩ := singleton t
        have sm := ba f.path List.mem_cons_self
        have e : key f = f.path := Ledger.short sm
        have u := View.older (p.join (.node f .nil)) (View.nil (v := v))
        rw [factor,price,price,e] at u
        simp only [mul_one] at u
        have eq : C ([f.path] ++ [p.path ++ suffix [f.path]]) =
            [] ++ [(p.join (.node f .nil)).path ++ suffix []] := by
          simp [C,pop,grow,suffix,Forest.path]
        rw [eq,show toll v ([f.path] ++ [p.path ++ suffix [f.path]]) false = v f.path by
          simp [toll,due],mul_left_comm]
        exact u
      | cons y ys =>
        let a := x::y::ys
        have len : 2 ≤ a.length := by simp [a]
        have eq : C (a ++ [p.path ++ suffix a]) = C a ++ [p.path ++ suffix (C a)] := by
          rw [closeSuffix len]
          simp [a,C,pop,grow]
        rw [eq,show toll v (a ++ [p.path ++ suffix a]) false = toll v a false from rfl,
          mul_left_comm]
        exact .older p (ih ba len)

theorem retained (v : Word → ℝ) (h : Reach s) : View v s (paid v s) := by
  suffices ∃ l, View v s l by
    obtain ⟨l,t⟩ := this
    rw [exactPaid t]
    exact t
  induction h with
  | nil => exact ⟨_,.nil⟩
  | @up s r ih =>
    obtain ⟨l,t⟩ := ih
    rcases opening r (fun _ => 0) with ⟨_,e,_⟩ | ⟨a,w,rfl,_,_,e,_⟩
    · rw [e]
      exact ⟨_,pushed t⟩
    obtain ⟨_,_,u,_⟩ := splitLast t
    rw [e]
    exact ⟨_,pushed u⟩
  | @down s r ih =>
    obtain ⟨l,t⟩ := ih
    cases s with
    | nil => exact ⟨_,.nil⟩
    | cons x xs =>
      cases xs with
      | nil => exact ⟨_,.nil⟩
      | cons => exact ⟨_,closedPart t (bounded r) (by simp)⟩

def child (s : Stack) : Word :=
  s.getLast?.getD [] ++ List.replicate (s.length - 1) false

theorem finalChild (a : Stack) (w : Word) :
    child (a ++ [w]) = w ++ List.replicate a.length false := by
  simp [child]

theorem realized (t : View v s l) : ∃ f : Forest, child s = f.path := by
  induction t with
  | nil => exact ⟨.nil,rfl⟩
  | @older a k f t ih =>
    obtain ⟨g,e⟩ := ih
    rw [finalChild]
    cases a using List.reverseRecOn with
    | nil => exact ⟨f,by simp [suffix]⟩
    | append_singleton z w =>
      rw [finalChild] at e
      exact ⟨f.join (.node g .nil),by simp [suffix,Forest.path,← e,List.replicate_succ']⟩

theorem shortChild (b : Small s) : size (child s) < 10 := by
  cases s using List.reverseRecOn with
  | nil => decide
  | append_singleton a w =>
    have h := b w (by simp)
    rw [finalChild]
    simpa [size,List.count_replicate] using h

theorem closeChild (h : 2 ≤ s.length) : child (C s) = child s := by
  cases s using List.reverseRecOn with
  | nil => contradiction
  | append_singleton a w =>
    cases a with
    | nil => contradiction
    | cons x xs =>
      rw [show C ((x::xs) ++ [w]) = C (x::xs) ++ [w ++ [false]] by simp [C,pop,grow],
        finalChild,finalChild]
      simp [C,pop,grow,List.replicate_succ]

end Charge
