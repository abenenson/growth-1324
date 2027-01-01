module

public import Growth1324.Lower.MaskedJoins.Wires

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.Automaton
open BlockRenewal
noncomputable section
variable {B : Library}

theorem weight_append (P Q : List B.shape) :
    vertices B (P ++ Q) = vertices B P + vertices B Q := by simp [vertices]

theorem weight_cons (x : B.shape) (P : List B.shape) :
    vertices B (x::P) = B.order x + vertices B P := rfl

def Pivot (B : Library) (n : ℕ) (P : List B.shape) (x : B.shape) (S : List B.shape) :=
  n + vertices B P ≤ B.m / 2 ∧
    (B.m / 2 < n + vertices B P + B.order x ∨ S = [])

theorem pivot_exists (n : ℕ) (le : n ≤ B.m / 2) (l : List B.shape) (ne : l ≠ []) :
    ∃ P x S, l = P ++ x::S ∧ Pivot B n P x S := by
  induction l generalizing n with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : B.m/2 < n + B.order a ∨ l = []
    · exact ⟨[],a,l,rfl,by simpa [vertices] using le,by simpa [vertices] using e⟩
    push Not at e
    obtain ⟨P,x,S,eq,h,g⟩ := ih _ e.1 e.2
    exact ⟨a::P,x,S,by rw [eq,List.cons_append],by rw [weight_cons,← add_assoc]; exact h,
      by rw [weight_cons,← add_assoc]; exact g⟩

theorem short {n : ℕ} {a b x : B.shape} {l P S : List B.shape}
    (e : a::l = (b::P) ++ x::S) (h : Pivot B n [] a l)
    (g : Pivot B n (b::P) x S) : False := by
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  have le := g.1
  rw [weight_cons] at le
  have z := h.2
  simp [vertices] at z
  omega

theorem pivot_unique {n : ℕ} {P Q S T : List B.shape} {x y : B.shape}
    (e : P ++ x::S = Q ++ y::T) (h : Pivot B n P x S) (g : Pivot B n Q y T) :
    P = Q ∧ x = y ∧ S = T := by
  induction P generalizing n Q with
  | nil =>
    cases Q with
    | nil => exact ⟨rfl,List.cons.inj e⟩
    | cons b Q => exact (short e h g).elim
  | cons a P ih =>
    cases Q with
    | nil => exact (short e.symm g h).elim
    | cons b Q =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      simp only [Pivot,weight_cons,← add_assoc] at h g
      obtain ⟨rfl,t⟩ := ih (n := n + B.order a) eq h g
      exact ⟨rfl,t⟩

theorem caps {i : Index B} {P S : List B.shape} {x : B.shape}
    (e : i.val = P ++ x::S) (h : Pivot B 0 P x S) :
    vertices B P ≤ B.m/2 ∧ vertices B S ≤ B.m - B.m/2 - 1 := by
  have a := i.property.2.1
  rw [e,weight_append,weight_cons] at a
  obtain ⟨le,g⟩ := h
  refine ⟨by omega,?_⟩
  rcases g with lt | rfl
  · omega
  · exact Nat.zero_le _

abbrev Token (B : Library) := B.shape × Option (Index B)
def free (P : List B.shape) : List (Token B) := P.map fun a => (a,none)
def encode (i : Index B) (P : List B.shape) (x : B.shape) (S : List B.shape) :=
  free P ++ (x,some i)::free S

theorem encoded (i : Index B) :
    ∃ w, ∀ P x S, i.val = P ++ x::S → Pivot B 0 P x S → w = encode i P x S := by
  obtain ⟨P,x,S,e,h⟩ := pivot_exists 0 (Nat.zero_le _) i.val i.property.1
  refine ⟨encode i P x S,?_⟩
  intro Q y T f g
  obtain ⟨rfl,rfl,rfl⟩ := pivot_unique (e.symm.trans f) h g
  rfl

def block (i : Index B) := Classical.choose (encoded i)
def stream (J : List (Index B)) := J.flatMap block

end
end Growth1324.Lower.MaskedJoins.Automaton
