module
prelude
public import Growth1324.Upper.Keys.Masks.Entrances

@[expose] public section
namespace Graph.Binding.Mask

/-- V may itself be a space of state-indexed functions. The stop data and
the comparison row live in the same ordered space. -/
def payoff {V : Type} (sol : Key → Nat → V) (pay : Nat → V) : Next → V
  | .done u => pay u
  | .go k s => sol k s

/-- Explicit interface for the analysis and the arithmetic. No field
asserts root coverage, propagation, validity, binding, or the final comparison. -/
structure Analysis (V : Type) [LE V] (d : Tables) (p : Plan) where
  sol : Key → Nat → V
  pay : Nat → V
  row : Nat → Nat → V
  input : Nat → Int → V
  Solution : (Fin 8 → V) → (Nat → V) → Prop
  Super : (Fin 8 → V) → (Nat → V) → Prop
  trans : ∀ {x y z : V}, x ≤ y → y ≤ z → x ≤ z
  equation : ∀ k, Valid k → Solution (fun a => payoff sol pay (stop k a.val)) (sol k)
  compare : ∀ {f g y z}, Solution f y → Super g z → (∀ a, f a ≤ g a) →
    ∀ i, i < 8 → y i ≤ z i
  terminalInput : ∀ b, b < 392348 → ∀ u, Ended p (p.coarse b) u →
    pay u ≤ input b (finish u)
  linkInput : ∀ b, b < 392348 → ∀ c s, Required p (p.coarse b) c s →
    row c s ≤ input b (jump c s)
  block : ∀ b, b < 392348 → p.use b ≠ 0 → ∀ z : Fin 8 → Int,
    (∀ a, Tv d b a = some (z a)) →
    ∃ y, Super (fun a => input b (z a)) y ∧ ∀ i, Used p b i → y i ≤ row b i

variable {V : Type} [LE V] {d : Tables} {p : Plan} {strict : Bool}
  {k : Key} {i : Nat} {w : Word}

/-- The only induction measure is concrete key size. An entrance at i requires
all eight inputs, including those indexed by unset source bits. -/
theorem sol_le_row (h : verify d p strict = true) (A : Analysis V d p)
    (hk : Valid k) (hu : Used p (Bv d (rank k)) i) :
    A.sol k i ≤ A.row (Bv d (rank k)) i := by
  induction n : size k using Nat.strongRecOn generalizing k i with
  | ind n ih =>
    let b := Bv d (rank k)
    let z := fun a : Fin 8 => Binding.code d (stop k a.val)
    have read : ∀ a, Tv d b a = some (z a) := binding (split_checks h).1 hk
    obtain ⟨y,hy,rounded⟩ := A.block b hu.1 (used_nonzero hu) z read
    refine A.trans (A.compare (A.equation k hk) hy ?_ i hu.2.1) (rounded i hu)
    intro a
    change payoff A.sol A.pay (stop k a.val) ≤ A.input b (Binding.code d (stop k a.val))
    cases e : stop k a.val with
    | done u =>
      exact A.terminalInput b hu.1 u (ending h hk (r := a) e).2.2.2
    | go t s =>
      obtain ⟨_,ht,drop,_,req,_⟩ := successor h hk (r := a) e
      have prev := ih (size t) (by omega) ht req.1 rfl
      exact A.trans prev (A.linkInput b hu.1 _ s req)

theorem visit_bound (h : verify d p strict = true) (A : Analysis V d p)
    (hv : Visit k i) : A.sol k i ≤ A.row (Bv d (rank k)) i := by
  obtain ⟨hk,_,hu⟩ := visit_used h hv
  exact sol_le_row h A hk hu

theorem root_bound (h : verify d p strict = true) (A : Analysis V d p)
    (hw : rootKey w = some k) :
    readRoot d w = some (jump (Bv d (rank k)) 0) ∧
      A.sol k 0 ≤ A.row (Bv d (rank k)) 0 := by
  exact ⟨(roots_used (split_checks h).2.1 hw).2.2,visit_bound h A (.root hw)⟩

end Graph.Binding.Mask
