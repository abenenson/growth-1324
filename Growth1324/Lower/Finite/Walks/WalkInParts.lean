module

public import Growth1324.Lower.Finite.Walks.TreeWalk

/-! # One walk made in parts

`Grove.walk` is one Boolean over the whole tree of labels. Here some subtrees are cut out of the tree. A
`Crown` is what is left, with a numbered mark at each cut.

* The crown is walked once. At a mark it compares the state that arrives with the stored entry state.
* Each part is walked on its own from its stored entry state.

Together they are the walk of the whole tree (`Crown.walk_fill`), so the premises of `site_of_walk` and of
`finite80_of_parts` stay as they are. Shape and labels split in the same way. The shape and the labels do not
depend on the site.

Given the crown shape and a walk from the correct initial state, acceptance forces each marked entry to equal the state at its cut
(`Crown.entry_eq`). -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.Rule
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

/-! ## Comparing two states -/

def sameHint : Option Hint → Option Hint → Bool
  | none, none => true
  | some (.initial d), some (.initial e) => Nat.beq d e
  | some (.seen b p d), some (.seen c q e) => (b == c) && decide (p = q) && Nat.beq d e
  | _, _ => false

def samePast : List (ℤ × ℤ) → List (ℤ × ℤ) → Bool
  | [], [] => true
  | a::s, b::t => decide (a.1 = b.1) && decide (a.2 = b.2) && samePast s t
  | _, _ => false

/-- The hint, and every ceiling and height. -/
def sameState (x y : State) : Bool := sameHint x.1 y.1 && samePast x.2 y.2

private theorem hint_eq {a b : Option Hint} (h : sameHint a b = true) : a = b := by
  rcases a with _|⟨d|⟨b₁,p,d⟩⟩ <;> rcases b with _|⟨e|⟨b₂,q,e⟩⟩ <;>
    simp_all [sameHint]

theorem samePast_eq {s t : List (ℤ × ℤ)} (h : samePast s t = true) : s = t := by
  induction s generalizing t with
  | nil => cases t with
    | nil => rfl
    | cons => exact absurd h (by simp [samePast])
  | cons a s ih => cases t with
    | nil => exact absurd h (by simp [samePast])
    | cons b t =>
      simp only [samePast,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [Prod.ext h.1.1 h.1.2,ih h.2]

theorem sameState_eq {x y : State} (h : sameState x y = true) : x = y := by
  rw [sameState,Bool.and_eq_true] at h
  exact Prod.ext (hint_eq h.1) (samePast_eq h.2)

theorem sameState_self (x : State) : sameState x x = true := by
  have past (t : List (ℤ × ℤ)) : samePast t t = true := by
    induction t with
    | nil => rfl
    | cons a t ih => simp [samePast,ih]
  rw [sameState,past,Bool.and_true]
  rcases x with ⟨_|⟨d|⟨b,p,d⟩⟩,t⟩ <;> simp [sameHint]

/-! ## A tree with cuts -/

/-- A tree of labels in which `part i` stands for a subtree that was cut out. -/
inductive Crown where
  | nil : Crown
  | part (i : ℕ) : Crown
  | node (own : Bool) (p : Forest) (e : Context.Entry) (kids next : Crown) : Crown

namespace Crown

/-- The numbers at the cuts. -/
def parts : Crown → List ℕ
  | .nil => []
  | .part i => [i]
  | .node _ _ _ kids next => parts kids++parts next

/-- The labels that are paid in the crown itself. -/
def labels : Crown → List Forest
  | .nil => []
  | .part _ => []
  | .node own p _ kids next => (bif own then [p] else [])++(labels kids++labels next)

/-- Put the parts back. -/
def fill (part : ℕ → Grove) : Crown → Grove
  | .nil => .nil
  | .part i => part i
  | .node own p e kids next => .node own p e (fill part kids) (fill part next)

/-- `name i` is the label whose children stand in part `i`, or go on in it. -/
def grows (name : ℕ → Forest) : Forest → Crown → Bool
  | _, .nil => true
  | q, .part i => decide (name i = q)
  | q, .node _ p e kids next =>
    decide (Context.trace p = Context.trace q++[e]) && grows name p kids && grows name q next

section Walk
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)

/-- The walk of `Grove.walk`. At a cut it compares the state with the stored one. -/
def walk (entry : ℕ → State) : State → Crown → Bool
  | _, .nil => true
  | x, .part i => sameState x (entry i)
  | x, .node own p e kids next => growWith R S C ch mode x e (fun y ↦
      (bif own then payOk R S ch mode p y else true) && walk entry y kids) && walk entry x next

end Walk

variable {R : RateTable} {S : FloorTable} {C : ChainTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool}
variable {part : ℕ → Grove} {name : ℕ → Forest} {entry : ℕ → State}

/-- **The whole walk from its parts.** -/
theorem walk_fill {c : Crown} {x : State} (top : c.walk R S C ch mode entry x = true)
    (below : ∀ i ∈ c.parts, (part i).walk R S C ch mode (entry i) = true) :
    (c.fill part).walk R S C ch mode x = true := by
  induction c generalizing x with
  | nil => rfl
  | part i =>
    rw [sameState_eq top]
    exact below i (List.mem_singleton_self i)
  | node own p e kids next ih₁ ih₂ =>
    rw [walk,growWith_eq,Bool.and_eq_true,Bool.and_eq_true] at top
    rw [fill,Grove.walk,growWith_eq,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨top.1.1,ih₁ top.1.2 fun i hi ↦ below i (List.mem_append_left _ hi)⟩,
      ih₂ top.2 fun i hi ↦ below i (List.mem_append_right _ hi)⟩

/-- The shape of the whole tree from its parts. -/
theorem grows_fill {c : Crown} {q : Forest} (top : c.grows name q = true)
    (below : ∀ i ∈ c.parts, (part i).grows (name i) = true) : (c.fill part).grows q = true := by
  induction c generalizing q with
  | nil => rfl
  | part i =>
    rw [← of_decide_eq_true top]
    exact below i (List.mem_singleton_self i)
  | node own p e kids next ih₁ ih₂ =>
    rw [grows,Bool.and_eq_true,Bool.and_eq_true] at top
    rw [fill,Grove.grows,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨top.1.1,ih₁ top.1.2 fun i hi ↦ below i (List.mem_append_left _ hi)⟩,
      ih₂ top.2 fun i hi ↦ below i (List.mem_append_right _ hi)⟩

/-- The paid labels are those of the crown and those of the parts. -/
theorem mem_fill {c : Crown} {p : Forest} :
    p ∈ (c.fill part).labels ↔ p ∈ c.labels ∨ ∃ i ∈ c.parts, p ∈ (part i).labels := by
  induction c with
  | nil => simp [fill,Grove.labels,labels,parts]
  | part i => simp [fill,labels,parts]
  | node own q e kids next ih₁ ih₂ =>
    simp only [fill,Grove.labels,labels,parts,List.mem_append,ih₁,ih₂,or_and_right,exists_or]
    rw [or_or_or_comm (a := p ∈ labels kids)]
    exact or_assoc.symm

/-- **An accepted entry state is the true one**: the state that the label at the cut passes on. -/
theorem entry_eq {c : Crown} {q : Forest} (shape : c.grows name q = true)
    (top : c.walk R S C ch mode entry (state R S C ch mode q) = true) :
    ∀ i ∈ c.parts, entry i = state R S C ch mode (name i) := by
  induction c generalizing q with
  | nil => simp [parts]
  | part i =>
    intro j hj
    rw [List.mem_singleton.mp hj,of_decide_eq_true shape,sameState_eq top]
  | node own p e kids next ih₁ ih₂ =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at shape
    rw [walk,growWith_eq,← state_extend shape.1.1,Bool.and_eq_true,Bool.and_eq_true] at top
    intro i hi
    rcases List.mem_append.mp hi with h|h
    · exact ih₁ shape.1.2 top.1.2 i h
    exact ih₂ shape.2 top.2 i h

/-- So no other entry state is accepted, whatever the parts say. -/
theorem entry_refused {c : Crown} {q : Forest} (shape : c.grows name q = true) {i : ℕ} (hi : i ∈ c.parts)
    (ne : entry i ≠ state R S C ch mode (name i)) :
    c.walk R S C ch mode entry (state R S C ch mode q) = false :=
  Bool.eq_false_iff.mpr fun h ↦ ne (entry_eq shape h i hi)

end Crown

/-! ## Two readers of the charges -/

namespace Grove

/-- The labels whose charges a walk reads. -/
def reads : Grove → List Forest
  | .nil => []
  | .node own p e kids next => (bif own then [p] else [])++(e.2::(reads kids++reads next))

variable {R : RateTable} {S : FloorTable} {C : ChainTable} {ch ch' : Forest → List (ℤ × ℤ)} {mode : Bool}

/-- Readers agreeing on the paid labels and every node's gap forest give the same walk. -/
theorem walk_congr {g : Grove} (h : ∀ f ∈ g.reads, ch f = ch' f) (x : State) :
    g.walk R S C ch mode x = g.walk R S C ch' mode x := by
  induction g generalizing x with
  | nil => rfl
  | node own p e kids next ih₁ ih₂ =>
    have kid : ch e.2 = ch' e.2 := h _ (List.mem_append_right _ List.mem_cons_self)
    have step (y : State) : grow R S C ch mode y e = grow R S C ch' mode y e := by
      simp only [grow,slotOf,kid]
    have pay (y : State) : (bif own then payOk R S ch mode p y else true) =
        bif own then payOk R S ch' mode p y else true := by
      cases own with
      | false => rfl
      | true =>
        rw [Bool.cond_true,Bool.cond_true,payOk,payOk,topValue,topValue,
          h p (List.mem_append_left _ (List.mem_singleton_self p))]
    rw [walk,walk,growWith_eq,growWith_eq,step,pay,
      ih₁ fun f hf ↦ h f (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hf))),
      ih₂ fun f hf ↦ h f (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hf)))]

end Grove

end Domino.Motif.Bind.Rule
