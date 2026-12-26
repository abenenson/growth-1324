module

public import Growth1324.Lower.Finite.Walks.PaymentPlans
public import Growth1324.Lower.Finite.Pages.Shards.StoredShard

/-! # One walk over a tree of labels

A node of the tree is one step longer than its parent. The walk passes the state of the parent on, so each
node costs one new height and, when its label is paid for, the last value of its own pass. The shape of the
tree does not depend on the site and is tested once.

`cut` removes the last vertex of a label. Its trace is the old one without the last entry, so a parent
always exists. It need not be a listed label. Such a node only carries the heights further and has
`own = false`. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

/-! ## The prefix of a label -/

/-- Remove the last vertex in the order of the trace. -/
def cut : Forest → Forest
  | .nil => .nil
  | .node .nil .nil => .nil
  | .node (.node c f) .nil => .node (cut (.node c f)) .nil
  | .node c (.node d f) => .node c (cut (.node d f))

private theorem scan_cut {p : Forest} (h : p ≠ .nil) (b : Bool) (a : Forest) :
    ∃ e, Context.scan b a p = Context.scan b a (cut p)++[e] := by
  induction p generalizing b a with
  | nil => contradiction
  | node c f hc hf =>
    cases f with
    | nil => cases c with
      | nil => exact ⟨(b,a),rfl⟩
      | node d g =>
        obtain ⟨e,he⟩ := hc (by simp) false .nil
        refine ⟨e,?_⟩
        rw [cut,Context.scan,he,Context.scan]
        simp [Context.scan]
    | node d g =>
      obtain ⟨e,he⟩ := hf (by simp) b (a.join (.node c .nil))
      refine ⟨e,?_⟩
      rw [cut,Context.scan,he,Context.scan]
      simp

/-- Every nonempty label is one step from its prefix. -/
theorem trace_cut {p : Forest} (h : p ≠ .nil) : ∃ e, Context.trace p = Context.trace (cut p)++[e] :=
  scan_cut h true .nil

/-! ## One step with its numbers written out

The hint, the ceiling and the height are evaluated once and passed on as literals. -/

section Forced
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)

def holdHint (h : Hint) (k : Hint → Bool) : Bool := match h with
  | .initial d => Matched.force d fun d ↦ k (.initial d)
  | .seen true p d => Matched.force d fun d ↦ k (.seen true p d)
  | .seen false p d => Matched.force d fun d ↦ k (.seen false p d)

theorem holdHint_eq (h : Hint) (k : Hint → Bool) : holdHint h k = k h := by
  rcases h with d|⟨_|_,p,d⟩ <;> cases d <;> rfl

def growWith (x : State) (e : Context.Entry) (k : State → Bool) : Bool :=
  holdHint (stepHint mode x.1 e) fun h ↦ Shard.forceInt (capN R h) fun u ↦
    Shard.forceInt (height C.a C.b ⟨u,storedN S C h,ch e.2⟩ x.2) fun y ↦ k (some h,(u,y)::x.2)

theorem growWith_eq (x : State) (e : Context.Entry) (k : State → Bool) :
    growWith R S C ch mode x e k = k (grow R S C ch mode x e) := by
  simp only [growWith,holdHint_eq,Shard.forceInt_eq]
  rfl

end Forced

/-! ## The tree -/

/-- First child and next sibling. `e` is the last entry of the trace of `p`. -/
inductive Grove where
  | nil : Grove
  | node (own : Bool) (p : Forest) (e : Context.Entry) (kids next : Grove) : Grove

namespace Grove

/-- The labels that are paid for. -/
def labels : Grove → List Forest
  | .nil => []
  | .node own p _ kids next => (bif own then [p] else [])++(labels kids++labels next)

/-- Every node is one step from its parent. This condition is independent of the site. -/
def grows : Forest → Grove → Bool
  | _, .nil => true
  | q, .node _ p e kids next =>
    decide (Context.trace p = Context.trace q++[e]) && grows p kids && grows q next

section Walk
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)

def walk : State → Grove → Bool
  | _, .nil => true
  | x, .node own p e kids next => growWith R S C ch mode x e (fun y ↦
      (bif own then payOk R S ch mode p y else true) && walk y kids) && walk x next

end Walk

variable {R : RateTable} {S : FloorTable} {C : ChainTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool}

/-- If `g` grows from `q` and the walk from its state succeeds, each label marked `own` passes `payOk`. -/
theorem walk_sound {g : Grove} {q : Forest} (shape : grows q g = true)
    (ok : walk R S C ch mode (state R S C ch mode q) g = true) :
    ∀ p ∈ g.labels, payOk R S ch mode p (state R S C ch mode p) = true := by
  induction g generalizing q with
  | nil => simp [labels]
  | node own p e kids next ih₁ ih₂ =>
    simp only [grows,Bool.and_eq_true,decide_eq_true_eq] at shape
    obtain ⟨⟨one,down⟩,side⟩ := shape
    rw [walk,growWith_eq,← state_extend one,Bool.and_eq_true,Bool.and_eq_true] at ok
    intro f hf
    simp only [labels,List.mem_append] at hf
    rcases hf with hf|hf|hf
    · cases own with
      | false => simp at hf
      | true =>
        rw [Bool.cond_true,List.mem_singleton] at hf
        subst hf
        exact ok.1.1
    · exact ih₁ down ok.1.2 f hf
    exact ih₂ side ok.2 f hf

end Grove

/-! ## A whole site -/

section Site
variable {κ : Type} {m : Menu} {B : Prices κ} {A : Assignment m B}
variable {g : ℕ} {r : ℝ} {P : LawPacket m} {x y : κ → ℝ}

/-- Replace the plans of a site table by the rule. -/
def tableBy (Q : SiteTable κ) (R : RateTable) (ch : Forest → List (ℤ × ℤ)) : SiteTable κ :=
  { Q with plan := planRule R Q.floors Q.chain ch }

/-- `SiteLaw` as it stands. One walk for each mode takes the place of the plans. The charges may come from
any reader with the entries that `PlanLaw` names, for example `chargesOf` with an accepted `PickTable`. -/
theorem site_of_walk (Z : Shared P A x y g r) {a : Fin 80} {Q : SiteTable κ}
    (floors : FloorLaw m Q.floors) (chain : ChainLaw m P.rates Q.floors Q.chain)
    (pay : ∀ i, PayLaw Q.power (shift (Z.xN i) (Z.yN i) a) (Q.point i) (Q.expo i) (Q.discount i))
    (bills : BillLaw Z.picks A.seed Z.budget Q.discount Z.runs Q.chain Q.bills)
    (low : ∀ f ∈ m.labels, 0 ≤ Q.floors.lower f 0) (keep : ∀ f ∈ m.labels, 0 ≤ Z.runs.keep (Z.codes f))
    {ch : Forest → List (ℤ × ℤ)}
    (charges : ∀ q ∈ m.labels, Charged Z.codes Z.picks Z.runs Q.chain Q.bills q (ch q))
    {tree : Grove} (shape : tree.grows .nil = true) (cover : ∀ p ∈ m.labels, p ≠ .nil → p ∈ tree.labels)
    (walks : ∀ mode : Bool, tree.walk P.rates Q.floors Q.chain ch mode (none,[]) = true) :
    SiteLaw Z a (tableBy Q P.rates ch) where
  floors := floors
  chain := chain
  pay := pay
  bills := bills
  plans mode p mem ne := plan_of_laws P.rate_ok chain low keep (fun x hx ↦ (bills.2.2.2 x hx).2.2) charges
    mem ne (Grove.walk_sound shape (walks mode) p (cover p mem ne))

end Site
end Domino.Motif.Bind.Rule
