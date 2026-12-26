module

public import Growth1324.Lower.Finite.Pages.Lanes.PaidLane
public import Growth1324.Lower.Finite.Prices.Bounds.RationalTarget

/-! # From paid shards to `Prices.Checked` through authenticated quotes

Given legality, a checked target and a verified chart, authentication bounds the quote
by the real kernel for `j ≤ i`. A cap on each witness ties its credit to the quote,
so the channel values in the shard need no meaning of their own.
-/
@[expose] public section
set_option autoImplicit false

namespace Domino.Shard
open Domino.Matched
open Axes (S)
noncomputable section

/-- A paid comparison whose net credit is capped by the quote `f`. -/
theorem paid_quote {b c d q s f : ℕ} {z : ℤ} (hd : 0 < d)
    (paid : Paid (b*c*D*S*B*d) q s z) (cap : s ≤ f*(D^3*S*B*d) + q) :
    (b:ℝ)/D * ((c:ℝ)/D) * Real.exp ((z:ℝ)/D) ≤ (f:ℝ)/D := by
  refine lane_real hd paid ?_
  have h : (s:ℝ) ≤ (f:ℝ)*((D:ℝ)^3*S*B*d) + q := by exact_mod_cast cap
  have e : (f:ℝ)/D*((D^4*S*B*d : ℕ):ℝ) = (f:ℝ)*((D:ℝ)^3*S*B*d) := by
    have hf : (f:ℝ)/D*D = f := div_mul_cancel₀ _ D_pos.ne'
    calc
      _ = ((f:ℝ)/D*D)*((D:ℝ)^3*S*B*d) := by push_cast; ring
      _ = _ := by rw [hf]
  rw [e]
  linarith

theorem lane_quote {s : Shard} {c : Column} {p : Page} {k f : ℕ} (hd : 0 < s.den)
    (paid : Paid (p.rate s.den c k) (p.debit k) (p.credit s.den c k) (p.score c k))
    (cap : p.credit s.den c k ≤ f*(D^3*S*B*s.den) + p.debit k) :
    (c.budget:ℝ)/D * (((field p.budget 64 k : ℕ):ℝ)/D) * Real.exp ((p.score c k:ℝ)/D) ≤
      (f:ℝ)/D := by
  have e : p.rate s.den c k = c.budget*field p.budget 64 k*D*S*B*s.den := by
    rw [Page.rate]
    ring
  rw [e] at paid
  exact paid_quote hd paid cap

end
end Domino.Shard

namespace Domino.Checker.Direct.Chart
open Cuts Cuts.Jump Real
noncomputable section

variable {n d : ℕ} {h : Params} {ps : List (Code × Mark)}

/-- Every field is an integer check. The first one refuses `den = 0`. The last one
requires a witness for each `j ≤ i` with credit at most the scaled quote plus debit. -/
structure QuoteTie (ps : List (Code × Mark)) (f : Quote) (F : List Shard.Shard) : Prop where
  den : ∀ s ∈ F, 0 < s.den
  cover : ∀ i j : Fin ps.length, j ≤ i → ∃ s ∈ F, ∃ c ∈ s.cols, ∃ p ∈ c.pages, ∃ k < p.n,
    c.budget = (ps.get i).2.budget ∧ Matched.field p.budget 64 k = (ps.get j).2.budget ∧
    p.score c k = dot (ps.get i).2 (ps.get j).2 ∧
    p.credit s.den c k ≤
      f i.val j.val*(Matched.D^3*Matched.Axes.S*Matched.B*s.den) + p.debit k

theorem scale_D : (scale:ℝ) = (Matched.D:ℝ) := by norm_num [scale,Matched.D]

/-- `ShardPaid` to `Checked` at the target `n/d`, with finite inputs only. -/
theorem quotes_checked {g : Grid} {x y : Code → ℕ} {f : Quote} {F : List Shard.Shard}
    (ok : rationalTarget n d h = true) (legal : ∀ i, Whole (ps.get i).1)
    (cells : g.verify h = true) (payment : authenticate ps f h (g.cache x y) = true)
    (t : QuoteTie ps f F) (paid : ∀ s ∈ F, ∃ m, Shard.ShardPaid s m) :
    (menu ps legal).Checked (rate h.g) (den h.g (small h.g)) := by
  obtain ⟨root,valid,_⟩ := rationalTarget_ok ok
  have law := Values.solves h.g (small h.g)
  have model : Model h (g.cache x y) (Values.solution h.g (small h.g)) (small h.g) :=
    ⟨law,valid,Grid.safe law valid cells x y⟩
  let b := menu ps legal
  have lower (i j : Fin ps.length) (le : j ≤ i) :
      b.budget i*b.budget j*exp (b.score i j) ≤
        paired (rate h.g) (den h.g (small h.g)) (b.code i) (b.code j) := by
    have hi : (ps.get i,i.val) ∈ ps.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt)
    have hj : (ps.get j,j.val) ∈ (ps.take (i.val+1)).zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      rw [List.getElem?_take_of_lt (Nat.lt_succ_of_le le)]
      exact List.getElem?_eq_getElem j.isLt
    have quote : lhs h (g.cache x y) (ps.get i).1 (ps.get j).1 = some (f i.val j.val) :=
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp payment _ hi) _ hj)
    have real := model.lhs_ok quote
    rw [pairing root (legal i) (legal j)] at real
    obtain ⟨s,hs,c,hc,p,hp,k,hk,bi,bj,z,cap⟩ := t.cover i j le
    obtain ⟨m,hm⟩ := paid s hs
    have lane := Shard.lane_quote (t.den s hs) (((hm.2 c hc).2 p hp).2 k hk) cap
    rw [bi,bj,z,← scale_D] at lane
    exact lane.trans real
  intro i j
  rcases le_total j i with e|e
  · exact lower i j e
  have sym : b.score i j = b.score j i := by
    rw [show b = menu ps legal from rfl,score_eq,score_eq]
    ring
  rw [paired_flip root,mul_comm ((menu ps legal).budget i),sym]
  exact lower j i e

/-- The rate at the end is the reciprocal of the checked target. A ledger at another
target cannot be read at this one unless `n'/d' = n/d`. -/
theorem quotes_target {n' d' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (ok : rationalTarget n d h = true) (ok' : rationalTarget n' d' h = true) :
    n*d' = n'*d := by
  have e := (rationalTarget_ok ok).2.2.symm.trans (rationalTarget_ok ok').2.2
  rw [div_eq_div_iff (Nat.cast_pos.mpr hn).ne' (Nat.cast_pos.mpr hn').ne'] at e
  have e' : d*n' = d'*n := by exact_mod_cast e
  rw [Nat.mul_comm n,Nat.mul_comm n']
  exact e'.symm

end
end Domino.Checker.Direct.Chart
