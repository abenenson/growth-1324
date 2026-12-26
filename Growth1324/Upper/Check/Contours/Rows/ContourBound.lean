import Growth1324.Upper.Rounding.Order.OrderedLift
import Growth1324.Upper.Rounding.Order.BoundaryTree
import Growth1324.Upper.Check.Contours.Rows.SharedPrices

section

/-! In a checked tree, the parent precedes each state other than the fixed point. -/
noncomputable section
namespace Folded.Order
open Contour Error Signed Packed

variable {T : Tree} {B : Book}

def Earlier (s : State) (l : List State) :=
  ∃ a b : List State, l = a ++ s :: b ∧ advance s ∈ a

theorem earlier_in (s p : State) (f : Forest) (v : valid B p f = true)
    (hs : s ∈ keys f) (a b : List State) (hp : p ∈ a) :
    Earlier s (a ++ (keys f ++ b)) := by
  induction f generalizing p a b with
  | nil => simp [keys] at hs
  | cons i x c t hc ht =>
    obtain ⟨⟨edge,_,_⟩,vc,vt⟩ := (cons_valid ..).mp v
    rw [keys,List.mem_cons,List.mem_append] at hs
    rcases hs with rfl|hs|hs
    · exact ⟨a,(keys c ++ keys t) ++ b,rfl,edge.symm ▸ hp⟩
    · have e := hc i vc hs (a ++ [i]) (keys t ++ b) (by simp)
      simpa only [keys,List.append_assoc,List.cons_append,List.nil_append] using e
    have e := ht p vt hs (a ++ i :: keys c) b (List.mem_append.mpr (.inl hp))
    simpa only [keys,List.append_assoc,List.cons_append] using e

theorem parent_first (h : check B T = true) (s : State) (ne : s ≠ ao) :
    Earlier s (order T) := by
  have mem := (List.mem_cons.mp (cover h s)).resolve_left
    (fun e => ne (e.trans (unpack h).1.1))
  simpa only [List.append_nil, List.cons_append, List.nil_append, order] using
    earlier_in s T.root T.forest (unpack h).2.1 mem [T.root] [] List.mem_cons_self

end Folded.Order

end
end

section

/-! Clients for the traversal, the arithmetic parser and the local law. -/
namespace ContourBinding
open Contour Folded.Order RootBinding Packed

def pricesOK (B : Book) : Bool := decide (∀ v ∈ Graph.codes, 0 < B.H v)

theorem bias_ext {a b : Scan.Bias} (h : ∀ i, a.q i = b.q i) : a = b := by
  cases a
  cases b
  cases funext h
  rfl

variable {B : Book} {T : Tree} (ok : accept B T = true)
include ok
/-- Given contour acceptance, any aligned bias equals the decoded bias and satisfies the parser and charge tests. -/
theorem common (b : Scan.Bias) (input : alignedBook B T b = true) :
    b = bias ok ∧ Folded.Error.Parsed b B.q ∧ Charge.Tests b (H B) (g B T) y := by
  rw [alignedBook,decide_eq_true_eq] at input
  obtain ⟨h,f,t⟩ := input
  have eq : b = bias ok := bias_ext fun i => (t i (cover h i)).trans (bias_eq ok i).symm
  exact ⟨eq,parsed h f t,eq.symm ▸ tests ok⟩

theorem endpoint :
    alignedBook B T (bias ok) = true ∧ Folded.Error.Parsed (bias ok) B.q ∧
    Charge.Tests (bias ok) (H B) (g B T) y ∧
    0 < Folded.Error.alpha ∧ Folded.Error.alpha ≤ 1 ∧
    (1-Folded.Error.alpha)*y < 1 ∧
    Folded.Error.alpha*(1-Folded.Error.alpha)*y = 1000/11999 := by
  exact ⟨aligned ok,(common ok _ (aligned ok)).2.1,tests ok,
    constants.1,constants.2.1,constants.2.2.2⟩

theorem all_rows (i : State) :
    (∃! j : Fin ((passed T).map Prod.fst).length, ((passed T).map Prod.fst).get j = i) ∧
    (i,expected B i,expected B (advance i)) ∈ passed T ∧
    (i ≠ ao → Earlier i (order T)) := by
  have c := (accepted ok).1
  refine ⟨?_,(passed_iff c i _ _).mpr ⟨rfl,rfl⟩,parent_first c i⟩
  rw [passed,trace_order]
  exact exactly_once c i
/-- In an accepted tree, each visited row has the specified book values and expiry code and passes the row test. -/
theorem reads {i : State} {x p : Literal} (hx : (i,x,p) ∈ passed T) :
    x.q = B.q i ∧ x.g = B.g i ∧ x.gc = B.g (enter (finish i)) ∧
    x.hs = B.H (current i.val) ∧ p.g = B.g (advance i) ∧ p.hs = B.H (current (O i.val)) ∧
    x.ho = (Charge.expire i.val).map (fun w => B.H (bits w)) ∧
    B.expiry i = (Charge.expire i.val).map bits ∧ rowOK B i x p = true := by
  obtain ⟨rfl,rfl⟩ := (passed_iff (accepted ok).1 i _ _).mp hx
  have v (s : State) : B.H (suffix s.val) = B.H (current s.val) :=
    ((keys_iff B s).mp (fields ok s).1).2
  exact ⟨rfl,rfl,rfl,v i,rfl,v (advance i),expired ok i,
    ((keys_iff B i).mp (fields ok i).1).1,checked ok i⟩

theorem start_row :
    plainOK (B.q (enter start)) (B.g (enter start)) U
      (B.g (advance (enter start))) (B.H (current (O []))) = true := by
  have s := (fields ok (enter start)).2.2.2.2
  rw [branch,expired ok,show Charge.expire (enter start).val = none from rfl] at s
  have h := (reads ok (all_rows ok (enter start)).2.1).2.2.2.2.2.1
  change (expected B (advance (enter start))).hs = B.H (current (O [])) at h
  rw [← (accepted ok).2.2.1,← h]
  exact s

theorem fixed_row :
    (ao,expected B ao,expected B ao) ∈ passed T ∧
    B.expiry ao = some (List.replicate 10 false) ∧
    lapseOK (B.q (enter start)) (B.q ao) (B.g ao) (B.H (suffix ao.val))
      (B.g ao) (B.H (suffix ao.val)) (B.H (List.replicate 10 false)) = true := by
  have f := (fixed_iff ao).mpr rfl
  have k : B.expiry ao = some (List.replicate 10 false) :=
    ((keys_iff B ao).mp (fields ok ao).1).1
  have h := (fields ok ao).2.2.2.2
  have e : (expected B ao).ho = some (B.H (List.replicate 10 false)) := by
    change (B.expiry ao).map B.H = _
    rw [k]
    rfl
  rw [f,branch,e] at h
  exact ⟨(passed_iff (accepted ok).1 ao _ _).mpr ⟨rfl,by rw [f]⟩,k,
    (Bool.and_eq_true_iff.mp h).2⟩

theorem loop_bound :
    y * H B (List.replicate 10 false) ≤ Charge.c (bias ok) * (bias ok).q ao := by
  have h := (tests ok).expiring ao (List.replicate 10 true) rfl
  have eq : O ao.val = ao.val := congrArg Subtype.val ((fixed_iff ao).mpr rfl)
  rw [eq] at h
  have p : 0 < Charge.val (H B) ao.val := price_here ok ao
  exact (mul_le_mul_iff_left₀ p).mp ((mul_le_mul_iff_left₀ (positive ok ao)).mp h)

theorem law (hp : pricesOK B = true) :
    Charge.LocalLaw (bias ok) (rate (height (H B))) ((y : ℝ) / Charge.c (bias ok))
      (Charge.c (bias ok)) (Charge.potential (bias ok) (H B) (g B T)) := by
  rw [pricesOK,decide_eq_true_eq] at hp
  refine Charge.rows ?_ ?_ (tests ok)
  · intro w hw
    exact Rat.cast_pos.mpr (div_pos (Nat.cast_pos.mpr (hp _ hw)) (by norm_num [U]))
  change (H B [] : ℝ) = 1
  rw [price_unit ok,Rat.cast_one]

end ContourBinding

end
