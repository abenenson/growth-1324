import Growth1324.Upper.Rounding.Order.Channels

/-! Shared literals and their signed, scaled interpretation. -/
namespace Folded.Order
open Contour Error

variable {B : Book} {T : Tree}

def passed (T : Tree) :=
  trace T (fun x => (x,x)) (fun _ x p => (x,p.1))

/-- Every row carries its own literal and the actual open successor's literal.
At the root the pair consists of two copies of the same literal. -/
theorem passed_iff (h : check B T = true) (s : State) (x p : Literal) :
    (s,x,p) ∈ passed T ↔ x = expected B s ∧ p = expected B (advance s) := by
  obtain ⟨u,mem,read,eq⟩ := traversal h (fun x => (x,x)) (fun _ x p => (x,p.1))
  have fst (i : State) : (u i).1 = expected B i := by
    have hi := eq i
    unfold At at hi
    rw [hi]
    split <;> rfl
  have pair : u s = (expected B s, expected B (advance s)) := by
    have atS := eq s
    unfold At at atS
    rw [atS]
    split
    · next hs => rw [(fixed_iff s).mpr hs]
    exact Prod.ext rfl (fst (advance s))
  constructor
  · intro hz
    have hu : u s = (x,p) := read _ hz
    rw [hu, Prod.mk.injEq] at pair
    exact pair
  rintro ⟨rfl,rfl⟩
  rw [← pair]
  exact mem s

theorem copies (h : check B T = true) {s : State} {x p c d : Literal}
    (hs : (s,x,p) ∈ passed T) (hc : (enter (finish s),c,d) ∈ passed T) :
    x.q = B.q s ∧ x.gc = c.g ∧ c.here = some (closeRow B x) ∧
    x.hs = B.H (suffix s.val) ∧ x.ho = (B.expiry s).map B.H ∧
    p.g = B.g (advance s) ∧ p.hs = B.H (suffix (O s.val)) ∧
    x.layout = [0,1,2,3,4,5,7] := by
  obtain ⟨rfl,rfl⟩ := (passed_iff h _ _ _).mp hs
  obtain ⟨rfl,rfl⟩ := (passed_iff h _ _ _).mp hc
  rw [here_eq, close_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def format (B : Book) (T : Tree) : Bool :=
  decide (∀ s ∈ order T, 4*B.q s < 3*Packed.Q ∧
    ∀ row ∈ (expected B s).here.toList, row.length = 26 ∧ ∀ v ∈ row, v ≤ 2^43)

theorem rows (h : check B T = true) (hf : format B T = true) (i : Site) :
    (B.phi i).length = 26 ∧ ∀ v ∈ B.phi i, v ≤ 2^43 := by
  unfold format at hf
  have hr := (of_decide_eq_true hf (enter i) (cover h _)).2
  rw [here_eq] at hr
  exact hr _ List.mem_cons_self

theorem parsed (h : check B T = true) (hf : format B T = true) {b : Scan.Bias}
    (bind : ∀ s ∈ order T, b.q s = (B.q s : ℚ) / 2^30) : Parsed b B.q := by
  unfold format at hf
  intro s
  refine ⟨?_, (of_decide_eq_true hf s (cover h s)).1⟩
  rw [bind s (cover h s)]
  norm_num

noncomputable section
variable {n : ℕ} {K : Type} (e : Site ≃ Fin n) (pick : K ↪ Fin 26)

def features (B : Book) : Mat (Fin n) K :=
  fun i j => (((B.phi (e.symm i))[(pick j).val]?.getD 0 : ℝ) - 2^42) / 2^40
/-- With a checked tree and valid format, each selected signed feature has absolute value at most four. -/
theorem feature_bound (h : check B T = true) (hf : format B T = true) (i : Fin n) (j : K) :
    |features e pick B i j| ≤ 4 := by
  obtain ⟨len,cap⟩ := rows h hf (e.symm i)
  have lt : (pick j).val < (B.phi (e.symm i)).length := by rw [len]; exact (pick j).isLt
  have lim := cap _ (List.getElem_mem lt)
  have hi : ((B.phi (e.symm i))[(pick j).val] : ℝ) ≤ 2^43 := by exact_mod_cast lim
  have lo : 0 ≤ ((B.phi (e.symm i))[(pick j).val] : ℝ) := by positivity
  rw [features, List.getElem?_eq_getElem lt, Option.getD_some, abs_le]
  constructor <;> linarith only [hi,lo]

include pick in
theorem feature_count [Fintype K] : Fintype.card K ≤ 26 := by
  simpa using Fintype.card_le_of_injective pick pick.injective

end
end Folded.Order
