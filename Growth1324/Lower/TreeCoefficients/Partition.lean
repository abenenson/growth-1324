module

public import Growth1324.Lower.TreeCoefficients.Rule

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open TreeGaps RoundedParents Finset
open scoped Classical
noncomputable section

def forests (n : ℕ) := (Draw.box (n+1)).image Draw.forest

theorem mem_forests {F : Forest} {n : ℕ} (h : size F ≤ n) : F ∈ forests n := by
  let b := List.replicate (size F) false
  have hb : b.length = size F := by simp [b]
  exact mem_image.mpr ⟨⟨F,b,b,hb,hb⟩, Draw.mem_box _ _ (Nat.lt_succ_of_le h), rfl⟩

def deg (P : Parts) (D : Forest) := size (P.1 ++ P.2) + size D

namespace Rule

theorem sizes (r : Rule) :
    size (r.out.1 ++ r.out.2) = size r.A + size (r.P.1 ++ r.P.2) + r.x.toNat ∧
    size r.dest = size r.D + size r.R + r.y.toNat := by
  obtain ⟨x,y,A,D,P,R⟩ := r
  constructor
  · cases x <;> simp [out, nextX, attach, size_append, size_graft, size_node,
      show size [] = 0 by rfl] <;> omega
  · cases y <;> simp [dest, nextY, size_reflect, size_graft, size_node] <;> omega

def all (n : ℕ) : Finset Rule :=
  let s := forests n
  (univ ×ˢ univ ×ˢ s ×ˢ s ×ˢ (s ×ˢ s) ×ˢ s).image
    (fun (v : Bool × Bool × Forest × Forest × Parts × Forest) =>
      ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩)

def rules (P : Parts) (D : Forest) :=
  (all (deg P D)).filter (fun r => r.out = P ∧ r.dest = D)

theorem mem_rules {P : Parts} {D : Forest} {r : Rule} :
    r ∈ rules P D ↔ r.out = P ∧ r.dest = D := by
  rw [rules, mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨rfl,rfl⟩ := h
  refine mem_image.mpr ⟨(r.x,r.y,r.A,r.D,r.P,r.R), ?_, rfl⟩
  have a := r.sizes.1
  have b := r.sizes.2
  rw [size_append r.P.1] at a
  simp only [mem_product, mem_univ, true_and, deg]
  exact ⟨mem_forests (by omega), mem_forests (by omega),
    ⟨mem_forests (by omega), mem_forests (by omega)⟩, mem_forests (by omega)⟩

theorem piece_sum (p : ℝ) (s : Finset Rule) (d : Draw) (r : Rule) (h : tag d = some r) :
    (∑ a ∈ s, piece p a d) = if r ∈ s then wt p d else 0 := by
  simp only [piece, term, h, Option.some.injEq]
  exact sum_ite_eq s r (fun _ => wt p d)

theorem partition {p : ℝ} (hp : 0 < p) (hq : p < 1/2) (P : Parts) (D : Forest) :
    E p P D = (if P = ([],[]) ∧ D = [] then 1 else 0) +
      ∑ r ∈ rules P D, value p r := by
  let v : ℝ := if P = ([],[]) ∧ D = [] then 1 else 0
  have hs := hasSum_sum (s := rules P D) (fun r _ => sum_piece hp hq r)
  have hz := hasSum_ite_eq Draw.empty v
  refine (sum_E hp hq P D).unique ((hz.add hs).congr_fun ?_)
  intro d
  rcases d.cases_draw with rfl | ⟨⟨x,y,J,H⟩,rfl⟩
  · have hY : Draw.empty.Y = [] := projectY_empty Draw.empty.hr rfl
    have hP : Draw.empty.parts = ([],[]) := rfl
    simp [aug, term, hP, hY, piece, tag_empty, v, wt,
      show size Draw.empty.forest = 0 by rfl, eq_comm]
  · let r : Rule := ⟨x,y,J.X,J.Y,H.parts,H.Y⟩
    let d := Draw.cons x y J H
    have ne : d ≠ Draw.empty := by
      intro h
      have f := congrArg Draw.forest h
      simp [d, Draw.cons, Draw.empty] at f
    change aug p P D d = (if d = Draw.empty then v else 0) + ∑ a ∈ rules P D, piece p a d
    rw [ite_eq_right ne, zero_add, piece_sum p _ d r (tag_cons x y J H)]
    have a : d.parts = r.out := (Draw.cons_read x y J H).1
    have b : d.Y = r.dest := (Draw.cons_read x y J H).2
    simp only [aug, term, a, b, mem_rules]

end Rule
end
end Growth1324.Lower.TreeCoefficients
