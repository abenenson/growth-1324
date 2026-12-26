module

public import Growth1324.Lower.Analytic.Slope.Rows.LabelEvaluator
public import Growth1324.Lower.Analytic.Slope.Packed.Arithmetic.SeriesLaws

/-! # Vectors of packed series

The vector enclosure lemmas take `PackLaws`. The final identities use only the real coordinates.
The six coordinates of a vector move together. The last lemmas are identities of six real numbers. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Filter Topology
noncomputable section

section Vectors
variable (P : PackLaws) {n m l : ℕ} {s : ℝ} {f g : V6} {F G : Vec (ℝ → ℝ)} {A B : ℝ → Six}
include P

theorem vec_weaken (h : VecRel (Rel n m s) f F) (le : l ≤ m) : VecRel (Rel n l s) f F :=
  ⟨P.weaken h.empty le,P.weaken h.single le,P.weaken h.val le,P.weaken h.l le,P.weaken h.tree le,
    P.weaken h.ll le⟩

theorem vec_near (h : VecRel (Rel n m s) f (lift A)) (e : A =ᶠ[𝓝 s] B) : VecRel (Rel n m s) f (lift B) :=
  ⟨P.congr h.empty (e.fun_comp Six.empty),P.congr h.single (e.fun_comp Six.single),
    P.congr h.val (e.fun_comp Six.val),P.congr h.l (e.fun_comp Six.l),P.congr h.tree (e.fun_comp Six.tree),
    P.congr h.ll (e.fun_comp Six.ll)⟩

theorem vec_tight (h : VecRel (Rel n m s) f F) : VecRel (Rel n m s) (tightV (par n) f) F :=
  ⟨P.tight h.empty,P.tight h.single,P.tight h.val,P.tight h.l,P.tight h.tree,P.tight h.ll⟩

theorem vec_plus (hm : m ≤ n) (a : VecRel (Rel n m s) f F) (b : VecRel (Rel n m s) g G) :
    VecRel (Rel n m s) (plusV (par n) f g) (F.plus G) :=
  ⟨P.add hm a.empty b.empty,P.add hm a.single b.single,P.add hm a.val b.val,P.add hm a.l b.l,
    P.add hm a.tree b.tree,P.add hm a.ll b.ll⟩

theorem vec_scale (hn : n ≤ 1000) (hm : m ≤ n) {c : Pk} {C : ℝ → ℝ} (h : Rel n m s c C)
    (a : VecRel (Rel n m s) f F) : VecRel (Rel n m s) (scaleV (par n) c f) (F.scale C) :=
  ⟨P.mul hn hm h a.empty,P.mul hn hm h a.single,P.mul hn hm h a.val,P.mul hn hm h a.l,P.mul hn hm h a.tree,
    P.mul hn hm h a.ll⟩

theorem vec_cat (hn : n ≤ 1000) (hm : m ≤ n) (a : VecRel (Rel n m s) f F) (b : VecRel (Rel n m s) g G) :
    VecRel (Rel n m s) (catV (par n) f g) (F.cat G) :=
  ⟨P.mul hn hm a.empty b.empty,
    P.add hm (P.mul hn hm a.empty b.single) (P.mul hn hm a.single b.empty),
    P.mul hn hm a.val b.val,
    P.add hm (P.mul hn hm a.l b.empty) (P.mul hn hm a.val b.l),
    P.add hm (P.mul hn hm a.tree b.empty) (P.mul hn hm a.val b.tree),
    P.add hm (P.add hm (P.mul hn hm a.ll b.empty) (P.mul hn hm a.l b.single)) (P.mul hn hm a.val b.ll)⟩
end Vectors

/-! ## Identities of six coordinates -/

theorem six_ext {A B : Six} (a : A.empty = B.empty) (b : A.single = B.single) (c : A.val = B.val)
    (d : A.l = B.l) (e : A.tree = B.tree) (f : A.ll = B.ll) : A = B := by
  cases A
  cases B
  simp_all

theorem cat_out (A K : Six) (t : ℝ) : (A.scale t).cat K = (A.cat K).scale t := by
  apply six_ext <;> simp only [Six.cat,Six.scale] <;> ring

theorem parent_out (W A L H : Six) (x t : ℝ) :
    ((W.scale x).plus ((A.scale t).cat L)).plus (H.scale t) =
      (W.scale x).plus (((A.cat L).plus H).scale t) := by
  apply six_ext <;> simp only [Six.cat,Six.scale,Six.plus] <;> ring

theorem cat_none (A : Six) : A.cat zeroSix = zeroSix := by
  apply six_ext <;> simp [Six.cat,zeroSix]

theorem plus_none (A : Six) : A.plus zeroSix = A := by
  apply six_ext <;> simp [Six.plus,zeroSix]

end
end Domino.Motif.Eight.Arith.Pack
