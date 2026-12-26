module

public import Growth1324.Lower.Analytic.Turn.Station.Ordered.KernelRemainder

/-! # Positive sources by regrouping before coordinate elimination -/
@[expose] public section
namespace Domino.Motif.Eight.Station
open Forest Weights Filter Topology Set
noncomputable section


/-- The order condition on each component. -/
structure SixGood (f : Point → Six) : Prop where
  empty : Good (fun x ↦ (f x).empty)
  single : Good (fun x ↦ (f x).single)
  val : Good (fun x ↦ (f x).val)
  l : Good (fun x ↦ (f x).l)
  tree : Good (fun x ↦ (f x).tree)
  ll : Good (fun x ↦ (f x).ll)

variable {f g : Point → Six} {r : Point → ℝ}

theorem SixGood.plus (a : SixGood f) (b : SixGood g) :
    SixGood (fun x ↦ (f x).plus (g x)) := by
  exact ⟨a.empty.add b.empty,a.single.add b.single,a.val.add b.val,
    a.l.add b.l,a.tree.add b.tree,a.ll.add b.ll⟩

theorem SixGood.scale (h : SixGood f) (a : Good r) :
    SixGood (fun x ↦ (f x).scale (r x)) := by
  exact ⟨a.mul h.empty,a.mul h.single,a.mul h.val,a.mul h.l,a.mul h.tree,a.mul h.ll⟩

theorem SixGood.cat (a : SixGood f) (b : SixGood g) :
    SixGood (fun x ↦ (f x).cat (g x)) := by
  exact ⟨a.empty.mul b.empty,(a.empty.mul b.single).add (a.single.mul b.empty),
    a.val.mul b.val,(a.l.mul b.empty).add (a.val.mul b.l),
    (a.tree.mul b.empty).add (a.val.mul b.tree),
    ((a.ll.mul b.empty).add (a.l.mul b.single)).add (a.val.mul b.ll)⟩

theorem SixGood.restore (h : SixGood f) (a : Good r) :
    SixGood (fun x ↦ Eight.restore (T x) (r x) (f x)) := by
  have t := size_ord (n := 2)
  have l := h.l.add (t.mul a)
  have b := ordered_const (n := 2) (show 0 ≤ chosen.y by norm_num [y,chosen])
  exact ⟨h.empty,h.single.add (t.mul h.empty),a,l,h.tree.add ((t.mul b).mul l),
    h.ll.add (t.mul l)⟩

theorem sixUnit : SixGood (fun _ ↦ unitSix) := by
  have e := ordered_const (n := 2) (c := 0) le_rfl
  have u := ordered_const (n := 2) (c := 1) zero_le_one
  exact ⟨u,e,u,e,e,e⟩

/-- Four source contributions in unit, pure, pair and cut order. -/
def mix (t : ℝ) (A W : Six) (j e h b : ℝ) : Six :=
  (((unitSix.scale j).plus (A.scale (t*e))).plus
    ((A.cat A).scale (t*t*h))).plus (W.scale (t*b))

theorem mix_good (a : SixGood f) (w : SixGood g) {j e h b : ℝ}
    (pj : 0 ≤ j) (pe : 0 ≤ e) (ph : 0 ≤ h) (pb : 0 ≤ b) :
    SixGood (fun x ↦ mix (T x) (f x) (g x) j e h b) := by
  have t := size_ord (n := 2)
  exact (((sixUnit.scale (ordered_const pj)).plus (a.scale (t.mul (ordered_const pe)))).plus
    ((a.cat a).scale ((t.mul t).mul (ordered_const ph)))).plus (w.scale (t.mul (ordered_const pb)))

/-- Negated last source. -/
def negative (x : Point) := (Z x).scale (-1)
/-- The combined vector before the row solve. -/
def combined (x : Point) :=
  (unitSix.scale chosen.x).plus ((Z x).plus ((C x).scale (chosen.x*T x)))

theorem negative_eq (x : Point) :
    negative x = mix (T x) (pureSix (S x) (T x)) (oneSix (S x) (T x))
      (-chosen.j) (-(chosen.e*chosen.y)) (-(chosen.h*chosen.c*chosen.y))
      (-(chosen.b*chosen.d)) := by
  unfold negative Z lastSix twigSix leafSix twoSix mix
  simp only [Six.withStart,Six.scale,Six.plus,Six.cat,unitSix]
  congr 1 <;> ring

theorem combined_eq (x : Point) :
    combined x = mix (T x) (pureSix (S x) (T x)) (oneSix (S x) (T x))
      (chosen.x+chosen.j) (chosen.x*chosen.a+chosen.e*chosen.y)
      (chosen.y*(chosen.x*chosen.i+chosen.h*chosen.c)) (chosen.x*chosen.o+chosen.b*chosen.d) := by
  unfold combined Z C wholeSix lastSix twigSix leafSix twoSix mix
  simp only [Six.withStart,Six.scale,Six.plus,Six.cat,unitSix]
  congr 1 <;> ring

/-- Only the red empty, pure and cut functions remain as ordered inputs. -/
theorem sources_of_red (e : Good U0) (a : Good (fun x ↦ pureValue (S x) (T x)))
    (w : Good (fun x ↦ cutValue (S x) (T x))) : Sources := by
  have t := size_ord (n := 2)
  have p : SixGood (fun x ↦ pureSix (S x) (T x)) := sixUnit.restore a
  have q : SixGood (fun x ↦ oneSix (S x) (T x)) := (p.scale t).restore (t.mul w)
  have c : SixGood C := by
    have ac := ordered_const (n := 2) (show 0 ≤ chosen.a by norm_num [chosen])
    have ic := ordered_const (n := 2) (show 0 ≤ chosen.i*chosen.y by norm_num [y,chosen])
    have oc := ordered_const (n := 2) (show 0 ≤ chosen.o by norm_num [chosen])
    exact (p.cat ((sixUnit.scale ac).plus ((p.scale t).scale ic))).plus (q.cat (sixUnit.scale oc))
  have z : SixGood negative := by
    rw [funext negative_eq]
    apply mix_good p q <;> norm_num [Weights.c,d,y,chosen]
  have b : SixGood combined := by
    rw [funext combined_eq]
    apply mix_good p q <;> norm_num [Weights.c,d,y,chosen]
  obtain ⟨_,z1,_,zl,zt,zh⟩ := z
  obtain ⟨b0,b1,bv,bl,bt,bh⟩ := b
  simp only [combined,negative,unitSix,Six.plus,Six.scale,mul_zero,mul_one,zero_add,
    neg_one_mul] at z1 zl zt zh b0 b1 bv bl bt bh
  exact ⟨e,c.empty,c.val,b0,bv,⟨z1,b1⟩,⟨zl,bl⟩,⟨zt,bt⟩,⟨zh,bh⟩⟩

end
end Domino.Motif.Eight.Station
