module

public import Growth1324.Lower.MaskedJoins.Volume

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open TreeGaps Growth1324.Forest.Trace BlockRenewal
open scoped ENNReal Classical
noncomputable section
variable {A H G I K : Forest} {E : ℕ → Prop} {p : Bool} {h : ℝ}

theorem live_split (ne : A ++ H ≠ [] ∨ G ≠ []) :
    live h A H G E p = first h A H G E p true + first h A H G E p false := by
  unfold live first vol
  rw [← tsum_add]
  apply tsum_congr
  intro s
  cases s with
  | nil =>
    have no : ¬ Accept A H G E p [] := by
      intro a
      have j := join_iff.mpr a.1.1.1
      exact ne.elim (fun h => h (size_zero j.1.symm)) (fun h => h (size_zero j.2.symm))
    simp [no]
  | cons x s => cases x <;> simp

theorem first_y_prev (q : Bool) :
    first h A H G E p false = first h A H G E q false := by
  refine vol_congr ?_ (fun _ _ => rfl)
  rintro (_ | ⟨x,s⟩)
  · simp
  cases x
  · rfl
  · simp

theorem first_x_map (hh : 0 < h)
    (loc : ∀ s, Local (A ++ H) G A.length p (true :: s) ↔
      Local (I ++ K) G I.length false s)
    (shift : ∀ B, Shift (ends (ready A H) B) (ends (ready I K) B) [true]) :
    first h A H G E p true =
      ENNReal.ofReal (offset h A * h⁻¹) * rest h I K G E false := by
  have e (s : Bits) : Accept A H G E p (true::s) ↔ Continue I K G E false s :=
    and_congr (loc s) (simple_shift (by simp) (by intro i a b; simp at b; omega) (shift E))
  have nn : 0 ≤ offset h A * h⁻¹ := by unfold offset; split <;> positivity
  unfold first rest
  rw [vol_map (P := Continue I K G E false) (List.cons true) _ ?_ ?_ ?_, ← vol_scale]
  · refine vol_congr (fun _ => Iff.rfl) (fun s _ => ?_)
    rw [bill,price_x hh.ne' (shift (Boundary G)),ENNReal.ofReal_mul nn,bill]
  · exact fun s c => ⟨rfl,(e s).mpr c⟩
  · exact fun _ _ _ _ eq => (List.cons.inj eq).2
  · rintro (_ | ⟨x,s⟩) ⟨st,a⟩
    · contradiction
    have t : x = true := Option.some.inj st
    subst x
    exact ⟨s,(e s).mp a,rfl⟩

theorem first_root (hh : 0 < h) (a : Tree) :
    first h [] (a::H) G E p true =
      ENNReal.ofReal h⁻¹ * rest h (children a) H G E false := by
  rw [← node_children a,children_node]
  simpa only [offset,ite_true,one_mul] using
    (first_x_map (A := []) (H := node (children a)::H) (I := children a)
      (K := H) (G := G) (E := E) (p := p) hh (by
        intro s
        simp [local_entry]) (fun B => x_root_shift B))

theorem first_active (hh : 0 < h) (a : Tree) :
    first h (a::A) H G E true true = rest h (promote (a::A)) H G E false := by
  have e : ENNReal.ofReal (offset h (a::A) * h⁻¹) = 1 := by simp [offset,hh.ne']
  rw [first_x_map (I := promote (a::A)) (K := H) hh _ (fun B =>
    x_shift B (promote_size a A).symm),e,one_mul]
  intro s
  rw [← node_children a,promote_node]
  simp [local_entry,List.append_assoc]

theorem blocked (a : Tree) : first h (a::A) H G E false true = 0 := by
  apply vol_empty
  rintro (_ | ⟨x,s⟩) ⟨st,b⟩
  · contradiction
  have t : x = true := Option.some.inj st
  subst x
  have l := b.1
  rw [← node_children a,List.cons_append,local_entry] at l
  exact Bool.false_ne_true (l.1 (by simp))

theorem empty_x : first h [] [] G E p true = 0 := by
  apply vol_empty
  rintro (_ | ⟨x,s⟩) ⟨st,b⟩
  · contradiction
  have t : x = true := Option.some.inj st
  have j := (join_iff.mpr b.1.1.1).1
  simp [t,size] at j

theorem empty_y : first h A H [] E p false = 0 := by
  apply vol_empty
  rintro (_ | ⟨x,s⟩) ⟨st,b⟩
  · contradiction
  have t : x = false := Option.some.inj st
  have j := (join_iff.mpr b.1.1.1).2
  simp [t,size] at j

end
end Growth1324.Lower.MaskedJoins
