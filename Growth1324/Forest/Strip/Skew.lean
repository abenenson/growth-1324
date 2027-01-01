module

public import Growth1324.Forest.Strip.Count

@[expose] public section

/-! The first and last entries of a 1324 pattern increase, so a copy
in a skew sum must lie entirely on one side of its cut. -/

namespace Growth1324.Forest.Strip
open Plot Growth1324

variable {m n : ℕ}

def skewMap (p : Avoider m) (q : Avoider n) (i : Fin (m+n)) : Fin (m+n) :=
  if h : i.val < m then ⟨n + (p.val ⟨i.val,h⟩).val, by omega⟩
  else ⟨(q.val ⟨i.val-m,by omega⟩).val, by omega⟩

theorem skewMap_injective (p : Avoider m) (q : Avoider n) :
    Function.Injective (skewMap p q) := by
  intro i j e
  have z := congrArg Fin.val e
  unfold skewMap at z
  split at z <;> split at z <;> dsimp only at z
  · have h := p.val.injective (Fin.ext (Nat.add_left_cancel z))
    have v := congrArg Fin.val h
    exact Fin.ext v
  · omega
  · omega
  · have h := q.val.injective (Fin.ext z)
    have := congrArg Fin.val h
    dsimp only at this
    exact Fin.ext (by omega)

theorem skew_avoids (p : Avoider m) (q : Avoider n) :
    Avoids (Equiv.ofBijective (skewMap p q) (skewMap_injective p q).bijective_of_finite) := by
  rintro ⟨i,j,k,l,ij,jk,kl,x,y,z⟩
  change (skewMap p q i).val < (skewMap p q k).val at x
  change (skewMap p q k).val < (skewMap p q j).val at y
  change (skewMap p q j).val < (skewMap p q l).val at z
  unfold skewMap at x y z
  by_cases a : i.val < m
  · have d : l.val < m := by
      by_contra e
      have g := x.trans (y.trans z)
      rw [dite_eq_left a,dite_eq_right e] at g
      dsimp only at g
      omega
    have b : j.val < m := by omega
    have c : k.val < m := by omega
    rw [dite_eq_left a,dite_eq_left c] at x
    rw [dite_eq_left c,dite_eq_left b] at y
    rw [dite_eq_left b,dite_eq_left d] at z
    exact p.property ⟨⟨i.val,a⟩,⟨j.val,b⟩,⟨k.val,c⟩,⟨l.val,d⟩,ij,jk,kl,
      Nat.lt_of_add_lt_add_left x,Nat.lt_of_add_lt_add_left y,Nat.lt_of_add_lt_add_left z⟩
  · have b : ¬ j.val < m := by omega
    have c : ¬ k.val < m := by omega
    have d : ¬ l.val < m := by omega
    rw [dite_eq_right a,dite_eq_right c] at x
    rw [dite_eq_right c,dite_eq_right b] at y
    rw [dite_eq_right b,dite_eq_right d] at z
    exact q.property ⟨⟨i.val-m,by omega⟩,⟨j.val-m,by omega⟩,
      ⟨k.val-m,by omega⟩,⟨l.val-m,by omega⟩,by simp only [Fin.lt_def]; omega,
      by simp only [Fin.lt_def]; omega,by simp only [Fin.lt_def]; omega,x,y,z⟩

noncomputable def skew (w : Avoider m × Avoider n) : Avoider (m+n) :=
  ⟨_,skew_avoids w.1 w.2⟩

theorem skew_injective (m n : ℕ) : Function.Injective (skew (m := m) (n := n)) := by
  rintro ⟨p,q⟩ ⟨r,s⟩ e
  have g (i : Fin (m+n)) : (skewMap p q i).val = (skewMap r s i).val :=
    congrArg (fun a : Avoider (m+n) => (a.val i).val) e
  have l : p = r := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := g ⟨i.val,by omega⟩
    simpa [skewMap,i.isLt,Fin.ext_iff] using h
  have b : q = s := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have h := g ⟨m+i.val,by omega⟩
    simpa [skewMap,Fin.ext_iff] using h
  rw [l,b]

theorem supermul (m n : ℕ) : a m * a n ≤ a (m+n) := by
  change Nat.card (Avoider m) * Nat.card (Avoider n) ≤ Nat.card (Avoider (m+n))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective _ (skew_injective m n)

end Growth1324.Forest.Strip
