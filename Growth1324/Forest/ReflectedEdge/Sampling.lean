module

public import Growth1324.Forest.ReflectedEdge.Shape
public import Growth1324.Forest.ReflectedEdge.Information

@[expose] public section

/-! Draw edges independently in descending order. At step i the first row
has the law of the second row followed by an independent draw of vertex i.
The entropy comparison runs backwards along the original path as well. -/
noncomputable section
namespace Growth1324.Forest.ReflectedEdge
open Trace Bundle Cuts Real

variable {D t i : Nat} {s : Profile D} {Ω : Type} [Fintype Ω]

def history (i : Nat) (x : Sample t s) (k : Fin (D+1)) : Triple :=
  if i ≤ k.val then edge k.val x else emptyTriple

theorem history_injective (t : Nat) (s : Profile D) :
    Function.Injective (history (t := t) (s := s) 0) := by
  intro x y h
  apply encode_edges_injective t s
  funext k
  simpa [history, edge, edges] using congrFun h k

theorem history_vertex (x y : Sample t s) (hi : i ≤ D+1)
    (h : history i x = history i y) : vertex i x = vertex i y := by
  by_cases e : i ≤ D
  · have eq : edge i x = edge i y := by
      simpa [history] using congrFun h ⟨i, Nat.lt_succ_of_le e⟩
    exact congrArg Triple.first eq
  · rw [show i = D+1 by omega]
    simp [vertex]

theorem history_step (hi : i ≤ D) (x y : Sample t s) :
    history i x = history i y ↔
      (history (i+1) x, edge i x) = (history (i+1) y, edge i y) := by
  rw [Prod.mk.injEq]
  constructor
  · intro h
    constructor
    · funext k
      by_cases hk : i+1 ≤ k.val
      · simpa [history, hk, show i ≤ k.val by omega] using congrFun h k
      · simp [history, hk]
    · simpa [history] using congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  · rintro ⟨h, e⟩
    funext k
    by_cases hk : i = k.val
    · subst i
      simpa [history] using e
    have iff : i ≤ k.val ↔ i+1 ≤ k.val := by omega
    simpa only [history, iff] using congrFun h k

theorem history_bound (q : Dist (Sample t s)) (hi : i ≤ D) :
    info q (history i) + info q (vertex (i+1)) ≤
      info q (history (i+1)) + info q (edge i) := by
  rw [info_congr q (history_step hi)]
  exact overlap q _ _ _ (fun x y => history_vertex x y (by omega))
    (fun _ _ h => congrArg Triple.second h)

structure Suffix (q : Dist (Sample t s)) (i : Nat) (p : Dist Ω) (z : Ω → Triple) : Prop where
  shape : ∀ w, Shape s i (z w)
  same : ∀ F : Bits → ℝ, avg p (fun w => F (z w).first) =
    avg p (fun w => avg q (fun x => F ((z w).second ++ vertex i x)))
  bound : info q (history i) + info p (fun w => (z w).second) ≤ info p z

theorem suffix_empty (q : Dist (Sample t s)) :
    Suffix q (D+1) (uniform Unit) (fun _ => emptyTriple) := by
  refine ⟨fun _ => empty_shape s, ?_, ?_⟩
  · intro F
    simp only [vertex, P_end, emptyTriple, List.append_nil, avg_const]
  · have e : history (t := t) (s := s) (D+1) = fun _ _ => emptyTriple := by
      funext x k
      simp [history, not_le.mpr k.isLt]
    rw [e, info_const, info_const, info_const, add_zero]

variable {q : Dist (Sample t s)} {p : Dist Ω} {z : Ω → Triple}

theorem Suffix.step (h : Suffix q (i+1) p z) (hi : i ≤ D) :
    Suffix q i (p.prod q) (fun w => appendTriple (z w.1) (edge i w.2)) := by
  refine ⟨fun w => (h.shape w.1).step hi w.2, ?_, ?_⟩
  · intro F
    rw [avg_prod, avg_prod]
    simpa only [appendTriple, edge, triple, vertex, List.append_assoc] using
      h.same (fun u => avg q (fun x => F (u ++ vertex i x)))
  · have joint : info (p.prod q) (fun w => appendTriple (z w.1) (edge i w.2)) =
        info p z + info q (edge i) := by
      rw [← info_prod]
      apply info_congr
      intro x y
      obtain ⟨u, v, w⟩ := (h.shape x.1).fixed (h.shape y.1)
      rw [Prod.mk.injEq]
      exact split_triples u v w
    have right : info (p.prod q) (fun w => (appendTriple (z w.1) (edge i w.2)).second) =
        info p (fun w => (z w).second) + info q (vertex (i+1)) := by
      rw [← info_prod]
      apply info_congr
      intro x y
      rw [Prod.mk.injEq]
      exact split_words ((h.shape x.1).fixed (h.shape y.1)).2.1
    rw [joint, right]
    linarith only [h.bound, history_bound q hi]

theorem suffix_exists (q : Dist (Sample t s)) (hi : i ≤ D+1) :
    ∃ (Λ : Type) (_ : Fintype Λ) (r : Dist Λ) (u : Λ → Triple), Suffix q i r u := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨Unit, inferInstance, _, _, suffix_empty q⟩
  | of_succ k hk ih =>
    obtain ⟨Λ, inst, r, u, h⟩ := ih
    exact ⟨Λ × Sample t s, inferInstance, _, _, h.step (Nat.le_of_lt_succ hk)⟩

structure HalfLaw (t : Nat) (G : Nat) (p : Dist Ω) (z : Ω → Triple) : Prop where
  shape : ∃ n, ∀ x, Half t n (z x)
  same : ∀ F : Bits → ℝ, avg p (fun x => F (z x).first) = avg p (fun x => F (z x).second)
  bound : log (G : ℝ) + info p (fun x => (z x).second) ≤ info p z

theorem half_exists (ne : (fiber t s).Nonempty) :
    ∃ (Λ : Type) (_ : Fintype Λ) (r : Dist Λ) (u : Λ → Triple),
      HalfLaw t (fiber t s).card r u := by
  obtain ⟨x, hx⟩ := ne
  let x₀ : Sample t s := ⟨x, hx⟩
  let : Nonempty (Sample t s) := ⟨x₀⟩
  obtain ⟨Λ, inst, r, u, h⟩ := suffix_exists (uniform (Sample t s)) (Nat.zero_le _)
  refine ⟨Λ, inst, r, fun w => appendTriple (u w) (cap s), ⟨_, fun w => (h.shape w).finish x₀⟩,
    ?_, ?_⟩
  · intro F
    simpa only [appendTriple, cap, vertex_zero, List.append_nil, avg_const] using h.same F
  · have joint : info r (fun w => appendTriple (u w) (cap s)) = info r u := by
      apply info_congr
      intro y z
      obtain ⟨a, b, c⟩ := (h.shape y).fixed (h.shape z)
      rw [split_triples a b c, and_iff_left rfl]
    have right : info r (fun w => (appendTriple (u w) (cap s)).second) =
        info r (fun w => (u w).second) := by
      apply info_congr
      intro y z
      simp only [appendTriple, List.append_cancel_right_eq]
    have bound := h.bound
    rw [info_uniform (history_injective t s), Fintype.card_coe] at bound
    rw [joint, right]
    exact bound

end Growth1324.Forest.ReflectedEdge
