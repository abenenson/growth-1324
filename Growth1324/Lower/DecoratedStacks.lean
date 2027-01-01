module

public import Growth1324.Lower.DecoratedStacks.Top
public import Growth1324.Lower.DecoratedStacks.Matches

@[expose] public section

/-!
# Decorated stacks at fixed height

* `tracks_injective` and `tracks_mem` use no side information beyond height.
  `Drawing.preserves` gives the increasing embedding of old contour positions,
  preserving close ranks, matches and strict nesting.
* `stack_bound` sums the rewards of complete stacks including both exterior joins.
* `Z_summable`, `Z_zero`, `Z_one` and `Z_succ_rows` give the top-row recursion.
* `Z_indexed` accepts finite families of distinct legal shuffles with destinations.
  `Z_split` and `Z_split_at` take the two pieces directly. For the latter the
  cut must be recoverable from the joined data, for instance a constant cut.
-/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps
noncomputable section

variable {ι : Type*} {r p : ℝ} {F : Forest}

theorem Z_indexed (a : Subcritical r p) (H : ℕ) (I : Finset ι)
    (G : ι → Forest) (s : ι → Bits)
    (legal : ∀ i ∈ I, Legal F (G i) (s i))
    (distinct : Set.InjOn (fun i => (G i, s i)) ↑I) :
    B r F * (∑ i ∈ I, V r F (G i) (s i) * Z H (G i) r) ≤ Z (H+1) F r := by
  classical
  let j : ↥I → Next F := fun i => ⟨G i.val, s i.val, legal _ i.property⟩
  have inj : Function.Injective j := by
    intro i k e
    exact Subtype.ext (distinct i.property k.property
      (congrArg (fun v : Next F => (v.1, v.2.val)) e))
  have t := Z_finite a H F (I.attach.image j)
  rw [Finset.sum_image inj.injOn] at t
  rw [← Finset.sum_attach I (fun i => V r F (G i) (s i) * Z H (G i) r)]
  exact t

def destination (q : Pieces) : Forest := q.y₁ ++ q.y₂
def word (q : Pieces) : Bits := q.front ++ q.back
def address (q : Pieces) : Forest × Bits := (destination q, word q)

structure Admissible (F : Forest) (q : Pieces) : Prop where
  source : F = q.x₁ ++ q.x₂
  first : Legal q.x₁ q.y₁ q.front
  second : Legal q.x₂ q.y₂ q.back

theorem Admissible.split {q : Pieces} (h : Admissible F q) :
    Split F (destination q) (word q) q.front.length q :=
  ⟨h.source, rfl, rfl, rfl, join_iff.mpr h.first.1, join_iff.mpr h.second.1⟩

theorem Admissible.legal {q : Pieces} (h : Admissible F q) :
    Legal F (destination q) (word q) := h.split.legal.mpr ⟨h.first, h.second⟩

def splitTerm (H : ℕ) (r : ℝ) (q : Pieces) :=
  (V r q.x₁ q.y₁ q.front * V r q.x₂ q.y₂ q.back) * Z H (q.y₁ ++ q.y₂) r

theorem split_term_eq {G : Forest} {s : Bits} {j : ℕ} {q : Pieces}
    (hr : r < 1) (H : ℕ) (e : Split F G s j q) :
    V r F G s * Z H G r = splitTerm H r q := by
  unfold splitTerm V
  rw [e.weight_mul (w_pos hr), e.2.1]

theorem Z_split (a : Subcritical r p) (H : ℕ) (I : Finset ι) (q : ι → Pieces)
    (ok : ∀ i ∈ I, Admissible F (q i)) (inj : Set.InjOn (fun i => address (q i)) ↑I) :
    B r F * (∑ i ∈ I, splitTerm H r (q i)) ≤ Z (H+1) F r := by
  have t := Z_indexed a H I (fun i => destination (q i)) (fun i => word (q i))
    (fun i hi => (ok i hi).legal) inj
  have eq := Finset.sum_congr (s₁ := I) rfl
    (fun i hi => split_term_eq (a.lt.trans a.small) H (ok i hi).split)
  rw [← eq]
  exact t

theorem Z_split_at (a : Subcritical r p) (H : ℕ) (I : Finset Pieces)
    (ok : ∀ q ∈ I, Admissible F q) (cut : Forest × Bits → ℕ)
    (atCut : ∀ q ∈ I, q.front.length = cut (address q)) :
    B r F * (∑ q ∈ I, splitTerm H r q) ≤ Z (H+1) F r := by
  apply Z_split a H I id ok
  intro q hq z hz eq
  change address q = address z at eq
  have rows : destination q = destination z := congrArg Prod.fst eq
  have sh : word q = word z := congrArg Prod.snd eq
  have len := (atCut q hq).trans ((congrArg cut eq).trans (atCut z hz).symm)
  have e := (ok q hq).split
  rw [rows, sh, len] at e
  exact e.unique (ok z hz).split

end
end Growth1324.Lower.DecoratedStacks
