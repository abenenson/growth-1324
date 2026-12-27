import Tests.Paper.DirectionVector

/-! # Section 5.1, the numbers κ(w) and μ(F) with the rates of the whole forest

The page defines κ(w) with the rates r_{j+i}(F) of the whole forest F, where j is the gap in front
of the vertex w. `κ` in `SecondHalfDefinitions` takes the forest E of the earlier siblings of w and
the child forest of w instead. This file writes κ(w) and μ(F) as the page does and proves that they are
the numbers `κ` and `μ` of the other files.

A vertex of F is given by its place j in preorder, 0 ≤ j < |F|. So gap j is the gap in front of it,
and `gapForest F j` is the forest E_j of its earlier siblings with their descendants. -/

namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! ### The vertices of a forest and their children -/

/-- H_v for the vertex v at the place j, the child forest of v. -/
def childForest (F : Forest) (j : ℕ) : Forest := (childForests F).getD j .nil

/-- The places of the roots of F in preorder. The first root has the place 0. The vertices of its
tree come next, and then the other trees. -/
def rootPlaces : Forest → List ℕ
  | .nil => []
  | .node H G => 0 :: (rootPlaces G).map (· + (nodes H + 1))

/-- The places in F of the children of the vertex at the place j. The descendants of this vertex
have the places j+1, j+2, …, and the children are the roots of its child forest. -/
def children (F : Forest) (j : ℕ) : List ℕ := (rootPlaces (childForest F j)).map (j + 1 + ·)

/-! ### κ(w) and μ(F) as on the page -/

/-- κ(w), Section 5.1, for the vertex w of F at the place j. It is 0 if w has no earlier siblings.
Otherwise it is the sum of log(r_{j+i}(F)/β) over 0 ≤ i ≤ min(d,4), where d = `firstDepth` is the
number of steps from w to its first child, to the first child of this child and so on to a leaf. -/
def κᵥ (F : Forest) (j : ℕ) : ℝ :=
  if gapForest F j = .nil then 0
  else ∑ i ∈ range (min (firstDepth (childForest F j)) 4 + 1), Real.log (rate F (j+i) / β)

/-- μ(F), Section 5.1, the sum of c - log ϖ(H_v) + ∑ κ(w) over the vertices v of F. The inner sum
runs over the children w of v, and κ(w) is taken in F. -/
def μᵥ (c : ℝ) (F : Forest) : ℝ :=
  ∑ j ∈ range (nodes F),
    (c - Real.log (ϖ (childForest F j)) + ((children F j).map (κᵥ F)).sum)

/-! ### The gaps along a line of first children -/

/-- The forests E_j of F in preorder, if the forest E stands before the roots of F. -/
private def spans (E F : Forest) : List Forest := (Context.scan true E F).map Prod.snd

private theorem spans_node (E H G : Forest) :
    spans E (.node H G) = E :: (spans .nil H ++ spans (E.join (.node H .nil)) G) := by
  change E :: ((Context.scan false .nil H ++
    Context.scan true (E.join (.node H .nil)) G).map Prod.snd) = _
  rw [List.map_append,Context.forget .nil H false]
  rfl

private theorem spans_length (E F : Forest) : (spans E F).length = nodes F := by
  rw [spans,List.length_map,Context.scan_length]

private theorem children_length (F : Forest) : (childForests F).length = nodes F := by
  induction F with
  | nil => rfl
  | node H G ihH ihG => simp only [childForests,List.length_cons,List.length_append,ihH,ihG,nodes]

private theorem gap_span (F : Forest) {j : ℕ} (hj : j < nodes F) :
    gapForest F j = (spans .nil F).getD j .nil := by
  rw [gapForest,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [Context.gap_length]; exact hj)]
  rfl

private theorem child_some {F : Forest} {j : ℕ} (hj : j < nodes F) :
    (childForests F)[j]? = some (childForest F j) := by
  have h : j < (childForests F).length := by rwa [children_length]
  exact (List.getElem?_eq_getElem h).trans (congrArg some (List.getD_eq_getElem _ _ h).symm)

private theorem getD_of {l l' : List Forest} {m n : ℕ} (h : l[m]? = l'[n]?) :
    l.getD m .nil = l'.getD n .nil := by
  simp only [List.getD_eq_getElem?_getD,h]

/-- The descendants of a vertex follow it, and there F has the same gaps and the same child forests
as the child forest of this vertex by itself. -/
private theorem segment (F : Forest) : ∀ (E : Forest) (j : ℕ) {H : Forest},
    (childForests F)[j]? = some H → ∀ m < nodes H,
      (spans E F)[j+1+m]? = (spans .nil H)[m]? ∧
        (childForests F)[j+1+m]? = (childForests H)[m]? := by
  induction F with
  | nil =>
    intro E j H h
    simp [childForests] at h
  | node K G ihK ihG =>
    intro E j H h m hm
    have c : childForests (.node K G) = K :: (childForests K ++ childForests G) := rfl
    rw [c] at h ⊢
    rw [spans_node]
    cases j with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      rw [show 0+1+m = m+1 by omega]
      constructor
      · rw [List.getElem?_cons_succ,List.getElem?_append_left (by rw [spans_length]; exact hm)]
      · rw [List.getElem?_cons_succ,List.getElem?_append_left (by rw [children_length]; exact hm)]
    | succ j =>
      rw [List.getElem?_cons_succ] at h
      rw [show j+1+1+m = (j+1+m)+1 by omega]
      by_cases lt : j < nodes K
      · rw [List.getElem?_append_left (by rw [children_length]; exact lt)] at h
        obtain ⟨a,b⟩ := ihK .nil j h m hm
        have inside : j+1+m < nodes K := by
          have s : m < (childForests H).length := by rwa [children_length]
          have l := (List.getElem?_eq_some_iff.mp (b.trans (List.getElem?_eq_getElem s))).1
          rwa [children_length] at l
        constructor
        · rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [spans_length]; exact inside)]
          exact a
        · rw [List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [children_length]; exact inside)]
          exact b
      · rw [List.getElem?_append_right (by rw [children_length]; omega),children_length] at h
        obtain ⟨a,b⟩ := ihG (E.join (.node K .nil)) _ h m hm
        have e : j+1+m-nodes K = j-nodes K+1+m := by omega
        constructor
        · rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [spans_length]; omega),spans_length,e]
          exact a
        · rw [List.getElem?_cons_succ,
            List.getElem?_append_right (by rw [children_length]; omega),children_length,e]
          exact b

/-- The vertices on the way from the first root through first children have no earlier siblings. -/
private theorem descent (H : Forest) : ∀ m < firstDepth H, (spans .nil H)[m]? = some .nil := by
  induction H with
  | nil => exact fun m hm ↦ absurd hm (Nat.not_lt_zero m)
  | node H G ih _ =>
    intro m hm
    rw [spans_node]
    cases m with
    | zero => rfl
    | succ m =>
      have s := ih m (Nat.lt_of_succ_lt_succ hm)
      rw [List.getElem?_cons_succ,List.getElem?_append_left (List.getElem?_eq_some_iff.mp s).1]
      exact s

/-- Let w be a vertex of F with earlier siblings, j the gap in front of it and d the number of steps
from w through first children to a leaf. Then E_j determines the rates of the gaps j+i with
0 ≤ i ≤ min(d,4), Section 5.1. The forest E_j is the last nonempty one before each of these gaps. -/
theorem rate_descent (F : Forest) {j i : ℕ} (hj : j < nodes F) (ne : gapForest F j ≠ .nil)
    (hi : i ≤ min (firstDepth (childForest F j)) 4) :
    rate F (j+i) = rateAfter (gapForest F j) i := by
  have empty (k : ℕ) (lo : 1 ≤ k) (up : k ≤ i) : gapForest F (j+k) = .nil := by
    have d := descent (childForest F j) (k-1) (by omega)
    have inside : k-1 < nodes (childForest F j) := by
      have l := (List.getElem?_eq_some_iff.mp d).1
      rwa [spans_length] at l
    have s := (segment F .nil j (child_some hj) (k-1) inside).1.trans d
    rw [show j+1+(k-1) = j+k by omega] at s
    have size : j+k < nodes F := by
      have l := (List.getElem?_eq_some_iff.mp s).1
      rwa [spans_length] at l
    rw [gap_span F size,List.getD_eq_getElem?_getD,s,Option.getD_some]
  have f : (List.range (min (j+i) 4 + 1)).find?
      (fun k ↦ decide (gapForest F (j+i-k) ≠ .nil)) = some i := by
    rw [List.find?_range_eq_some]
    refine ⟨by simpa using ne,List.mem_range.mpr (by omega),fun k hk ↦ ?_⟩
    have e := empty (i-k) (by omega) (by omega)
    rw [show j+(i-k) = j+i-k by omega] at e
    simpa using e
  rw [rate,f]
  change rateAfter (gapForest F (j+i-i)) i = _
  rw [Nat.add_sub_cancel]

/-- κ(w) of the page is the number `κ` of the earlier siblings of w and the child forest of w. -/
theorem κᵥ_eq (F : Forest) {j : ℕ} (hj : j < nodes F) :
    κᵥ F j = κ (gapForest F j) (childForest F j) := by
  by_cases e : gapForest F j = .nil
  · rw [κᵥ,κ,ite_eq_left e,ite_eq_left e]
  rw [κᵥ,κ,ite_eq_right e,ite_eq_right e]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [rate_descent F hj e (Nat.lt_succ_iff.mp (mem_range.mp hi))]

/-! ### Equation (39) -/

private theorem zip_sum (l l' : List Forest) (h : l.length = l'.length) :
    (List.zipWith κ l l').sum = ∑ j ∈ range l.length, κ (l.getD j .nil) (l'.getD j .nil) := by
  induction l generalizing l' with
  | nil => simp
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      rw [List.zipWith_cons_cons,List.sum_cons,List.length_cons,sum_range_succ',
        ih l' (by simpa using h)]
      exact add_comm _ _

private theorem charge_sum (E F : Forest) : (List.zipWith κ (spans E F) (childForests F)).sum =
    rootSum E F + ((childForests F).map (rootSum .nil)).sum := by
  induction F generalizing E with
  | nil => simp [spans,Context.scan,rootSum,childForests]
  | node H G ihH ihG =>
    have c : childForests (.node H G) = H :: (childForests H ++ childForests G) := rfl
    rw [spans_node,c,List.zipWith_cons_cons,
      List.zipWith_append (by rw [spans_length,children_length]),List.sum_cons,List.sum_append,
      ihH,ihG,rootSum]
    simp only [List.map_cons,List.map_append,List.sum_cons,List.sum_append]
    ring

/-- Equation (39), (eq:charges), log ρ(F) = |F| log β + ∑ κ(w). The sum runs over all vertices w of
F, and κ(w) is the number of the page. -/
theorem eq_charges_vertices (F : Forest) :
    Real.log (ρ F) = nodes F * Real.log β + ∑ j ∈ range (nodes F), κᵥ F j := by
  have s := zip_sum (spans .nil F) (childForests F) (by rw [spans_length,children_length])
  rw [charge_sum,spans_length] at s
  rw [eq_charges,s]
  refine congrArg (nodes F * Real.log β + ·) (sum_congr rfl fun j hj ↦ ?_)
  have h := mem_range.mp hj
  rw [κᵥ_eq F h,gap_span F h]
  rfl

/-! ### The sum over the children of a vertex -/

private theorem rootPlaces_lt {F : Forest} {r : ℕ} (h : r ∈ rootPlaces F) : r < nodes F := by
  induction F generalizing r with
  | nil => simp [rootPlaces] at h
  | node H G _ ih =>
    simp only [rootPlaces,List.mem_cons,List.mem_map] at h
    simp only [nodes]
    rcases h with rfl|⟨q,hq,rfl⟩
    · omega
    · have := ih hq
      omega

private theorem shifted (x : Forest) (a b : List Forest) {n : ℕ} (h : a.length = n) (r : ℕ) :
    (x :: (a ++ b)).getD (r+(n+1)) .nil = b.getD r .nil := by
  subst h
  refine getD_of ?_
  rw [show r+(a.length+1) = (a.length+r)+1 by omega,List.getElem?_cons_succ,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

private theorem root_charges (E F : Forest) : rootSum E F = ((rootPlaces F).map fun r ↦
    κ ((spans E F).getD r .nil) ((childForests F).getD r .nil)).sum := by
  induction F generalizing E with
  | nil => simp [rootSum,rootPlaces]
  | node H G _ ih =>
    have c : childForests (.node H G) = H :: (childForests H ++ childForests G) := rfl
    rw [rootSum,ih,rootPlaces,List.map_cons,List.sum_cons,List.map_map,spans_node,c]
    refine congrArg (κ E H + ·) (congrArg List.sum (List.map_congr_left fun r _ ↦ ?_))
    exact (congrArg₂ κ (shifted _ _ _ (spans_length _ _) r)
      (shifted _ _ _ (children_length _) r)).symm

private theorem sum_places (g : Forest → ℝ) (l : List Forest) :
    (l.map g).sum = ∑ j ∈ range l.length, g (l.getD j .nil) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,sum_range_succ',ih]
    exact add_comm _ _

/-- μ(F) of the page is the number `μ` that the other files use. So (40), (eq:statistic), (41),
(eq:ratio), (44), Proposition 21 and (46), (eq:slope), are statements about μ(F) of the page. -/
theorem μᵥ_eq (c : ℝ) (F : Forest) : μᵥ c F = μ c F := by
  rw [μᵥ,μ,sum_places,children_length]
  refine sum_congr rfl fun j hj ↦ ?_
  have h := mem_range.mp hj
  change _ = c - Real.log (ϖ (childForest F j)) + rootSum .nil (childForest F j)
  rw [root_charges,children,List.map_map]
  refine congrArg (c - Real.log (ϖ (childForest F j)) + ·)
    (congrArg List.sum (List.map_congr_left fun r hr ↦ ?_))
  have inside := rootPlaces_lt hr
  obtain ⟨a,b⟩ := segment F .nil j (child_some h) r inside
  have size : j+1+r < nodes F := by
    have l := (List.getElem?_eq_some_iff.mp (b.trans (child_some inside))).1
    rwa [children_length] at l
  change κᵥ F (j+1+r) = _
  rw [κᵥ_eq F size,gap_span F size]
  exact congrArg₂ κ (getD_of a) (getD_of b)

/-! ### κ* and ι -/

/-- κ*(T) in (45), (eq:events), is the sum of the numbers κ(w) of the page over the roots w
of T*. -/
theorem κstar_vertices (T : Forest) :
    κstar T = ((rootPlaces T.mirror).map (κᵥ T.mirror)).sum := by
  rw [κstar,root_charges]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  have h := rootPlaces_lt hr
  rw [κᵥ_eq _ h,gap_span _ h]
  rfl

/-- ι(H) = c - log ϖ*(H) + κ*(H), Appendix D.3, with the numbers κ(w) of the page. -/
theorem ι_vertices (c : ℝ) (H : Forest) :
    ι c H = c - Real.log (ϖ H.mirror) + ((rootPlaces H.mirror).map (κᵥ H.mirror)).sum := by
  rw [ι,κstar_vertices,ϖstar]

/-- info: 'PaperLower.rate_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rate_descent
/-- info: 'PaperLower.κᵥ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms κᵥ_eq
/-- info: 'PaperLower.eq_charges_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_charges_vertices
/-- info: 'PaperLower.μᵥ_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms μᵥ_eq
/-- info: 'PaperLower.κstar_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms κstar_vertices
/-- info: 'PaperLower.ι_vertices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ι_vertices

end
end PaperLower
