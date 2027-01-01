module

public import Growth1324.Lower.TreeCoefficients.ClaimValues

@[expose] public section

/-!
# The outputs of the sheet are at most the step map

If the claims are closed for a list of shapes, then each output of the sheet is at most the step map at the shape
that the list gives it. The inputs are read with the same list.
-/

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins MaskedJoins.ReadingMap AlignedTransfer TreeGaps ProductRows Form
open scoped Classical
noncomputable section
variable {B : Library} {L : ReadingMap B} {n : ℕ} {T : Sheet n} {h : ℝ}

theorem mem_times {f g : Form} {q : ℕ × ℤ × List ℕ} (m : q ∈ times f g) (pos : 0 < q.1) :
    ∃ a ∈ f, ∃ b ∈ g, 0 < a.1 ∧ 0 < b.1 ∧ q.2.2 = a.2.2 ++ b.2.2 := by
  obtain ⟨a, ma, m⟩ := List.mem_flatMap.mp m
  obtain ⟨b, mb, rfl⟩ := List.mem_map.mp m
  exact ⟨a, ma, b, mb, Nat.pos_of_mul_pos_right pos, Nat.pos_of_mul_pos_left pos, rfl⟩

/-- A monomial of a claimed form is a monomial of the offer, or the address of a row. -/
theorem Reach.names {f g : Form} (r : Reach T f g) {q : ℕ × ℤ × List ℕ} (m : q ∈ f) (pos : 0 < q.1) :
    (∃ b ∈ g, 0 < b.1 ∧ (b.2.2 : Multiset ℕ) = q.2.2) ∨ ∃ a < T.size, q.2.2 = [a] := by
  rcases r with sub | ⟨e, i, r, rfl, row, _⟩
  · obtain ⟨b, mb, pb, _, e⟩ := mem_of_count ((count_pos m pos).trans_le (sub _ _))
    exact .inl ⟨b, mb, pb, e⟩
  · obtain rfl := List.mem_singleton.mp m
    exact .inr ⟨_, Sheet.row_lt row, rfl⟩

namespace Claims
variable {c : Claims B} {coord : Fin n → Index B} {v : Values B}

/-- Every monomial claimed for a nonempty aligned pair names an address of the sheet. -/
theorem Closed.aligned_names (closed : c.Closed L coord h T)
    (cells : ∀ d a i, c.cell d a = some i → ∃ k, T.constants[i]? = some k) {J I : List B.shape} (ne : J ≠ [])
    {q : ℕ × ℤ × List ℕ} (m : q ∈ c.aligned J I) (pos : 0 < q.1) : ∃ a ∈ q.2.2, a < T.size := by
  obtain ⟨d, J, rfl⟩ := List.exists_cons_of_ne_nil ne
  match I with
  | [] => rw [closed.unequal _ _ (by simp)] at m; exact (List.not_mem_nil m).elim
  | a::I =>
    rcases (closed.aligned d J a I).names m pos with ⟨b, mb, pb, e⟩ | ⟨b, lt, e⟩
    · obtain ⟨x, mx, z, _, _, _, g⟩ := mem_times mb pb
      unfold cellForm at mx
      split at mx
      · rename_i i eq
        obtain ⟨k, hk⟩ := cells d a i eq
        obtain rfl := List.mem_singleton.mp mx
        refine ⟨1 + n + i, ?_, Sheet.constant_lt hk⟩
        rw [← Multiset.mem_coe, ← e, Multiset.mem_coe, g]
        simp
      · exact (List.not_mem_nil mx).elim
    · exact ⟨b, by simp [e], lt⟩

/-- Every output is read at an address of the sheet. -/
theorem Closed.output_lt (closed : c.Closed L coord h T)
    (cells : ∀ d a i, c.cell d a = some i → ∃ k, T.constants[i]? = some k) (j : Fin n) : (T.out j).2 < T.size := by
  rcases (closed.output j).names (List.mem_singleton_self _) Nat.one_pos with ⟨b, mb, pb, e⟩ | ⟨a, lt, e⟩
  · obtain ⟨I, _, mb⟩ := List.mem_flatMap.mp mb
    obtain ⟨x, mx, z, _, px, _, g⟩ := mem_times mb pb
    obtain ⟨a, ma, lt⟩ := closed.aligned_names cells (coord j).property.1 mx px
    have m : a ∈ ([(T.out j).2] : List ℕ) := by
      rw [← Multiset.mem_coe, ← e, Multiset.mem_coe, g]
      exact List.mem_append_left _ ma
    rwa [← List.mem_singleton.mp m]
  · rwa [(List.cons.inj e).1]

variable {y : ℕ → ℝ} {t : Table B}

theorem Setting.aligned (X : Setting L c coord h T v y) (ht : 0 ≤ t)
    (prices : ∀ d a i, c.cell d a = some i → ∃ k, T.constants[i]? = some k ∧ (k : ℝ) / T.scale ≤ entry t d a)
    (J I : List B.shape) : (c.aligned J I).value h y ≤ tensor (entry t) J I := by
  induction J generalizing I with
  | nil =>
    cases I with
    | nil => rw [X.closed.alignedNil, value_pow, zpow_zero]; exact le_rfl
    | cons a I => rw [X.closed.unequal _ _ (by simp)]; exact le_rfl
  | cons d J ih =>
    cases I with
    | nil => rw [X.closed.unequal _ _ (by simp)]; exact le_rfl
    | cons a I =>
      refine ((X.closed.aligned d J a I).value X.price.1 X.values X.nonneg).trans ?_
      rw [value_times X.price.1, tensor]
      refine mul_le_mul ?_ (ih I) (value_nonneg X.price.1 X.nonneg _) (entry_nn ht d a)
      unfold cellForm
      split
      · rename_i i eq
        obtain ⟨k, hk, le⟩ := prices d a i eq
        rw [value_one, List.map_singleton, List.prod_singleton, X.values.2.2.1 i k hk]
        simpa using le
      · exact entry_nn ht d a

theorem Setting.full [Finite (Index B)] {p : ℝ} (hp : PriceOK (1 - p)) (X : Setting L c coord (1 - p) T v y)
    (I : Index B) :
    (c.full I).value (1 - p) y ≤ L.alpha hp v I := by
  refine ((X.closed.full I).value X.price.1 X.values X.nonneg).trans ?_
  rw [value_times X.price.1, ReadingMap.alpha]
  have start := (X.start I).numerator hp X.inside
  exact mul_le_mul start (X.closed.inverse v X.inside y X.values).1 (value_nonneg X.price.1 X.nonneg _)
    ((value_nonneg X.price.1 X.nonneg _).trans start)

end Claims

/-- Each output of the sheet is nonnegative and at most the step map at its shape. The same injective list `coord`
gives the shapes of the inputs and of the outputs. The conditions `Closed` are a hypothesis: for a wrong list they
can fail, and then the theorem says nothing. -/
theorem outputs_lower [Finite (Index B)] (L : ReadingMap B) {p : ℝ} (hp : PriceOK (1 - p)) (T : Sheet n)
    (coord : Fin n → Index B) (c : Claims B) (t : Table B) (link : T.Linked) (inj : Function.Injective coord)
    (ht : 0 ≤ t)
    (prices : ∀ d a i, c.cell d a = some i → ∃ k, T.constants[i]? = some k ∧ (k : ℝ) / T.scale ≤ entry t d a)
    (closed : c.Closed L coord (1 - p) T) (v : Values B) (hv : Inside v) (j : Fin n) :
    0 ≤ T.eval (1 - p) (v ∘ coord) j ∧ T.eval (1 - p) (v ∘ coord) j ≤ L.step hp t v (coord j) := by
  have solved := T.value_spec (1 - p) (v ∘ coord) link
  let y := T.trim (T.value (1 - p) (v ∘ coord))
  have nn (a : ℕ) : 0 ≤ y a := by
    change 0 ≤ ite _ _ _
    split
    · rename_i lt
      exact solved.nonneg link hp.1 (fun j => hv.1 (coord j)) a lt
    · exact le_rfl
  have X : Claims.Setting L c coord (1 - p) T v y := ⟨closed, inj, hp, hv, solved.trim link, nn⟩
  have lt := closed.output_lt (fun d a i e => (prices d a i e).imp fun _ => And.left) j
  have e : T.eval (1 - p) (v ∘ coord) j = value (1 - p) y [(1, (T.out j).1, [(T.out j).2])] := by
    rw [value_one, List.map_singleton, List.prod_singleton, Nat.cast_one, one_mul, Sheet.eval]
    exact congrArg (_ * ·) (Sheet.trim_eq lt).symm
  rw [e]
  refine ⟨value_nonneg hp.1 nn _, ((closed.output j).value hp.1 X.values nn).trans ?_⟩
  rw [value_flatMap, Finset.sum_map_toList, Finset.sum_congr rfl fun I _ => value_times hp.1 _ _]
  exact output_lower hp (coord j) c.starts _ _ hv ht
    (fun I _ => ⟨value_nonneg hp.1 nn _, X.aligned ht prices _ _⟩)
    (fun I _ => ⟨value_nonneg hp.1 nn _, X.full hp I⟩)

end
end Growth1324.Lower.TreeCoefficients

open Growth1324.Lower.TreeCoefficients
