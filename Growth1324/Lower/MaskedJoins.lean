module

public import Growth1324.Lower.TreeGaps
public import Growth1324.Lower.BlockRenewal
public import Growth1324.Lower.AlignedTransfer
public import Growth1324.Lower.EndpointTransfer
public import Growth1324.Lower.VectorSupport
public import Growth1324.Lower.PositiveCircuit
public import Growth1324.Lower.MaskedJoins.Finite
public import Growth1324.Lower.MaskedJoins.Bound

@[expose] public section

/-! First-close partition for projected tree lists. Use `first_cut` with
quota zero at ordinary entry and quota `A.length` while finishing A.
`C_eq_sum` counts the child shuffles before the separate terminal close.

`Data.alternative`: if G is nonnegative and at most the step map of the limit at every v with `Inside v`, then
it has a supersolution or `L` is larger than `1 / p ^ 2`. Here 1/4 ≤ p < 1/2, and the data have an expansion.
The theorem `masked_joins` states this for a circuit. -/
namespace Growth1324.Lower.MaskedJoins
open Growth1324.Forest.Trace TreeGaps

variable {A H F D G : Forest} {e : Nat} {s : Bits}

theorem first_cut (prev : Bool) :
    (s[0]? = some false ∧ Local F (node D :: G) e prev s) ↔
      ∃! p : Branch F D G e, p.word = s := by
  rw [← mem_firstWords prev, firstWords, Finset.mem_image]
  exact ⟨fun ⟨p, _, h⟩ => ⟨p, h, fun _ g => word_injective (g.trans h.symm)⟩,
    fun ⟨p, h, _⟩ => ⟨p, Finset.mem_univ _, h⟩⟩

theorem Branch.singleton (p : Branch F D G e) (h : p.front = []) :
    D = [] ∧ p.mask = [] ∧ p.back = F ∧ p.word = false :: p.rest := by
  have len := p.choice.1
  rw [h] at len
  have eq : p.mask = [] := List.length_eq_zero_iff.mp len
  have g := p.split
  rw [h, List.nil_append] at g
  exact ⟨p.part.empty_iff.mp h, eq, g.symm, by rw [Branch.word, eq]; rfl⟩

theorem Branch.ordinary (p : Branch F D G 0) (h : p.front ≠ []) :
    Eligible p.front 1 p.mask D ∧ Local p.back G 0 true p.rest := by
  have q : quota p.front 0 = 1 := min_eq_left (List.length_pos_of_ne_nil h)
  exact ⟨q ▸ p.choice, by simpa using p.tail⟩

/-- For a nonempty active prefix A, a positive X consumption either
leaves compulsory roots or consumes exactly A and a prefix of H.
Both suffixes can use the contact with the terminal close. -/
theorem Branch.active (p : Branch (A ++ H) D G A.length) (hA : A ≠ []) (h : p.front ≠ []) :
    (∃ J, p.front ≠ [] ∧ J ≠ [] ∧ A = p.front ++ J ∧ p.back = J ++ H ∧
      Eligible p.front p.front.length p.mask D ∧ Local p.back G J.length true p.rest) ∨
    (∃ J, H = J ++ p.back ∧ p.front = A ++ J ∧
      Eligible p.front A.length p.mask D ∧ Local p.back G 0 true p.rest) := by
  have c := p.choice
  have t := p.tail
  have pos := List.length_pos_of_ne_nil hA
  by_cases lt : size p.front < size A
  · obtain ⟨J, eq, g⟩ := split_le p.split.symm lt.le
    have ne : J ≠ [] := by
      intro z
      rw [z, List.append_nil] at eq
      exact lt.ne (congrArg size eq.symm)
    have len := congrArg List.length eq
    rw [List.length_append] at len
    rw [show quota p.front A.length = p.front.length by unfold quota; omega] at c
    rw [show A.length - p.front.length = J.length by omega] at t
    exact .inl ⟨J, h, ne, eq, g, c, t⟩
  · obtain ⟨J, eq, g⟩ := split_le p.split (le_of_not_gt lt)
    have len := congrArg List.length eq
    rw [List.length_append] at len
    rw [show quota p.front A.length = A.length by unfold quota; omega] at c
    rw [show A.length - p.front.length = 0 by omega] at t
    exact .inr ⟨J, g, eq, c, t⟩


open BlockRenewal PositiveCircuit
variable {B : Library} [Finite (Index B)] {L : ReadingMap B} {p : ℝ}
    {n k m : ℕ} {d : Source n k m} {g : Graph n}
    {r : Routing m g.Wire} {q : Fin k → Fraction}

/-- The first-cut recurrence and its circuit consequence at a fixed price.

The library and reading map specify the projected problem. `data` supplies
finite realizations, physical exclusion and convergence of the actual
coefficients. `X` supplies full readings and the singleton column expansion.
The circuit data are local source labels, a checked routing and rational
lower bounds on parameters. See `Schedule.synthesize` for source existence.

`Bound.first` identifies the unmasked numerator before its one trailing
factor. `Bound.strict` discharges the rate at this very price when the
lower polynomial has no supersolution in the indicated region. -/
theorem masked_joins (data : Data L p) (X : data.Expansion)
    (lo : 1/4 ≤ p) (hi : p < 1/2)
    (W : Wiring (price_ok lo hi) (L.output (price_ok lo hi)) d)
    (check : d.check g r q = true)
    (bounds : ∀ j, (q j).real ≤ W.parameters data.limit j) :
    Bound data W g q := by
  have hp := price_ok lo hi
  have low := W.below check bounds
  have alt := data.alternative X lo hi low
  refine ⟨fun hv => L.firstCut hp hv,L.admissible hp,data.regular hp,
    data.increasing_step hp,⟨data.support hp X⟩,W.exactStep,W.lowerStep check,low,alt,?_⟩
  intro fails
  rcases alt with sol | growth
  · exact (fails ⟨_,(L.inside hp).mp sol.interior,sol.lower,sol.supersolution⟩).elim
  · exact growth

end Growth1324.Lower.MaskedJoins
