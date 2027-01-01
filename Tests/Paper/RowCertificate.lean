module

public import Growth1324.Lower.ProductRows.Acceptance
public import Growth1324.Lower.ProductRows.Exclusion

@[expose] public section

/-! # The lower bound, a certificate in integers

The data of a map G and of a certificate are collected in a `Sheet n`, a list of payments for each row and a list of
loads for the coordinates. Rows are numbered from 0, and coordinates j from 0 to n-1.

* The place 0 holds the number 1, the place 1+j holds the coordinate v_j, then come the constants, and the places from
  `T.first` on hold the rows. There are `T.size` places in all.
* σ is `T.scale` and Δ is `T.loss`. The constants are c/σ for the numbers c in the list `T.constants`.
* A row consists of the place ϱ, which is `r.factor`, and of its terms. A term t has the numbers a, e, λ and μ, which are
  `t.mult`, `t.exp`, `t.left` and `t.right`. The first n₀ rows are fixed, where n₀ is `T.fixed`.
* `T.out j` consists of the exponent e_j and the place o(j).
* `T.power e` is π_e and `T.z γ` is z_γ. The load Q of the row i is `T.load i`, the load Q_j of the coordinate j is
  `incoming j`, and the weight P_j is `T.weight j`.
* The list `lines i` repeats the terms of the row i. Each entry q also has the share w, which is `q.pay`, and the charge
  ε, which is `q.extra`.

`T.Values h v y` says that the numbers y_γ satisfy y_0 = 1 and y_(1+j) = v_j, that they are the constants c/σ at the
places of the constants, and that y_γ = y_ϱ ∑ a h^e y_λ y_μ holds for each row. -/

open Growth1324.Lower ProductRows

namespace PaperLower
noncomputable section
open scoped Classical
variable {n : ℕ}

/-! ## Definitions -/

/-- The conditions on the data of the map G. The place of a constant or of a row is before `T.size`. -/
structure RowData (T : Sheet n) : Prop where
  scale : 1 ≤ T.scale
  constants : ∀ c ∈ T.constants, 0 < c
  /-- In each row a ≥ 1, and ϱ, λ and μ are places before the row. -/
  rows : ∀ i r, T.rows[i]? = some r → r.factor < T.first + i ∧
    ∀ t ∈ r.terms, 0 < t.mult ∧ t.left < T.first + i ∧ t.right < T.first + i
  /-- A fixed row uses fixed places only. These are the place 0, the constants and the fixed rows. -/
  fixed : ∀ i r, T.rows[i]? = some r → i < T.fixed →
    T.Fixed r.factor ∧ ∀ t ∈ r.terms, T.Fixed t.left ∧ T.Fixed t.right
  outputs : ∀ j, (T.out j).2 < T.size

/-- The exponent e occurs in a row or in an output. -/
def Occurs (T : Sheet n) (e : ℤ) : Prop :=
  (∃ r ∈ T.rows, ∃ t ∈ r.terms, t.exp = e) ∨ ∃ j, (T.out j).1 = e

/-- The numbers of the rows that are not fixed. -/
def freeRows (T : Sheet n) : Finset ℕ := (Finset.range T.rows.length).filter fun i ↦ T.fixed ≤ i

/-- What the place γ receives. Each row i that is not fixed pays its load Q to its place ϱ and the share of each term to
the places λ and μ of the term, and each j pays P_j to o(j). -/
def received (T : Sheet n) (lines : ℕ → List Sheet.Line) (γ : ℕ) : ℕ :=
  (∑ i ∈ freeRows T, ((if T.factorOf i = γ then T.load i else 0) +
    ((lines i).map fun q ↦ (if q.left = γ then q.pay else 0) + if q.right = γ then q.pay else 0).sum)) +
  ∑ j, if (T.out j).2 = γ then T.weight j else 0

/-- The conditions (K1) to (K4). For a term t the number b = a π_e z_λ z_μ is `T.amount t`. The number
z'_j = ⌊π_(e_j) z_(o(j))/σ⌋ is `T.outAt j`. -/
structure Certificate (T : Sheet n) (lines : ℕ → List Sheet.Line) (incoming : Fin n → ℕ) (h : ℝ) : Prop where
  /-- 0 ≤ π_e ≤ σ h^e for each exponent e that occurs. -/
  powers : ∀ e, Occurs T e → (T.power e : ℝ) ≤ T.scale * h ^ e
  positive : ∀ γ < T.size, 0 < T.z γ
  /-- (K1) z_0 = σ. -/
  one : T.z 0 = T.scale
  /-- (K1) z_j ≤ σ for each coordinate. -/
  inputs : ∀ j : Fin n, T.z (1 + j.val) ≤ T.scale
  /-- (K1) z_γ = c for the constant c/σ. -/
  constants : ∀ i c, T.constants[i]? = some c → T.z (1 + n + i) = c
  /-- (K1) σ³ z_γ ≤ z_ϱ S for each row, where S is the sum of the numbers b of its terms. -/
  row : ∀ i r, T.rows[i]? = some r → T.scale ^ 3 * T.z (T.first + i) ≤ T.z r.factor * (r.terms.map T.amount).sum
  /-- (K2) In each row that is not fixed the shares add up to Q, and w S ≤ (Q + ε) b for each term. -/
  shares : ∀ i r, T.rows[i]? = some r → T.fixed ≤ i →
    (lines i).map Sheet.Line.toTerm = r.terms ∧ ((lines i).map Sheet.Line.pay).sum = T.load i ∧
    ∀ q ∈ lines i, q.pay * (r.terms.map T.amount).sum ≤ (T.load i + q.extra) * T.amount q.toTerm
  /-- (K3) for the coordinates. -/
  receivedInput : ∀ j : Fin n, received T lines (1 + j.val) = incoming j
  /-- (K3) for the rows that are not fixed. -/
  receivedRow : ∀ i ∈ freeRows T, received T lines (T.first + i) = T.load i
  /-- (K4) z'_j > 0 and P_j ≤ Q_j. -/
  outputs : ∀ j, 0 < T.outAt j ∧ T.weight j ≤ incoming j

/-- The number ∑ ⌊P_j (z'_j - z_j)/z'_j⌋ - Δ ∑ (Q_j - P_j) - K, where K is the sum of all charges. The division of
integers rounds down, because z'_j > 0. -/
def score (T : Sheet n) (lines : ℕ → List Sheet.Line) (incoming : Fin n → ℕ) : ℤ :=
  ∑ j, (T.weight j : ℤ) * ((T.outAt j : ℤ) - T.z (1 + j.val)) / T.outAt j -
    T.loss * ∑ j, ((incoming j : ℤ) - T.weight j) - (∑ i ∈ freeRows T, ((lines i).map Sheet.Line.extra).sum : ℕ)

/-! ## The accounts of the library -/

variable {T : Sheet n} {lines : ℕ → List Sheet.Line} {incoming : Fin n → ℕ} {h : ℝ}

theorem tally_flatMap {α : Type} (f : α → List (ℕ × ℕ)) (l : List α) (γ : ℕ) :
    tally (l.flatMap f) γ = (l.map fun i ↦ tally (f i) γ).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,tally_append,ih,List.map_cons,List.sum_cons]

theorem tally_ofFn (f : Fin n → ℕ × ℕ) (γ : ℕ) :
    tally (List.ofFn f) γ = ∑ j, if (f j).1 = γ then (f j).2 else 0 := by
  rw [tally,List.map_ofFn,List.sum_ofFn]
  rfl

theorem loaded_nodup (T : Sheet n) : T.loaded.Nodup := List.nodup_range.filter _

theorem mem_loaded {i : ℕ} : i ∈ T.loaded ↔ i < T.rows.length ∧ T.fixed ≤ i := by
  simp [Sheet.loaded]

theorem mem_free {i : ℕ} : i ∈ freeRows T ↔ i < T.rows.length ∧ T.fixed ≤ i := by
  simp [freeRows]

theorem sum_loaded (T : Sheet n) (F : ℕ → ℕ) : (T.loaded.map F).sum = ∑ i ∈ freeRows T, F i := by
  rw [← List.sum_toFinset F (loaded_nodup T)]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  rw [List.mem_toFinset,mem_loaded,mem_free]

theorem tally_entries {γ : ℕ} (free : ¬ T.Fixed γ) : tally (T.entries lines) γ = received T lines γ := by
  have keep := tally_filter (fun q ↦ decide ¬ T.Fixed q.1)
    ((T.loaded.flatMap fun i ↦ (T.factorOf i,T.load i) :: (lines i).flatMap fun q ↦ [(q.left,q.pay),(q.right,q.pay)]) ++
      List.ofFn fun j ↦ ((T.out j).2,T.weight j)) γ true fun q _ e ↦ by rw [e]; exact decide_eq_true free
  refine keep.trans ?_
  rw [ite_eq_left rfl,tally_append,tally_flatMap,tally_ofFn,sum_loaded,received]
  refine congrArg (· + _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [tally_cons,tally_flatMap]
  refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun q _ ↦ ?_))
  simp [tally]

theorem demand_input (j : Fin n) : tally (T.demand incoming) (1 + j.val) = incoming j := by
  rw [Sheet.demand,tally_append,tally_ofFn,tally_zero _ _ fun q m ↦ ?_,Nat.add_zero]
  · rw [Finset.sum_eq_single j (fun k _ ne ↦ ite_eq_right fun e ↦ ne (Fin.ext (Nat.add_left_cancel e)))
      fun no ↦ (no (Finset.mem_univ j)).elim]
    exact ite_eq_left rfl
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    have := j.isLt
    change T.first + i ≠ _
    unfold Sheet.first
    omega

theorem demand_row {i : ℕ} (m : i ∈ freeRows T) : tally (T.demand incoming) (T.first + i) = T.load i := by
  rw [Sheet.demand,tally_append,tally_zero (List.ofFn _) _ fun q k ↦ ?_,Nat.zero_add]
  · have e : (T.loaded.map fun i ↦ (T.first + i,T.load i)) =
        (T.loaded.map fun i ↦ (i,T.load i)).map fun q ↦ (T.first + q.1,q.2) := by
      rw [List.map_map]
      rfl
    rw [e,tally_map (T.first + ·) _ i fun q _ ↦ Nat.add_left_cancel_iff,tally_keys _ _ (loaded_nodup T)]
    exact ite_eq_left (mem_loaded.mpr (mem_free.mp m))
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp k
    have := j.isLt
    change 1 + j.val ≠ _
    unfold Sheet.first
    omega

theorem demand_zero {γ : ℕ} (input : ∀ j : Fin n, γ ≠ 1 + j.val) (row : ∀ i ∈ freeRows T, γ ≠ T.first + i) :
    tally (T.demand incoming) γ = 0 := by
  refine tally_zero _ _ fun q m ↦ ?_
  rcases List.mem_append.mp m with m | m
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact (input j).symm
  · obtain ⟨i,k,rfl⟩ := List.mem_map.mp m
    exact (row i (mem_free.mpr (mem_loaded.mp k))).symm

theorem factor_of {i : ℕ} {r : Row} (e : T.rows[i]? = some r) : T.factorOf i = r.factor := by
  rw [Sheet.factorOf,e]
  rfl

theorem entries_lt (ok : RowData T)
    (shares : ∀ i r, T.rows[i]? = some r → T.fixed ≤ i → (lines i).map Sheet.Line.toTerm = r.terms) :
    ∀ q ∈ T.entries lines, q.1 < T.size := by
  intro q m
  rcases List.mem_append.mp (List.mem_filter.mp m).1 with m | m
  · obtain ⟨i,mi,m⟩ := List.mem_flatMap.mp m
    obtain ⟨lt,le⟩ := mem_loaded.mp mi
    have e : T.rows[i]? = some T.rows[i] := List.getElem?_eq_getElem lt
    obtain ⟨f,ts⟩ := ok.rows i _ e
    have below : T.first + i < T.size := Nat.add_lt_add_left lt _
    rcases List.mem_cons.mp m with rfl | m
    · exact (factor_of e).trans_lt (f.trans below)
    · obtain ⟨p,mp,m⟩ := List.mem_flatMap.mp m
      have t := ts p.toTerm (shares i _ e le ▸ List.mem_map_of_mem mp)
      rcases List.mem_pair.mp m with rfl | rfl
      · exact t.2.1.trans below
      · exact t.2.2.trans below
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact ok.outputs j

/-- (K3) says that the payments and the loads agree at every place. -/
theorem accounts (ok : RowData T) (A : Certificate T lines incoming h) (γ : ℕ) :
    tally (T.entries lines) γ = tally (T.demand incoming) γ := by
  by_cases fix : T.Fixed γ
  · have none : ∀ q ∈ T.entries lines, q.1 ≠ γ := fun q m e ↦
      (of_decide_eq_true (p := ¬ T.Fixed q.1) (List.mem_filter.mp m).2) (e ▸ fix)
    rw [tally_zero _ _ none,demand_zero]
    · rintro j rfl
      have := j.isLt
      rcases fix with e | e <;> omega
    · rintro i m rfl
      have := (mem_free.mp m).2
      have : 1 + n ≤ T.first := Nat.le_add_right _ _
      rcases fix with e | e <;> omega
  by_cases input : ∃ j : Fin n, γ = 1 + j.val
  · obtain ⟨j,rfl⟩ := input
    rw [tally_entries fix,A.receivedInput,demand_input]
  by_cases row : ∃ i ∈ freeRows T, γ = T.first + i
  · obtain ⟨i,m,rfl⟩ := row
    rw [tally_entries fix,A.receivedRow i m,demand_row m]
  push Not at input row
  rw [demand_zero input row]
  refine tally_zero _ _ fun q m e ↦ ?_
  have lt := e ▸ entries_lt ok (fun i r e le ↦ (A.shares i r e le).1) q m
  have zero : γ ≠ 0 := fun e ↦ fix (.inl e)
  have large : n < γ := by
    by_contra no
    exact input ⟨γ - 1,by omega⟩ (by simp only []; omega)
  have above : T.first + T.fixed ≤ γ := Nat.le_of_not_lt fun lt ↦ fix (.inr ⟨large,lt⟩)
  have len : γ - T.first < T.rows.length := by
    unfold Sheet.size at lt
    omega
  exact row (γ - T.first) (mem_free.mpr ⟨len,by omega⟩) (by omega)

/-! ## The certificate of the library -/

/-- The same data with 0 in place of π_e for the exponents that do not occur. -/
def onlyUsed (T : Sheet n) : Sheet n := {T with power := fun e ↦ if Occurs T e then T.power e else 0}

theorem amount_used {t : Term} (o : Occurs T t.exp) : (onlyUsed T).amount t = T.amount t := by
  change t.mult * (if Occurs T t.exp then T.power t.exp else 0) * T.z t.left * T.z t.right = _
  rw [ite_eq_left o]
  rfl

theorem amounts_used {i : ℕ} {r : Row} (e : T.rows[i]? = some r) {t : Term} (m : t ∈ r.terms) :
    (onlyUsed T).amount t = T.amount t :=
  amount_used (.inl ⟨r,List.mem_of_getElem? e,t,m,rfl⟩)

theorem out_used (j : Fin n) : (onlyUsed T).outAt j = T.outAt j := by
  change (if Occurs T (T.out j).1 then T.power (T.out j).1 else 0) * T.z (T.out j).2 / T.scale = _
  rw [ite_eq_left (.inr ⟨j,rfl⟩)]
  rfl

theorem score_eq (T : Sheet n) (lines : ℕ → List Sheet.Line) (incoming : Fin n → ℕ) :
    (∑ j, (IntegerSplit.gain (T.weight j) (T.outAt j) (T.z (1 + j.val)) -
      (T.loss : ℤ) * ((incoming j : ℤ) - T.weight j))) - (T.charge lines : ℤ) = score T lines incoming := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Sheet.charge,sum_loaded]
  rfl

theorem accepted (hh : 0 < h) (ok : RowData T) (A : Certificate T lines incoming h)
    (pos : 0 < score T lines incoming) : (onlyUsed T).Accepted lines incoming h where
  linked := ok.rows
  scale := ok.scale
  price := hh
  powers e := by
    have hs : (0 : ℝ) < T.scale := by exact_mod_cast ok.scale
    change ((if Occurs T e then T.power e else 0 : ℕ) : ℝ) / T.scale ≤ h ^ e
    by_cases o : Occurs T e
    · rw [ite_eq_left o,div_le_iff₀ hs,mul_comm]
      exact A.powers e o
    · rw [ite_eq_right o,Nat.cast_zero,zero_div]
      exact zpow_nonneg hh.le e
  one := A.one
  positive := A.positive
  inputs := A.inputs
  constants := A.constants
  row i r e := by
    have terms : r.terms.map (onlyUsed T).amount = r.terms.map T.amount :=
      List.map_congr_left fun t m ↦ amounts_used (T := T) e m
    rw [terms]
    exact (Nat.mul_comm _ _).trans_le (A.row i r e)
  fixed := ok.fixed
  shares i r e le := by
    obtain ⟨same,sum,each⟩ := A.shares i r e le
    refine ⟨same,sum,fun q m ↦ ?_⟩
    have terms : r.terms.map (onlyUsed T).amount = r.terms.map T.amount :=
      List.map_congr_left fun t m ↦ amounts_used (T := T) e m
    rw [terms,amounts_used (T := T) e (same ▸ List.mem_map_of_mem m)]
    exact each q m
  accounts := accounts (T := T) ok A
  outputs j := ⟨ok.outputs j,by rw [out_used]; exact (A.outputs j).1⟩
  enough j := (A.outputs j).2
  score := by
    simp only [out_used]
    exact pos.trans_eq (score_eq T lines incoming).symm

/-- An accepted sheet of the library satisfies the printed conditions. -/
theorem certificate_of (A : T.Accepted lines incoming h) :
    RowData T ∧ Certificate T lines incoming h ∧ 0 < score T lines incoming := by
  have hs : (0 : ℝ) < T.scale := by exact_mod_cast A.scale
  have free (j : Fin n) : ¬ T.Fixed (1 + j.val) := by
    have := j.isLt
    rintro (e | e) <;> omega
  have free' {i : ℕ} (m : i ∈ freeRows T) : ¬ T.Fixed (T.first + i) := by
    have := (mem_free.mp m).2
    have : 1 + n ≤ T.first := Nat.le_add_right _ _
    rintro (e | e) <;> omega
  refine ⟨⟨A.scale,fun c m ↦ ?_,A.linked,A.fixed,fun j ↦ (A.outputs j).1⟩,
    ⟨fun e _ ↦ ?_,A.positive,A.one,A.inputs,A.constants,fun i r e ↦ (Nat.mul_comm _ _).trans_le (A.row i r e),A.shares,
      fun j ↦ ?_,fun i m ↦ ?_,fun j ↦ ⟨(A.outputs j).2,A.enough j⟩⟩,A.score.trans_eq (score_eq T lines incoming)⟩
  · obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem m
    have e := A.constants i _ (List.getElem?_eq_getElem lt)
    rw [← e]
    refine A.positive _ ?_
    unfold Sheet.size Sheet.first
    omega
  · have := (div_le_iff₀ hs).mp (A.powers e)
    rwa [mul_comm] at this
  · rw [← tally_entries (free j),A.accounts,demand_input]
  · rw [← tally_entries (free' m),A.accounts,demand_row m]

/-! ## The proposition -/

/-- The rows determine the numbers at all places. -/
theorem values_unique (ok : RowData T) {v : Fin n → ℝ} {y y' : ℕ → ℝ} (hy : T.Values h v y) (hy' : T.Values h v y')
    (γ : ℕ) (lt : γ < T.size) : y γ = y' γ := by
  induction γ using Nat.strong_induction_on with
  | _ γ ih =>
    obtain ⟨one,input,constant,row⟩ := hy
    obtain ⟨one',input',constant',row'⟩ := hy'
    by_cases c0 : γ = 0
    · rw [c0,one,one']
    by_cases c1 : γ - 1 < n
    · have e := input ⟨γ - 1,c1⟩
      have e' := input' ⟨γ - 1,c1⟩
      rw [show 1 + (γ - 1) = γ by omega] at e e'
      rw [e,e']
    by_cases c2 : γ < T.first
    · have k : γ - (1 + n) < T.constants.length := by unfold Sheet.first at c2; omega
      have e := constant (γ - (1 + n)) _ (List.getElem?_eq_getElem k)
      have e' := constant' (γ - (1 + n)) _ (List.getElem?_eq_getElem k)
      rw [show 1 + n + (γ - (1 + n)) = γ by omega] at e e'
      rw [e,e']
    · have k : γ - T.first < T.rows.length := by unfold Sheet.size at lt; omega
      have g := List.getElem?_eq_getElem k
      obtain ⟨f,ts⟩ := ok.rows _ _ g
      have e := row _ _ g
      have e' := row' _ _ g
      have back : T.first + (γ - T.first) = γ := by omega
      rw [back] at e e' f ts
      rw [e,e',ih _ f (f.trans lt)]
      refine congrArg (_ * ·) (congrArg List.sum (List.map_congr_left fun t m ↦ ?_))
      obtain ⟨_,l,r⟩ := ts t m
      rw [ih _ l (l.trans lt),ih _ r (r.trans lt)]

/-- The proposition on the certificate. Let h > 0 be real, and let the rows and a certificate with (K1) to (K4) be given.
For every vector v there are numbers y_γ that satisfy the rows. They are determined at all places, and
G(v)_j = h^(e_j) y_(o(j)). If the number `score` is positive, then there is no v with G(v) ≤ v and v_j ≥ 2^(-Δ) for all
j. -/
theorem proposition_cert (T : Sheet n) (lines : ℕ → List Sheet.Line) (incoming : Fin n → ℕ) {h : ℝ} (hh : 0 < h)
    (ok : RowData T) (A : Certificate T lines incoming h) (pos : 0 < score T lines incoming) :
    (∀ v : Fin n → ℝ, (∃ y, T.Values h v y) ∧
      ∀ y y', T.Values h v y → T.Values h v y' → ∀ γ < T.size, y γ = y' γ) ∧
    ¬ ∃ (v : Fin n → ℝ) (y : ℕ → ℝ), T.Values h v y ∧
      (∀ j, h ^ (T.out j).1 * y (T.out j).2 ≤ v j) ∧ ∀ j, (2 : ℝ) ^ (-(T.loss : ℤ)) ≤ v j := by
  refine ⟨fun v ↦ ⟨⟨_,T.value_spec h v ok.rows⟩,fun y y' hy hy' ↦ values_unique ok hy hy'⟩,?_⟩
  rintro ⟨v,y,hy,le,low⟩
  refine (onlyUsed T).excludes h lines incoming (accepted hh ok A pos) ⟨v,fun j ↦ ?_,low⟩
  have same : (onlyUsed T).value h v (T.out j).2 = y (T.out j).2 :=
    values_unique ok ((onlyUsed T).value_spec h v ok.rows) hy _ (ok.outputs j)
  change h ^ (T.out j).1 * (onlyUsed T).value h v (T.out j).2 ≤ v j
  rw [same]
  exact le j

end
end PaperLower

/-- info: 'PaperLower.proposition_cert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.proposition_cert
