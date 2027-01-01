module

public import Growth1324.Lower.ProductRows.Entries
public import Growth1324.Lower.ProductRows.Sheet

@[expose] public section

/-!
# The tests imply acceptance

`Certificate.sheet` reads a sheet from the stored numbers, and `Certificate.lines` its payments.
For `h > 0`, if `c.Passes` holds and `(c.power e : ℝ) / 2^36 ≤ h^e` for every integer `e`, then
`c.sheet.Accepted c.lines c.incoming h`.
-/

namespace Growth1324.Lower.ProductRows

theorem tally_cons (q : ℕ × ℕ) (l : List (ℕ × ℕ)) (a : ℕ) :
    tally (q :: l) a = (if q.1 = a then q.2 else 0) + tally l a := by simp [tally]

theorem tally_filter (keep : ℕ × ℕ → Bool) (l : List (ℕ × ℕ)) (a : ℕ) (b : Bool)
    (h : ∀ q ∈ l, q.1 = a → keep q = b) : tally (l.filter keep) a = if b then tally l a else 0 := by
  induction l with
  | nil => cases b <;> rfl
  | cons q l ih =>
    have e := ih fun x m => h x (List.mem_cons_of_mem q m)
    rw [List.filter_cons]
    by_cases qa : q.1 = a
    · rw [h q List.mem_cons_self qa]
      cases b <;> simp_all [tally_cons]
    · split <;> simp [tally_cons, qa, e]

theorem tally_keys (g : ℕ → ℕ) (l : List ℕ) (nd : l.Nodup) (a : ℕ) :
    tally (l.map fun k => (k, g k)) a = if a ∈ l then g a else 0 := by
  induction l with
  | nil => simp [tally]
  | cons k l ih =>
    obtain ⟨no, nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, tally_cons, ih nd]
    by_cases ka : k = a
    · subst ka; simp [no]
    · simp [ka, Ne.symm ka]

theorem tally_zero (l : List (ℕ × ℕ)) (a : ℕ) (h : ∀ q ∈ l, q.1 ≠ a) : tally l a = 0 := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [tally_cons, ih fun x m => h x (List.mem_cons_of_mem q m), ite_eq_right (h q List.mem_cons_self)]

theorem tally_map (f : ℕ → ℕ) (l : List (ℕ × ℕ)) (a : ℕ) (h : ∀ q ∈ l, f q.1 = f a ↔ q.1 = a) :
    tally (l.map fun q => (f q.1, q.2)) (f a) = tally l a := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, tally_cons, tally_cons, ih fun x m => h x (List.mem_cons_of_mem q m)]
    simp only [h q List.mem_cons_self]

private theorem flatMap_same {α β : Type*} {f g : α → List β} (l : List α) (h : ∀ a ∈ l, f a = g a) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih fun b m => h b (List.mem_cons_of_mem a m)]

theorem zipIdx_range (l : List ℕ) (v : ℕ) :
    l.zipIdx v = (List.range l.length).map fun k => (l.getD k 0, v + k) := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  have lt : k < l.length := by simpa using h1
  simp [List.getD, lt]

theorem sum_range_fin (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  rw [← Finset.sum_range]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

namespace Table
variable (d : Table)

theorem account_eq (a : ℕ) :
    d.account a = if a ≤ d.coordinates then a else d.coordinates + 1 + (a - d.last) := by
  unfold account
  split
  · next h => rw [Nat.ble_eq.mpr h]
  · next h => rw [Bool.eq_false_iff.mpr fun e => h (Nat.ble_eq.mp e)]; rfl

theorem last_eq : d.last = d.coordinates + (d.constants + d.fixed) := rfl

theorem account_iff {a : ℕ} (h : 0 < a ∧ a ≤ d.coordinates ∨ d.last < a) (x : ℕ) :
    d.account x = d.account a ↔ x = a := by
  have := d.last_eq
  rw [account_eq, account_eq]
  split <;> split <;> omega

theorem valuesTest_append (l r : List ℕ) (v : ℕ) :
    d.valuesTest (l ++ r) v = (d.valuesTest l v && d.valuesTest r (v + l.length)) := by
  induction l generalizing v with
  | nil => rfl
  | cons x l ih =>
    have e (m : List ℕ) : d.valuesTest (x :: m) v = (d.valueTest v x && d.valuesTest m (v + 1)) := rfl
    rw [List.cons_append, e, e, ih, Bool.and_assoc, List.length_cons,
      show v + 1 + l.length = v + (l.length + 1) by omega]

theorem addRows_append (f : ℕ → ℕ → ℕ) (l r : List ℕ) (v : ℕ) :
    addRows f (l ++ r) v = addRows f l v + addRows f r (v + l.length) := by
  rw [addRows_eq, addRows_eq, addRows_eq, List.zipIdx_append, List.map_append, List.sum_append]

end Table

namespace Certificate
open Table IntegerSplit
open scoped Classical
noncomputable section

theorem parts_facts (d : Table) (l : List Part) (v : ℕ) (h : PartsPass d v l) :
    d.valuesTest (l.flatMap Part.rows) v = true ∧
    List.rec 0 (fun q _ s => Nat.add q.paid s) l = d.posted (d.allEntries (l.flatMap Part.rows) v) ∧
    List.rec 0 (fun q _ s => Nat.add q.allowed s) l =
      addRows (fun a r => d.allowance (d.load a) r) (l.flatMap Part.rows) v := by
  induction l generalizing v with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := h
    simp only [Table.partTest, Bool.and_eq_true, Nat.beq_eq] at h1
    obtain ⟨a, b, e⟩ := ih _ h2
    refine ⟨?_, ?_, ?_⟩
    · rw [List.flatMap_cons, valuesTest_append, h1.1, a]; rfl
    · rw [List.flatMap_cons, allEntries_append, posted_append, ← addRows_payments, h1.2.1, ← b]; rfl
    · rw [List.flatMap_cons, addRows_append, h1.2.2, ← e]; rfl

variable (c : Certificate)

def term (x : ℕ) : Term := ⟨(c.kindOf (kind x)).1, (c.kindOf (kind x)).2, left x, right x⟩
def row (r : ℕ) : Row := ⟨factor r, (products r).map c.term⟩

/-- The sheet of a certificate. -/
def sheet : Sheet c.table.coordinates where
  scale := 2 ^ 36
  loss := c.loss
  constants := (List.range c.table.constants).map fun i => c.table.value (1 + c.table.coordinates + i)
  rows := c.words.map c.row
  fixed := c.table.fixed
  out j := c.outOf j
  weight j := c.demandOf j
  z := c.table.value
  load i := c.table.load (1 + c.table.coordinates + c.table.constants + i)
  power := c.power

def line (q : ℕ × ℕ × ℕ) : Sheet.Line := { toTerm := c.term q.1, pay := q.2.1, extra := q.2.2 }

/-- The products of each row with their payments. -/
def lines (i : ℕ) : List Sheet.Line :=
  ((c.words[i]?).map fun r => (c.table.shares (c.sheet.load i) r).map c.line).getD []

def incoming (j : Fin c.table.coordinates) : ℕ := c.received j

theorem first_eq : c.sheet.first = 1 + c.table.coordinates + c.table.constants := by
  simp [Sheet.first, sheet]

theorem lines_eq {i r : ℕ} (e : c.words[i]? = some r) :
    c.lines i = (c.table.shares (c.sheet.load i) r).map c.line := by simp [lines, e]

theorem row_of {i : ℕ} {r : Row} (e : c.sheet.rows[i]? = some r) :
    ∃ w, c.words[i]? = some w ∧ r = c.row w := by
  obtain ⟨w, h, g⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map (f := c.row)).symm.trans e)
  exact ⟨w, h, g.symm⟩

variable {c}

theorem amount_eq (h : ∀ i < 256, c.kindTest i = true) (x : ℕ) :
    c.sheet.amount (c.term x) = c.table.weight x := by
  have k := h (kind x) (Nat.lt_succ_of_le Nat.and_le_right)
  simp only [kindTest, Bool.and_eq_true, Nat.beq_eq] at k
  have e : c.table.weight x =
    field 48 c.table.coefficients (kind x) * (c.table.value (left x) * c.table.value (right x)) := rfl
  rw [e, k.2, ← Nat.mul_assoc]; rfl

theorem amounts_eq (h : ∀ i < 256, c.kindTest i = true) (r : ℕ) :
    ((c.row r).terms.map c.sheet.amount).sum = c.table.total r := by
  rw [total_eq, row, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun x _ => amount_eq h x)

theorem loaded_eq (len : c.fixedRows.length = c.table.fixed) :
    c.sheet.loaded = (List.range c.loadedRows.length).map fun k => c.table.fixed + k := by
  have e : c.sheet.rows.length = c.table.fixed + c.loadedRows.length := by simp [sheet, words, len]
  rw [Sheet.loaded, e, List.range_add, List.filter_append]
  have a : (List.range c.table.fixed).filter (fun i => c.sheet.fixed ≤ i) = [] := by
    exact List.filter_eq_nil_iff.mpr fun i m h =>
      absurd (of_decide_eq_true h) (Nat.not_le.mpr (List.mem_range.mp m))
  have b : ((List.range c.loadedRows.length).map fun k => c.table.fixed + k).filter (fun i => c.sheet.fixed ≤ i) =
      (List.range c.loadedRows.length).map fun k => c.table.fixed + k := by
    simp [List.filter_eq_self, sheet]
  rw [a, b, List.nil_append]

theorem word_loaded (len : c.fixedRows.length = c.table.fixed) {k : ℕ} (h : k < c.loadedRows.length) :
    c.words[c.table.fixed + k]? = some (c.loadedRows.getD k 0) := by
  rw [words, List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
  simp [List.getD, h]

theorem load_eq (k : ℕ) : c.sheet.load (c.table.fixed + k) = c.table.load (c.table.last + 1 + k) := by
  have : 1 + c.table.coordinates + c.table.constants + (c.table.fixed + k) = c.table.last + 1 + k := by
    have := c.table.last_eq; omega
  exact congrArg c.table.load this

theorem payments_loaded (len : c.fixedRows.length = c.table.fixed) :
    (c.sheet.loaded.flatMap fun i => (c.sheet.factorOf i, c.sheet.load i) ::
      (c.lines i).flatMap fun q => [(q.left, q.pay), (q.right, q.pay)]) =
      c.table.allEntries c.loadedRows (c.table.last + 1) := by
  rw [loaded_eq len, allEntries, zipIdx_range, List.flatMap_map, List.flatMap_map]
  refine flatMap_same _ fun k m => ?_
  have e := word_loaded len (List.mem_range.mp m)
  have f : c.sheet.factorOf (c.table.fixed + k) = factor (c.loadedRows.getD k 0) := by
    simp [Sheet.factorOf, sheet, e, row]
  simp only [f, load_eq, lines_eq c e, entries, List.flatMap_map]
  rfl

theorem charge_eq (len : c.fixedRows.length = c.table.fixed) :
    c.sheet.charge c.lines =
      addRows (fun a r => c.table.allowance (c.table.load a) r) c.loadedRows (c.table.last + 1) := by
  rw [Sheet.charge, loaded_eq len, addRows_eq, zipIdx_range, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun k m => ?_)
  have e := word_loaded len (List.mem_range.mp m)
  simp only [Function.comp_apply, lines_eq c e, load_eq, List.map_map]
  exact c.table.shares_allowance _ _

/-- The addresses that have an account of their own. -/
def keys (c : Certificate) : List ℕ :=
  (List.ofFn fun j : Fin c.table.coordinates => 1 + j.val) ++
    (List.range c.loadedRows.length).map fun k => c.table.last + 1 + k

theorem mem_keys (a : ℕ) : a ∈ c.keys ↔
    0 < a ∧ a ≤ c.table.coordinates ∨ c.table.last < a ∧ a < c.table.last + 1 + c.loadedRows.length := by
  simp only [keys, List.mem_append, List.mem_ofFn, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨k, h, rfl⟩)
    · have := j.isLt; omega
    · omega
  · rintro (h | h)
    · exact .inl ⟨⟨a - 1, by omega⟩, by simp only; omega⟩
    · exact .inr ⟨a - (c.table.last + 1), by omega, by omega⟩

theorem keys_nodup : c.keys.Nodup := by
  refine List.Nodup.append (List.nodup_ofFn.mpr fun i j h => Fin.ext (Nat.add_left_cancel h))
    (List.nodup_range.map fun i j h => Nat.add_left_cancel h) ?_
  intro a h1 h2
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp h1
  obtain ⟨k, _, e⟩ := List.mem_map.mp h2
  change c.table.last + 1 + k = 1 + j.val at e
  have := j.isLt
  have := c.table.last_eq
  omega

theorem demand_eq (len : c.fixedRows.length = c.table.fixed) :
    c.sheet.demand c.incoming = c.keys.map fun a => (a, c.table.load a) := by
  rw [Sheet.demand, keys, List.map_append, loaded_eq len, List.map_ofFn, List.map_map, List.map_map]
  congr 1
  · refine congrArg List.ofFn (funext fun j => ?_)
    have lt := j.isLt
    have e : c.table.account (1 + j.val) = j.val + 1 := by
      rw [account_eq, ite_eq_left (by omega)]; omega
    simp only [Function.comp_apply, Table.load, e]
    rfl
  · refine List.map_congr_left fun k _ => ?_
    have : c.sheet.first + (c.table.fixed + k) = c.table.last + 1 + k := by
      have := c.table.last_eq; rw [first_eq]; omega
    simp only [Function.comp_apply, load_eq, this]

theorem gain_ge {w o x : ℕ} (h : 0 < o) : (w : ℤ) - ((w * x / o + 1 : ℕ) : ℤ) ≤ gain w o x := by
  have lt : w * x < (w * x / o + 1) * o := by
    rw [Nat.mul_comm (_ + 1)]
    exact Nat.lt_mul_div_succ _ h
  refine (Int.le_ediv_iff_mul_le (by exact_mod_cast h)).mpr ?_
  have : ((w * x : ℕ) : ℤ) ≤ ((w * x / o + 1 : ℕ) : ℤ) * o := by exact_mod_cast lt.le
  push_cast at this ⊢
  linarith only [this]

/-- For `h > 0`, if `c.Passes` holds and `(c.power e : ℝ) / 2^36 ≤ h^e` for every integer `e`, then
`c.sheet.Accepted c.lines c.incoming h`. -/
theorem accepted (pass : c.Passes) {h : ℝ} (price : 0 < h)
    (powers : ∀ e, (c.power e : ℝ) / (2 ^ 36 : ℕ) ≤ h ^ e) :
    c.sheet.Accepted c.lines c.incoming h := by
  obtain ⟨fixed, parts, final⟩ := pass
  simp only [fixedPart, Bool.and_eq_true, Nat.beq_eq, every_iff] at fixed
  obtain ⟨len, noCoordinate, valuesFixed⟩ := fixed
  simp only [finalTest, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, every_iff, List.mem_range] at final
  obtain ⟨kinds, one, constants, coordinates, packedAll, bound, balance⟩ := final
  obtain ⟨valuesLoaded, paid, allowed⟩ := parts_facts c.table c.parts _ parts
  have lastEq := c.table.last_eq
  have firstEq := c.first_eq
  have values : ∀ i w, c.words[i]? = some w → c.table.valueTest (c.sheet.first + i) w = true := by
    refine (c.table.valuesTest_iff c.words c.sheet.first).mp ?_
    have e1 : c.sheet.first = Nat.succ (Nat.add c.table.coordinates c.table.constants) := by
      rw [firstEq]; change _ = c.table.coordinates + c.table.constants + 1; omega
    have e2 : c.sheet.first + c.fixedRows.length = Nat.succ c.table.last := by
      rw [firstEq, len]; change _ = c.table.last + 1; omega
    rw [words, valuesTest_append, e2, e1, valuesFixed, Bool.true_and]
    exact valuesLoaded
  have sizeEq : c.sheet.size = c.table.last + 1 + c.loadedRows.length := by
    have : c.sheet.rows.length = c.table.fixed + c.loadedRows.length := by simp [sheet, words, len]
    rw [Sheet.size, firstEq, this]; omega
  have fixedIff (a : ℕ) : c.sheet.Fixed a ↔ a = 0 ∨ c.table.coordinates < a ∧ a < c.table.last + 1 := by
    have : c.sheet.first + c.sheet.fixed = c.table.last + 1 := by
      rw [firstEq]; change _ + c.table.fixed = _; omega
    rw [Sheet.Fixed, this]
  have kindPos (x : ℕ) : 0 < (c.term x).mult := by
    have k := kinds (kind x) (Nat.lt_succ_of_le Nat.and_le_right)
    simp only [kindTest, Bool.and_eq_true, Nat.ble_eq] at k
    exact k.1
  have linked : c.sheet.Linked := by
    intro i r e
    obtain ⟨w, ew, rfl⟩ := c.row_of e
    obtain ⟨_, _, f, t, _⟩ := c.table.value_facts (values i w ew)
    refine ⟨f, fun s m => ?_⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    exact ⟨kindPos x, t x mx⟩
  have coordinate (j : Fin c.table.coordinates) := coordinates j j.isLt
  simp only [coordinateTest, Bool.and_eq_true, Nat.ble_eq] at coordinate
  have outLt (j : Fin c.table.coordinates) : (c.sheet.out j).2 < c.sheet.size := by
    rw [sizeEq]
    have h := (coordinate j).2.2.1
    change (c.outOf j).2 ≤ c.table.last + c.loadedRows.length at h
    change (c.outOf j).2 < _
    omega
  -- all payments, by address
  set all := c.table.allEntries c.loadedRows (c.table.last + 1) ++
    List.ofFn fun j : Fin c.table.coordinates => ((c.sheet.out j).2, c.sheet.weight j) with allEq
  have allLt : ∀ q ∈ all, q.1 < c.sheet.size := by
    intro q m
    rcases List.mem_append.mp m with m | m
    · obtain ⟨⟨w, v⟩, mw, m⟩ := List.mem_flatMap.mp m
      rw [zipIdx_range] at mw
      obtain ⟨k, mk, e⟩ := List.mem_map.mp mw
      cases e
      have lt := List.mem_range.mp mk
      have t := values _ _ (word_loaded len lt)
      obtain ⟨_, _, f, t, _⟩ := c.table.value_facts t
      have vlt : c.sheet.first + (c.table.fixed + k) < c.sheet.size := by rw [sizeEq, firstEq]; omega
      rcases List.mem_cons.mp m with rfl | m
      · exact f.trans vlt
      · obtain ⟨s, ms, m⟩ := List.mem_flatMap.mp m
        have p := t s.1 (by rw [← c.table.shares_products]; exact List.mem_map_of_mem ms)
        rcases List.mem_cons.mp m with rfl | m
        · exact p.1.trans vlt
        · rw [List.mem_singleton.mp m]
          exact p.2.trans vlt
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp m
      exact outLt j
  have over (f : ℕ → ℕ) : c.overCoordinates f = ∑ j : Fin c.table.coordinates, f j := by
    rw [overCoordinates, add_eq, sum_range_fin]
  have postedOut : c.table.posted (List.ofFn fun j : Fin c.table.coordinates =>
      ((c.sheet.out j).2, c.sheet.weight j)) =
      ∑ j : Fin c.table.coordinates, c.table.post (c.outOf j).2 (c.demandOf j) := by
    rw [Table.posted, packed, List.map_ofFn, List.map_ofFn, List.sum_ofFn]; rfl
  have packedEq : c.table.posted all = c.table.loads := by
    rw [allEq, posted_append, postedOut, ← over fun j => c.table.post (c.outOf j).2 (c.demandOf j)]
    rw [← packedAll]
    exact congrArg (· + _) paid.symm
  have small (b : ℕ) : tally (all.map fun q => (c.table.account q.1, q.2)) b < 2 ^ 52 := by
    refine (tally_le_total _ _).trans_lt (lt_of_le_of_lt (le_of_eq ?_) (Nat.lt_of_succ_le bound))
    rw [List.map_map]
    change (all.map Prod.snd).sum = 3 * c.loadSum + c.overCoordinates c.demandOf
    rw [allEq, List.map_append, List.sum_append, allEntries_total, over, List.map_ofFn, List.sum_ofFn]
    rfl
  have read (a : ℕ) (own : 0 < a ∧ a ≤ c.table.coordinates ∨ c.table.last < a) :
      tally all a = c.table.load a := by
    rw [← tally_map c.table.account all a fun q _ => c.table.account_iff own q.1, Table.load, field_eq,
      ← packedEq]
    exact (field_packed small _).symm
  have accounts : ∀ a, tally (c.sheet.entries c.lines) a = tally (c.sheet.demand c.incoming) a := by
    intro a
    rw [demand_eq len, tally_keys _ _ keys_nodup, Sheet.entries, payments_loaded len, ← allEq]
    rw [tally_filter _ _ a (decide ¬ c.sheet.Fixed a) fun q _ e => by rw [e]]
    by_cases own : a ∈ c.keys
    · have k := (mem_keys a).mp own
      rw [ite_eq_left own, ite_eq_left, read a (k.imp_right And.left)]
      rw [decide_eq_true_eq, fixedIff]
      omega
    · rw [ite_eq_right own]
      split
      · next free =>
        rw [decide_eq_true_eq, fixedIff] at free
        rw [mem_keys] at own
        exact tally_zero _ _ fun q m e => by have := allLt q m; rw [sizeEq] at this; omega
      · rfl
  refine
    { linked := linked
      scale := Nat.two_pow_pos 36
      price := price
      powers := powers
      one := one
      positive := ?_
      inputs := fun j => ?_
      constants := fun i k e => ?_
      row := fun i r e => ?_
      fixed := fun i r e lt => ?_
      shares := fun i r e _ => ?_
      accounts := accounts
      outputs := fun j => ⟨outLt j, (coordinate j).2.2.2⟩
      enough := fun j => (coordinate j).2.1
      score := ?_ }
  · intro a lt
    by_cases small : a < c.sheet.first
    · refine constants a ?_
      change a < c.table.coordinates + c.table.constants + 1
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt small)
      have li : i < c.words.length := by
        have : c.sheet.rows.length = c.words.length := by simp [sheet]
        unfold Sheet.size at lt; omega
      exact (c.table.value_facts (values i _ (List.getElem?_eq_getElem li))).1
  · have h := (coordinate j).1
    rw [show 1 + j.val = Nat.succ j.val from Nat.add_comm _ _]
    exact h
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp e
    simp [sheet]
  · obtain ⟨w, ew, rfl⟩ := c.row_of e
    rw [amounts_eq kinds]
    exact (c.table.value_facts (values i w ew)).2.2.2.2
  · obtain ⟨w, ew, rfl⟩ := c.row_of e
    have lw : i < c.fixedRows.length := by rw [len]; exact lt
    rw [words, List.getElem?_append_left lw] at ew
    have t := noCoordinate w (List.mem_of_getElem? ew)
    have at_ (a : ℕ) (f : c.table.fixedAt a = true) (b : a < c.sheet.first + i) : c.sheet.Fixed a := by
      simp only [fixedAt, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at f
      rw [fixedIff]
      have : i < c.table.fixed := lt
      omega
    simp only [fixedTest, Bool.and_eq_true, every_iff] at t
    obtain ⟨f, l⟩ := linked i _ e
    refine ⟨at_ _ t.1 f, fun s m => ?_⟩
    have ls := l s m
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    exact ⟨at_ _ (t.2 x mx).1 ls.2.1, at_ _ (t.2 x mx).2 ls.2.2⟩
  · obtain ⟨w, ew, rfl⟩ := c.row_of e
    rw [lines_eq c ew, amounts_eq kinds]
    refine ⟨?_, ?_, fun q m => ?_⟩
    · rw [List.map_map, row, ← c.table.shares_products (c.sheet.load i) w, List.map_map]; rfl
    · rw [List.map_map]
      exact c.table.shares_sum _ _
    · obtain ⟨s, ms, rfl⟩ := List.mem_map.mp m
      have b := c.table.shares_bound (c.table.value_facts (values i w ew)).2.1 s ms
      change s.2.1 * _ ≤ (_ + s.2.2) * c.sheet.amount (c.term s.1)
      rw [amount_eq kinds]
      exact b
  · have least : ∀ j : Fin c.table.coordinates, (c.demandOf j : ℤ) - c.cost j - c.loss * c.excess j ≤
        gain (c.sheet.weight j) (c.sheet.outAt j) (c.sheet.z (1 + j.val)) -
          (c.sheet.loss : ℤ) * ((c.incoming j : ℤ) - c.sheet.weight j) := by
      intro j
      have g := gain_ge (w := c.demandOf j) (x := c.anchor j) (coordinate j).2.2.2
      have e : (c.excess j : ℤ) = (c.received j : ℤ) - c.demandOf j :=
        Nat.cast_sub (coordinate j).2.1
      rw [e, show 1 + j.val = Nat.succ j.val from Nat.add_comm _ _]
      exact sub_le_sub_right g _
    have sum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => least j
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at sum
    rw [over, over, over] at balance
    have charge : c.sheet.charge c.lines = c.allowedSum := (charge_eq len).trans allowed.symm
    rw [charge]
    have b : ((∑ j : Fin c.table.coordinates, c.cost j : ℕ) : ℤ) +
        c.loss * (∑ j : Fin c.table.coordinates, c.excess j : ℕ) + c.allowedSum + 1 ≤
          (∑ j : Fin c.table.coordinates, c.demandOf j : ℕ) := by exact_mod_cast balance
    push_cast at b
    linarith only [b, sum]

end
end Certificate
end Growth1324.Lower.ProductRows

open Growth1324.Lower.ProductRows
