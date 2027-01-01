module

public import Growth1324.Lower.ForestTable.Marks
public import Growth1324.Lower.TreeCoefficients.Claims

@[expose] public section

/-!
# Offers

An offer is a function that gives, for the key of a monomial, a lower bound of its multiplicity in a form. The test
`Store.reach` compares a claimed form, or the row that it names, with an offer. `Store.reach_ok` proves that it
implies `Reach`.
-/

namespace Growth1324.Lower.ForestTable
open ProductRows ProductRows.Table TreeCoefficients TreeCoefficients.Form

/-! ## Multiplicities -/

section
variable {f g : Form} {e x : ℤ} {s : Multiset ℕ}

theorem count_nil : Form.count [] e s = 0 := rfl

theorem count_cons (q : ℕ × ℤ × List ℕ) (f : Form) :
    Form.count (q :: f) e s = (if q.2.1 = e ∧ (q.2.2 : Multiset ℕ) = s then q.1 else 0) + f.count e s := by
  simp only [Form.count, List.map_cons, List.sum_cons]

theorem count_append (f g : Form) : (f ++ g).count e s = f.count e s + g.count e s := by
  simp only [Form.count, List.map_append, List.sum_append]

theorem count_flatMap {α : Type*} (l : List α) (F : α → Form) :
    Form.count (l.flatMap F) e s = (l.map fun i => (F i).count e s).sum := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, count_append, ih, List.map_cons, List.sum_cons]

theorem count_member {α : Type*} {l : List α} (F : α → Form) {i : α} (m : i ∈ l) :
    (F i).count e s ≤ Form.count (l.flatMap F) e s := by
  rw [count_flatMap]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m)

theorem count_times (l : List ℕ) (f : Form) (e' : ℤ) (h : e' = x + e) :
    (times [(1, x, l)] f).count e' ((l : Multiset ℕ) + s) = f.count e s := by
  subst h
  rw [times, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  induction f with
  | nil => rfl
  | cons r f ih =>
    rw [List.map_cons, count_cons, count_cons, ih, one_mul]
    refine congrArg (· + _) (if_congr (and_congr (add_right_inj x) ?_) rfl rfl)
    rw [← Multiset.coe_add]
    exact add_right_inj _

theorem count_pow (n : ℤ) (f : Form) : (times (pow n) f).count e s = f.count (e - n) s := by
  have := count_times (e := e - n) (s := s) (x := n) [] f e (by ring)
  rwa [Multiset.coe_nil, zero_add] at this

theorem count_right (l : List ℕ) (f : Form) : (times f [(1, 0, l)]).count e ((l : Multiset ℕ) + s) = f.count e s := by
  induction f with
  | nil => rfl
  | cons r f ih =>
    rw [times, List.flatMap_cons, count_append, count_cons, ← times, ih]
    simp only [List.map_cons, List.map_nil, count_cons, count_nil, mul_one, add_zero]
    refine congrArg (· + _) (if_congr (and_congr_right fun _ => ?_) rfl rfl)
    rw [← Multiset.coe_add, add_comm]
    exact add_right_inj _

/-- A form with different monomials is contained in a form that has each of them often enough. -/
theorem within_of_nodup (f g : Form) (nd : (f.map key).Nodup) (h : ∀ q ∈ f, q.1 ≤ g.count q.2.1 q.2.2) :
    f.Within g := by
  intro e s
  induction f with
  | nil => exact Nat.zero_le _
  | cons q f ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨hq, hf⟩ := List.forall_mem_cons.mp h
    rw [count_cons]
    split
    · next c =>
      obtain ⟨rfl, rfl⟩ := c
      have z : Form.count f q.2.1 q.2.2 = 0 := by
        by_contra no
        obtain ⟨r, m, _, a, b⟩ := mem_of_count (Nat.pos_of_ne_zero no)
        exact nd.1 (List.mem_map.mpr ⟨r, m, Prod.ext a b⟩)
      rw [z]
      exact hq
    · rw [Nat.zero_add]
      exact ih nd.2 hf

end

/-! ## Keys -/

/-- The exponent of h in a key. -/
def power (k : ℕ) : ℤ := ((k / 16384 : ℕ) : ℤ) - 16

/-- The addresses other than zero among two. -/
def spots (a b : ℕ) : Multiset ℕ := (([a, b].filter (· ≠ 0) : List ℕ) : Multiset ℕ)

/-- The addresses of a key with a second address. -/
def address (k r : ℕ) : Multiset ℕ := spots (k % 16384) r

theorem spots_zero (a : ℕ) : spots a 0 = (([a].filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
  unfold spots
  by_cases h : a = 0 <;> simp [h]

theorem spots_pos {a : ℕ} (h : a ≠ 0) : spots a 0 = (([a] : List ℕ) : Multiset ℕ) := by
  rw [spots_zero]; simp [h]

theorem spots_split (a b : ℕ) : spots a b = spots a 0 + spots b 0 := by
  rw [spots_zero, spots_zero, Multiset.coe_add, ← List.filter_append]; rfl

theorem spots_comm (a b : ℕ) : spots a b = spots b a := by rw [spots_split a b, spots_split b a, add_comm]

/-- Either the second address is zero or the first is positive and no greater than the second. -/
def Tidy (a b : ℕ) : Prop := b = 0 ∨ 0 < a ∧ a ≤ b

theorem spots_inj {a b c d : ℕ} (h : Tidy a b) (k : Tidy c d) (e : spots a b = spots c d) : a = c ∧ b = d := by
  have form (x y : ℕ) (t : Tidy x y) : ([x, y].filter (· ≠ 0)).Pairwise (· ≤ ·) := by
    rcases t with rfl | ⟨p, q⟩
    · by_cases z : x = 0 <;> simp [z]
    · exact (List.pairwise_pair.mpr q).filter _
  have l := (Multiset.coe_eq_coe.mp e).eq_of_pairwise (fun _ _ _ _ => le_antisymm) (form a b h) (form c d k)
  have cut (x y : ℕ) (t : Tidy x y) : ([x, y].filter (· ≠ 0)) = [] ∧ x = 0 ∧ y = 0 ∨
      ([x, y].filter (· ≠ 0)) = [x] ∧ y = 0 ∨ ([x, y].filter (· ≠ 0)) = [x, y] := by
    rcases t with rfl | ⟨p, q⟩
    · by_cases z : x = 0
      · subst z; exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr (.inl ⟨by simp [z], rfl⟩)
    · exact .inr (.inr (by simp [p.ne', (p.trans_le q).ne']))
  rcases cut a b h with ⟨x, y, z⟩ | ⟨x, y⟩ | x <;> rcases cut c d k with ⟨x', y', z'⟩ | ⟨x', y'⟩ | x' <;>
    rw [x, x'] at l
  · exact ⟨y.trans y'.symm, z.trans z'.symm⟩
  · cases l
  · cases l
  · cases l
  · exact ⟨(List.cons.inj l).1, y.trans y'.symm⟩
  · cases (List.cons.inj l).2
  · cases l
  · cases (List.cons.inj l).2
  · exact ⟨(List.cons.inj l).1, (List.cons.inj (List.cons.inj l).2).1⟩

/-- What g gives for a key and a second address, together with the factor c, is in the form. -/
def Offers (g : ℕ → ℕ → ℕ) (c : ℕ) (f : Form) : Prop :=
  ∀ k, ∀ r < 16384, g k r ≤ f.count (power k) (spots c 0 + address k r)

theorem Offers.alone {g : ℕ → ℕ} {f : Form} (h : ∀ k, g k ≤ f.count (power k) (address k 0)) :
    Offers (Store.alone g) 0 f := by
  intro k r _
  rw [Store.alone, pick_eq]
  split
  · next c =>
    obtain rfl := Nat.eq_of_beq_eq_true c
    rw [show spots 0 0 = 0 from rfl, zero_add]
    exact h k
  · exact Nat.zero_le _

/-! ## Rows and forms by number -/

theorem Trie.all_get {f : ℕ → Bool} {t : Trie} (h : t.all f = true) (i : ℕ) : f (t.get i) = true := by
  induction t generalizing i with
  | leaf n => exact h
  | node x y hx hy =>
    have h : (x.all f && y.all f) = true := h
    rw [Bool.and_eq_true] at h
    change f (Nat.rec (motive := fun _ => ℕ) (x.get (Nat.shiftRight i 1)) (fun _ _ => y.get (Nat.shiftRight i 1))
      (Nat.land i 1)) = true
    cases Nat.land i 1 with
    | zero => exact hx h.1 _
    | succ => exact hy h.2 _

def monomial (q : ℕ) : ℕ × ℤ × List ℕ := (q % 1024, power (q >>> 10), [(q >>> 10) % 16384].filter (· ≠ 0))

namespace Store
variable (s : Store)

/-- The form with the number c. -/
noncomputable def form (c : ℕ) : Form := (s.monomials c).map monomial

noncomputable def term (x : ℕ) : Term := ⟨s.mult x, s.exp x, left x, right x⟩
noncomputable def row (w : ℕ) : Row := ⟨factor w, (products w).map s.term⟩

/-- The sheet has the rows of the tables. -/
structure Rows {n : ℕ} (T : Sheet n) : Prop where
  pos : 0 < s.first
  first : T.first = s.first
  row : ∀ i, s.first + i < s.stop → T.rows[i]? = some (s.row (s.rows.get i))
  tidy : ∀ i, rowTidy s.exps (s.rows.get i) = true
  forms : ∀ c, formTidy (s.forms.get c) = true

variable {s} {n : ℕ} {T : Sheet n}

theorem label_inj {x y : ℕ} (h : s.exp x = s.exp y) (l : left x = left y) (r : right x = right y) :
    label s.exps x = label s.exps y := by
  have cut (z : ℕ) : Nat.land (Nat.shiftRight z 8) 268435455 = left z + 2 ^ 14 * right z := by
    have c : Nat.land (Nat.shiftRight z 8) 268435455 = z >>> 8 % 2 ^ 28 := Nat.and_two_pow_sub_one_eq_mod _ 28
    have a : left z = z >>> 8 % 2 ^ 14 := Nat.and_two_pow_sub_one_eq_mod _ 14
    have b : right z = z >>> 22 % 2 ^ 14 := Nat.and_two_pow_sub_one_eq_mod _ 14
    rw [a, b, c]
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  exact congrArg₂ Nat.add h (congrArg (Nat.shiftLeft · 4) ((cut x).trans (l ▸ r ▸ (cut y).symm)))

theorem row_nodup {w : ℕ} (h : rowTidy s.exps w = true) (e : ℤ) :
    ((times (pow e) (ofRow (s.row w))).map key).Nodup := by
  simp only [rowTidy, Bool.and_eq_true, every_iff] at h
  obtain ⟨a, c, d⟩ := h
  have nd : ((products w).map (label s.exps)).Nodup := by
    rw [products, List.map_cons, List.nodup_cons]
    refine ⟨fun m => ?_, ?_⟩
    · obtain ⟨x, m, q⟩ := List.mem_map.mp m
      have := c x m
      rw [q, Nat.beq_refl] at this
      cases this
    · cases l : tail w with
      | nil => exact List.nodup_nil
      | cons x t =>
        rw [l] at d
        exact ((ascending_iff _ _).mp d).imp fun a => a.ne
  have nd' : (products w).Nodup := nd.of_map _
  have eq : (times (pow e) (ofRow (s.row w))).map key = (products w).map fun x =>
      (e + (s.exp x : ℤ), spots (factor w) 0 + spots (left x) (right x)) := by
    simp only [times, pow, ofRow, row, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    refine List.map_congr_left fun x _ => Prod.ext rfl ?_
    simp only [Function.comp_apply, key, term, List.nil_append]
    rw [spots_zero, spots, Multiset.coe_add, ← List.filter_append]
    rfl
  rw [eq]
  refine List.Nodup.map_on (fun x mx y my q => ?_) nd'
  rw [Prod.mk.injEq] at q
  have t (z : ℕ) (m : z ∈ products w) : Tidy (left z) (right z) := by
    have := a z m
    simp only [ForestTable.tidy, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at this
    exact this
  obtain ⟨p, q'⟩ := spots_inj (t x mx) (t y my) (add_left_cancel q.2)
  exact List.inj_on_of_nodup_map nd mx my (label_inj
    (by exact_mod_cast add_left_cancel q.1) p q')

theorem form_nodup {c : ℕ} (h : formTidy (s.forms.get c) = true) : ((s.form c).map key).Nodup := by
  have nd : ((s.monomials c).map fun q => q >>> 10).Nodup := by
    have h : (List.rec (motive := fun _ => Bool) true (fun q l _ =>
      ascending (l.map fun q => Nat.shiftRight q 10) (Nat.shiftRight q 10)) (s.monomials c)) = true := h
    cases l : s.monomials c with
    | nil => exact List.nodup_nil
    | cons q t =>
      rw [l] at h
      exact ((ascending_iff _ _).mp h).imp fun a => a.ne
  rw [form, List.map_map]
  refine List.Nodup.map_on (fun x mx y my q => ?_) (nd.of_map _)
  refine List.inj_on_of_nodup_map nd mx my ?_
  have q : (power (x >>> 10), _) = (power (y >>> 10), _) := q
  rw [Prod.mk.injEq] at q
  have a : x >>> 10 / 16384 = y >>> 10 / 16384 := by
    have := q.1
    unfold power at this
    omega
  have b := (spots_inj (b := 0) (d := 0) (.inl rfl) (.inl rfl) ((spots_zero _).trans (q.2.trans (spots_zero _).symm))).1
  change x >>> 10 = y >>> 10
  omega

theorem low (x : ℕ) : Nat.land x 1023 = x % 1024 := Nat.and_two_pow_sub_one_eq_mod x 10
theorem spot_eq (k : ℕ) : spot k = k % 16384 := Nat.and_two_pow_sub_one_eq_mod k 14
theorem left_lt (x : ℕ) : left x < 16384 := Nat.lt_succ_of_le Nat.and_le_right
theorem right_lt (x : ℕ) : right x < 16384 := Nat.lt_succ_of_le Nat.and_le_right

/-- A row whose products are in an offer reaches the form of the offer. -/
theorem row_ok (r : s.Rows T) {g : ℕ → ℕ → ℕ} {f v e : ℕ} {G : Form} (o : Offers g f G)
    (h : s.rowReach g f v e = true) : v ≠ 0 ∧ Reach T [(1, (e : ℤ) - 16, [v])] G := by
  simp only [rowReach, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, every_iff] at h
  obtain ⟨lo, hi, fac, all⟩ := h
  have pos := r.pos
  have at' := r.row (v - s.first) (by rw [Nat.add_sub_cancel' lo]; exact hi)
  refine ⟨by omega, .inr ⟨_, v - s.first, _, by rw [r.first, Nat.add_sub_cancel' lo], at',
    within_of_nodup _ _ (row_nodup (r.tidy _) _) fun p m => ?_⟩⟩
  simp only [times, pow, ofRow, row, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map] at m
  obtain ⟨x, k, rfl⟩ := List.mem_map.mp m
  have le := (all x k).trans (o _ _ (right_lt x))
  have ex : power (left x + (e + s.exp x) * 16384) = (e : ℤ) - 16 + s.exp x := by
    have := left_lt x
    unfold power
    omega
  have ad : (left x + (e + s.exp x) * 16384) % 16384 = left x := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (left_lt x)]
  have le : s.mult x ≤ G.count (power (left x + (e + s.exp x) * 16384))
    (spots f 0 + spots ((left x + (e + s.exp x) * 16384) % 16384) (right x)) := le
  rw [ex, ad, ← fac, spots_zero, spots, Multiset.coe_add, ← List.filter_append] at le
  change 1 * s.mult x ≤ _
  rw [one_mul]
  exact le

/-- The test of a claimed form is sound. -/
theorem reach_ok (r : s.Rows T) {g : ℕ → ℕ → ℕ} {f c : ℕ} {G : Form} (o : Offers g f G) (h : s.reach g f c = true) :
    Reach T (s.form c) G := by
  rw [reach, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨z, h⟩ | h
  · obtain rfl := Nat.eq_of_beq_eq_true z
    refine .inl (within_of_nodup _ _ (form_nodup (r.forms c)) fun q m => ?_)
    obtain ⟨q, k, rfl⟩ := List.mem_map.mp m
    have le := Nat.ble_eq.mp ((every_iff _ _).mp h q k)
    rw [low] at le
    have := le.trans (o _ _ (by decide))
    rwa [show spots 0 0 = 0 from rfl, zero_add, address, spots_zero] at this
  · unfold named at h
    cases l : s.monomials c with
    | nil => rw [l] at h; cases h
    | cons q t =>
      cases t with
      | cons => rw [l] at h; cases h
      | nil =>
        rw [l] at h
        have h : (Nat.beq (Nat.land q 1023) 1 &&
          s.rowReach g f (Nat.land (Nat.shiftRight q 10) 16383) (Nat.shiftRight q 24)) = true := h
        rw [Bool.and_eq_true, Nat.beq_eq, low] at h
        obtain ⟨ne, reach⟩ := row_ok r o h.2
        have eq : s.form c = [(1, ((q >>> 24 : ℕ) : ℤ) - 16, [Nat.land (q >>> 10) 16383])] := by
          have ad : (q >>> 10) % 16384 = Nat.land (q >>> 10) 16383 := (Nat.and_two_pow_sub_one_eq_mod _ 14).symm
          have ex : power (q >>> 10) = ((q >>> 24 : ℕ) : ℤ) - 16 := by
            rw [power, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
          rw [Store.form, l, List.map_cons, List.map_nil, monomial, h.1, ad, ex]
          have ne : Nat.land (q >>> 10) 16383 ≠ 0 := ne
          simp only [List.filter_cons, List.filter_nil, ne, ne_eq, not_false_eq_true, decide_true, ite_true]
        rw [eq]
        exact reach

end Store
end Growth1324.Lower.ForestTable
