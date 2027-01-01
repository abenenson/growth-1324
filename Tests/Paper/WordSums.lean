module

public import Tests.Paper.ShapeSums
public import Growth1324.Lower.MaskedJoins.Recurrence

@[expose] public section

/-! # The lower bound, the columns of the sum over primitive words

A primitive word for I is read from the left. Between two letters the state consists of three forests: A is the forest
of the unread vertices of the begun tree of I, or empty if no tree is begun, T is the forest of the later trees of I,
and S is the forest of the unread trees of the current shape J_i. A column is a function of S. This file defines the
continuations of a state, the columns r, p, v and z as sums over continuations, the operators M_D and C(E,e), and
compares them with the library. -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents
open scoped ENNReal

namespace PaperLower
noncomputable section
variable {m : ℕ}

/-! ## Definitions -/

/-- If n letters X are read after the state (A,T,S), then no tree of I is begun: these letters are the vertices of A
and of some first trees of T. The next X is then a root of I, and otherwise it is not. -/
def Rest (A T : Forest) (n : ℕ) : Prop := ∃ k, n = size A + k ∧ Boundary T k

/-- The word s is a continuation of the state (A,T,S) with the later shapes J. The flag y says whether the letter
before s was a Y. -/
structure Continuation (A T S : Forest) (J : List (Shape m)) (y : Bool) (s : Bits) : Prop where
  /-- s is an allowed interleaving of AT and SJ₁⋯J_ℓ. -/
  allowed : Legal (A ++ T) (S ++ word J) s
  /-- (P1) for X. Each X that is not a root of I comes directly after a Y. -/
  afterY : ∀ u v, s = u ++ true :: v → ¬ Rest A T (u.count true) →
    (u = [] ∧ y = true) ∨ ∃ w, u = w ++ [false]
  /-- (P1) for Y. Each Y that is not a root comes directly before an X. -/
  beforeX : ∀ u v, s = u ++ false :: v → ¬ Boundary (S ++ word J) (u.count false + 1) → ∃ w, v = true :: w
  /-- (P2) No nonempty proper prefix ends both after complete trees of I and after a complete shape. -/
  whole : ∀ u v, s = u ++ v → u ≠ [] → v ≠ [] →
    ¬ (Rest A T (u.count true) ∧ ∃ K K', J = K ++ K' ∧ u.count false = size S + size (word K))

open scoped Classical in
/-- The number of free cuts of s after the start, for the state (A,T) and the forest G of the Y. -/
def freeCuts (A T G : Forest) (s : Bits) : ℕ :=
  ((Finset.range s.length).filter fun j ↦
    Rest A T ((s.take (j + 1)).count true) ∧ Boundary G ((s.take (j + 1)).count false)).card

/-- The sum over the continuations s of the state (A,T,S) with the property Q s. Each completed tree of the Y has the
weight h, each free cut after the start the weight h⁻¹, and each shape J the weight v(J) when it is begun. -/
def wordSum (h : ℝ) (v : Shape m → ℝ) (A T S : Forest) (y : Bool) (Q : Bits → Prop) : ℝ≥0∞ :=
  ∑' a : {a : List (Shape m) × Bits // Continuation A T S a.1 y a.2 ∧ Q a.2},
    ENNReal.ofReal (h ^ (S ++ word a.val.1).length * h⁻¹ ^ freeCuts A T (S ++ word a.val.1) a.val.2 *
      (a.val.1.map v).prod)

/-- The column z(F), the sum over the nonempty continuations in the state A = ∅, T = F. No X needs the flag. -/
def colZ (h : ℝ) (v : Shape m → ℝ) (F S : Forest) : ℝ≥0∞ := wordSum h v [] F S false (· ≠ [])

/-- The column v(T), the same sum for A = ∅, but a word that is already complete there stops. -/
def colV (h : ℝ) (v : Shape m → ℝ) (T S : Forest) : ℝ≥0∞ :=
  wordSum h v [] T S false fun s ↦ S = [] → s = []

open scoped Classical in
/-- The column r(A,T). For A ≠ ∅ it is h times the sum over the continuations that begin with Y, and
r(∅,T) = v(T). -/
def colR (h : ℝ) (v : Shape m → ℝ) (A T S : Forest) : ℝ≥0∞ :=
  if A = [] then colV h v T S
  else ENNReal.ofReal h * wordSum h v A T S false fun s ↦ s[0]? = some false

/-- The column p(A,T) for A ≠ ∅, h times the sum over all continuations after a letter Y. -/
def colP (h : ℝ) (v : Shape m → ℝ) (A T S : Forest) : ℝ≥0∞ :=
  ENNReal.ofReal h * wordSum h v A T S true fun _ ↦ True

/-- r°(A,T)(S) for A ≠ ∅, the part of r(A,T)(S) that belongs to the continuations that do not begin with |S|+1
letters Y. -/
def colRo (h : ℝ) (v : Shape m → ℝ) (A T S : Forest) : ℝ≥0∞ :=
  ENNReal.ofReal h * wordSum h v A T S false fun s ↦
    s[0]? = some false ∧ ¬ List.replicate (size S + 1) false <+: s

open scoped Classical in
/-- The operator M_D. It sends a column f to the column with the value f(S') at •(D)S', the value 0 at •(D')S' for
D' ≠ D, and the value ∑ v(J) f(S') at ∅, a sum over the shapes J = •(D)S'. -/
def opM (v : Shape m → ℝ) (D : Forest) (f : Forest → ℝ≥0∞) : Forest → ℝ≥0∞
  | [] => ∑ J : Shape m, if J.val.head? = some (node D) then ENNReal.ofReal (v J) * f J.val.tail else 0
  | a :: S => if a = node D then f S else 0

/-- The set b of vertices of E, a word in preorder, contains all vertices that are not roots and the first e roots. -/
structure Kept (E : Forest) (e : ℕ) (b : Bits) : Prop where
  len : b.length = size E
  inner : ∀ i < size E, ¬ Boundary E i → b[i]? = some true
  first : ∀ j < e, j < E.length → b[size (E.take j)]? = some true

/-- The operator C(E,e) = ∑ M_D. The sum runs over the pairs of a set b as in `Kept` and a forest D with |D| = |b| for
which the word with a Y directly before each X in b and no other Y, that is `spell b`, is an allowed interleaving of E
and D. -/
def opC (v : Shape m → ℝ) (E : Forest) (e : ℕ) (f : Forest → ℝ≥0∞) (S : Forest) : ℝ≥0∞ :=
  ∑' q : {q : Bits × Forest // Kept E e q.1 ∧ size q.2 = q.1.count true ∧
    Legal E q.2 (MaskedJoins.spell q.1)}, opM v q.val.2 f S

/-- Λ(v) is the sum of h^j v(o_j) over 1 ≤ j ≤ m. -/
def Lam (h : ℝ) (v : Shape m → ℝ) : ℝ := ∑ j : Fin m, h ^ (j.val + 1) * v (dots j)

/-- Expressions built from the variables v(J), nonnegative constants and 1/(1-Λ(v)) by sums and products. -/
inductive Expression (m : ℕ)
  | const (x : ℝ) (nonneg : 0 ≤ x)
  | var (J : Shape m)
  | inverse
  | add (a b : Expression m)
  | mul (a b : Expression m)

/-- The value of an expression at v. -/
def Expression.eval (h : ℝ) (v : Shape m → ℝ) : Expression m → ℝ
  | .const x _ => x
  | .var J => v J
  | .inverse => (1 - Lam h v)⁻¹
  | .add a b => a.eval h v + b.eval h v
  | .mul a b => a.eval h v * b.eval h v

/-! ## Continuations -/

theorem after_iff (s : Bits) (y : Bool) (P : ℕ → Prop) :
    (∀ i, (MaskedJoins.xMask y s)[i]? = some false → P i) ↔
      ∀ u v, s = u ++ true :: v → ¬ P (u.count true) →
        (u = [] ∧ y = true) ∨ ∃ w, u = w ++ [false] := by
  constructor
  · intro h u v e np
    rcases List.eq_nil_or_concat u with rfl | ⟨w,b,rfl⟩
    · cases y with
      | true => exact .inl ⟨rfl,rfl⟩
      | false => exact (np (h 0 (by rw [e]; rfl))).elim
    · cases b with
      | false => exact .inr ⟨w,by simp⟩
      | true =>
        have e' : s = w ++ true :: true :: v := by simpa using e
        have a := h (w.count true + 1) (by rw [e']; exact MaskedJoins.xx y w v)
        exact (np (by simpa using a)).elim
  · intro h i hi
    rcases MaskedJoins.xx_inv y i hi with ⟨ey,rfl,v,rfl⟩ | ⟨u,v,rfl,rfl⟩
    · by_contra np
      rcases h [] v rfl np with ⟨_,ht⟩ | ⟨w,hw⟩
      · exact Bool.false_ne_true (ey.symm.trans ht)
      · exact List.append_ne_nil_of_right_ne_nil w (List.cons_ne_nil _ _) hw.symm
    · by_contra np
      rcases h (u ++ [true]) v (by simp) (by simpa using np) with ⟨hu,_⟩ | ⟨w,hw⟩
      · exact List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil _ _) hu
      · exact Bool.false_ne_true (List.cons.inj (List.append_inj' hw rfl).2).1.symm

theorem before_iff {G : Forest} {s : Bits} (num : s.count false = size G) :
    (∀ i, (MaskedJoins.yMask s)[i]? = some false → Boundary G (i + 1)) ↔
      ∀ u v, s = u ++ false :: v → ¬ Boundary G (u.count false + 1) → ∃ w, v = true :: w := by
  constructor
  · intro h u v e nb
    cases v with
    | nil =>
      rw [e,List.count_append,List.count_singleton_self] at num
      exact (nb (num ▸ boundary_end G)).elim
    | cons b v =>
      cases b with
      | true => exact ⟨v,rfl⟩
      | false => exact (nb (h _ (by rw [e]; exact MaskedJoins.yy u v))).elim
  · intro h i hi
    rcases MaskedJoins.yy_inv i hi with e | ⟨u,v,rfl,rfl⟩
    · rw [e,num]
      exact boundary_end G
    · by_contra nb
      obtain ⟨w,hw⟩ := h u (false :: v) rfl nb
      exact Bool.false_ne_true (List.cons.inj hw).1

theorem required_rest {A T : Forest} {b : Bits} (len : b.length = size (A ++ T)) :
    MaskedJoins.Required (A ++ T) A.length b ↔ ∀ i, b[i]? = some false → Rest A T i := by
  have h := MaskedJoins.required_active (A := A) (H := T) (e := 0) (b := b)
  rw [Nat.add_zero] at h
  rw [size_append] at len
  rw [h,MaskedJoins.req_iff (by rw [List.length_drop,len]; omega)]
  constructor
  · rintro ⟨a,t⟩ i hi
    by_cases lt : i < size A
    · rw [a i lt] at hi
      exact (Bool.false_ne_true (Option.some.inj hi).symm).elim
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
      exact ⟨k,rfl,t k (by rw [List.getElem?_drop]; exact hi)⟩
  · intro h
    refine ⟨fun k lt ↦ ?_,fun k hk ↦ ?_⟩
    · have hk : k < b.length := by omega
      rw [List.getElem?_eq_getElem hk]
      cases e : b[k] with
      | true => rfl
      | false =>
        obtain ⟨j,hj,_⟩ := h k ((List.getElem?_eq_getElem hk).trans (congrArg some e))
        omega
    · obtain ⟨j,hj,bj⟩ := h (size A + k) (by rw [← List.getElem?_drop]; exact hk)
      obtain rfl : k = j := by omega
      exact bj

theorem simple_iff (E : BlockRenewal.Ends) (s : Bits) :
    BlockRenewal.Simple E s ↔ ∀ u v, s = u ++ v → u ≠ [] → v ≠ [] →
      ¬ (E true (u.count true) ∧ E false (u.count false)) := by
  constructor
  · intro h u v e nu nv cut
    rcases h u ⟨v,e.symm⟩ cut with a | a
    · exact nu a
    · rw [a] at e
      exact nv (List.append_right_eq_self.mp e.symm)
  · rintro h u ⟨v,e⟩ cut
    by_contra no
    obtain ⟨a,b⟩ := not_or.mp no
    refine h u v e.symm a (fun z ↦ b ?_) cut
    rw [← e,z,List.append_nil]

variable (hm : 2 ≤ m)

/-- The library for the empty set of trees. The sums over primitive words do not depend on this set. -/
abbrev lib : BlockRenewal.Library := trees hm ∅

/-- The reading of the library. -/
abbrev rd : MaskedJoins.ReadingMap (lib hm) := reading hm ∅

theorem row_eq (S : Forest) (J : List (Shape m)) :
    (rd hm).row S (J.map (shapeEquiv hm ∅)) = S ++ word J := by
  have a := forest_id hm ∅ (BlockRenewal.shapes (J.map (shapeEquiv hm ∅)))
  exact congrArg (fun F : Forest ↦ S ++ F) (a.trans (word_shapes hm ∅ J))

theorem stops_iff (S : Forest) (J : List (Shape m)) (n : ℕ) :
    MaskedJoins.stops (B := lib hm) S (J.map (shapeEquiv hm ∅)) n ↔
      ∃ K K', J = K ++ K' ∧ n = size S + size (word K) := by
  constructor
  · rintro ⟨k,rfl,h⟩
    obtain ⟨K,K',e,w⟩ := (ends_word hm ∅ J k).mp h
    exact ⟨K,K',e,by rw [w]⟩
  · rintro ⟨K,K',e,rfl⟩
    exact ⟨_,rfl,(ends_word hm ∅ J _).mpr ⟨K,K',e,rfl⟩⟩

/-- Continuations are the accepted words of the library. -/
theorem accept_iff (A T S : Forest) (J : List (Shape m)) (y : Bool) (s : Bits) :
    Continuation A T S J y s ↔
      MaskedJoins.Accept A T ((rd hm).row S (J.map (shapeEquiv hm ∅)))
        (MaskedJoins.stops (B := lib hm) S (J.map (shapeEquiv hm ∅))) y s := by
  rw [row_eq]
  have marks (j : Join (A ++ T) (S ++ word J) s) :=
    and_congr ((required_rest ((MaskedJoins.x_len s y).trans j.1)).trans (after_iff s y (Rest A T)))
      ((MaskedJoins.yreq_iff ((MaskedJoins.y_length s).trans j.2)).trans (before_iff j.2))
  have whole := (simple_iff (BlockRenewal.ends (MaskedJoins.ready A T)
    (MaskedJoins.stops (B := lib hm) S (J.map (shapeEquiv hm ∅)))) s).trans
    (forall₂_congr fun u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      not_congr (and_congr (Iff.rfl (a := Rest A T (u.count true))) (stops_iff hm S J (u.count false))))
  constructor
  · intro a
    obtain ⟨r,q⟩ := (marks (join_iff.mpr a.allowed.1)).mpr ⟨a.afterY,a.beforeX⟩
    exact ⟨⟨a.allowed,r,q⟩,whole.mpr a.whole⟩
  · rintro ⟨⟨l,r,q⟩,w⟩
    obtain ⟨x,z⟩ := (marks (join_iff.mpr l.1)).mp ⟨r,q⟩
    exact ⟨l,x,z,whole.mp w⟩

theorem ite_same {P Q : Prop} (a : Decidable P) (b : Decidable Q) (h : P ↔ Q) :
    @ite ℕ P a 1 0 = @ite ℕ Q b 1 0 := by
  by_cases p : P
  · rw [ite_eq_left p,ite_eq_left (h.mp p)]
  · rw [ite_eq_right p,ite_eq_right (mt h.mpr p)]

theorem charge_eq (h : ℝ) (A T G : Forest) (s : Bits) :
    MaskedJoins.charge h A T G s =
      MaskedJoins.offset h A * (h ^ G.length * h⁻¹ ^ freeCuts A T G s) := by
  have e : BlockRenewal.cuts (MaskedJoins.gapsAt A T G) s = freeCuts A T G s := by
    rw [freeCuts,Finset.card_filter,BlockRenewal.cuts,tally]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold tick
    exact ite_same _ _ Iff.rfl
  rw [MaskedJoins.charge,e,mul_assoc]

theorem pull_map (v : Shape m → ℝ) (J : List (Shape m)) :
    (J.map (shapeEquiv hm ∅)).map (pull hm ∅ v) = J.map v := by
  rw [List.map_map]
  rfl

/-- A sum over two cases that exclude each other. -/
theorem vol_or {A : Type} {P Q R : A → Prop} {w : A → ℝ≥0∞} (h : ∀ a, R a ↔ P a ∨ Q a)
    (no : ∀ a, P a → ¬ Q a) : MaskedJoins.vol R w = MaskedJoins.vol P w + MaskedJoins.vol Q w := by
  rw [MaskedJoins.vol,MaskedJoins.vol,MaskedJoins.vol,← tsum_add]
  refine tsum_congr fun a ↦ ?_
  by_cases p : P a
  · rw [ite_eq_left ((h a).mpr (.inl p)),ite_eq_left p,ite_eq_right (no a p),add_zero]
  · by_cases q : Q a
    · rw [ite_eq_left ((h a).mpr (.inr q)),ite_eq_right p,ite_eq_left q,zero_add]
    · rw [ite_eq_right (mt (h a).mp (not_or.mpr ⟨p,q⟩)),ite_eq_right p,ite_eq_right q,zero_add]

theorem start_or (s : Bits) (R : Prop) :
    s ≠ [] ∧ R ↔ (s[0]? = some true ∧ R) ∨ (s[0]? = some false ∧ R) := by
  cases s with
  | nil => simp
  | cons b s => cases b <;> simp

/-- A sum over continuations is a sum of the library. -/
theorem sum_eq {h : ℝ} (hh : 0 < h) {v : Shape m → ℝ} (hv : 0 ≤ v) (A T S : Forest) (y : Bool)
    (Q : Bits → Prop) :
    ENNReal.ofReal (MaskedJoins.offset h A) * wordSum h v A T S y Q =
      MaskedJoins.total (pull hm ∅ v) fun J ↦ MaskedJoins.vol
        (fun s ↦ Q s ∧ MaskedJoins.Accept A T ((rd hm).row S J)
          (MaskedJoins.stops (B := lib hm) S J) y s)
        (MaskedJoins.bill h A T ((rd hm).row S J)) := by
  let P (a : List (Shape m) × Bits) := Continuation A T S a.1 y a.2 ∧ Q a.2
  let w (a : List (Shape m) × Bits) : ℝ≥0∞ :=
    ENNReal.ofReal (h ^ (S ++ word a.1).length * h⁻¹ ^ freeCuts A T (S ++ word a.1) a.2 * (a.1.map v).prod)
  have first : wordSum h v A T S y Q = MaskedJoins.vol P w := (MaskedJoins.vol_sub P w).symm
  have pos : 0 ≤ MaskedJoins.offset h A := MaskedJoins.ReadingMap.factor_nn hh A
  rw [first,MaskedJoins.vol,← ENNReal.tsum_mul_left,tsum_prod',MaskedJoins.total,
    ← (Equiv.listEquivOfEquiv (shapeEquiv hm ∅)).tsum_eq]
  refine tsum_congr fun J ↦ ?_
  change _ = BlockRenewal.pay (BlockRenewal.nn (pull hm ∅ v)) (J.map (shapeEquiv hm ∅)) *
    MaskedJoins.vol (fun s ↦ Q s ∧ MaskedJoins.Accept A T ((rd hm).row S (J.map (shapeEquiv hm ∅)))
      (MaskedJoins.stops (B := lib hm) S (J.map (shapeEquiv hm ∅))) y s)
      (MaskedJoins.bill h A T ((rd hm).row S (J.map (shapeEquiv hm ∅))))
  rw [MaskedJoins.vol,← ENNReal.tsum_mul_left]
  refine tsum_congr fun s ↦ ?_
  have iff : P (J,s) ↔ Q s ∧ MaskedJoins.Accept A T ((rd hm).row S (J.map (shapeEquiv hm ∅)))
      (MaskedJoins.stops (B := lib hm) S (J.map (shapeEquiv hm ∅))) y s :=
    and_comm.trans (and_congr_right fun _ ↦ accept_iff hm A T S J y s)
  by_cases ok : P (J,s)
  · rw [ite_eq_left ok,ite_eq_left (iff.mp ok),(pay_real (pull_nonneg hm ∅ hv) _).2,pull_map,
      MaskedJoins.bill,row_eq,charge_eq,← ENNReal.ofReal_mul pos,
      ← ENNReal.ofReal_mul (List.prod_nonneg (by
        intro x hx
        obtain ⟨I,_,rfl⟩ := List.mem_map.mp hx
        exact hv I))]
    congr 1
    ring
  · rw [ite_eq_right ok,ite_eq_right (mt iff.mpr ok),mul_zero,mul_zero]

/-! ## The columns of the library -/

section Columns
variable {h : ℝ} (hh : 0 < h) {v : Shape m → ℝ} (hv : 0 ≤ v)
include hh hv

theorem colZ_eq (F S : Forest) : colZ h v F S = (rd hm).z (pull hm ∅ v) h F S := by
  have e := sum_eq hm hh hv [] F S false (· ≠ [])
  rw [MaskedJoins.offset,ite_eq_left rfl,ENNReal.ofReal_one,one_mul] at e
  rw [colZ,e,MaskedJoins.ReadingMap.z,MaskedJoins.ReadingMap.Y,← MaskedJoins.total_add]
  congr 1
  funext J
  exact vol_or (fun s ↦ start_or s _) fun s a b ↦
    Bool.false_ne_true (Option.some.inj (a.1.symm.trans b.1)).symm

theorem colV_eq (T S : Forest) : colV h v T S = (rd hm).V (pull hm ∅ v) h T S := by
  have e := sum_eq hm hh hv [] T S false fun s ↦ S = [] → s = []
  rw [MaskedJoins.offset,ite_eq_left rfl,ENNReal.ofReal_one,one_mul] at e
  rw [colV,e]
  change _ = MaskedJoins.total _ ((rd hm).remnant h [] T S false)
  congr 1
  funext J
  refine MaskedJoins.vol_congr (fun s ↦ ?_) fun _ _ ↦ rfl
  rw [(rd hm).mask]
  exact and_comm.trans (and_congr_right fun _ ↦ ⟨fun a _ ↦ a,fun a ↦ a rfl⟩)

theorem colP_eq (a : Tree) (A T S : Forest) :
    colP h v (a :: A) T S = (rd hm).P (pull hm ∅ v) h (a :: A) T S := by
  have e := sum_eq hm hh hv (a :: A) T S true fun _ ↦ True
  rw [MaskedJoins.offset,ite_eq_right (List.cons_ne_nil a A)] at e
  rw [colP,e]
  change _ = MaskedJoins.total _ ((rd hm).remnant h (a :: A) T S true)
  congr 1
  funext J
  refine MaskedJoins.vol_congr (fun s ↦ ?_) fun _ _ ↦ rfl
  rw [(rd hm).mask]
  exact ⟨fun b ↦ ⟨b.2,fun n ↦ (List.cons_ne_nil a A n).elim⟩,fun b ↦ ⟨trivial,b.1⟩⟩

theorem colR_close (a : Tree) (A T S : Forest) :
    colR h v (a :: A) T S = MaskedJoins.total (pull hm ∅ v) ((rd hm).close h (a :: A) T S) := by
  have e := sum_eq hm hh hv (a :: A) T S false fun s ↦ s[0]? = some false
  rw [MaskedJoins.offset,ite_eq_right (List.cons_ne_nil a A)] at e
  rw [colR,ite_eq_right (List.cons_ne_nil a A),e]
  rfl

theorem colR_eq (A T S : Forest) : colR h v A T S = (rd hm).R (pull hm ∅ v) h A T S := by
  cases A with
  | nil =>
    rw [colR,ite_eq_left rfl]
    exact colV_eq hm hh hv T S
  | cons a A =>
    rw [colR_close hm hh hv,(rd hm).r_active]
    rfl

end Columns

/-! ## The first return -/

/-- For A ≠ ∅ the continuations of (A,T,S) that begin with |S|+1 letters Y exist only if all trees of S are single
vertices. Then they are the continuations of (A,T,∅) that begin with Y, after |S| letters Y. -/
theorem long_eq {h : ℝ} (hh : 0 < h) (a : Tree) (A T S : Forest) (J : List (BlockRenewal.Index (lib hm)))
    (y : Bool) :
    MaskedJoins.vol (fun s ↦ List.replicate (size S + 1) false <+: s ∧
        MaskedJoins.Accept (a :: A) T ((rd hm).row S J) (MaskedJoins.stops S J) y s)
      (MaskedJoins.bill h (a :: A) T ((rd hm).row S J)) =
      ENNReal.ofReal (MaskedJoins.ReadingMap.loop h (a :: A) S) * (rd hm).close h (a :: A) T [] J := by
  induction S generalizing y with
  | nil =>
    rw [MaskedJoins.ReadingMap.loop,ENNReal.ofReal_one,one_mul,MaskedJoins.ReadingMap.close,
      MaskedJoins.first_y_prev (p := false) y]
    refine MaskedJoins.vol_congr (fun s ↦ and_congr_left' ?_) fun _ _ ↦ rfl
    change [false] <+: s ↔ _
    cases s with
    | nil => simp
    | cons b s => simp [eq_comm]
  | cons x S ih =>
    obtain ⟨D,rfl⟩ := RoundedParents.children x
    have width : size (node D :: S) = size D + 1 + size S := by
      rw [size_cons]
      exact congrArg (· + size S) (MaskedJoins.half_node D)
    have row : (rd hm).row (node D :: S) J = MaskedJoins.node D :: (rd hm).row S J := rfl
    have child : MaskedJoins.children (node D) = D := MaskedJoins.children_node D
    rw [MaskedJoins.ReadingMap.loop,child,row]
    have ne : a :: A ≠ [] := List.cons_ne_nil a A
    by_cases empty : [] = D
    · subst D
      have sub := (rd hm).stops_sub (MaskedJoins.node [] :: S) J
      have pop := MaskedJoins.stops_pop (MaskedJoins.node []) S J
      let d := MaskedJoins.Segment.skip (a :: A) T
      have tail : d.tail = T := by
        change T.drop (0 - (a :: A).length) = T
        rw [Nat.zero_sub]
        rfl
      have cont (s : Bits) : MaskedJoins.Continue d.active d.tail ((rd hm).row S J)
          (MaskedJoins.stops S J) true s ↔
          MaskedJoins.Accept (a :: A) T ((rd hm).row S J) (MaskedJoins.stops S J) true s := by
        rw [tail]
        change MaskedJoins.Continue (a :: A) T ((rd hm).row S J) (MaskedJoins.stops S J) true s ↔ _
        rw [(rd hm).mask]
        exact and_iff_left fun n ↦ (ne n).elim
      have front (n : ℕ) (s : Bits) :
          List.replicate (n + 1) false <+: false :: s ↔ List.replicate n false <+: s := by
        rw [List.replicate_succ,List.cons_prefix_cons]
        exact and_iff_right rfl
      have num : size (node [] :: S) + 1 = size S + 1 + 1 := by
        rw [width,show size [] = 0 from rfl]
        omega
      rw [ite_eq_left rfl,MaskedJoins.ReadingMap.permit,
        ite_eq_right (fun n : a :: A = [] ∧ S = [] ↦ ne n.1),one_mul,MaskedJoins.offset,ite_eq_right ne,
        ENNReal.ofReal_mul hh.le,mul_assoc,← ih true,← MaskedJoins.vol_scale]
      rw [MaskedJoins.vol_map (P := fun s ↦ List.replicate (size S + 1) false <+: s ∧
        MaskedJoins.Accept (a :: A) T ((rd hm).row S J) (MaskedJoins.stops S J) true s)
        (List.cons false) _ ?_ ?_ ?_]
      · refine MaskedJoins.vol_congr (fun _ ↦ Iff.rfl) fun s _ ↦ ?_
        have price := d.price hh.ne' ((rd hm).row S J) s
        rw [tail] at price
        change MaskedJoins.charge h (a :: A) T (MaskedJoins.node [] :: (rd hm).row S J) (false :: s) =
          MaskedJoins.offset h (a :: A) * MaskedJoins.charge h (a :: A) T ((rd hm).row S J) s at price
        rw [MaskedJoins.offset,ite_eq_right ne] at price
        rw [MaskedJoins.bill,price,ENNReal.ofReal_mul hh.le,MaskedJoins.bill]
      · rintro s ⟨long,acc⟩
        refine ⟨by rw [num]; exact (front _ s).mpr long,?_⟩
        exact (d.assemble sub pop ((cont s).mpr acc) y).2
      · exact fun _ _ _ _ e ↦ (List.cons.inj e).2
      · rintro s ⟨long,acc⟩
        rw [num] at long
        cases s with
        | nil => simp at long
        | cons b s =>
          obtain rfl : b = false := by
            rw [List.replicate_succ,List.cons_prefix_cons] at long
            exact long.1.symm
          obtain ⟨r,u,c,w,z⟩ := MaskedJoins.Segment.decompose sub pop rfl acc
          have same := MaskedJoins.Segment.unique (d := r) (r := d) (v := u) (s := s) c w
          obtain ⟨rfl,rfl⟩ := same
          exact ⟨u,⟨(front _ u).mp long,(cont u).mp z⟩,rfl⟩
    · rw [ite_eq_right empty,ENNReal.ofReal_zero,zero_mul]
      refine MaskedJoins.vol_empty ?_
      rintro s ⟨long,acc⟩
      have pos : size D ≠ 0 := fun z ↦ empty (size_zero z).symm
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero pos
      obtain ⟨t,rfl⟩ := long
      have marks := acc.1.2.2
      rw [MaskedJoins.YRequired,MaskedJoins.half_node,Nat.add_sub_cancel,hn,width,hn,
        show n + 1 + 1 + size S + 1 = n + size S + 1 + 1 + 1 by omega,List.replicate_succ,
        List.replicate_succ,List.replicate_succ (n := n)] at marks
      exact Bool.false_ne_true (List.cons.inj marks.1).1

theorem colRo_eq {h : ℝ} (hh : 0 < h) (up : h ≤ 1) {v : Shape m → ℝ} (hv : 0 ≤ v) (hu : U v < 1)
    (a : Tree) (A T S : Forest) :
    colRo h v (a :: A) T S =
      MaskedJoins.total (pull hm ∅ v) ((rd hm).peel h (a :: A) T S) := by
  have : Finite (BlockRenewal.Index (lib hm)) := index_finite hm ∅
  have inside : MaskedJoins.Inside (pull hm ∅ v) :=
    ⟨pull_nonneg hm ∅ hv,(u_eq hm ∅ v).symm.trans_lt hu⟩
  have ne : a :: A ≠ [] := List.cons_ne_nil a A
  have e := sum_eq hm hh hv (a :: A) T S false fun s ↦
    s[0]? = some false ∧ ¬ List.replicate (size S + 1) false <+: s
  rw [MaskedJoins.offset,ite_eq_right ne] at e
  rw [colRo,e]
  let c := ENNReal.ofReal (MaskedJoins.ReadingMap.loop h (a :: A) S) *
    MaskedJoins.total (pull hm ∅ v) ((rd hm).close h (a :: A) T [])
  have finite : c ≠ ∞ := by
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    have f := ((rd hm).finite_columns (pull hm ∅ v) ⟨hh,up⟩ inside (a :: A) T []).1
    rwa [(rd hm).r_active] at f
  have one : MaskedJoins.total (pull hm ∅ v) ((rd hm).close h (a :: A) T S) =
      MaskedJoins.total (pull hm ∅ v) ((rd hm).peel h (a :: A) T S) + c := by
    rw [funext ((rd hm).eliminate hh (a :: A) T S),MaskedJoins.total_add,MaskedJoins.total_scale]
  have two : MaskedJoins.total (pull hm ∅ v) ((rd hm).close h (a :: A) T S) =
      MaskedJoins.total (pull hm ∅ v) (fun J ↦ MaskedJoins.vol
        (fun s ↦ (s[0]? = some false ∧ ¬ List.replicate (size S + 1) false <+: s) ∧
          MaskedJoins.Accept (a :: A) T ((rd hm).row S J) (MaskedJoins.stops (B := lib hm) S J) false s)
        (MaskedJoins.bill h (a :: A) T ((rd hm).row S J))) + c := by
    change _ = _ + ENNReal.ofReal (MaskedJoins.ReadingMap.loop h (a :: A) S) *
      MaskedJoins.total (pull hm ∅ v) ((rd hm).close h (a :: A) T [])
    rw [← MaskedJoins.total_scale,← MaskedJoins.total_add]
    congr 1
    funext J
    rw [← long_eq hm hh a A T S J false]
    have start (s : Bits) : List.replicate (size S + 1) false <+: s → s[0]? = some false := by
      rintro ⟨t,rfl⟩
      rw [List.replicate_succ]
      rfl
    refine vol_or (fun s ↦ ?_) fun s a b ↦ a.1.2 b.1
    constructor
    · rintro ⟨x,y⟩
      by_cases l : List.replicate (size S + 1) false <+: s
      · exact .inr ⟨l,y⟩
      · exact .inl ⟨⟨x,l⟩,y⟩
    · rintro (⟨⟨x,_⟩,y⟩ | ⟨l,y⟩)
      · exact ⟨x,y⟩
      · exact ⟨start s l,y⟩
  exact (ENNReal.add_left_inj finite).mp (two.symm.trans one)

/-! ## The operators -/

theorem kept_iff {E : Forest} {e : ℕ} {b : Bits} :
    Kept E e b ↔ b.length = size E ∧ MaskedJoins.Required E e b := by
  induction E generalizing e b with
  | nil =>
    exact ⟨fun k ↦ ⟨k.len,trivial⟩,fun k ↦ ⟨k.1,fun i hi ↦ (Nat.not_lt_zero i hi).elim,
      fun j _ hj ↦ (Nat.not_lt_zero j hj).elim⟩⟩
  | cons x E ih =>
    have pos := (tree_counts x).2.2
    rw [MaskedJoins.Required]
    constructor
    · intro k
      have len := k.len
      rw [size_cons] at len
      refine ⟨k.len,?_,(ih.mp ⟨?_,?_,?_⟩).2⟩
      · intro i hi ok
        rcases Nat.eq_zero_or_pos i with rfl | pi
        · exact k.first 0 (ok.resolve_left (Nat.lt_irrefl 0)) (Nat.succ_pos _)
        · refine k.inner i (by rw [size_cons]; omega) fun cut ↦ ?_
          obtain ⟨n,hn,_⟩ := (boundary_cons x E pi).mp cut
          omega
      · rw [List.length_drop]
        omega
      · intro i hi nb
        rw [List.getElem?_drop]
        exact k.inner _ (by rw [size_cons]; omega) (mt (MaskedJoins.boundary_after x E i).mp nb)
      · intro j hj lj
        have h := k.first (j + 1) (by omega) (Nat.succ_lt_succ lj)
        rw [List.take_succ_cons,size_cons] at h
        rw [List.getElem?_drop]
        exact h
    · rintro ⟨len,h,t⟩
      have len' := len
      rw [size_cons] at len'
      have k := ih.mpr ⟨show (b.drop (half x)).length = size E by rw [List.length_drop]; omega,t⟩
      refine ⟨len,?_,?_⟩
      · intro i hi nb
        by_cases lt : i < half x
        · refine h i lt (.inl (Nat.pos_of_ne_zero ?_))
          rintro rfl
          exact nb (boundary_zero _)
        · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt lt)
          rw [size_cons] at hi
          have a := k.inner n (by omega) (mt (MaskedJoins.boundary_after x E n).mpr nb)
          rwa [List.getElem?_drop] at a
      · intro j hj lj
        cases j with
        | zero => exact h 0 pos (.inr hj)
        | succ j =>
          have a := k.first j (by omega) (Nat.lt_of_succ_lt_succ lj)
          rw [List.getElem?_drop] at a
          rw [List.take_succ_cons,size_cons]
          exact a

/-- The operator M_D is a transition of the library. -/
theorem opM_eq (v : Shape m → ℝ) (D : Forest) (f : Forest → ℝ≥0∞) (S : Forest) :
    MaskedJoins.act ((rd hm).transition (pull hm ∅ v) D) f S = opM v D f S := by
  cases S with
  | nil =>
    rw [(rd hm).start,← (shapeEquiv hm ∅).tsum_eq,tsum_fintype]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change BlockRenewal.nn (pull hm ∅ v) (shapeEquiv hm ∅ J) *
      MaskedJoins.ReadingMap.consume D f ((rd hm).forest J.val) = _
    rw [forest_id]
    obtain ⟨I,ne,small⟩ := J
    cases I with
    | nil => exact (ne rfl).elim
    | cons a I =>
      obtain ⟨E,rfl⟩ := RoundedParents.children a
      have child : MaskedJoins.children (node E) = E := MaskedJoins.children_node E
      rw [MaskedJoins.ReadingMap.consume,child]
      change _ = if some (node E) = some (node D) then _ else 0
      by_cases e : D = E
      · subst E
        rw [ite_eq_left rfl,ite_eq_left rfl]
        rfl
      · rw [ite_eq_right e,ite_eq_right (fun h ↦ e (node_inj (Option.some.inj h)).symm),mul_zero]
  | cons a S =>
    obtain ⟨E,rfl⟩ := RoundedParents.children a
    refine ((rd hm).pop (pull hm ∅ v) D E f S).trans ?_
    change _ = if node E = node D then f S else 0
    by_cases e : D = E
    · subst E
      rw [ite_eq_left rfl,ite_eq_left rfl]
    · rw [ite_eq_right e,ite_eq_right (fun h ↦ e (node_inj h).symm)]

/-- The operator C(E,e) is a matrix of the library. -/
theorem opC_eq (v : Shape m → ℝ) (E : Forest) (e : ℕ) (f : Forest → ℝ≥0∞) (S : Forest) :
    MaskedJoins.act ((rd hm).matrixC (pull hm ∅ v) E e) f S = opC v E e f S := by
  have test (b : Bits) (D : Forest) : MaskedJoins.Eligible E e b D ↔
      Kept E e b ∧ size D = b.count true ∧ Legal E D (MaskedJoins.spell b) := by
    rw [kept_iff,MaskedJoins.eligible_iff]
    constructor
    · rintro ⟨r,l⟩
      have a := MaskedJoins.eligible_iff.mpr ⟨r,l⟩
      exact ⟨⟨a.1,r⟩,a.2.1.symm,l⟩
    · rintro ⟨⟨_,r⟩,_,l⟩
      exact ⟨r,l⟩
  let g : MaskedJoins.Choices E e ≃ {q : Bits × Forest // Kept E e q.1 ∧ size q.2 = q.1.count true ∧
      Legal E q.2 (MaskedJoins.spell q.1)} :=
    { toFun := fun d ↦ ⟨(d.1.val,d.2.val),(test _ _).mp d.2.property⟩
      invFun := fun q ↦ ⟨⟨q.val.1,q.property.1.len⟩,⟨q.val.2,(test _ _).mpr q.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [(rd hm).c_action,opC,← g.tsum_eq]
  exact tsum_congr fun d ↦ opM_eq hm v d.2.val f S

/-- Λ(v) is the discount of the library. -/
theorem lam_eq (h : ℝ) (v : Shape m → ℝ) : MaskedJoins.discount h (pull hm ∅ v) = Lam h v := by
  have e : ∑' j : Fin m, v (dots j) * h ^ (j.val + 1) = ∑ j : Fin m, v (dots j) * h ^ (j.val + 1) :=
    tsum_fintype _
  exact e.trans (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)

/-- The expression that belongs to a formula of the library. -/
def translate : MaskedJoins.Formula (lib hm) → Expression m
  | .lit x ok => .const x ok
  | .input i => .var ((shapeEquiv hm ∅).symm i)
  | .add a b => .add (translate a) (translate b)
  | .mul a b => .mul (translate a) (translate b)
  | .factor => .inverse

theorem translate_eval (h : ℝ) (v : Shape m → ℝ) (e : MaskedJoins.Formula (lib hm)) :
    (translate hm e).eval h v = e.eval h (pull hm ∅ v) := by
  induction e with
  | lit _ _ => rfl
  | input _ => rfl
  | add a b x y => rw [translate,Expression.eval,x,y,MaskedJoins.Formula.eval]
  | mul a b x y => rw [translate,Expression.eval,x,y,MaskedJoins.Formula.eval]
  | factor => rw [translate,Expression.eval,MaskedJoins.Formula.eval,lam_eq]

end
end PaperLower
