module

public import Growth1324.Lower.Finite.Walks.TreeWalk

/-! # Kept floor rows and their shared index

A site keeps a floor row for the empty label and for every label that a nonempty label promotes to. The rows
stand in the order of the labels, five numbers for each. Which labels these are does not depend on the site.
One index gives for every label either nothing or the number of its row.

`KeptIndex.Law` says that the index is exactly this set, that the numbers follow the order of the labels
without gap or repetition, and how many there are. Two walks over the labels prove it. A third walk proves
that the promotion pointers of a label list are the map `promote`.

Nothing is assumed about the rows themselves. `FloorLaw` is tested on the table that is read. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Finset Forest Checker Checker.Direct

/-- `drop` is the promotion on places. `slot` is zero, or one more than the number of a row. -/
structure KeptIndex where
  size : ℕ
  drop : ℕ → ℕ
  slot : ℕ → ℕ

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

namespace KeptIndex
variable (t : KeptIndex)

/-- The empty label, or the promotion of a nonempty one. -/
def Target (i : ℕ) : Prop := i = 0 ∨ ∃ j, 0 < j ∧ j < t.size ∧ t.drop j = i

def kept (i : ℕ) : Bool := Nat.blt 0 (t.slot i)

/-- The number of rows before the place `i`. -/
def rank (i : ℕ) : ℕ := (List.range i).countP t.kept

/-- The places that have a row, in the order of the labels. -/
def targets : List ℕ := (List.range t.size).filter t.kept

/-- The index has exactly the wanted rows, numbered in the order of the labels, `n` of them. -/
structure Law (n : ℕ) : Prop where
  inside : ∀ j, 0 < j → j < t.size → t.drop j < t.size
  exact : ∀ i < t.size, t.slot i ≠ 0 ↔ t.Target i
  order : ∀ i < t.size, t.slot i ≠ 0 → t.slot i = t.rank i+1
  total : t.rank t.size = n

variable {t} {n : ℕ}

theorem kept_iff {i : ℕ} : t.kept i = true ↔ t.slot i ≠ 0 := by
  rw [kept,Nat.blt_eq,Nat.pos_iff_ne_zero]

theorem rank_succ (i : ℕ) : t.rank (i+1) = t.rank i+bif t.kept i then 1 else 0 := by
  cases h : t.kept i <;> simp [rank,List.range_succ,List.countP_append,h]

/-! ## What the law gives -/

namespace Law

/-- The total number of rows. -/
theorem length (h : t.Law n) : t.targets.length = n := by
  rw [targets,← List.countP_eq_length_filter]
  exact h.total

theorem mem (h : t.Law n) {i : ℕ} : i ∈ t.targets ↔ i < t.size ∧ t.Target i := by
  rw [targets,List.mem_filter,List.mem_range,kept_iff]
  exact and_congr_right fun hi ↦ h.exact i hi

end Law

/-- Each place occurs once and the order is that of the labels. -/
theorem targets_sorted : t.targets.Pairwise (· < ·) := List.pairwise_lt_range.filter _

private theorem filter_get (p : ℕ → Bool) {i m : ℕ} (h : i < m) (hp : p i = true) :
    ((List.range m).filter p)[(List.range i).countP p]? = some i := by
  obtain ⟨k,rfl⟩ : ∃ k, m = i+1+k := ⟨m-(i+1),by omega⟩
  rw [List.range_add,List.filter_append,List.range_succ,List.filter_append,List.append_assoc,
    List.getElem?_append_right (by rw [List.countP_eq_length_filter]),List.countP_eq_length_filter,
    Nat.sub_self]
  simp [hp]

namespace Law

/-- The number that the index gives for a place is the position of that place among the rows. -/
theorem position (h : t.Law n) {i : ℕ} (hi : i < t.size) (ht : t.slot i ≠ 0) :
    t.targets[t.slot i-1]? = some i := by
  rw [h.order i hi ht,Nat.add_sub_cancel]
  exact filter_get _ hi (kept_iff.mpr ht)

/-- Every row belongs to a label. -/
theorem used (h : t.Law n) {k : ℕ} (hk : k < n) : ∃ i < t.size, t.Target i ∧ t.slot i = k+1 := by
  rw [← h.length] at hk
  obtain ⟨hi,ht⟩ := h.mem.mp (List.getElem_mem hk)
  have ne := (h.exact _ hi).mpr ht
  have e := h.position hi ne
  rw [← List.getElem?_eq_getElem hk] at e
  have nodup : t.targets.Nodup := targets_sorted.imp fun l ↦ l.ne
  obtain ⟨_,eq⟩ := List.getElem?_eq_some_iff.mp (e.trans (List.getElem?_eq_getElem hk))
  have same := nodup.getElem_inj_iff.mp eq
  exact ⟨_,hi,ht,by omega⟩

/-- Two labels never share a row. -/
theorem apart (h : t.Law n) {i j : ℕ} (hi : i < t.size) (hj : j < t.size) (ht : t.slot i ≠ 0)
    (e : t.slot i = t.slot j) : i = j :=
  Option.some.inj ((h.position hi ht).symm.trans (e ▸ h.position hj (e ▸ ht)))

end Law

/-! ## Reading five numbers for each row -/

private theorem flat_get {l : List ℕ} {full : ℕ → List ℤ} (five : ∀ i ∈ l, (full i).length = 5) {k i : ℕ}
    (hk : l[k]? = some i) {d : ℕ} (hd : d < 5) : (l.flatMap full)[5*k+d]? = (full i)[d]? := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    have len := five a List.mem_cons_self
    rw [List.flatMap_cons]
    cases k with
    | zero =>
      rw [List.getElem?_cons_zero,Option.some.injEq] at hk
      subst hk
      rw [List.getElem?_append_left (by omega),Nat.mul_zero,Nat.zero_add]
    | succ k =>
      rw [List.getElem?_cons_succ] at hk
      rw [List.getElem?_append_right (by omega),show 5*(k+1)+d-(full a).length = 5*k+d by omega]
      exact ih (fun i hi ↦ five i (List.mem_cons_of_mem _ hi)) hk

variable {full : ℕ → List ℤ} {place : Forest → Option ℕ} {word : ℕ → ℤ} {f : Forest}

/-- Five times the number of rows is the length of the column. -/
theorem Law.words (h : t.Law n) (five : ∀ i < t.size, (full i).length = 5) :
    (t.targets.flatMap full).length = 5*n := by
  have aux (l : List ℕ) (all : ∀ i ∈ l, (full i).length = 5) : (l.flatMap full).length = 5*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,all a List.mem_cons_self,List.length_cons,
        ih fun i hi ↦ all i (List.mem_cons_of_mem _ hi)]
      omega
  rw [aux _ fun i hi ↦ five i (h.mem.mp hi).1,h.length]

/-- The row of a label, or nothing. `place` finds a label in the list and `word` reads the column. -/
def rowAt (t : KeptIndex) (place : Forest → Option ℕ) (word : ℕ → ℤ) (f : Forest) : Option (ℕ → ℤ) :=
  match place f with
  | none => none
  | some i => match t.slot i with
    | 0 => none
    | k+1 => some fun d ↦ word (5*k+d)

/-- **The right row.** The column holds the rows of `full` at the wanted labels, in the order of the labels.
For a target found at the specified place, the reader gives the five entries of its row. -/
theorem Law.reads (h : t.Law n) (five : ∀ i < t.size, (full i).length = 5)
    (column : ∀ j x, (t.targets.flatMap full)[j]? = some x → word j = x) {i : ℕ} (hi : i < t.size)
    (hp : place f = some i) (ht : t.Target i) :
    ∃ r, t.rowAt place word f = some r ∧ ∀ d < 5, (full i)[d]? = some (r d) := by
  have ne := (h.exact i hi).mpr ht
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ne
  refine ⟨fun d ↦ word (5*k+d),by simp only [rowAt,hp,hk],fun d hd ↦ ?_⟩
  have pos := h.position hi ne
  rw [hk,Nat.succ_sub_one] at pos
  have g := flat_get (fun i hi ↦ five i (h.mem.mp hi).1) pos hd
  have e := List.getElem?_eq_getElem (l := full i) (show d < (full i).length by rw [five i hi]; exact hd)
  rw [e] at g ⊢
  exact congrArg some (column _ _ g).symm

/-- Any other label has no row, so that its own smaller slack is used. -/
theorem Law.silent (h : t.Law n) {i : ℕ} (hi : i < t.size) (hp : place f = some i) (ht : ¬t.Target i) :
    t.rowAt place word f = none := by
  have z : t.slot i = 0 := not_not.mp fun ne ↦ ht ((h.exact i hi).mp ne)
  simp only [rowAt,hp,z]

/-- The floors of a site from its two columns of slacks and its column of kept rows. -/
def floors (t : KeptIndex) (C : ChainTable) (R : RateTable) (s : Bool → Forest → ℤ)
    (place : Forest → Option ℕ) (word : ℕ → ℤ) : FloorTable :=
  floorsBy C R s word (t.rowAt place word)

/-- The first row is the empty label's. Both of its slacks and its floor are that row. -/
theorem floors_empty (C : ChainTable) (R : RateTable) (s : Bool → Forest → ℤ) (b : Bool) (d : ℕ) :
    (t.floors C R s place word).slack b .nil d = word d ∧ (t.floors C R s place word).lower .nil d = word d :=
  ⟨rfl,rfl⟩

/-- Exactly `n` words of 64 bits, the last one not zero. -/
def lengthOk (x n : ℕ) : Bool := Nat.ble (2^(64*(n-1))) x && Nat.blt x (2^(64*n))

/-! ## Two walks over the labels -/

/-- The first walk counts rows. Except at place zero, `first k` witnesses a promotion to the place of row `k`. -/
def scan (t : KeptIndex) (first : ℕ → ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, k => some k
  | m+1, i, k => match t.slot i with
    | 0 => Matched.force (i+1) fun i ↦ scan t first m i k
    | s+1 =>
      bif Nat.beq s k && (Nat.beq i 0 || (Nat.blt 0 (first k) && Nat.blt (first k) t.size &&
        Nat.beq (t.drop (first k)) i))
      then Matched.force (i+1) fun i ↦ Matched.force (k+1) fun k ↦ scan t first m i k
      else none

/-- The second walk finds a row for the promotion of every nonempty label. -/
def cover (t : KeptIndex) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, i => (Nat.beq i 0 || Matched.force (t.drop i) fun d ↦ Nat.blt d t.size && Nat.blt 0 (t.slot d)) &&
      Matched.force (i+1) fun i ↦ cover t m i

/-- Walks can be made in pieces. -/
theorem scan_trans {first : ℕ → ℕ} {a b i k k' k'' : ℕ} (h : t.scan first a i k = some k')
    (u : t.scan first b (i+a) k' = some k'') : t.scan first (a+b) i k = some k'' := by
  induction a generalizing i k with
  | zero =>
    rw [scan,Option.some.injEq] at h
    rwa [Nat.zero_add,h]
  | succ a ih =>
    rw [show i+(a+1) = i+1+a by omega] at u
    rw [show a+1+b = a+b+1 by omega]
    rw [scan] at h ⊢
    split at h
    · rw [force_eq] at h ⊢
      exact ih h u
    rw [Bool.cond_eq_ite] at h ⊢
    split at h
    · rename_i c
      rw [ite_eq_left c]
      simp only [force_eq] at h ⊢
      exact ih h u
    contradiction

theorem cover_trans {a b i : ℕ} (h : t.cover a i = true) (u : t.cover b (i+a) = true) :
    t.cover (a+b) i = true := by
  induction a generalizing i with
  | zero => rwa [Nat.zero_add]
  | succ a ih =>
    rw [show i+(a+1) = i+1+a by omega] at u
    rw [show a+1+b = a+b+1 by omega]
    rw [cover,Bool.and_eq_true,force_eq] at h ⊢
    exact ⟨h.1,ih h.2 u⟩

private theorem scan_sound {first : ℕ → ℕ} {m i k k' : ℕ} (h : t.scan first m i k = some k')
    (hk : k = t.rank i) : k' = t.rank (i+m) ∧
      ∀ j, i ≤ j → j < i+m → t.slot j ≠ 0 → t.slot j = t.rank j+1 ∧ t.Target j := by
  induction m generalizing i k with
  | zero =>
    rw [scan,Option.some.injEq] at h
    exact ⟨h ▸ hk,fun j a b ↦ by omega⟩
  | succ m ih =>
    rw [scan] at h
    split at h
    · rename_i z
      rw [force_eq] at h
      have none : t.kept i = false := Bool.eq_false_iff.mpr fun e ↦ kept_iff.mp e z
      obtain ⟨e,all⟩ := ih h (by rw [rank_succ,none,hk]; rfl)
      refine ⟨by rw [e,show i+1+m = i+(m+1) by omega],fun j a b ne ↦ ?_⟩
      rcases a.eq_or_lt with rfl|lt
      · exact absurd z ne
      exact all j lt (by omega) ne
    rename_i s hs
    rw [Bool.cond_eq_ite] at h
    split at h
    · rename_i c
      simp only [force_eq] at h
      simp only [Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at c
      have one : t.kept i = true := kept_iff.mpr (by omega)
      obtain ⟨e,all⟩ := ih h (by rw [rank_succ,one,hk]; rfl)
      refine ⟨by rw [e,show i+1+m = i+(m+1) by omega],fun j a b ne ↦ ?_⟩
      rcases a.eq_or_lt with rfl|lt
      · exact ⟨by omega,c.2.imp id fun w ↦ ⟨_,w.1.1,w.1.2,w.2⟩⟩
      exact all j lt (by omega) ne
    contradiction

private theorem cover_sound {m i : ℕ} (h : t.cover m i = true) :
    ∀ j, i ≤ j → j < i+m → 0 < j → t.drop j < t.size ∧ t.slot (t.drop j) ≠ 0 := by
  induction m generalizing i with
  | zero => intro j a b; omega
  | succ m ih =>
    simp only [cover,force_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,Nat.blt_eq] at h
    intro j a b pos
    rcases a.eq_or_lt with rfl|lt
    · obtain ⟨x,y⟩ := h.1.resolve_left pos.ne'
      exact ⟨x,y.ne'⟩
    exact ih h.2 j lt (by omega) pos

/-- **The certificate.** Two walks and the row of the empty label give the law. -/
theorem law_of {first : ℕ → ℕ} (count : t.scan first t.size 0 0 = some n) (all : t.cover t.size 0 = true)
    (zero : t.slot 0 ≠ 0) : t.Law n := by
  obtain ⟨total,rows⟩ := scan_sound count rfl
  have down := cover_sound all
  rw [Nat.zero_add] at total rows down
  refine ⟨fun j pos lt ↦ (down j (Nat.zero_le _) lt pos).1,
    fun i hi ↦ ⟨fun ne ↦ (rows i (Nat.zero_le _) hi ne).2,?_⟩,
    fun i hi ne ↦ (rows i (Nat.zero_le _) hi ne).1,total.symm⟩
  rintro (rfl|⟨j,pos,lt,rfl⟩)
  · exact zero
  exact (down j (Nat.zero_le _) lt pos).2

/-! ## Promotion pointers

A list of labels stores each label by the place `left` of the forest without its last root and the place
`kids` of that root's children. -/

/-- The pointer to the promotion agrees with the two others. -/
def linkOk (t : KeptIndex) (left kids : ℕ → ℕ) (i : ℕ) : Bool :=
  Matched.force (left i) fun p ↦ Matched.force (t.drop i) fun d ↦ Nat.blt p i &&
    bif Nat.beq p 0 then Nat.beq d (kids i) else Nat.blt 0 d && Nat.blt d t.size &&
      Nat.beq (left d) (t.drop p) && Nat.beq (kids d) (kids i)

def links (t : KeptIndex) (left kids : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | m+1, i => (Nat.beq i 0 || t.linkOk left kids i) && Matched.force (i+1) fun i ↦ links t left kids m i

theorem links_trans {left kids : ℕ → ℕ} {a b i : ℕ} (h : t.links left kids a i = true)
    (u : t.links left kids b (i+a) = true) : t.links left kids (a+b) i = true := by
  induction a generalizing i with
  | zero => rwa [Nat.zero_add]
  | succ a ih =>
    rw [show i+(a+1) = i+1+a by omega] at u
    rw [show a+1+b = a+b+1 by omega]
    rw [links,Bool.and_eq_true,force_eq] at h ⊢
    exact ⟨h.1,ih h.2 u⟩

private theorem links_sound {left kids : ℕ → ℕ} {m i : ℕ} (h : t.links left kids m i = true) :
    ∀ j, i ≤ j → j < i+m → 0 < j → t.linkOk left kids j = true := by
  induction m generalizing i with
  | zero => intro j a b; omega
  | succ m ih =>
    simp only [links,force_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq] at h
    intro j a b pos
    rcases a.eq_or_lt with rfl|lt
    · exact h.1.resolve_left pos.ne'
    exact ih h.2 j lt (by omega) pos

private theorem promote_join {p : Forest} (h : p ≠ .nil) (q : Forest) :
    promote (p.join q) = (promote p).join q := by
  cases p with
  | nil => contradiction
  | node c f => exact (join_assoc c f q).symm

/-- **The pointer is the promotion** at each positive place below the size, given the stored form and successful link checks. -/
theorem promote_drop {left kids : ℕ → ℕ} {label : ℕ → Forest} (zero : label 0 = .nil)
    (step : ∀ i, 0 < i → i < t.size → label i = (label (left i)).join (.node (label (kids i)) .nil))
    (ok : t.links left kids t.size 0 = true) {i : ℕ} (pos : 0 < i) (hi : i < t.size) :
    promote (label i) = label (t.drop i) := by
  have good := links_sound ok
  rw [Nat.zero_add] at good
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have g := good i (Nat.zero_le _) hi pos
    simp only [linkOk,force_eq,Bool.and_eq_true,Nat.blt_eq] at g
    obtain ⟨lt,g⟩ := g
    rw [step i pos hi]
    by_cases p : left i = 0
    · rw [show Nat.beq (left i) 0 = true from Nat.beq_eq.mpr p,Bool.cond_true,Nat.beq_eq] at g
      rw [p,zero,g]
      exact join_nil _
    rw [show Nat.beq (left i) 0 = false from Bool.eq_false_iff.mpr fun e ↦ p (Nat.beq_eq.mp e),
      Bool.cond_false] at g
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at g
    obtain ⟨⟨⟨low,high⟩,a⟩,b⟩ := g
    have before := Nat.pos_of_ne_zero p
    have ne : label (left i) ≠ .nil := by
      rw [step _ before (lt.trans hi)]
      cases label (left (left i)) <;> simp [join]
    rw [promote_join ne,ih _ lt before (lt.trans hi),step _ low high,a,b]

/-- For distinct labels with correct promotion pointers, rows occur at place zero and at promotions from positive places. -/
theorem Law.image (h : t.Law n) {label : ℕ → Forest}
    (apart : ∀ i < t.size, ∀ j < t.size, label i = label j → i = j)
    (down : ∀ j, 0 < j → j < t.size → promote (label j) = label (t.drop j)) {i : ℕ} (hi : i < t.size) :
    t.slot i ≠ 0 ↔ i = 0 ∨ ∃ j, 0 < j ∧ j < t.size ∧ promote (label j) = label i := by
  rw [h.exact i hi]
  refine or_congr_right (exists_congr fun j ↦ and_congr_right fun pos ↦ and_congr_right fun lt ↦ ?_)
  rw [down j pos lt]
  exact ⟨congrArg label,apart _ (h.inside j pos lt) _ hi⟩

end KeptIndex

/-! ## The place of a label -/

/-- Bisection on the keys of the label codes, with both guards of `PickTable`. -/
def placeBy (names : PickTable ℕ) (codes : Forest → Code) (f : Forest) : Option ℕ := names.find (codes f)

/-- Labels in increasing key order are found at their own places. The order by length and then by digits is
increasing. -/
theorem placeBy_label {names : PickTable ℕ} {codes : Forest → Code} {label : ℕ → Forest}
    (up : ∀ i, i+1 < names.size → names.key i < names.key (i+1)) (deep : names.size ≤ 2^names.depth)
    (same : ∀ i < names.size, names.val i = i)
    (key : ∀ i < names.size, codeKey (codes (label i)) = some (names.key i)) {i : ℕ} (hi : i < names.size) :
    placeBy names codes (label i) = some i := by
  have at' : names.place (names.key i) = i := PickTable.seek_eq up hi _ _ (Nat.zero_le _) (by omega)
  have hit : names.hits (names.key i) = true := names.hits_iff.mpr (by rw [at']; exact ⟨hi,rfl⟩)
  simp only [placeBy,PickTable.find,key i hi,hit,at',same i hi,Bool.cond_true]

/-- Nothing else is found: a code with a place has the key that stands there. -/
theorem placeBy_only {names : PickTable ℕ} {codes : Forest → Code} {f : Forest} {i : ℕ}
    (same : ∀ i < names.size, names.val i = i) (h : placeBy names codes f = some i) :
    i < names.size ∧ codeKey (codes f) = some (names.key i) := by
  unfold placeBy PickTable.find at h
  cases e : codeKey (codes f) with
  | none => simp [e] at h
  | some x =>
    cases c : names.hits x with
    | false => simp [e,c] at h
    | true =>
      obtain ⟨lt,eq⟩ := names.hits_iff.mp c
      simp only [e,c,Bool.cond_true,Option.some.injEq] at h
      rw [same _ lt] at h
      subst h
      exact ⟨lt,congrArg some eq.symm⟩

end Domino.Motif.Bind.Rule
