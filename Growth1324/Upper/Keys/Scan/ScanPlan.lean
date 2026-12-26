import Growth1324.Upper.Keys.Scan.RankMemo

/-! The complete scan plan of the key check (`Graph.Binding.check`), from `rank` and `unrank`.

A rank is either bare (empty stack) or one of the eight consecutive ranks of a
unique octet. `canon` lists the runs of bare ranks and octets in rank order. Its
length, coverage and counts are theorems about the numbering. No store, supplied
list or accepted table is assumed. For these counts `canon_ones`, `unit_count` and `marked_count`
evaluate numerals. -/
namespace Graph.Binding.KeyPack.Tile
open Word22

variable {S : Store} {a b c d i j k l limit m n o r s : Nat}

/-! ### One rank -/

def Bare (i : Nat) : Prop := (unrank i).saved = []

/-- The nearest reserve, or zero for an empty stack. -/
def digit (i : Nat) : Nat :=
  match (unrank i).saved with
  | [] => 0
  | (_,r)::_ => r

theorem digit_bare (h : Bare i) : digit i = 0 := by
  unfold Bare at h
  simp only [digit,h]

theorem digit_head (h : Head a) : digit a = 0 := by
  obtain ⟨l,x,y,st,e⟩ := h
  simp only [digit,e]

theorem bare_not_head (h : Bare a) : ¬ Head a := by
  rintro ⟨l,x,y,st,e⟩
  simp [Bare,e] at h

theorem head_of {y : Forest} {st : Stack} (e : (unrank a).saved = (y,0)::st) : Head a := by
  obtain ⟨t,h⟩ : ∃ t, unrank a = t := ⟨_,rfl⟩
  rw [h] at e
  rcases t with ⟨l,x,st'⟩
  change st' = (y,0)::st at e
  subst e
  exact ⟨l,x,y,st,h⟩

/-- The eight ranks starting at a head vary only in the nearest reserve. -/
theorem octet_keys (ha : a < 520198) (h : Head a) (hr : r < 8) :
    ∃ l x y st, unrank a = ⟨l,x,(y,0)::st⟩ ∧ unrank (a+r) = ⟨l,x,(y,r)::st⟩ ∧
      a+r < 520198 := by
  obtain ⟨l,x,y,st,e⟩ := h
  obtain ⟨hk,eq⟩ := rank_unrank ha
  rw [e] at hk eq
  have v : Valid ⟨l,x,(y,r)::st⟩ := (vary_digit hk ⟨r,hr⟩).1
  have er : rank ⟨l,x,(y,r)::st⟩ = a+r := by rw [rank_digit,eq]
  have u := unrank_rank v
  have lt := rank_lt v
  rw [er] at u lt
  exact ⟨l,x,y,st,e,u,lt⟩

theorem octet_digit (ha : a < 520198) (h : Head a) (hr : r < 8) : digit (a+r) = r := by
  obtain ⟨l,x,y,st,_,e,_⟩ := octet_keys ha h hr
  simp only [digit,e]

theorem octet_not_bare (ha : a < 520198) (h : Head a) (hr : r < 8) : ¬ Bare (a+r) := by
  obtain ⟨l,x,y,st,_,e,_⟩ := octet_keys ha h hr
  intro g
  simp [Bare,e] at g

/-- No octet runs past the last rank. -/
theorem head_end (ha : a < 520198) (h : Head a) : a+8 ≤ 520198 := by
  obtain ⟨_,_,_,_,_,_,lt⟩ := octet_keys ha h (show 7 < 8 by decide)
  omega

theorem split_rank (hi : i < 520198) :
    Bare i ∨ ∃ a r, r < 8 ∧ i = a+r ∧ a < 520198 ∧ Head a := by
  obtain ⟨hk,eq⟩ := rank_unrank hi
  obtain ⟨t,e⟩ : ∃ t, unrank i = t := ⟨_,rfl⟩
  rw [e] at hk eq
  rcases t with ⟨l,x,st⟩
  cases st with
  | nil => exact .inl (congrArg Key.saved e)
  | cons fr st =>
    obtain ⟨y,s⟩ := fr
    have hs : s < 8 := hk.1.2.1
    have v : Valid ⟨l,x,(y,0)::st⟩ := (vary_digit hk ⟨0,by decide⟩).1
    exact .inr ⟨rank ⟨l,x,(y,0)::st⟩,s,hs,eq.symm.trans (rank_digit l x y st s),
      rank_lt v,l,x,y,st,unrank_rank v⟩

theorem owner_unique (ha : a < 520198) (hb : b < 520198) (h : Head a) (g : Head b)
    (hr : r < 8) (hs : s < 8) (e : a+r = b+s) : a = b ∧ r = s := by
  have d := octet_digit ha h hr
  rw [e,octet_digit hb g hs] at d
  omega

/-- The canonical tiling. Bare ranks lie in no octet, and every other rank lies in
exactly one octet at exactly one offset. -/
theorem tiles (hi : i < 520198) :
    (Bare i ∧ ∀ a r, r < 8 → a < 520198 → Head a → i ≠ a+r) ∨
      (¬ Bare i ∧ ∃ a r, (r < 8 ∧ a < 520198 ∧ Head a ∧ i = a+r) ∧
        ∀ b s, s < 8 → b < 520198 → Head b → i = b+s → b = a ∧ s = r) := by
  rcases split_rank hi with h | ⟨a,r,hr,rfl,ha,hh⟩
  · exact .inl ⟨h,fun a r hr ha hh e => octet_not_bare ha hh hr (e ▸ h)⟩
  · exact .inr ⟨octet_not_bare ha hh hr,a,r,⟨hr,ha,hh,rfl⟩,fun b s hs hb hg e =>
      owner_unique hb ha hg hh hs hr e.symm⟩

/-- Round an arbitrary boundary down to the start of the tile that contains it. -/
def snap (i : Nat) : Nat := i - digit i

theorem snap_spec (hi : i < 520198) :
    snap i ≤ i ∧ i < snap i + 8 ∧
      ((Bare i ∧ snap i = i) ∨ (Head (snap i) ∧ i = snap i + digit i ∧ digit i < 8)) := by
  rcases split_rank hi with h | ⟨a,r,hr,rfl,ha,hh⟩
  · have d := digit_bare h
    have e : snap i = i := by unfold snap; omega
    exact ⟨by omega,by omega,.inl ⟨h,e⟩⟩
  · have d := octet_digit ha hh hr
    have e : snap (a+r) = a := by unfold snap; omega
    exact ⟨by omega,by omega,.inr ⟨by rw [e]; exact hh,by omega,by omega⟩⟩

/-! ### Where the class numbering puts bare ranks and heads -/

/-- Bare keys of weight `s+1` in a class of kind `j`. -/
def oneCount (j s : Nat) : Nat := catalan (s+1-j)

/-- Octets of weight `s+1` in a class of kind `j`. -/
def octCount (j s : Nat) : Nat := total (fun i => layer j (s-(i+1)) * catalan (i+1)) s

theorem total_eight (w : Nat → Nat) (m : Nat) :
    total (fun i => w i * 8) m = 8 * total w m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have l : total (fun i => w i * 8) (m+1) = total (fun i => w i * 8) m + w m * 8 := rfl
    have r : total w (m+1) = total w m + w m := rfl
    rw [l,r,ih]
    omega

theorem widths_total (c : Nat → Nat) (s m : Nat) :
    total (widths c s) m = 8 * total (fun i => c (s-(i+1)) * catalan (i+1)) m :=
  total_eight (fun i => c (s-(i+1)) * catalan (i+1)) m

theorem layer_split (j s : Nat) : layer j (s+1) = oneCount j s + 8 * octCount j s := by
  rw [layer_succ,widths_total]
  rfl

/-- Inside a weight the bare keys come first. Later positions carry the reserve as
the residue modulo eight of their offset from the end of the bare prefix. -/
theorem rebuild_tail {fuel : Nat} (ha : a < layer (kind l) (s+1)) :
    (a < catalan (s+1-kind l) → (rebuild l (fuel+1) (s+1) a).2 = []) ∧
    (catalan (s+1-kind l) ≤ a → ∃ y st,
      (rebuild l (fuel+1) (s+1) a).2 = (y,(a - catalan (s+1-kind l)) % 8)::st) := by
  constructor
  · intro h
    simp only [rebuild,ite_eq_left h]
  · intro h
    have lt : a - catalan (s+1-kind l) < total (widths (layer (kind l)) s) s := by
      rw [layer_succ] at ha
      omega
    obtain ⟨i,q,eq,_,_,ea⟩ := block_decode lt
    have hm : q % 8 = (a - catalan (s+1-kind l)) % 8 := by
      rw [← ea,widths_total]
      omega
    refine ⟨(rebuild l fuel (s-(i+1)) (q/8/catalan (i+1))).1,
      (rebuild l fuel (s-(i+1)) (q/8/catalan (i+1))).2,?_⟩
    simp only [rebuild,ite_eq_right (Nat.not_lt.mpr h),eq,hm]

theorem class_tail (hs : s < limit) (ha : a < layer (kind l) (s+1)) :
    (fromClass l limit (total (layer (kind l)) (s+1) + a)).saved =
      (rebuild l (s+1) (s+1) a).2 := by
  obtain ⟨_,eq⟩ := block_encode (show s+1 < limit+1 by omega) ha
  simp only [fromClass,eq]

theorem unrank_unit (h : a < units) : unrank a = fromClass 0 9 a := by
  rw [unrank,ite_eq_left h]

theorem unrank_marked {w : Nat} (hd : d < 10) (hc : c < catalan d) (hw : w < span 1 (10-d)) :
    ∃ u, Legal u ∧ unrank (units + (total groupWidth d + (c * span 1 (10-d) + w))) =
      fromClass (tag u) (10-d) w := by
  obtain ⟨hp,div,rem⟩ := pair_encode hc hw
  change _ < groupWidth d at hp
  obtain ⟨_,eq⟩ := block_encode hd hp
  obtain ⟨hu,_,_⟩ := label_decode hd hc
  refine ⟨cutLabel (unrankF d c),hu,?_⟩
  rw [unrank,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]
  simp only [decodeGroup,eq,div,rem]

/-- For each offset `w` in the span, decoding agrees with `fromClass` for some label of kind `j`. -/
def Covers (o j limit : Nat) : Prop :=
  ∀ w, w < span j limit → ∃ u, kind u = j ∧ unrank (o+w) = fromClass u limit w

theorem unit_covers : Covers 0 0 9 :=
  fun w hw => ⟨0,rfl,(congrArg unrank (Nat.zero_add w)).trans (unrank_unit hw)⟩

theorem marked_covers (hd : d < 10) (hc : c < catalan d) :
    Covers (units + (total groupWidth d + c * span 1 (10-d))) 1 (10-d) := by
  intro w hw
  obtain ⟨u,_,e⟩ := unrank_marked hd hc hw
  refine ⟨tag u,kind_tag u,?_⟩
  rw [show units + (total groupWidth d + c * span 1 (10-d)) + w =
    units + (total groupWidth d + (c * span 1 (10-d) + w)) by omega]
  exact e

/-! ### Runs -/

/-- `ones` bare ranks followed by `octs` octets. A plan stores no start address, so
its runs cannot overlap or leave a gap. -/
structure Run where
  ones : Nat
  octs : Nat

def Run.len (r : Run) : Nat := r.ones + 8 * r.octs

structure Good (a : Nat) (r : Run) : Prop where
  bare : ∀ i, i < r.ones → Bare (a+i)
  head : ∀ j, j < r.octs → Head (a+r.ones+8*j)

/-- Exact positions for one weight of one class. -/
theorem class_good (h : Covers o j limit) (hs : s < limit) :
    Good (o + total (layer j) (s+1)) ⟨oneCount j s,octCount j s⟩ := by
  have lay := layer_split j s
  have key (w : Nat) (hw : w < layer j (s+1)) : ∃ u, kind u = j ∧
      (unrank (o + total (layer j) (s+1) + w)).saved = (rebuild u (s+1) (s+1) w).2 := by
    have inside : total (layer j) (s+1) + w < span j limit :=
      (block_encode (show s+1 < limit+1 by omega) hw).1
    obtain ⟨u,hu,e⟩ := h _ inside
    refine ⟨u,hu,?_⟩
    rw [Nat.add_assoc o (total (layer j) (s+1)) w,e]
    subst hu
    exact class_tail hs hw
  constructor
  · intro i hi
    change i < oneCount j s at hi
    have hw : i < layer j (s+1) := by omega
    obtain ⟨u,hu,e⟩ := key i hw
    subst hu
    exact e.trans ((rebuild_tail (fuel := s) hw).1 hi)
  · intro i hi
    change i < octCount j s at hi
    have hw : oneCount j s + 8*i < layer j (s+1) := by omega
    obtain ⟨u,hu,e⟩ := key _ hw
    subst hu
    obtain ⟨y,st,t⟩ := (rebuild_tail (fuel := s) hw).2 (Nat.le_add_right _ _)
    have z : (oneCount (kind u) s + 8*i - catalan (s+1-kind u)) % 8 = 0 := by
      change (oneCount (kind u) s + 8*i - oneCount (kind u) s) % 8 = 0
      omega
    rw [z] at t
    have p := head_of (e.trans t)
    rw [← Nat.add_assoc] at p
    exact p

theorem unit_good (hs : s < 9) :
    Good (0 + total (layer 0) (s+1)) ⟨oneCount 0 s,octCount 0 s⟩ :=
  class_good unit_covers hs

/-- Head and bare positions of weight `s+1` under the label with digits `d`, `c`. -/
theorem marked_good (hd : d < 10) (hc : c < catalan d) (hs : s < 10-d) :
    Good (units + (total groupWidth d + c * span 1 (10-d)) + total (layer 1) (s+1))
      ⟨oneCount 1 s,octCount 1 s⟩ :=
  class_good (marked_covers hd hc) hs

def extent : List Run → Nat
  | [] => 0
  | r::rs => r.len + extent rs

/-- The plan matches the numbering from rank `a`. -/
def Laid : Nat → List Run → Prop
  | _, [] => True
  | a, r::rs => Good a r ∧ Laid (a+r.len) rs

theorem extent_append (p q : List Run) : extent (p++q) = extent p + extent q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons r rs ih =>
    rw [List.cons_append,extent,extent,ih,Nat.add_assoc]

theorem laid_append {p q : List Run} : Laid a (p++q) ↔ Laid a p ∧ Laid (a+extent p) q := by
  induction p generalizing a with
  | nil => exact ⟨fun h => ⟨True.intro,h⟩,fun h => h.2⟩
  | cons r rs ih =>
    simp only [List.cons_append,Laid,ih,extent,Nat.add_assoc,and_assoc]

theorem laid_one {r : Run} (h : Good a r) : Laid a [r] := by
  rw [Laid]
  exact ⟨h,True.intro⟩

/-! ### The canonical plan -/

/-- Weights `1` to `T` of one class. -/
def classPlan (j : Nat) : Nat → List Run
  | 0 => []
  | T+1 => classPlan j T ++ [⟨oneCount j T,octCount j T⟩]

def copies (p : List Run) : Nat → List Run
  | 0 => []
  | n+1 => copies p n ++ p

/-- Marked labels with fewer than `d` opens, in rank order. -/
def groupPlan : Nat → List Run
  | 0 => []
  | d+1 => groupPlan d ++ copies (classPlan 1 (10-d)) (catalan d)

def canon : List Run := classPlan 0 9 ++ groupPlan 10

theorem class_extent (j T : Nat) : extent (classPlan j T) = total (layer j) (T+1) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [classPlan,extent_append,ih]
    change total (layer j) (T+1) + (oneCount j T + 8*octCount j T + 0) =
      total (layer j) (T+1) + layer j (T+1)
    simp only [layer_split,Nat.add_zero]

theorem class_laid {T : Nat} (h : Covers o j limit) (hT : T ≤ limit) :
    Laid o (classPlan j T) := by
  induction T with
  | zero => exact True.intro
  | succ T ih =>
    rw [classPlan,laid_append,class_extent]
    exact ⟨ih (by omega),laid_one (class_good h (by omega))⟩

theorem copies_extent (p : List Run) (n : Nat) : extent (copies p n) = n * extent p := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [copies,extent_append,ih,Nat.succ_mul]

theorem copies_laid {p : List Run} (h : ∀ c, c < n → Laid (o + c * extent p) p) :
    Laid o (copies p n) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    rw [copies,laid_append,copies_extent]
    exact ⟨ih fun c hc => h c (by omega),h n (by omega)⟩

theorem group_extent (d : Nat) : extent (groupPlan d) = total groupWidth d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : extent (groupPlan (d+1)) =
        total groupWidth d + catalan d * total (layer 1) (10-d+1) := by
      rw [groupPlan,extent_append,ih,copies_extent,class_extent]
    exact e

theorem group_laid (hd : d ≤ 10) : Laid units (groupPlan d) := by
  induction d with
  | zero => exact True.intro
  | succ d ih =>
    rw [groupPlan,laid_append,group_extent]
    refine ⟨ih (by omega),copies_laid fun c hc => ?_⟩
    rw [class_extent,Nat.add_assoc]
    exact class_laid (marked_covers (by omega) hc) (Nat.le_refl _)

/-- The plan ends exactly after the last rank. -/
theorem canon_extent : extent canon = 520198 := by
  have u : extent (classPlan 0 9) = units := class_extent 0 9
  have g : extent (groupPlan 10) = marked := group_extent 10
  rw [canon,extent_append,u,g,unit_count,marked_count]

theorem canon_le : 0 + extent canon ≤ 520198 :=
  Nat.le_of_eq ((Nat.zero_add _).trans canon_extent)

theorem canon_laid : Laid 0 canon := by
  have u : extent (classPlan 0 9) = units := class_extent 0 9
  rw [canon,laid_append,u,Nat.zero_add]
  exact ⟨class_laid unit_covers (Nat.le_refl _),group_laid (Nat.le_refl _)⟩

/-! ### Counts of the plan -/

def tally (f : Run → Nat) : List Run → Nat
  | [] => 0
  | r::rs => f r + tally f rs

theorem tally_append (f : Run → Nat) (p q : List Run) :
    tally f (p++q) = tally f p + tally f q := by
  induction p with
  | nil => exact (Nat.zero_add _).symm
  | cons r rs ih => rw [List.cons_append,tally,tally,ih,Nat.add_assoc]

theorem tally_copies (f : Run → Nat) (p : List Run) (n : Nat) :
    tally f (copies p n) = n * tally f p := by
  induction n with
  | zero => exact (Nat.zero_mul _).symm
  | succ n ih => rw [copies,tally_append,ih,Nat.succ_mul]

theorem tally_class (f : Run → Nat) (j T : Nat) :
    tally f (classPlan j T) = total (fun s => f ⟨oneCount j s,octCount j s⟩) T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : tally f (classPlan j (T+1)) =
        total (fun s => f ⟨oneCount j s,octCount j s⟩) T +
          tally f [⟨oneCount j T,octCount j T⟩] := by rw [classPlan,tally_append,ih]
    exact e

theorem tally_group (f : Run → Nat) (d : Nat) :
    tally f (groupPlan d) = total (fun d => catalan d * tally f (classPlan 1 (10-d))) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : tally f (groupPlan (d+1)) =
        total (fun d => catalan d * tally f (classPlan 1 (10-d))) d +
          catalan d * tally f (classPlan 1 (10-d)) := by
      rw [groupPlan,tally_append,ih,tally_copies]
    exact e

theorem extent_tally (p : List Run) :
    extent p = tally Run.ones p + 8 * tally Run.octs p := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    have len : r.len = r.ones + 8 * r.octs := rfl
    rw [extent,tally,tally,ih,len]
    omega

/-- The only new numeral evaluation. It uses Catalan numbers, not the layers. -/
theorem canon_ones : tally Run.ones canon = 30630 := by
  have u : tally Run.ones (classPlan 0 9) = total (fun s => catalan (s+1-0)) 9 :=
    tally_class Run.ones 0 9
  have w (d : Nat) : tally Run.ones (classPlan 1 (10-d)) =
      total (fun s => catalan (s+1-1)) (10-d) := tally_class Run.ones 1 (10-d)
  have g : tally Run.ones (groupPlan 10) =
      total (fun d => catalan d * total (fun s => catalan (s+1-1)) (10-d)) 10 := by
    rw [tally_group]
    exact total_congr fun d _ => congrArg (catalan d * ·) (w d)
  rw [canon,tally_append,u,g]
  decide +kernel

/-- The octet count follows from the length and the bare count. -/
theorem canon_octs : tally Run.octs canon = 61196 := by
  have e := extent_tally canon
  rw [canon_extent,canon_ones] at e
  omega

/-! ### The same counts for `unrank` itself -/

def bareB (i : Nat) : Bool := (unrank i).saved.isEmpty

def headB (i : Nat) : Bool :=
  match (unrank i).saved with
  | (_,0)::_ => true
  | _ => false

theorem bareB_iff : bareB i = true ↔ Bare i := List.isEmpty_iff

theorem headB_iff : headB i = true ↔ Head i := by
  unfold headB Head
  obtain ⟨t,e⟩ : ∃ t, unrank i = t := ⟨_,rfl⟩
  rw [e]
  rcases t with ⟨l,x,st⟩
  rcases st with _ | ⟨⟨y,s⟩,st⟩
  · exact iff_of_false Bool.false_ne_true (by rintro ⟨_,_,_,_,h⟩; cases h)
  · cases s with
    | zero => exact iff_of_true rfl ⟨l,x,y,st,rfl⟩
    | succ s => exact iff_of_false Bool.false_ne_true (by rintro ⟨_,_,_,_,h⟩; cases h)

/-- How many of the `n` ranks from `a` satisfy `f`. -/
def census (f : Nat → Bool) (a n : Nat) : Nat :=
  total (fun i => if f (a+i) = true then 1 else 0) n

variable {f : Nat → Bool}

theorem census_succ (f : Nat → Bool) (a n : Nat) :
    census f a (n+1) = census f a n + if f (a+n) = true then 1 else 0 := rfl

theorem census_add (f : Nat → Bool) (a m n : Nat) :
    census f a (m+n) = census f a m + census f (a+m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : census f a (m+(n+1)) =
        census f a (m+n) + if f (a+(m+n)) = true then 1 else 0 := rfl
    rw [e,census_succ f (a+m) n,ih,← Nat.add_assoc a m n]
    exact Nat.add_assoc _ _ _

theorem census_true (h : ∀ i, i < n → f (a+i) = true) : census f a n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [census_succ,ih fun i hi => h i (by omega),ite_eq_left (h n (by omega))]

theorem census_false (h : ∀ i, i < n → f (a+i) = false) : census f a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [census_succ,ih fun i hi => h i (by omega),
      ite_eq_right (Bool.eq_false_iff.mp (h n (by omega)))]

theorem census_blocks (h : ∀ j, j < m → census f (a+8*j) 8 = c) :
    census f a (8*m) = m*c := by
  induction m with
  | zero => exact (Nat.zero_mul c).symm
  | succ m ih =>
    rw [Nat.mul_succ,census_add,ih fun j hj => h j (by omega),h m (by omega),Nat.succ_mul]

theorem octet_census (ha : a < 520198) (h : Head a) :
    census bareB a 8 = 0 ∧ census headB a 8 = 1 := by
  constructor
  · exact census_false fun r hr => Bool.eq_false_iff.mpr fun g =>
      octet_not_bare ha h hr (bareB_iff.mp g)
  · have rest : census headB (a+1) 7 = 0 := by
      refine census_false fun r hr => Bool.eq_false_iff.mpr fun g => ?_
      have d := digit_head (headB_iff.mp g)
      rw [show a+1+r = a+(r+1) by omega,octet_digit ha h (by omega)] at d
      omega
    have first : census headB a 1 = 1 := by
      refine census_true fun r hr => headB_iff.mpr ?_
      rw [show a+r = a by omega]
      exact h
    have e := census_add headB a 1 7
    rw [first,rest] at e
    exact e

theorem run_census {r : Run} (g : Good a r) (le : a + r.len ≤ 520198) :
    census bareB a r.len = r.ones ∧ census headB a r.len = r.octs := by
  have len : r.len = r.ones + 8*r.octs := rfl
  have o1 : census bareB a r.ones = r.ones :=
    census_true fun i hi => bareB_iff.mpr (g.bare i hi)
  have h1 : census headB a r.ones = 0 :=
    census_false fun i hi => Bool.eq_false_iff.mpr fun h =>
      bare_not_head (g.bare i hi) (headB_iff.mp h)
  have both (j : Nat) (hj : j < r.octs) :=
    octet_census (a := a+r.ones+8*j) (by omega) (g.head j hj)
  have o8 : census bareB (a+r.ones) (8*r.octs) = r.octs*0 :=
    census_blocks fun j hj => (both j hj).1
  have h8 : census headB (a+r.ones) (8*r.octs) = r.octs*1 :=
    census_blocks fun j hj => (both j hj).2
  rw [len,census_add,census_add,o1,h1,o8,h8]
  exact ⟨by omega,by omega⟩

theorem plan_census {p : List Run} (g : Laid a p) (le : a + extent p ≤ 520198) :
    census bareB a (extent p) = tally Run.ones p ∧
      census headB a (extent p) = tally Run.octs p := by
  induction p generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    rw [Laid] at g
    rw [extent] at le ⊢
    obtain ⟨u,v⟩ := run_census g.1 (by omega)
    obtain ⟨x,y⟩ := ih (a := a+r.len) g.2 (by omega)
    rw [census_add,census_add,u,v,x,y]
    exact ⟨rfl,rfl⟩

/-- Exactly 30630 ranks have an empty stack. -/
theorem bare_count : census bareB 0 520198 = 30630 := by
  have h := (plan_census canon_laid canon_le).1
  rw [canon_extent,canon_ones] at h
  exact h

/-- Exactly 61196 ranks are heads. -/
theorem head_count : census headB 0 520198 = 61196 := by
  have h := (plan_census canon_laid canon_le).2
  rw [canon_extent,canon_octs] at h
  exact h

/-- Bare ranks and octet heads together number 91826. -/
theorem word_count : census bareB 0 520198 + census headB 0 520198 = 91826 := by
  rw [bare_count,head_count]

theorem census_range (f : Nat → Bool) (n : Nat) : census f 0 n = (List.range n).countP f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.countP_append,List.countP_singleton,← ih,census_succ,Nat.zero_add]

theorem bare_list : (List.range 520198).countP bareB = 30630 :=
  (census_range _ _).symm.trans bare_count

theorem head_list : (List.range 520198).countP headB = 61196 :=
  (census_range _ _).symm.trans head_count

/-! ### Head positions -/

def heads : Nat → List Run → List Nat
  | _, [] => []
  | a, r::rs => (List.range r.octs).map (fun j => a+r.ones+8*j) ++ heads (a+r.len) rs

theorem heads_length (a : Nat) (p : List Run) : (heads a p).length = tally Run.octs p := by
  induction p generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [heads,List.length_append,List.length_map,List.length_range,ih,tally]

theorem mem_heads {p : List Run} (g : Laid a p) (le : a + extent p ≤ 520198) :
    i ∈ heads a p ↔ a ≤ i ∧ i < a + extent p ∧ Head i := by
  induction p generalizing a with
  | nil =>
    refine iff_of_false List.not_mem_nil ?_
    rintro ⟨l,u,_⟩
    change i < a+0 at u
    omega
  | cons r rs ih =>
    have len : r.len = r.ones + 8*r.octs := rfl
    rw [Laid] at g
    rw [extent] at le ⊢
    rw [heads,List.mem_append,List.mem_map,ih (a := a+r.len) g.2 (by omega)]
    constructor
    · rintro (⟨j,hj,e⟩ | ⟨l,u,h⟩)
      · have hj' := List.mem_range.mp hj
        have e' : a+r.ones+8*j = i := e
        subst e'
        exact ⟨by omega,by omega,g.1.head j hj'⟩
      · exact ⟨by omega,by omega,h⟩
    · rintro ⟨l,u,h⟩
      by_cases e : i < a + r.len
      · left
        by_cases v : i < a + r.ones
        · have b := g.1.bare (i-a) (by omega)
          rw [Nat.add_sub_of_le l] at b
          exact absurd h (bare_not_head b)
        · have hj : (i-(a+r.ones))/8 < r.octs := by omega
          have t := octet_digit (r := (i-(a+r.ones))%8)
            (show a+r.ones+8*((i-(a+r.ones))/8) < 520198 by omega) (g.1.head _ hj) (by omega)
          rw [show a+r.ones+8*((i-(a+r.ones))/8)+(i-(a+r.ones))%8 = i by omega,
            digit_head h] at t
          refine ⟨(i-(a+r.ones))/8,List.mem_range.mpr hj,?_⟩
          show a+r.ones+8*((i-(a+r.ones))/8) = i
          omega
      · exact .inr ⟨by omega,by omega,h⟩

/-- Every head occurs in the plan, and nothing else does. -/
theorem head_positions : i ∈ heads 0 canon ↔ i < 520198 ∧ Head i := by
  rw [mem_heads canon_laid canon_le,canon_extent,Nat.zero_add]
  exact ⟨fun h => h.2,fun h => ⟨Nat.zero_le _,h⟩⟩

theorem heads_count : (heads 0 canon).length = 61196 := (heads_length _ _).trans canon_octs

/-- The bare ranks are the ranks that no listed octet contains. -/
theorem bare_positions (hi : i < 520198) :
    Bare i ↔ ∀ a, a ∈ heads 0 canon → ¬ (a ≤ i ∧ i < a+8) := by
  constructor
  · rintro h a ha ⟨l,u⟩
    obtain ⟨la,hh⟩ := head_positions.mp ha
    refine octet_not_bare la hh (show i-a < 8 by omega) ?_
    rw [Nat.add_sub_of_le l]
    exact h
  · intro h
    rcases split_rank hi with b | ⟨a,r,hr,rfl,ha,hh⟩
    · exact b
    · exact absurd ⟨Nat.le_add_right _ _,by omega⟩ (h a (head_positions.mpr ⟨ha,hh⟩))

/-! ### The scan -/

def depth (n : Nat) : Nat := Nat.log2 n + 1

theorem depth_ok (n : Nat) : n ≤ 2^depth n := Nat.le_of_lt Nat.lt_log2_self

/-- Two calls to the existing range check, on the existing single and octet tests. -/
def runOK (D : Nat → Key) (R : Key → Nat) (S : Store) (a : Nat) (r : Run) : Bool :=
  checkRange (fun i => strict i (single D R S)) (depth r.ones) a r.ones &&
    checkRange (fun j => strict (a+r.ones+8*j) (octet D R S)) (depth r.octs) 0 r.octs

def scan (D : Nat → Key) (R : Key → Nat) (S : Store) : Nat → List Run → Bool
  | _, [] => true
  | a, r::rs => runOK D R S a r && scan D R S (a+r.len) rs

/-- Each listed octet starts at reserve zero. -/
def Starts : Nat → List Run → Prop
  | _, [] => True
  | a, r::rs => (∀ j, j < r.octs → Head (a+r.ones+8*j)) ∧ Starts (a+r.len) rs

theorem Laid.starts {p : List Run} (g : Laid a p) : Starts a p := by
  induction p generalizing a with
  | nil => exact True.intro
  | cons r rs ih =>
    rw [Laid] at g
    rw [Starts]
    exact ⟨g.1.head,ih g.2⟩

theorem run_iff {r : Run} (le : a + r.len ≤ 520198) :
    runOK operands within S a r = true ↔
      (∀ j, j < r.octs → Head (a+r.ones+8*j)) ∧ Span S a (a+r.len) := by
  have len : r.len = r.ones + 8*r.octs := rfl
  have one := singles_iff (S := S) (D := operands) (R := within) rfl rfl (depth_ok r.ones)
    (show a+r.ones ≤ 520198 by omega)
  have eight := octets_iff (S := S) (D := operands) (R := within) rfl rfl (depth_ok r.octs)
    (show a+r.ones+8*r.octs ≤ 520198 by omega)
  rw [runOK,Bool.and_eq_true,one,eight]
  constructor
  · rintro ⟨h,hh,g⟩
    refine ⟨hh,?_⟩
    rw [len,← Nat.add_assoc]
    exact h.join g
  · rintro ⟨hh,g⟩
    exact ⟨fun i l u => g i l (by omega),hh,fun i l u => g i (by omega) (by omega)⟩

/-- For any plan inside the domain, acceptance means aligned octets and a full span. -/
theorem scan_iff {p : List Run} (le : a + extent p ≤ 520198) :
    scan operands within S a p = true ↔ Starts a p ∧ Span S a (a+extent p) := by
  induction p generalizing a with
  | nil =>
    refine iff_of_true rfl ⟨True.intro,fun i l u => ?_⟩
    change i < a+0 at u
    omega
  | cons r rs ih =>
    rw [extent] at le ⊢
    rw [scan,Bool.and_eq_true,run_iff (a := a) (r := r) (by omega),
      ih (a := a+r.len) (by omega),Starts]
    constructor
    · rintro ⟨⟨hh,g⟩,st,rest⟩
      refine ⟨⟨hh,st⟩,?_⟩
      rw [← Nat.add_assoc]
      exact g.join rest
    · rintro ⟨⟨hh,st⟩,g⟩
      exact ⟨⟨hh,fun i l u => g i l (by omega)⟩,st,fun i l u => g i (by omega) (by omega)⟩

/-- The complete canonical scan is the unchanged key check, for every store. -/
theorem canon_scan : scan operands within S 0 canon = true ↔ check (tables S) = true := by
  rw [scan_iff canon_le,span_check,canon_extent,Nat.zero_add]
  exact and_iff_right canon_laid.starts

/-- The same scan through the shared rank tables. -/
theorem canon_memo {M : Memo} (h : M.OK) :
    scan (operandsM M) (withinM M) S 0 canon = true ↔ check (tables S) = true := by
  rw [operandsM_eq h,withinM_eq h]
  exact canon_scan

/-- A supplied plan needs only its length checked. Its coverage is never assumed. -/
theorem any_plan {p : List Run} (all : extent p = 520198)
    (ok : scan operands within S 0 p = true) : check (tables S) = true := by
  have le : 0 + extent p ≤ 520198 := by omega
  have g := ((scan_iff le).mp ok).2
  rw [all,Nat.zero_add] at g
  exact span_check.mpr g

/-! ### Shards with arbitrary cuts

A cut inside an octet moves down to the head of that octet. -/

/-- Split a plan after at most `k` ranks, at the last tile boundary. -/
def cutAt : Nat → List Run → List Run × List Run
  | _, [] => ([],[])
  | k, r::rs =>
    if r.len ≤ k then (r::(cutAt (k-r.len) rs).1,(cutAt (k-r.len) rs).2)
    else if k ≤ r.ones then ([⟨k,0⟩],⟨r.ones-k,r.octs⟩::rs)
    else ([⟨r.ones,(k-r.ones)/8⟩],⟨0,r.octs-(k-r.ones)/8⟩::rs)

theorem cut_whole {r : Run} {rs : List Run} (h : r.len ≤ k) :
    cutAt k (r::rs) = (r::(cutAt (k-r.len) rs).1,(cutAt (k-r.len) rs).2) := by
  rw [cutAt,ite_eq_left h]

theorem cut_bare {r : Run} {rs : List Run} (h : ¬ r.len ≤ k) (g : k ≤ r.ones) :
    cutAt k (r::rs) = ([⟨k,0⟩],⟨r.ones-k,r.octs⟩::rs) := by
  rw [cutAt,ite_eq_right h,ite_eq_left g]

theorem cut_octet {r : Run} {rs : List Run} (h : ¬ r.len ≤ k) (g : ¬ k ≤ r.ones) :
    cutAt k (r::rs) = ([⟨r.ones,(k-r.ones)/8⟩],⟨0,r.octs-(k-r.ones)/8⟩::rs) := by
  rw [cutAt,ite_eq_right h,ite_eq_right g]

/-- The two extents sum to the original. The cut never moves up, and for `k ≤ extent p` it moves down by at most seven. -/
theorem cut_spec (k : Nat) (p : List Run) :
    extent (cutAt k p).1 + extent (cutAt k p).2 = extent p ∧
      extent (cutAt k p).1 ≤ k ∧ (k ≤ extent p → k < extent (cutAt k p).1 + 8) := by
  induction p generalizing k with
  | nil =>
    refine ⟨rfl,Nat.zero_le _,fun h => ?_⟩
    change k ≤ 0 at h
    change k < 0+8
    omega
  | cons r rs ih =>
    have len : r.len = r.ones + 8*r.octs := rfl
    by_cases h : r.len ≤ k
    · obtain ⟨x,y,z⟩ := ih (k-r.len)
      rw [cut_whole h]
      change r.len + extent (cutAt (k-r.len) rs).1 + extent (cutAt (k-r.len) rs).2 =
          r.len + extent rs ∧ r.len + extent (cutAt (k-r.len) rs).1 ≤ k ∧
        (k ≤ r.len + extent rs → k < r.len + extent (cutAt (k-r.len) rs).1 + 8)
      refine ⟨by omega,by omega,fun u => ?_⟩
      have := z (by omega)
      omega
    · by_cases g : k ≤ r.ones
      · rw [cut_bare h g]
        change k + 8*0 + 0 + (r.ones-k + 8*r.octs + extent rs) = r.len + extent rs ∧
          k + 8*0 + 0 ≤ k ∧ (k ≤ r.len + extent rs → k < k + 8*0 + 0 + 8)
        exact ⟨by omega,by omega,fun _ => by omega⟩
      · rw [cut_octet h g]
        change r.ones + 8*((k-r.ones)/8) + 0 +
            (0 + 8*(r.octs-(k-r.ones)/8) + extent rs) = r.len + extent rs ∧
          r.ones + 8*((k-r.ones)/8) + 0 ≤ k ∧
          (k ≤ r.len + extent rs → k < r.ones + 8*((k-r.ones)/8) + 0 + 8)
        exact ⟨by omega,by omega,fun _ => by omega⟩

theorem cut_laid {p : List Run} (g : Laid a p) :
    Laid a (cutAt k p).1 ∧ Laid (a + extent (cutAt k p).1) (cutAt k p).2 := by
  induction p generalizing a k with
  | nil => exact ⟨True.intro,True.intro⟩
  | cons r rs ih =>
    have len : r.len = r.ones + 8*r.octs := rfl
    rw [Laid] at g
    obtain ⟨gr,gs⟩ := g
    by_cases h : r.len ≤ k
    · obtain ⟨x,y⟩ := ih (a := a+r.len) (k := k-r.len) gs
      rw [cut_whole h]
      change Laid a (r::(cutAt (k-r.len) rs).1) ∧
        Laid (a + (r.len + extent (cutAt (k-r.len) rs).1)) (cutAt (k-r.len) rs).2
      rw [Laid,← Nat.add_assoc]
      exact ⟨⟨gr,x⟩,y⟩
    · by_cases v : k ≤ r.ones
      · rw [cut_bare h v]
        refine ⟨laid_one ⟨fun i hi => gr.bare i (Nat.lt_of_lt_of_le hi v),
          fun j hj => absurd hj (Nat.not_lt_zero _)⟩,?_⟩
        change Laid (a+k) (⟨r.ones-k,r.octs⟩::rs)
        rw [Laid]
        refine ⟨⟨fun i hi => ?_,fun j hj => ?_⟩,?_⟩
        · change i < r.ones-k at hi
          have t := gr.bare (k+i) (by omega)
          rw [← Nat.add_assoc] at t
          exact t
        · change Head (a+k+(r.ones-k)+8*j)
          rw [show a+k+(r.ones-k) = a+r.ones by omega]
          exact gr.head j hj
        · change Laid (a+k+(r.ones-k+8*r.octs)) rs
          rw [show a+k+(r.ones-k+8*r.octs) = a+r.len by omega]
          exact gs
      · have small : (k-r.ones)/8 ≤ r.octs := by omega
        rw [cut_octet h v]
        refine ⟨laid_one ⟨gr.bare,fun j hj => gr.head j (Nat.lt_of_lt_of_le hj small)⟩,?_⟩
        change Laid (a+(r.ones+8*((k-r.ones)/8))) (⟨0,r.octs-(k-r.ones)/8⟩::rs)
        rw [Laid]
        refine ⟨⟨fun i hi => absurd hi (Nat.not_lt_zero _),fun j hj => ?_⟩,?_⟩
        · change j < r.octs-(k-r.ones)/8 at hj
          change Head (a+(r.ones+8*((k-r.ones)/8))+0+8*j)
          rw [show a+(r.ones+8*((k-r.ones)/8))+0+8*j =
            a+r.ones+8*((k-r.ones)/8+j) by omega]
          exact gr.head _ (by omega)
        · change Laid (a+(r.ones+8*((k-r.ones)/8))+(0+8*(r.octs-(k-r.ones)/8))) rs
          rw [show a+(r.ones+8*((k-r.ones)/8))+(0+8*(r.octs-(k-r.ones)/8)) = a+r.len by omega]
          exact gs

/-- An actual shard boundary lies at most seven ranks below the requested one. -/
theorem boundary {p : List Run} (ha : a ≤ c) (hc : c ≤ a + extent p) :
    a + extent (cutAt (c-a) p).1 ≤ c ∧ c < a + extent (cutAt (c-a) p).1 + 8 := by
  obtain ⟨_,y,z⟩ := cut_spec (c-a) p
  have := z (by omega)
  omega

/-- Shards with their start addresses. Unsorted or oversized cuts are harmless. -/
def pieces : List Nat → Nat → List Run → List (Nat × List Run)
  | [], a, p => [(a,p)]
  | c::cs, a, p => (a,(cutAt (c-a) p).1) ::
      pieces cs (a+extent (cutAt (c-a) p).1) (cutAt (c-a) p).2

theorem pieces_iff {cs : List Nat} {p : List Run} (g : Laid a p)
    (le : a + extent p ≤ 520198) :
    (∀ x, x ∈ pieces cs a p → scan operands within S x.1 x.2 = true) ↔
      Span S a (a+extent p) := by
  induction cs generalizing a p with
  | nil =>
    constructor
    · intro h
      exact ((scan_iff le).mp (h (a,p) (List.mem_singleton.mpr rfl))).2
    · intro h x hx
      have e : x = (a,p) := List.mem_singleton.mp hx
      subst e
      exact (scan_iff le).mpr ⟨g.starts,h⟩
  | cons c cs ih =>
    obtain ⟨sum,_,_⟩ := cut_spec (c-a) p
    obtain ⟨gl,gr⟩ := cut_laid (k := c-a) g
    have hl := scan_iff (S := S) (a := a) (p := (cutAt (c-a) p).1) (by omega)
    have hr := ih (a := a+extent (cutAt (c-a) p).1) (p := (cutAt (c-a) p).2) gr (by omega)
    constructor
    · intro h
      have x := (hl.mp (h (a,(cutAt (c-a) p).1) List.mem_cons_self)).2
      have y := hr.mp fun z hz => h z (List.mem_cons_of_mem _ hz)
      have t := x.join y
      rw [Nat.add_assoc,sum] at t
      exact t
    · intro h x hx
      rcases List.mem_cons.mp hx with e | hx
      · subst e
        exact hl.mpr ⟨gl.starts,fun i l u => h i l (by omega)⟩
      · exact hr.mpr (fun i l u => h i (by omega) (by omega)) x hx

/-- Every choice of cuts gives a complete set of shards for the unchanged check. -/
theorem shard_scan (cs : List Nat) :
    (∀ x, x ∈ pieces cs 0 canon → scan operands within S x.1 x.2 = true) ↔
      check (tables S) = true := by
  rw [pieces_iff canon_laid canon_le,span_check,canon_extent,Nat.zero_add]

theorem shard_memo {M : Memo} (h : M.OK) (cs : List Nat) :
    (∀ x, x ∈ pieces cs 0 canon → scan (operandsM M) (withinM M) S x.1 x.2 = true) ↔
      check (tables S) = true := by
  rw [operandsM_eq h,withinM_eq h]
  exact shard_scan cs

/-- The interior boundaries of the 128 existing key shards. Most are not aligned. -/
def keyCuts : List Nat := (List.range 127).map fun j => lo (j+1)

/-- The old shard statements, for the consumers that still ask for them. They follow
from all pieces together. One piece does not give one old shard, because an old
shard also bounds target blocks that belong to other pieces. -/
theorem old_shards {cs : List Nat}
    (h : ∀ x, x ∈ pieces cs 0 canon → scan operands within S x.1 x.2 = true) :
    ∀ j, j < 128 → shardOK (keyOK (tables S)) j = true := by
  intro j hj
  have all : allShards (keyOK (tables S)) = true := (shard_scan cs).mp h
  exact List.all_eq_true.mp all j (List.mem_range.mpr hj)

end Graph.Binding.KeyPack.Tile
