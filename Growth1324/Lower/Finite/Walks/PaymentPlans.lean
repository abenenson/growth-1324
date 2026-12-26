module

public import Growth1324.Lower.Finite.Walks.IndexedChoice
public import Growth1324.Lower.Finite.Walks.SlackRows

/-! # Payment plans by rule

A plan is computed from the other tables of a site. The first height is the stored slack. Each later height is the
larger of the stored slack and a bound from a chain step or a pass divided by the cap, less one unit. In a pass

`V' = inc + ⌊V/U⌋ + ⌊step*H⌋`

with both quotients rounded down to 10^-16. The division by the cap is rounded down too. The generator uses the same rule.

`PlanLaw`, `PassLaw`, `storedN`, `capN`, `lowStep` and `lowInc` are the definitions of `Growth1324.Lower.Check.SiteTables`,
unchanged. `PassLaw` requires positive ceilings and nonnegative pass values, steps and increments. `PlanLaw` also requires nonnegative heights.
`plan_of_laws` obtains all of them from laws that are tested once for each label. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule
open Finset Forest Predictor Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump

/-! ## The rule on lists

Lists run backwards from the position at hand. A charge is a pair of step and increment, an entry of the
past is a pair of ceiling and height. -/

structure Slot where
  cap : ℤ
  stored : ℤ
  kid : List (ℤ × ℤ)

/-- The value of a pass after its last position. -/
def runPass : List (ℤ × ℤ) → List (ℤ × ℤ) → ℤ
  | (s,i)::c, (u,h)::t => i+runPass c t*unit16/u+s*h/unit16
  | _, _ => 0

/-- The first height is the stored one. A later one may also come from the pass that ends there, or from
one chain step when the gap is empty. -/
def height (a b : ℤ) (x : Slot) : List (ℤ × ℤ) → ℤ
  | [] => x.stored
  | (u,h)::t => max ((match x.kid with
      | [] => a*unit16+b*h
      | e::c => runPass (e::c) ((u,h)::t)*unit16)/x.cap-unit16) x.stored

def hist (a b : ℤ) (rows : List Slot) : List (ℤ × ℤ) :=
  rows.foldl (fun t x ↦ (x.cap,height a b x t)::t) []

def slotAt (rows : List Slot) (k : ℕ) : Slot := rows[k]?.getD ⟨0,0,[]⟩

/-- All entries of one pass. Only the last value is ever computed by a test. -/
def passBy (c t : List (ℤ × ℤ)) (u : ℕ) : PassTable where
  step k := (c[u-k-1]?.getD (0,0)).1
  inc k := (c[u-k-1]?.getD (0,0)).2
  V k := runPass (c.drop (u-k)) (t.drop (u-k))

def planBy (a b : ℤ) (rows : List Slot) (last : List (ℤ × ℤ)) : PlanTable where
  H k := height a b (slotAt rows k) (hist a b (rows.take k))
  pass u := passBy (bif Nat.beq u rows.length then last else (slotAt rows u).kid) (hist a b (rows.take u)) u

abbrev Charges (c : List (ℤ × ℤ)) : Prop := ∀ e ∈ c, 0 ≤ e.1 ∧ 0 ≤ e.2
abbrev Past (t : List (ℤ × ℤ)) : Prop := ∀ e ∈ t, 0 < e.1 ∧ 0 ≤ e.2

private theorem unit_nn : (0:ℤ) ≤ unit16 := by decide
private theorem unit_ne : unit16 ≠ 0 := by decide

private theorem run_left (t : List (ℤ × ℤ)) : runPass [] t = 0 := by cases t <;> rfl
private theorem run_right (c : List (ℤ × ℤ)) : runPass c [] = 0 := by
  rcases c with _|⟨⟨s,i⟩,c⟩ <;> rfl

theorem runPass_nn {c t : List (ℤ × ℤ)} (hc : Charges c) (ht : Past t) : 0 ≤ runPass c t := by
  induction c generalizing t with
  | nil => rw [run_left]
  | cons e c ih =>
    obtain ⟨s,i⟩ := e
    cases t with
    | nil => rw [run_right]
    | cons b t =>
      obtain ⟨u,h⟩ := b
      have x := hc _ List.mem_cons_self
      have y := ht _ List.mem_cons_self
      have r := ih (fun e he ↦ hc e (List.mem_cons_of_mem _ he)) fun e he ↦ ht e (List.mem_cons_of_mem _ he)
      rw [runPass]
      exact add_nonneg (add_nonneg x.2 (Int.ediv_nonneg (mul_nonneg r unit_nn) y.1.le))
        (Int.ediv_nonneg (mul_nonneg x.1 y.2) unit_nn)

/-- Both floors together stay below the exact step of `PassLaw`. -/
private theorem floors {v i s h u : ℤ} (hu : 0 < u) :
    (i+v*unit16/u+s*h/unit16)*unit16*u ≤ v*unit16*unit16+i*unit16*u+s*h*u := by
  have x := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (v*unit16) hu.ne') unit_nn
  have y := mul_le_mul_of_nonneg_right (Int.ediv_mul_le (s*h) unit_ne) hu.le
  calc
    _ = i*unit16*u+v*unit16/u*u*unit16+s*h/unit16*unit16*u := by ring
    _ ≤ i*unit16*u+v*unit16*unit16+s*h*u := add_le_add (add_le_add le_rfl x) y
    _ = _ := by ring

private theorem cons_drop {α : Type} {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) :
    l.drop i = a::l.drop (i+1) := by
  obtain ⟨hi,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons hi,e]

theorem pass_law {U H s i : ℕ → ℤ} {size u : ℕ} {c t : List (ℤ × ℤ)} (len : c.length = size)
    (get : ∀ j < size, c[j]? = some (s (j+1),i (j+1))) (hc : Charges c) (old : t.length = u)
    (past : ∀ k < u, t[u-1-k]? = some (U k,H k)) (ht : Past t) :
    PassLaw U H s i size u (passBy c t u) := by
  refine ⟨?_,fun k hk ↦ ?_⟩
  · change runPass _ (t.drop (u-0)) = 0
    rw [show t.drop (u-0) = [] from List.drop_eq_nil_of_le (by omega),run_right]
  have hk := mem_range.mp hk
  have b := past k hk
  have live := ht _ (List.mem_of_getElem? b)
  have nn : 0 ≤ runPass (c.drop (u-k)) (t.drop (u-k)) := runPass_nn
    (fun e he ↦ hc e (List.mem_of_mem_drop he)) fun e he ↦ ht e (List.mem_of_mem_drop he)
  have old' := cons_drop b
  rw [show u-1-k = u-(k+1) by omega,show u-(k+1)+1 = u-k by omega] at old'
  dsimp only [passBy]
  by_cases le : u-k ≤ size
  · have g := get (u-k-1) (by omega)
    have new := cons_drop g
    rw [show u-k-1+1 = u-k by omega] at g new
    rw [show u-k-1 = u-(k+1) by omega] at new
    have sg := hc _ (List.mem_of_getElem? g)
    rw [g,Option.getD_some,ite_eq_left le,ite_eq_left le,new,old',runPass]
    exact ⟨live.1,nn,⟨sg.1,le_rfl⟩,⟨sg.2,le_rfl⟩,floors live.1⟩
  rw [List.getElem?_eq_none (by omega : c.length ≤ u-k-1),Option.getD_none,ite_eq_right le,ite_eq_right le,
    List.drop_eq_nil_of_le (by omega : c.length ≤ u-(k+1)),List.drop_eq_nil_of_le (by omega : c.length ≤ u-k),
    run_left,run_left]
  exact ⟨live.1,le_rfl,⟨le_rfl,le_rfl⟩,⟨le_rfl,le_rfl⟩,by simp⟩

section Past
variable (a b : ℤ) {rows : List Slot}

private theorem hist_succ {k : ℕ} {x : Slot} (h : rows[k]? = some x) :
    hist a b (rows.take (k+1)) =
      (x.cap,height a b x (hist a b (rows.take k)))::hist a b (rows.take k) := by
  rw [List.take_add_one,h]
  simp [hist]

theorem hist_length (rows : List Slot) : (hist a b rows).length = rows.length := by
  induction rows using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih => simpa [hist] using ih

theorem hist_get {u : ℕ} (hu : u ≤ rows.length) {k : ℕ} (hk : k < u) :
    (hist a b (rows.take u))[u-1-k]? =
      some ((slotAt rows k).cap,height a b (slotAt rows k) (hist a b (rows.take k))) := by
  induction u with
  | zero => omega
  | succ u ih =>
    have e := List.getElem?_eq_getElem (l := rows) (show u < rows.length by omega)
    rw [hist_succ a b e]
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|lt
    · rw [show k+1-1-k = 0 by omega,List.getElem?_cons_zero,slotAt,e,Option.getD_some]
    rw [show u+1-1-k = u-1-k+1 by omega,List.getElem?_cons_succ]
    exact ih (by omega) lt

end Past

section Rows
variable {κ : Type} {m : Menu} {R : RateTable} {S : FloorTable} {C : ChainTable}
variable {codes : Forest → Code} {L : List (Code × κ)} {T : RunTable} {D : BillTable}
variable {mode : Bool} {p : Forest}

/-- The charges of a label are the lower ends that `PlanLaw` compares with, in its own order. -/
structure Charged (codes : Forest → Code) (L : List (Code × κ)) (T : RunTable) (C : ChainTable)
    (D : BillTable) (q : Forest) (c : List (ℤ × ℤ)) : Prop where
  len : c.length = nodes q
  get : ∀ j < nodes q, c[j]? = some (lowStep codes T C q (j+1),lowInc codes L T C D q (j+1))

/-- What the rows of a plan have to say. Any faster reader only has to meet this. -/
structure RowLaw (R : RateTable) (S : FloorTable) (C : ChainTable) (codes : Forest → Code)
    (L : List (Code × κ)) (T : RunTable) (D : BillTable) (mode : Bool) (p : Forest)
    (rows : List Slot) (last : List (ℤ × ℤ)) : Prop where
  len : rows.length = nodes p
  cap : ∀ k < nodes p, (slotAt rows k).cap = capN R (Hint.read mode p k)
  stored : ∀ k < nodes p, (slotAt rows k).stored = storedN S C (Hint.read mode p k)
  kid : ∀ k < nodes p, Charged codes L T C D (kid p k) (slotAt rows k).kid
  last : Charged codes L T C D p last

/-- **Plans by rule.** The signs are hypotheses. The last one is the payment of the label itself. -/
theorem plan_sound {rows : List Slot} {last : List (ℤ × ℤ)} (ne : p ≠ .nil)
    (h : RowLaw R S C codes L T D mode p rows last) (past : Past (hist C.a C.b rows))
    (kids : ∀ x ∈ rows, Charges x.kid) (own : Charges last)
    (fin : (unit16+S.slack mode p 0)*R.rate mode p 0 ≤ runPass last (hist C.a C.b rows)*unit16) :
    PlanLaw R S C codes L T D mode p (planBy C.a C.b rows last) := by
  have pos : 0 < nodes p := by cases p <;> simp_all [nodes]
  have whole : hist C.a C.b (rows.take (nodes p)) = hist C.a C.b rows := by
    rw [List.take_of_length_le h.len.le]
  have get {u : ℕ} (hu : u ≤ nodes p) {k : ℕ} (hk : k < u) :
      (hist C.a C.b (rows.take u))[u-1-k]? =
        some (capN R (Hint.read mode p k),(planBy C.a C.b rows last).H k) := by
    rw [hist_get C.a C.b (hu.trans h.len.ge) hk,h.cap k (hk.trans_le hu)]
    rfl
  have live {k : ℕ} (hk : k < nodes p) :
      0 < capN R (Hint.read mode p k) ∧ 0 ≤ (planBy C.a C.b rows last).H k := by
    have g := get le_rfl hk
    rw [whole] at g
    exact past _ (List.mem_of_getElem? g)
  have part {u : ℕ} (hu : u ≤ nodes p) : Past (hist C.a C.b (rows.take u)) := fun e he ↦ by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    rw [hist_length,List.length_take] at hi
    have g := get hu (show u-1-i < u by omega)
    rw [show u-1-(u-1-i) = i by omega] at g
    obtain ⟨_,g⟩ := List.getElem?_eq_some_iff.mp g
    rw [g]
    exact live (by omega)
  have size {u : ℕ} (hu : u ≤ nodes p) : (hist C.a C.b (rows.take u)).length = u := by
    rw [hist_length,List.length_take,h.len,min_eq_left hu]
  have mem {k : ℕ} (hk : k < nodes p) : slotAt rows k ∈ rows := by
    rw [slotAt,List.getElem?_eq_getElem (h.len.symm ▸ hk),Option.getD_some]
    exact List.getElem_mem _
  have inner {k : ℕ} (hk : k+1 < nodes p) : (planBy C.a C.b rows last).pass (k+1) =
      passBy (slotAt rows (k+1)).kid (hist C.a C.b (rows.take (k+1))) (k+1) := by
    have e : Nat.beq (k+1) rows.length = false := by
      rw [h.len,Bool.eq_false_iff,ne_eq,Nat.beq_eq]
      omega
    simp only [planBy,e,Bool.cond_false]
  have outer : (planBy C.a C.b rows last).pass (nodes p) = passBy last (hist C.a C.b rows) (nodes p) := by
    have e : Nat.beq (nodes p) rows.length = true := by rw [h.len,Nat.beq_eq]
    simp only [planBy,e,Bool.cond_true,whole]
  refine ⟨fun k hk ↦ (live (mem_range.mp hk)).symm,(h.stored 0 pos).le,fun k _ hk ↦ ?_,?_,?_⟩
  · have ch := h.kid (k+1) hk
    have capped := (live hk).1
    have now : (planBy C.a C.b rows last).H (k+1) = max ((match (slotAt rows (k+1)).kid with
        | [] => C.a*unit16+C.b*(planBy C.a C.b rows last).H k
        | e::c => runPass (e::c) (hist C.a C.b (rows.take (k+1)))*unit16)/
          capN R (Hint.read mode p (k+1))-unit16) (storedN S C (Hint.read mode p (k+1))) := by
      have g := cons_drop (get hk.le (Nat.lt_succ_self k))
      rw [show k+1-1-k = 0 by omega,List.drop_zero] at g
      change height C.a C.b (slotAt rows (k+1)) (hist C.a C.b (rows.take (k+1))) = _
      rw [g,height,h.cap _ hk,h.stored _ hk]
    refine ⟨fun e ↦ ?_,fun e ↦ ⟨?_,?_⟩⟩
    · have none : (slotAt rows (k+1)).kid = [] := List.length_eq_zero_iff.mp (by rw [ch.len,e]; rfl)
      rw [now,none]
      rcases max_choice ((C.a*unit16+C.b*(planBy C.a C.b rows last).H k)/
        capN R (Hint.read mode p (k+1))-unit16) (storedN S C (Hint.read mode p (k+1))) with c|c
      · refine .inr ?_
        dsimp only
        rw [c,sub_add_cancel]
        exact Int.ediv_mul_le _ capped.ne'
      exact .inl c.le
    · rw [inner hk]
      exact pass_law ch.len ch.get (kids _ (mem hk)) (size hk.le) (fun j hj ↦ get hk.le hj) (part hk.le)
    rw [inner hk,now]
    cases c : (slotAt rows (k+1)).kid with
    | nil =>
      have z := ch.len
      rw [c] at z
      cases f : kid p (k+1) with
      | nil => exact False.elim (e f)
      | node => rw [f] at z; simp [nodes] at z
    | cons d l =>
      dsimp only [passBy]
      rw [Nat.sub_self,List.drop_zero,List.drop_zero]
      rcases max_choice (runPass (d::l) (hist C.a C.b (rows.take (k+1)))*unit16/
        capN R (Hint.read mode p (k+1))-unit16) (storedN S C (Hint.read mode p (k+1))) with q|q
      · refine .inr ?_
        rw [q,sub_add_cancel]
        exact Int.ediv_mul_le _ capped.ne'
      exact .inl q.le
  · rw [outer,← whole]
    exact pass_law h.last.len h.last.get own (size le_rfl) (fun j hj ↦ get le_rfl hj) (part le_rfl)
  rw [outer]
  dsimp only [passBy]
  rwa [Nat.sub_self,List.drop_zero,List.drop_zero]

/-! ## The charges of a label -/

section Build
variable (codes : Forest → Code) (paid : Code → Bool) (T : RunTable) (C : ChainTable) (D : BillTable)

/-- The charge of the suffix `g` with `j` vertices. An unpaid label adds its retained sum only. -/
def charge (j : ℕ) (g : Forest) : ℤ × ℤ :=
  ((bif Nat.beq j 1 then C.b else 0)+T.keep (codes g),
    (bif Nat.beq j 1 then C.a else 0)+(T.keep (codes g)+bif paid (codes g) then D.lo (codes g) else 0))

def chargesTo (ch : ℕ → Forest → ℤ × ℤ) : ℕ → Forest → List (ℤ × ℤ) → List (ℤ × ℤ)
  | 0, _, acc => acc
  | n+1, g, acc => chargesTo ch n (promote g) (ch (n+1) g::acc)

/-- One walk down the promotions of `q`. -/
def chargesOf (q : Forest) : List (ℤ × ℤ) := chargesTo (charge codes paid T C D) (nodes q) q []

end Build

private theorem chargesTo_eq (ch : ℕ → Forest → ℤ × ℤ) (n : ℕ) (g : Forest) (acc : List (ℤ × ℤ)) :
    chargesTo ch n g acc =
      (List.range n).map (fun i ↦ ch (i+1) (Context.trim (n-(i+1)) g))++acc := by
  induction n generalizing g acc with
  | zero => rfl
  | succ n ih =>
    rw [chargesTo,ih,List.range_succ,List.map_append,List.map_singleton,List.append_assoc,
      List.singleton_append,Nat.sub_self]
    refine congrArg₂ (·++·) (List.map_congr_left fun i hi ↦ ?_) rfl
    have lt := List.mem_range.mp hi
    rw [show n+1-(i+1) = n-(i+1)+1 by omega,Context.trim,Context.trim,Function.iterate_succ_apply]

private theorem beq_one (j : ℕ) (x : ℤ) : (bif Nat.beq j 1 then x else 0) = if j = 1 then x else 0 := by
  by_cases h : j = 1
  · subst h; rfl
  rw [ite_eq_right h,show Nat.beq j 1 = false from Bool.eq_false_iff.mpr fun e ↦ h (Nat.beq_eq.mp e),
    Bool.cond_false]

/-- The two rejected labels, and all other unpaid ones, never contribute a bill. -/
theorem charge_eq {paid : Code → Bool} (hp : ∀ c, paid c = (pickOf L c).isSome) (q : Forest) (j : ℕ) :
    charge codes paid T C D j (Context.trim (nodes q-j) q) =
      (lowStep codes T C q j,lowInc codes L T C D q j) := by
  simp only [charge,lowStep,lowInc,beq_one,hp]
  cases pickOf L (codes (Context.trim (nodes q-j) q)) <;> simp

theorem charges_law {paid : Code → Bool} (hp : ∀ c, paid c = (pickOf L c).isSome) (q : Forest) :
    Charged codes L T C D q (chargesOf codes paid T C D q) := by
  constructor
  · simp [chargesOf,chargesTo_eq]
  intro j hj
  rw [chargesOf,chargesTo_eq,List.append_nil,List.getElem?_map,List.getElem?_range hj,Option.map_some,
    charge_eq hp]

/-! ## Growing a label by its last vertex

The trace of a label is read once. All that a prefix passes on is its last hint and the list of its
ceilings and heights, and one more vertex adds one hint and one height. -/

/-- One step of `Hint.read`. -/
def hintNext (mode : Bool) (h : Hint) (e : Context.Entry) : Hint :=
  match e.2 with
  | .nil => h.advance
  | .node c f => .seen (mode && e.1) (.node c f) 0

theorem read_succ (mode : Bool) (p : Forest) (k : ℕ) : Hint.read mode p (k+1) =
    hintNext mode (Hint.read mode p k) ((Context.trace p)[k+1]?.getD (false,.nil)) := by
  rw [Hint.read]
  generalize (Context.trace p)[k+1]?.getD (false,.nil) = e
  obtain ⟨b,q⟩ := e
  cases q <;> simp [hintNext]

/-- The first position has no hint before it. -/
def stepHint (mode : Bool) : Option Hint → Context.Entry → Hint
  | none, _ => .initial (if mode then 0 else 1)
  | some h, e => hintNext mode h e

abbrev State := Option Hint × List (ℤ × ℤ)

section Build
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)

def slotOf (h : Hint) (q : Forest) : Slot := ⟨capN R h,storedN S C h,ch q⟩

def slotsFrom : Option Hint → List Context.Entry → List Slot
  | _, [] => []
  | h, e::l => slotOf R S C ch (stepHint mode h e) e.2::slotsFrom (some (stepHint mode h e)) l

def slotsOf (p : Forest) : List Slot := slotsFrom R S C ch mode none (Context.trace p)

/-- One more vertex. The old heights are used and not computed again. -/
def grow (x : State) (e : Context.Entry) : State :=
  (some (stepHint mode x.1 e),
    (capN R (stepHint mode x.1 e),height C.a C.b (slotOf R S C ch (stepHint mode x.1 e) e.2) x.2)::x.2)

/-- What a label passes on to the labels it is a prefix of. -/
def state (p : Forest) : State := (Context.trace p).foldl (grow R S C ch mode) (none,[])

/-- The plan that a site table holds in place of literal entries. -/
def planRule (p : Forest) : PlanTable := planBy C.a C.b (slotsOf R S C ch mode p) (ch p)

/-- The value that pays the label: the last entry of its own pass, on the heights of the state `x`. -/
def topValue (p : Forest) (x : State) : ℤ := runPass (ch p) x.2

end Build

section Extend
variable {ch : Forest → List (ℤ × ℤ)} {q : Forest} {e : Context.Entry}

theorem state_nil : state R S C ch mode .nil = (none,[]) := rfl

/-- **The state of a label is one step from the state of its prefix.** -/
theorem state_extend (h : Context.trace p = Context.trace q++[e]) :
    state R S C ch mode p = grow R S C ch mode (state R S C ch mode q) e := by
  unfold state
  rw [h,List.foldl_append]
  rfl

private theorem state_from (l : List Context.Entry) (h : Option Hint) (t : List (ℤ × ℤ)) :
    (l.foldl (grow R S C ch mode) (h,t)).2 =
      (slotsFrom R S C ch mode h l).foldl (fun t x ↦ (x.cap,height C.a C.b x t)::t) t := by
  induction l generalizing h t with
  | nil => rfl
  | cons e l ih => exact ih _ _

theorem state_hist (p : Forest) :
    (state R S C ch mode p).2 = hist C.a C.b (slotsOf R S C ch mode p) := state_from _ _ _

private theorem from_append (l l' : List Context.Entry) (h : Option Hint) :
    ∃ h', slotsFrom R S C ch mode h (l++l') =
      slotsFrom R S C ch mode h l++slotsFrom R S C ch mode h' l' := by
  induction l generalizing h with
  | nil => exact ⟨h,rfl⟩
  | cons e l ih =>
    obtain ⟨h',eq⟩ := ih (some (stepHint mode h e))
    exact ⟨h',by rw [List.cons_append,slotsFrom,eq,slotsFrom,List.cons_append]⟩

private theorem from_length (l : List Context.Entry) (h : Option Hint) :
    (slotsFrom R S C ch mode h l).length = l.length := by
  induction l generalizing h with
  | nil => rfl
  | cons e l ih => rw [slotsFrom,List.length_cons,List.length_cons,ih]

theorem slots_length (p : Forest) : (slotsOf R S C ch mode p).length = nodes p := by
  rw [slotsOf,from_length,Context.trace,Context.scan_length]

/-- The heights of a prefix are those of the label, position by position. -/
theorem heights_extend (h : Context.trace p = Context.trace q++[e]) {k : ℕ} (hk : k < nodes q) :
    (planRule R S C ch mode p).H k = (planRule R S C ch mode q).H k := by
  obtain ⟨h',eq⟩ := from_append (R := R) (S := S) (C := C) (ch := ch) (mode := mode)
    (Context.trace q) [e] none
  have len := slots_length (R := R) (S := S) (C := C) (ch := ch) (mode := mode) q
  rw [← h] at eq
  change slotsOf R S C ch mode p = slotsOf R S C ch mode q++_ at eq
  simp only [planRule,planBy,slotAt]
  rw [eq,List.getElem?_append_left (by omega),List.take_append_of_le_length (by omega)]

private def before (mode : Bool) (p : Forest) : ℕ → Option Hint
  | 0 => none
  | k+1 => some (Hint.read mode p k)

private theorem slots_from (l : List Context.Entry) (o : ℕ) (h : (Context.trace p).drop o = l) (k : ℕ)
    (hk : k < l.length) : (slotsFrom R S C ch mode (before mode p o) l)[k]? =
      some (slotOf R S C ch (Hint.read mode p (o+k)) (kid p (o+k))) := by
  induction l generalizing o k with
  | nil => simp at hk
  | cons e l ih =>
    have he : (Context.trace p)[o]? = some e := by rw [← List.head?_drop,h]; rfl
    have next : stepHint mode (before mode p o) e = Hint.read mode p o := by
      cases o with
      | zero => rfl
      | succ o => rw [read_succ,he,Option.getD_some]; rfl
    have rest : (Context.trace p).drop (o+1) = l := by
      have t := congrArg List.tail h
      rwa [List.tail_drop] at t
    rw [slotsFrom,next]
    cases k with
    | zero => rw [List.getElem?_cons_zero,Nat.add_zero,kid,he,Option.getD_some]
    | succ k =>
      rw [List.getElem?_cons_succ,show o+(k+1) = o+1+k by omega]
      exact ih (o+1) rest k (by simpa using hk)

theorem slots_get {k : ℕ} (hk : k < nodes p) : (slotsOf R S C ch mode p)[k]? =
    some (slotOf R S C ch (Hint.read mode p k) (kid p k)) := by
  have g := slots_from (R := R) (S := S) (C := C) (ch := ch) (mode := mode) (Context.trace p) 0 rfl k
    (by rwa [Context.trace,Context.scan_length])
  rwa [Nat.zero_add] at g

/-- The rule reads exactly the ceilings, stored slacks and charges that `PlanLaw` names. -/
theorem rows_law (kids : ∀ k < nodes p, Charged codes L T C D (kid p k) (ch (kid p k)))
    (own : Charged codes L T C D p (ch p)) :
    RowLaw R S C codes L T D mode p (slotsOf R S C ch mode p) (ch p) := by
  have all (k : ℕ) (hk : k < nodes p) : slotAt (slotsOf R S C ch mode p) k =
      slotOf R S C ch (Hint.read mode p k) (kid p k) := by rw [slotAt,slots_get hk,Option.getD_some]
  exact ⟨slots_length p,fun k hk ↦ by rw [all k hk]; rfl,fun k hk ↦ by rw [all k hk]; rfl,
    fun k hk ↦ by rw [all k hk]; exact kids k hk,own⟩

/-! ## With every sign tested for the plan itself -/

def pairOk (e : ℤ × ℤ) : Bool := decide (0 ≤ e.1) && decide (0 ≤ e.2)

/-- The payment of the label itself. -/
def payOk (R : RateTable) (S : FloorTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool) (p : Forest)
    (x : State) : Bool :=
  decide ((unit16+S.slack mode p 0)*R.rate mode p 0 ≤ topValue ch p x*unit16)

/-- One test for one label and mode: signs of ceilings, heights, steps and increments, then the payment. -/
def planOk (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)
    (p : Forest) : Bool :=
  (state R S C ch mode p).2.all (fun e ↦ decide (0 < e.1) && decide (0 ≤ e.2)) &&
    (slotsOf R S C ch mode p).all (fun x ↦ x.kid.all pairOk) && (ch p).all pairOk &&
    payOk R S ch mode p (state R S C ch mode p)

theorem planOk_sound (hch : ∀ q, Charged codes L T C D q (ch q)) (ne : p ≠ .nil)
    (h : planOk R S C ch mode p = true) :
    PlanLaw R S C codes L T D mode p (planRule R S C ch mode p) := by
  simp only [planOk,payOk,pairOk,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,topValue,
    state_hist] at h
  exact plan_sound ne (rows_law (fun _ _ ↦ hch _) (hch p)) h.1.1.1 h.1.1.2 h.1.2 h.2

/-! ## With the signs taken from laws of the labels -/

private theorem kid_listed (hp : p ∈ m.labels) {k : ℕ} (hk : k < nodes p) : kid p k ∈ m.labels := by
  have t : k < (Context.trace p).length := by rwa [Context.trace,Context.scan_length]
  rw [kid,List.getElem?_eq_getElem t,Option.getD_some]
  exact m.internal p hp _ (List.mem_map_of_mem (List.getElem_mem t))

/-- Every `.seen` hint of a listed label names a listed, nonempty label. -/
theorem read_listed (hp : p ∈ m.labels) (mode : Bool) (k : ℕ) :
    match Hint.read mode p k with
    | .initial _ => True
    | .seen _ q _ => q ∈ m.labels ∧ q ≠ .nil := by
  induction k with
  | zero => rw [Hint.read]; trivial
  | succ k ih =>
    rw [read_succ]
    cases e : (Context.trace p)[k+1]? with
    | none =>
      rw [Option.getD_none,hintNext]
      revert ih
      cases Hint.read mode p k <;> exact id
    | some x =>
      obtain ⟨b,q⟩ := x
      rw [Option.getD_some]
      cases q with
      | nil =>
        rw [hintNext]
        revert ih
        cases Hint.read mode p k <;> exact id
      | node c f =>
        exact ⟨m.internal p hp _ (List.mem_map_of_mem (List.mem_of_getElem? e)),by simp⟩

theorem cap_pos (hr : RateLaw m R) (hp : p ∈ m.labels) (mode : Bool) (k : ℕ) :
    0 < capN R (Hint.read mode p k) := by
  have base : (0:ℤ) < baseN := by decide
  have h := read_listed hp mode k
  revert h
  cases Hint.read mode p k with
  | initial d =>
    intro _
    rw [capN]
    split
    · obtain ⟨a,_,b⟩ := (hr.1 .nil m.empty d (mem_range.mpr (by omega))).1 false
      exact base.trans_le (a.trans b)
    exact base
  | seen masked q d =>
    intro h
    rw [capN]
    split
    · obtain ⟨a,b,_⟩ := (hr.1 q h.1 d (mem_range.mpr (by omega))).1 false
      cases masked
      · exact base.trans_le a
      exact base.trans_le (a.trans b)
    exact base

theorem stored_nn (hc : ChainLaw m R S C) (low : ∀ f ∈ m.labels, 0 ≤ S.lower f 0) (hp : p ∈ m.labels)
    (mode : Bool) (k : ℕ) : 0 ≤ storedN S C (Hint.read mode p k) := by
  have z (d : ℕ) (hd : d ≤ 4) : 0 ≤ C.z d := hc.2.1 d (mem_range.mpr (by omega))
  have h := read_listed hp mode k
  revert h
  cases Hint.read mode p k with
  | initial d =>
    intro _
    rw [storedN]
    split
    · exact le_min (z _ (by omega)) (low _ m.empty)
    exact z _ (by omega)
  | seen masked q d =>
    intro h
    rw [storedN]
    split
    · split
      · rename_i zero
        subst zero
        cases masked
        · exact (hc.2.2.2.2 q h.1 h.2 false).1 0 (by simp)
        exact low q h.1
      exact le_max_of_le_right (z _ (by omega))
    exact z _ (by omega)

private theorem height_stored (a b : ℤ) (x : Slot) (t : List (ℤ × ℤ)) : x.stored ≤ height a b x t := by
  rcases t with _|⟨⟨u,h⟩,t⟩
  · exact le_rfl
  exact le_max_right _ _

/-- The base bound in `ChainLaw` implies that `C.a` is nonnegative. -/
theorem chain_a (hc : ChainLaw m R S C) : 0 ≤ C.a := by
  have z := hc.2.1 4 (by simp)
  have e : 0 ≤ (C.a-baseN)*unit16 := (mul_nonneg z (sub_nonneg.mpr hc.1.2.1.le)).trans hc.1.2.2.2
  have u : (0:ℤ) < unit16 := by decide
  have b : (0:ℤ) ≤ baseN := by decide
  have := nonneg_of_mul_nonneg_left e u
  omega

theorem charges_nn (hc : ChainLaw m R S C) (keep : ∀ g ∈ m.labels, 0 ≤ T.keep (codes g))
    (bill : ∀ x ∈ L, 0 ≤ T.keep x.1+D.lo x.1) (hq : q ∈ m.labels) {c : List (ℤ × ℤ)}
    (law : Charged codes L T C D q c) : Charges c := by
  intro e he
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
  have g := law.get j (law.len ▸ hj)
  rw [List.getElem?_eq_getElem hj,Option.some.injEq] at g
  rw [g]
  have k := keep _ (trim_mem hq (nodes q-(j+1)))
  constructor
  · refine add_nonneg ?_ k
    split
    · exact hc.1.1
    exact le_rfl
  refine add_nonneg ?_ ?_
  · split
    · exact chain_a hc
    exact le_rfl
  cases e : pickOf L (codes (Context.trim (nodes q-(j+1)) q)) with
  | none => simpa using k
  | some i => simpa using bill _ (pickOf_mem e)

/-- **Plans by rule from the site laws.** Ceilings come from `RateLaw`, stored slacks from `ChainLaw`, paid
increments from `BillLaw`. What is left for a label and mode is one inequality. -/
theorem plan_of_laws (hr : RateLaw m R) (hc : ChainLaw m R S C) (low : ∀ f ∈ m.labels, 0 ≤ S.lower f 0)
    (keep : ∀ g ∈ m.labels, 0 ≤ T.keep (codes g)) (bill : ∀ x ∈ L, 0 ≤ T.keep x.1+D.lo x.1)
    (hch : ∀ q ∈ m.labels, Charged codes L T C D q (ch q)) (mem : p ∈ m.labels) (ne : p ≠ .nil)
    (fin : payOk R S ch mode p (state R S C ch mode p) = true) :
    PlanLaw R S C codes L T D mode p (planRule R S C ch mode p) := by
  have law : RowLaw R S C codes L T D mode p (slotsOf R S C ch mode p) (ch p) :=
    rows_law (fun _ hk ↦ hch _ (kid_listed mem hk)) (hch p mem)
  rw [payOk,decide_eq_true_eq,topValue,state_hist] at fin
  refine plan_sound ne law (fun e he ↦ ?_) (fun x hx ↦ ?_) (charges_nn hc keep bill mem (hch p mem)) fin
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem he
    rw [hist_length,law.len] at hi
    have g := hist_get C.a C.b (rows := slotsOf R S C ch mode p) law.len.ge
      (show nodes p-1-i < nodes p by omega)
    rw [show nodes p-1-(nodes p-1-i) = i by omega,List.take_of_length_le law.len.le] at g
    obtain ⟨_,g⟩ := List.getElem?_eq_some_iff.mp g
    rw [g,law.cap _ (by omega)]
    refine ⟨cap_pos hr mem mode _,le_trans ?_ (height_stored ..)⟩
    rw [law.stored _ (by omega)]
    exact stored_nn hc low mem mode _
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
  have lt : i < nodes p := law.len ▸ hi
  have g := slots_get (R := R) (S := S) (C := C) (ch := ch) (mode := mode) lt
  rw [List.getElem?_eq_getElem hi,Option.some.injEq] at g
  rw [g]
  exact charges_nn hc keep bill (kid_listed mem lt) (hch _ (kid_listed mem lt))

/-- **A label extends the plan of its prefix.** `x` is what the prefix `q` has passed on. One step gives the
state of `p`, and one inequality on that state gives `PlanLaw` for `p`. The heights of `q` are reused. -/
theorem plan_extends (hr : RateLaw m R) (hc : ChainLaw m R S C) (low : ∀ f ∈ m.labels, 0 ≤ S.lower f 0)
    (keep : ∀ g ∈ m.labels, 0 ≤ T.keep (codes g)) (bill : ∀ x ∈ L, 0 ≤ T.keep x.1+D.lo x.1)
    (hch : ∀ q ∈ m.labels, Charged codes L T C D q (ch q)) (mem : p ∈ m.labels)
    (one : Context.trace p = Context.trace q++[e]) {x : State} (hx : x = state R S C ch mode q)
    (fin : payOk R S ch mode p (grow R S C ch mode x e) = true) :
    grow R S C ch mode x e = state R S C ch mode p ∧
      PlanLaw R S C codes L T D mode p (planRule R S C ch mode p) := by
  have eq : grow R S C ch mode x e = state R S C ch mode p := by rw [hx,state_extend one]
  refine ⟨eq,plan_of_laws hr hc low keep bill hch mem ?_ (eq ▸ fin)⟩
  rintro rfl
  simpa [Context.trace,Context.scan] using congrArg List.length one

end Extend
end Rows
end Domino.Motif.Bind.Rule
