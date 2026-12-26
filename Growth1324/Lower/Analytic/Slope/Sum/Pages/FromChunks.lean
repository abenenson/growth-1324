module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.WeightedSums

/-! # A page from chunks of labels

A chunk is a short list of entries. `chunkOk` adds its rows with `addPart` and compares
the running numbers with twenty-five published cells: twelve for the promoted rows, twelve for the stopped rows and the
absolute tolls. The published cells only have to contain what was added, so they may be rounded outward.

Every read goes through `Option`. A missing rate, promoted row or stopped row gives `false` before any number is used.

* Given `Binds`, distinct listed labels, matching rates and sound records, `chunk_facts` turns acceptance into enclosures for the exact sums.
* `WideFacts.join`, `WideFacts.total`: chunks and pages add up. The stopped rows stay in twelve sums.
* `WideFacts.close`: the stopped rows are contracted once, at the end, into the fourteen cells of `rising_of_sums`. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (nf nf_eq dig)
open Arith.Pack.Stored (Rec Row RecFacts)
noncomputable section
set_option maxRecDepth 8192

/-! ## 1. The Boolean -/

/-- Twenty-five cells. -/
structure Wide where
  prom : Row
  stop : Row
  mass : C20

/-- The continuation of a chunk: the three numbers of the promoted rows and the three of the stopped rows. -/
abbrev Next := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def addDepth (e : Entry) : List ℕ → Next → Next
  | [], k => k
  | d :: ds, k => fun A R T B S U ↦
    match e.w[d]?, e.r.prom[d]?, e.r.stop[d]? with
    | some w, some x, some y =>
      addPart w.masked w.parent x A R T fun A R T ↦ addPart w.plain w.masked y B S U fun B S U ↦
        addDepth e ds k A R T B S U
    | _, _, _ => false

def addEntries : List Entry → Next → Next
  | [], k => k
  | e :: E, k => addDepth e [0,1,2,3,4] (addEntries E k)

/-- Check limb `k` against a cell. In `outOk`, `low` is the offset plus the error for `n` rows and `high` is twice that error. -/
def limbOk (A R low high k : ℕ) (c : C20) : Bool :=
  c.ok && (decide (c.lo*2^66 ≤ ((Nat.mod (Nat.div A (Nat.pow 2 (Nat.mul 192 k))) (Nat.pow 2 192) : ℕ) : ℤ)-low) &&
    decide (((Nat.add (Nat.mod (Nat.div A (Nat.pow 2 (Nat.mul 192 k))) (Nat.pow 2 192))
      (Nat.mod (Nat.div R (Nat.pow 2 (Nat.mul 192 k))) (Nat.pow 2 192)) : ℕ) : ℤ)+high ≤ c.hi*2^66+low))

/-- Twelve published cells against the running numbers of `n` rows. -/
def outOk (n A R T : ℕ) (c : Row) : Bool :=
  Nat.blt (Nat.mul T topN) (Nat.pow 2 192) &&
    nf (Nat.add (Nat.mul offN T) (Nat.mul (Nat.mul 2 offN) n)) fun low ↦ nf (Nat.mul (Nat.mul 4 offN) n) fun high ↦
      (limbOk A R low high 0 c.v.empty && (limbOk A R low high 1 c.v.single && (limbOk A R low high 2 c.v.val &&
        (limbOk A R low high 3 c.v.l && (limbOk A R low high 4 c.v.tree && limbOk A R low high 5 c.v.ll))))) &&
      (limbOk A R low high 6 c.s.empty && (limbOk A R low high 7 c.s.single && (limbOk A R low high 8 c.s.val &&
        (limbOk A R low high 9 c.s.l && (limbOk A R low high 10 c.s.tree && limbOk A R low high 11 c.s.ll)))))

def massOk (n T : ℕ) (c : C20) : Bool :=
  c.ok && (decide (c.lo*2^66+2*n*10^20 ≤ (T:ℤ)*10^20) && decide ((T:ℤ)*10^20+2*n*10^20 ≤ c.hi*2^66))

/-- THE BOOLEAN OF ONE CHUNK. -/
def chunkOk (E : List Entry) (c : Wide) : Bool :=
  addEntries E (fun A R T B S U ↦ nf (Nat.mul 5 E.length) fun n ↦
    outOk n A R T c.prom && (outOk n B S U c.stop && massOk n T c.mass)) 0 0 0 0 0 0

/-! ## 2. The published cells -/

section Out
variable {A R T n : ℕ} {F : ℕ → ℝ} {M : ℝ}

theorem scale20 : ((Compact.scale (12+8) : ℤ) : ℝ) = 10^20 := by norm_num [Compact.scale]

theorem limb_sound {α ρ : ℕ → ℕ} (hA : ∀ k < 12, α k < 2^192) (hR : ∀ k < 12, ρ k < 2^192) {k : ℕ} (hk : k < 12) {r : ℝ}
    (h : (α k:ℝ)-(offN*T+2*offN*n) ≤ r*(2^66*10^20) ∧ r*(2^66*10^20) ≤ (α k:ℝ)+ρ k-offN*T+2*offN*n) {c : C20}
    (ok : limbOk (dig 192 12 α) (dig 192 12 ρ) (offN*T+2*offN*n) (4*offN*n) k c = true) : Bound c r := by
  have a : (dig 192 12 α).div (Nat.pow 2 (Nat.mul 192 k)) % (Nat.pow 2 192) = α k := Arith.Pack.Read.digit hA hk
  have b : (dig 192 12 ρ).div (Nat.pow 2 (Nat.mul 192 k)) % (Nat.pow 2 192) = ρ k := Arith.Pack.Read.digit hR hk
  simp only [limbOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨o,x,y⟩ := ok
  have x' : c.lo*2^66 ≤ ((α k : ℕ) : ℤ)-((offN*T+2*offN*n : ℕ) : ℤ) := by
    refine x.trans (le_of_eq ?_)
    exact congrArg (fun z : ℕ ↦ (z:ℤ)-((offN*T+2*offN*n : ℕ) : ℤ)) a
  have y' : ((α k+ρ k : ℕ) : ℤ)+((4*offN*n : ℕ) : ℤ) ≤ c.hi*2^66+((offN*T+2*offN*n : ℕ) : ℤ) := by
    refine (le_of_eq ?_).trans y
    exact congrArg₂ (fun z w : ℕ ↦ ((z+w : ℕ) : ℤ)+((4*offN*n : ℕ) : ℤ)) a.symm b.symm
  have x'' : (c.lo:ℝ)*2^66 ≤ (α k:ℝ)-(offN*T+2*offN*n) := by exact_mod_cast x'
  have y'' : (α k:ℝ)+ρ k+4*offN*n ≤ (c.hi:ℝ)*2^66+(offN*T+2*offN*n) := by exact_mod_cast y'
  refine ⟨o,?_⟩
  have p : (0:ℝ) < 2^66 := by positivity
  constructor
  · rw [scale20]
    refine le_of_mul_le_mul_right ?_ p
    linarith only [x'',h.1]
  rw [scale20]
  refine le_of_mul_le_mul_right ?_ p
  linarith only [y'',h.2]

set_option exponentiation.threshold 2400 in
theorem out_sound (h : Load A R T n F M) {c : Row} (ok : outOk n A R T c = true) :
    ∀ k < 12, Bound (at12 c k) (F k) := by
  obtain ⟨⟨α,ρ,rfl,rfl,q⟩,_⟩ := h
  simp only [outOk,nf_eq,Bool.and_eq_true] at ok
  obtain ⟨room,⟨a₀,a₁,a₂,a₃,a₄,a₅⟩,b₀,b₁,b₂,b₃,b₄,b₅⟩ := ok
  have room : T*topN < 2^192 := by
    have := Nat.le_of_ble_eq_true room
    exact this
  have hA := fun k hk ↦ (q k hk).1.trans_lt room
  have hR := fun k hk ↦ (q k hk).2.1.trans_lt room
  have g : ∀ k < 12, limbOk (dig 192 12 α) (dig 192 12 ρ) (offN*T+2*offN*n) (4*offN*n) k (at12 c k) = true := by
    intro k hk
    interval_cases k <;> assumption
  exact fun k hk ↦ limb_sound hA hR hk (q k hk).2.2 (g k hk)

theorem mass_sound (h : Load A R T n F M) {c : C20} (ok : massOk n T c = true) : Bound c M := by
  simp only [massOk,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨o,x,y⟩ := ok
  obtain ⟨a,b⟩ := abs_le.mp h.mass
  have x' : (c.lo:ℝ)*2^66+2*n*10^20 ≤ (T:ℝ)*10^20 := by exact_mod_cast x
  have y' : (T:ℝ)*10^20+2*n*10^20 ≤ (c.hi:ℝ)*2^66 := by exact_mod_cast y
  refine ⟨o,?_⟩
  have p : (0:ℝ) < 2^66 := by positivity
  constructor
  · rw [scale20]
    refine le_of_mul_le_mul_right ?_ p
    linarith only [x',a]
  rw [scale20]
  refine le_of_mul_le_mul_right ?_ p
  linarith only [y',b]
end Out

/-! ## 3. The rows of a chunk -/

/-- What the soundness of a chunk needs of its rows: the two weights of a row, and the rows as real functions. -/
structure Reads (E : List Entry) (toll adj : ℕ × Forest → ℝ) (P S : ℕ × Forest → ℕ → ℝ) : Prop where
  toll : ∀ e ∈ E, ∀ d < 5, ∀ w, e.w[d]? = some w → toll (d,e.u) = Real.log ((w.masked:ℝ)/w.parent)
  adj : ∀ e ∈ E, ∀ d < 5, ∀ w, e.w[d]? = some w → adj (d,e.u) = Real.log ((w.plain:ℝ)/w.masked)
  prom : ∀ e ∈ E, ∀ d < 5, ∀ x, e.r.prom[d]? = some x → ∀ k < 12, Bound (at12 x k) (P (d,e.u) k)
  stop : ∀ e ∈ E, ∀ d < 5, ∀ x, e.r.stop[d]? = some x → ∀ k < 12, Bound (at12 x k) (S (d,e.u) k)

/-- Both halves of the running state after the rows `L`, on top of what was there. -/
structure Both (toll adj : ℕ × Forest → ℝ) (P S : ℕ × Forest → ℕ → ℝ) (L : List (ℕ × Forest)) (A R T B Q U : ℕ) : Prop where
  prom : Load A R T L.length (fun k ↦ (L.map fun j ↦ toll j*P j k).sum) (L.map fun j ↦ |toll j|).sum
  stop : Load B Q U L.length (fun k ↦ (L.map fun j ↦ adj j*S j k).sum) (L.map fun j ↦ |adj j|).sum

section Rows
variable {E : List Entry} {toll adj : ℕ × Forest → ℝ} {P S : ℕ × Forest → ℕ → ℝ}

theorem depth_sound (r : Reads E toll adj P S) {e : Entry} (he : e ∈ E) {ds : List ℕ} (lt : ∀ d ∈ ds, d < 5)
    {L : List (ℕ × Forest)} {A R T B Q U : ℕ} (h : Both toll adj P S L A R T B Q U) {k : Next}
    (ok : addDepth e ds k A R T B Q U = true) :
    ∃ A R T B Q U, k A R T B Q U = true ∧ Both toll adj P S (L++ds.map fun d ↦ (d,e.u)) A R T B Q U := by
  induction ds generalizing L A R T B Q U with
  | nil => exact ⟨A,R,T,B,Q,U,ok,by simpa using h⟩
  | cons d ds ih =>
    have hd := lt d List.mem_cons_self
    unfold addDepth at ok
    split at ok
    · rename_i w x y ew ex ey
      obtain ⟨A₁,R₁,T₁,ok,h₁⟩ := part_sound (r.prom e he d hd x ex) h.prom ok
      obtain ⟨B₁,Q₁,U₁,ok,h₂⟩ := part_sound (r.stop e he d hd y ey) h.stop ok
      have n : (L++[(d,e.u)]).length = L.length+1 := by simp
      have s (g : ℕ × Forest → ℝ) : ((L++[(d,e.u)]).map g).sum = (L.map g).sum+g (d,e.u) := by simp
      have both : Both toll adj P S (L++[(d,e.u)]) A₁ R₁ T₁ B₁ Q₁ U₁ := by
        refine ⟨?_,?_⟩
        · rw [n]
          simp only [s,r.toll e he d hd w ew]
          exact h₁
        rw [n]
        simp only [s,r.adj e he d hd w ew]
        exact h₂
      obtain ⟨A,R,T,B,Q,U,ok,z⟩ := ih (fun d hd ↦ lt d (List.mem_cons_of_mem _ hd)) both ok
      refine ⟨A,R,T,B,Q,U,ok,?_⟩
      rw [List.append_assoc] at z
      exact z
    exact absurd ok Bool.false_ne_true

theorem entries_sound (r : Reads E toll adj P S) {D : List Entry} (sub : ∀ e ∈ D, e ∈ E) {L : List (ℕ × Forest)}
    {A R T B Q U : ℕ} (h : Both toll adj P S L A R T B Q U) {k : Next} (ok : addEntries D k A R T B Q U = true) :
    ∃ A R T B Q U, k A R T B Q U = true ∧ Both toll adj P S (L++rowsOf D) A R T B Q U := by
  induction D generalizing L A R T B Q U with
  | nil => exact ⟨A,R,T,B,Q,U,ok,by simpa [rowsOf] using h⟩
  | cons e D ih =>
    obtain ⟨A,R,T,B,Q,U,ok,z⟩ := depth_sound r (sub e List.mem_cons_self)
      (fun d hd ↦ by simp only [List.mem_cons,List.not_mem_nil,or_false] at hd; omega) h ok
    obtain ⟨A,R,T,B,Q,U,ok,z⟩ := ih (fun e he ↦ sub e (List.mem_cons_of_mem _ he)) z ok
    refine ⟨A,R,T,B,Q,U,ok,?_⟩
    rw [List.append_assoc] at z
    exact z

theorem rows_length (D : List Entry) : (rowsOf D).length = 5*D.length := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    have : rowsOf (e :: D) = ((List.range 5).map fun d ↦ (d,e.u))++rowsOf D := rfl
    rw [this,List.length_append,ih,List.length_map,List.length_range,List.length_cons]
    omega

/-- Given `Reads` for the weights and row enclosures, an accepted chunk encloses the sums over its list of rows. -/
theorem chunk_list (r : Reads E toll adj P S) {c : Wide} (ok : chunkOk E c = true) :
    (∀ k < 12, Bound (at12 c.prom k) (((rowsOf E).map fun j ↦ toll j*P j k).sum)) ∧
    (∀ k < 12, Bound (at12 c.stop k) (((rowsOf E).map fun j ↦ adj j*S j k).sum)) ∧
    Bound c.mass (((rowsOf E).map fun j ↦ |toll j|).sum) := by
  have start : Both toll adj P S [] 0 0 0 0 0 0 := ⟨by simpa using Load.zero,by simpa using Load.zero⟩
  obtain ⟨A,R,T,B,Q,U,ok,h⟩ := entries_sound r (fun _ h ↦ h) start ok
  rw [List.nil_append] at h
  obtain ⟨p,q⟩ := h
  rw [rows_length] at p q
  simp only [nf_eq,Bool.and_eq_true] at ok
  obtain ⟨a,b,m⟩ := ok
  exact ⟨out_sound p a,out_sound q b,mass_sound p m⟩
end Rows

/-! ## 4. The exact sums over the labels of a chunk -/

variable {m : Menu} (f : Frozen m)

/-- The twenty-five exact sums over the rows `R` lie in the cells. -/
structure WideFacts (R : Finset (ℕ × Forest)) (c : Wide) : Prop where
  prom : ∀ k < 12, Bound (at12 c.prom k) (∑ j ∈ R, (f.rates j.1).toll j.2*num12 (rowLine 0 j.1 j.2) k)
  stop : ∀ k < 12, Bound (at12 c.stop k) (∑ j ∈ R, (f.rates j.1).adjust j.2*num12 (eventSource false j.2 j.1) k)
  mass : Bound c.mass (∑ j ∈ R, |(f.rates j.1).toll j.2|)

variable {f}

theorem toll_log {t : Ticks} (hf : Binds f t) {d : ℕ} {u : Forest} (l : Listed f d u) :
    (f.rates d).toll u = Real.log ((t true u d:ℝ)/t true (promote u) d) := by
  have k : u ∈ m.labels := (Finset.mem_erase.mp l.2).2
  have k' := m.closed u k
  simp only [Rates.toll,Frozen.rates,m.exact_label k,m.exact_label k']
  rw [hf.table true u k d l.1,hf.table true _ k' d l.1,div_div_div_cancel_right₀ (by norm_num)]

theorem adjust_log {t : Ticks} (hf : Binds f t) {d : ℕ} {u : Forest} (l : Listed f d u) :
    (f.rates d).adjust u = Real.log ((t false u d:ℝ)/t true u d) := by
  have k : u ∈ m.labels := (Finset.mem_erase.mp l.2).2
  simp only [Rates.adjust,Frozen.rates,m.exact_label k]
  rw [hf.table false u k d l.1,hf.table true u k d l.1,div_div_div_cancel_right₀ (by norm_num)]

/-- THE CHUNK. Its labels are listed and distinct, its rates are those of the table, its records are sound, and one
Boolean is accepted. -/
theorem chunk_facts {t : Ticks} (hf : Binds f t) {E : List Entry} (listed : ∀ e ∈ E, e.u ∈ m.labels.erase .nil)
    (keys : keysOk E = true) (rates : ratesOk t E = true) (recs : ∀ e ∈ E, RecFacts e.u e.r) {c : Wide}
    (ok : chunkOk E c = true) : WideFacts f (Finset.range 5 ×ˢ labelsOf E) c := by
  have lis (e) (he : e ∈ E) (d) (hd : d < 5) : Listed f d e.u := ⟨Finset.mem_range.mpr hd,listed e he⟩
  have rd (e) (he : e ∈ E) (d) (hd : d < 5) (w : Tick3) (ew : e.w[d]? = some w) :
      t true e.u d = w.masked ∧ t true (promote e.u) d = w.parent ∧ t false e.u d = w.plain := by
    have g := List.all_eq_true.mp (List.all_eq_true.mp rates e he) d (List.mem_range.mpr hd)
    simp only [ew,Bool.and_eq_true,decide_eq_true_eq] at g
    exact g
  have r : Reads E (fun j ↦ (f.rates j.1).toll j.2) (fun j ↦ (f.rates j.1).adjust j.2)
      (fun j ↦ num12 (rowLine 0 j.1 j.2)) (fun j ↦ num12 (eventSource false j.2 j.1)) := by
    refine ⟨fun e he d hd w ew ↦ ?_,fun e he d hd w ew ↦ ?_,fun e he d hd x ex ↦ ?_,fun e he d hd x ex ↦ ?_⟩
    · obtain ⟨a,b,_⟩ := rd e he d hd w ew
      rw [← a,← b]
      exact toll_log hf (lis e he d hd)
    · obtain ⟨a,_,b⟩ := rd e he d hd w ew
      rw [← a,← b]
      exact adjust_log hf (lis e he d hd)
    · obtain ⟨y,ey,h⟩ := (recs e he).prom d hd
      cases ex.symm.trans ey
      exact row_twelve h
    obtain ⟨y,ey,h⟩ := (recs e he).stop d hd
    cases ex.symm.trans ey
    exact row_twelve h
  have n := rowsOf_nodup (keys_nodup keys)
  obtain ⟨a,b,s⟩ := chunk_list r ok
  rw [← rowsOf_finset]
  refine ⟨fun k hk ↦ ?_,fun k hk ↦ ?_,?_⟩
  · rw [List.sum_toFinset _ n]
    exact a k hk
  · rw [List.sum_toFinset _ n]
    exact b k hk
  rw [List.sum_toFinset _ n]
  exact s

end
end Domino.Motif.Eight.Trajectory.SlopePage
