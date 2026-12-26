module

public import Growth1324.Lower.Finite.Pages.Shards.BulkAdapter

/-! # A stricter page test and a whole shard

`pageRow` is sound for the lanes that a page claims. It leaves four things to its caller,
and this file checks them. `pageRow` and its theorems are used as they stand.

* The number of lanes is the required one, and it is not zero.
* Every score lies within 32 units of zero.
* Every lane outside the list is tied. `pageRow` also takes such a lane on the present test.
* The denominator is positive for the shard, so a shard without pages cannot avoid the test.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut
open Domino.Matched Domino.Tier
noncomputable section

/-- Every score of the page lies in the range of the present test. -/
def rangeOk (c : Column) (p : Page) : Bool :=
  every p.n fun j ↦ Nat.ble (p.score c j).natAbs (32*D)

/-- Every lane is listed or tied. A failed tie is not excused by the present test. -/
def tiedOk (den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : Bool :=
  every p.n fun j ↦ d.miss.contains j || tied (cellOf d j) (ofPage den c p j)

/-- `need` is the length that the caller requires. It is not read from the page. -/
def guardRow (need Cs Fs den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : Bool :=
  Nat.ble 1 need && (Nat.beq p.n need && (rangeOk c p && (tiedOk den c p d &&
    pageRow Cs Fs den c p d)))

theorem guardRow_elim {need Cs Fs den : ℕ} {c : Column} {p : Page} {d : Cost.Cells}
    (ok : guardRow need Cs Fs den c p d = true) :
    0 < need ∧ p.n = need ∧ (∀ j < p.n, (p.score c j).natAbs ≤ 32*D) ∧
      (∀ j < p.n, d.miss.contains j = false → tied (cellOf d j) (ofPage den c p j) = true) ∧
        pageRow Cs Fs den c p d = true := by
  simp only [guardRow,rangeOk,tiedOk,every,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,Nat.ble_eq] at ok
  obtain ⟨some,len,range,ties,row⟩ := ok
  exact ⟨some,Nat.eq_of_beq_eq_true len,range,
    fun j hj out ↦ (ties j hj).resolve_left fun m ↦ Bool.false_ne_true (out.symm.trans m),row⟩

/-- The width check is part of every accepted row. -/
theorem pageRow_width {Cs Fs den : ℕ} {c : Column} {p : Page} {d : Cost.Cells}
    (ok : pageRow Cs Fs den c p d = true) : d.rate < 2^239 := by
  simp only [pageRow,Bool.and_eq_true] at ok
  exact Nat.le_of_ble_eq_true ok.2.1

/-- One accepted page has a positive denominator. This says nothing about other pages. -/
theorem pageRow_den {Cs Fs den : ℕ} {c : Column} {p : Page} {d : Cost.Cells}
    (ok : pageRow Cs Fs den c p d = true) : 0 < den := by
  simp only [pageRow,Bool.and_eq_true] at ok
  exact (ties_elim ok.2.2.2.2.2).1

/-- With `w.Above` and the short bank check, a passing guard pays every required lane. -/
theorem guardRow_paid {need Cs Fs den : ℕ} {w : Wide} {c : Column} {p : Page} {d : Cost.Cells}
    (hw : w.Above) (short : (Cost.shortBank Cs Fs).check w = true)
    (ok : guardRow need Cs Fs den c p d = true) {i : ℕ} (hi : i < need) :
    Paid (p.rate den c i) (p.debit i) (p.credit den c i) (p.score c i) := by
  obtain ⟨_,len,_,_,row⟩ := guardRow_elim ok
  exact pageRow_paid hw short row (by rw [len]; exact hi)

/-! ## A whole shard -/

/-- One required length and one stored row for each page, in order. -/
def pagesOk (Cs Fs den : ℕ) (c : Column) : List ℕ → List Page → List Cost.Cells → Bool
  | [],[],[] => true
  | m::ms,p::ps,d::ds => guardRow m Cs Fs den c p d && pagesOk Cs Fs den c ms ps ds
  | _,_,_ => false

/-- Every column has the same required page lengths. -/
def colsOk (lens : List ℕ) (Cs Fs den : ℕ) : List Column → List (List Cost.Cells) → Bool
  | [],[] => true
  | c::cs,r::rs => pagesOk Cs Fs den c lens c.pages r && colsOk lens Cs Fs den cs rs
  | _,_ => false

/-- Require a positive denominator and total length at shard level before checking shape and pages. -/
def guardShard (lens : List ℕ) (Cs Fs : ℕ) (s : Shard) (rows : List (List Cost.Cells)) : Bool :=
  Nat.ble 1 s.den && (Nat.ble 1 lens.sum && (s.check lens.sum (fun _ _ _ _ ↦ true) &&
    colsOk lens Cs Fs s.den s.cols rows))

theorem pagesOk_rows {Cs Fs den : ℕ} {c : Column} {ms : List ℕ} {ps : List Page}
    {ds : List Cost.Cells} (ok : pagesOk Cs Fs den c ms ps ds = true) :
    ps.map Page.n = ms ∧ ∀ p ∈ ps, ∃ d, guardRow p.n Cs Fs den c p d = true := by
  induction ms generalizing ps ds with
  | nil =>
    match ps,ds,ok with
    | [],[],_ => exact ⟨rfl,fun _ h ↦ absurd h List.not_mem_nil⟩
  | cons m ms ih =>
    match ps,ds,ok with
    | p::ps,d::ds,ok =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨e,r⟩ := ih b
      have h := (guardRow_elim a).2.1
      refine ⟨by rw [List.map_cons,h,e],fun q hq ↦ ?_⟩
      rcases List.mem_cons.mp hq with same|rest
      · subst same
        exact ⟨d,by rw [h]; exact a⟩
      · exact r q rest

theorem colsOk_rows {lens : List ℕ} {Cs Fs den : ℕ} {cs : List Column}
    {rs : List (List Cost.Cells)} (ok : colsOk lens Cs Fs den cs rs = true) :
    ∀ c ∈ cs, c.pages.map Page.n = lens ∧
      ∀ p ∈ c.pages, ∃ d, guardRow p.n Cs Fs den c p d = true := by
  induction cs generalizing rs with
  | nil => exact fun _ h ↦ absurd h List.not_mem_nil
  | cons c cs ih =>
    match rs,ok with
    | r::rs,ok =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
      intro x hx
      rcases List.mem_cons.mp hx with same|rest
      · subst same
        exact pagesOk_rows a
      · exact ih b x rest

/-- The payment proof, returned with the facts that `ShardPaid` alone forgets. -/
theorem guardShard_paid {lens : List ℕ} {Cs Fs : ℕ} {w : Wide} {l : Ladder}
    (bank : w.check l = true) (short : (Cost.shortBank Cs Fs).check w = true) {s : Shard}
    {rows : List (List Cost.Cells)} (ok : guardShard lens Cs Fs s rows = true) :
    0 < s.den ∧ 0 < lens.sum ∧ (∀ c ∈ s.cols, c.pages.map Page.n = lens) ∧
      ShardPaid s lens.sum := by
  simp only [guardShard,Bool.and_eq_true,Nat.ble_eq] at ok
  obtain ⟨den,lanes,shape,cols⟩ := ok
  have each := colsOk_rows cols
  refine ⟨den,lanes,fun c hc ↦ (each c hc).1,rows_paid bank short shape fun c hc p hp ↦ ?_⟩
  obtain ⟨d,h⟩ := (each c hc).2 p hp
  exact ⟨d,(guardRow_elim h).2.2.2.2⟩

/-- A zero denominator is refused for every shard, with or without pages. -/
theorem guardShard_den (lens : List ℕ) (Cs Fs : ℕ) (cols : List Column)
    (rows : List (List Cost.Cells)) : guardShard lens Cs Fs ⟨0,cols⟩ rows = false := rfl

/-- An empty requirement is refused for every shard. -/
theorem guardShard_empty (Cs Fs : ℕ) (s : Shard) (rows : List (List Cost.Cells)) :
    guardShard [] Cs Fs s rows = false := by
  simp only [guardShard,List.sum_nil,show Nat.ble 1 0 = false from rfl,Bool.false_and,
    Bool.and_false]

end
end Domino.Shard.Cut
