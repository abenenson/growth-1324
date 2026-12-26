module

public import Growth1324.Lower.Finite.Pages.Quotes.RowTies
public import Growth1324.Lower.Finite.Pages.Lanes.PreciseTest
public import Growth1324.Lower.Finite.Pages.Tiers.LiteralPanel

/-! # Optional adapter: the bulk reader on shard pages

This is the only file of the set that needs Mathlib. It ends
in `ShardPaid`, which is the hypothesis of `quotes_checked`.
-/
@[expose] public section
set_option autoImplicit false
namespace Domino.Shard.Cut
open Domino.Matched Domino.Tier
noncomputable section

attribute [local irreducible] Domino.Matched.D Domino.Matched.expUp cut

/-- Lane `j` of a stored row, in the numbers that the bulk reader uses. -/
def cellOf (d : Cost.Cells) (j : ℕ) : Cell :=
  ⟨d.column.credit j,d.column.debit j,d.column.budget j,d.column.score j⟩

/-- The whole test of one page. -/
def pageRow (Cs Fs den : ℕ) (c : Column) (p : Page) (d : Cost.Cells) : Bool :=
  Nat.beq d.n p.n && (Cost.fitsOk d &&
    (Nat.beq d.credit (pack 352 d.column.credit d.n) &&
      (Nat.beq d.debit (pack 352 d.column.debit d.n) &&
        (d.column.bulk (Cost.shortBank Cs Fs) ⟨d.credit,d.debit⟩ d.miss &&
          pageTies den c p d.rate (cellOf d) d.miss))))

/-- The offset score of `Growth1324.Lower.Finite.Pages.Lanes.PreciseTest` has the same body. -/
theorem seat_eq (z : ℤ) : Domino.Shard.seat z = Domino.Shard.Cut.seat z := rfl

/-- The real step, over variables. -/
theorem bulk_step {g r t c b b' e e' q q' s s' : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ g*c)
    (hb : 0 ≤ b) (hb' : 0 ≤ b') (he : 0 ≤ e) (rate : r*t ≤ g*c) (budget : b ≤ b')
    (exp : e ≤ e') (value : q + g*s' ≤ s + g*q') (paid : c*b'*e' + q' ≤ s') :
    r*b*t*e + q ≤ s := by
  have a : (r*t)*(b*e) ≤ (g*c)*(b'*e') :=
    mul_le_mul rate (mul_le_mul budget exp he hb') (mul_nonneg hb he) hc
  have p := mul_le_mul_of_nonneg_left paid hg
  have m : r*b*t*e = (r*t)*(b*e) := by ring
  have n : g*(c*b'*e' + q') = (g*c)*(b'*e') + g*q' := by ring
  rw [n] at p
  rw [m]
  linarith

theorem tied_paid {r : ℕ} {d : Cost.Cells} {j : ℕ} {u : Raw} (rate : r*D ≤ cut*d.rate)
    (t : tied (cellOf d j) u = true) (paid : d.column.Priced j) :
    Paid (r*u.budget) u.debit u.credit u.score := by
  obtain ⟨v,b,s⟩ := tied_iff.mp t
  have hr : (r:ℝ)*D ≤ cut*d.rate := by
    rw [← Nat.cast_mul,← Nat.cast_mul]
    exact Nat.cast_le.mpr rate
  have hv : (u.debit:ℝ) + cut*(d.column.credit j : ℕ) ≤ u.credit + cut*(d.column.debit j : ℕ) := by
    rw [← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add]
    exact Nat.cast_le.mpr v
  have hs : ((seat u.score : ℕ):ℝ) ≤ (d.column.score j : ℕ) := Nat.cast_le.mpr s
  have he : Real.exp ((u.score:ℝ)/D) ≤ Real.exp (((d.column.score j : ℕ):ℝ)/tick - 32) := by
    have low := seat_ge u.score
    rw [seat_eq] at low
    rw [tick_eq]
    exact Real.exp_le_exp.mpr (low.trans
      (sub_le_sub_right (div_le_div_of_nonneg_right hs tick_pos.le) 32))
  unfold Paid
  rw [Nat.cast_mul]
  exact bulk_step (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Real.exp_pos _).le hr (Nat.cast_le.mpr b) he hv paid

/-- With `w.Above` and the short bank check, every accepted page pays all its lanes. -/
theorem pageRow_paid {Cs Fs den : ℕ} {w : Wide} {c : Column} {p : Page} {d : Cost.Cells}
    (hw : w.Above) (short : (Cost.shortBank Cs Fs).check w = true)
    (ok : pageRow Cs Fs den c p d = true) {i : ℕ} (hi : i < p.n) :
    Paid (p.rate den c i) (p.debit i) (p.credit den c i) (p.score c i) := by
  simp only [pageRow,Bool.and_eq_true] at ok
  obtain ⟨len,fit,credit,debit,run,lanes⟩ := ok
  obtain ⟨_,rate,each⟩ := ties_elim lanes
  rcases each i hi with ⟨out,t⟩|h
  · have lt : i < d.column.n := by
      change i < d.n
      rwa [Nat.eq_of_beq_eq_true len]
    have paid := (d.column.bulk_sound (g := ⟨d.credit,d.debit⟩) (Short.above hw short)
      ⟨Nat.eq_of_beq_eq_true credit,Nat.eq_of_beq_eq_true debit⟩ (Cost.fits_of_ok fit Cs Fs)
      run lt).resolve_right fun m ↦ by simp [m] at out
    rw [page_rate]
    exact tied_paid rate t paid
  · exact old_paid (page_alone h)

/-- The shape comes from the present check with a test that accepts every lane. `rows`
names the stored row of a page. -/
theorem rows_paid {Cs Fs : ℕ} {w : Wide} {l : Ladder} (bank : w.check l = true)
    (short : (Cost.shortBank Cs Fs).check w = true) {s : Shard} {n : ℕ}
    (shape : s.check n (fun _ _ _ _ ↦ true) = true)
    (rows : ∀ c ∈ s.cols, ∀ p ∈ c.pages, ∃ d, pageRow Cs Fs s.den c p d = true) :
    ShardPaid s n := by
  obtain ⟨four,h⟩ := check_lanes shape
  refine ⟨four,fun c hc ↦ ⟨(h c hc).1,fun p hp ↦ ⟨((h c hc).2 p hp).1,fun i hi ↦ ?_⟩⟩⟩
  obtain ⟨d,ok⟩ := rows c hc p hp
  exact pageRow_paid (Wide.above bank) short ok hi

end
end Domino.Shard.Cut
