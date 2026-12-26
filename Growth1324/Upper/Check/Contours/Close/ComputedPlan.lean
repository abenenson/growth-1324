import Growth1324.Upper.Check.Contours.Close.ComputedWords

/-! The computed close words in the production packet. The plan takes its close word from the
rule, the rows are the codec's rows, and the site stage of the walk is then a theorem. -/
namespace CloseRule
open Folded.Order Assembly
open TableCodec (Bank modes)

/-- `TableCodec.plan` with a function of the site in place of the stored bank. -/
def plan (m offsets mask blank root : ℕ) (W : ℕ → ℕ) : Plan :=
  ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,
    fun s _ => W (SiteIndex.rank (Contour.finish s)).val⟩

/-- Equal words at every site give the same plan, so nothing downstream changes. -/
theorem plan_eq {m offsets mask blank root : ℕ} {closes : Bank} {W : ℕ → ℕ}
    (h : ∀ i, i < 16796 → closes.nat i = W i) :
    TableCodec.plan m offsets mask blank root closes = plan m offsets mask blank root W := by
  unfold TableCodec.plan plan
  congr 1
  funext s _
  exact h _ (SiteIndex.rank (Contour.finish s)).isLt

/-- Replace the plan and row function, set t to 30 and keep the remaining fields of x. -/
def sheetWith {s : Intake.Shape} (x : Intake.SheetData s) (φ M direct c F : Bank)
    (offsets mask blank root : ℕ) (W : ℕ → ℕ) : Intake.SheetData s :=
  { x with
    pack := plan s.m offsets mask blank root W
    t := 30
    row := fun z => TableCodec.rowOf φ M direct c F s.k s.m z.val }

/-- The close product that a reader finds in the codec's row of reserve `r` and site `i`. -/
theorem row_near (φ M direct c F : Bank) (k m i : ℕ) {r : ℕ} (hr : r < 8) (l : Fin m) :
    RowSource.closeAt (TableCodec.rowOf φ M direct c F k m (r+8*i))
        ((TableCodec.rowOf φ M direct c F k m (r+8*i)).picks.get l) =
      SliceGuard.select (RowSource.view
        (TableCodec.wordOf 60 m (TableCodec.dotAt φ M k i r) .nearest)) l.val := by
  have site : (r+8*i) / 8 = i := by omega
  have slot : (r+8*i) % 8 = r := by omega
  unfold TableCodec.rowOf
  dsimp only [RowSource.closeAt]
  rw [site,slot,PayTab.get_vec]

/-- The upward value in the same row. -/
theorem row_up (φ M direct c F : Bank) (k m i : ℕ) {r : ℕ} (hr : r < 8) :
    Arithmetic.amount 30 (RowSource.budget (TableCodec.rowOf φ M direct c F k m (r+8*i))) =
      Arithmetic.result (SliceGuard.select (RowSource.view
        (TableCodec.wordOf 30 1 (fun _ => TableCodec.upAt φ c i r) .up)) 0) 30 := by
  have site : (r+8*i) / 8 = i := by omega
  have slot : (r+8*i) % 8 = r := by omega
  unfold TableCodec.rowOf
  dsimp only [RowSource.budget,Arithmetic.amount]
  rw [site,slot]

theorem sheet_reads {s : Intake.Shape} (x : Intake.SheetData s) (φ M direct c F : Bank)
    (offsets mask blank root : ℕ) (W : ℕ → ℕ) (ok : s.valid = true) :
    Reads (RowSource.tier (Gauge.deck
      (Intake.sheet (sheetWith x φ M direct c F offsets mask blank root W) ok))) φ M c := by
  have row (z : Signed.Reserve 16796) :
      RowSource.fetch (Gauge.deck
        (Intake.sheet (sheetWith x φ M direct c F offsets mask blank root W) ok)) z =
      TableCodec.rowOf φ M direct c F s.k s.m (z.1.val+8*z.2.val) :=
    PayTab.get_vec _ _
  refine ⟨rfl,rfl,rfl,fun l z => ?_,fun z => ?_⟩
  · refine (RowSource.physical _ z l).1.trans ?_
    exact (congrArg (fun a : RowSource.Row s.m 30 => RowSource.closeAt a (a.picks.get l))
      (row z)).trans (row_near φ M direct c F s.k s.m z.2.val z.1.isLt l)
  · exact (congrArg (fun a : RowSource.Row s.m 30 => Arithmetic.amount 30 (RowSource.budget a))
      (row z)).trans (row_up φ M direct c F s.k s.m z.2.val z.1.isLt)

variable {p : Gauge.Packet} {t : Bool} {φ M c : Bank} {g : Kit}

/-- The site stage of the packed walk. It has no per-site premise. -/
theorem site_order (h : Reads (RowSource.tier (Gauge.deck (p.sheets t))) φ M c)
    (w : Widths φ M c) (kit : g.For M c (p.sheets t).k (p.sheets t).m)
    (close : ∀ s x, (p.sheets t).pack.close s x =
      rule g φ (SiteIndex.rank (Contour.finish s)).val) :
    TierWalk.SiteOrder (Gauge.input p) t fun i => rule g φ i.val where
  factors := fun s => close s _
  sites := (PayTab.five_iff (Gauge.input p) _).mpr fun i => rule_site h w kit i

end CloseRule
