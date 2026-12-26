import Growth1324.Upper.Check.Contours.Close.CloseFields
import Growth1324.Upper.Check.SiteWalk.WordWindows
import Growth1324.Upper.Check.Walks.TableTree

/-! The tests of the packed and extra columns in site order, before the walk (`Assembly.packedOK`).

The close test of a state reads the state only through its finish site and its close
word. When the plan takes the close word from a table of sites, the test is a function of
the site. It can then run once per site, in index order, and the walk keeps only the
boundary-word comparison. There is no second table of required words: the producer's
close table is itself the subject of the site test. -/
namespace Fused
open Contour Folded Folded.Order Folded.Order.Arithmetic Signed Assembly

variable {n : ℕ} (P : Plan) (e : Site ≃ Fin n) (B : Book) (D : Tier n)

/-- `closeOK` with the site as its argument. -/
def closeSite (l : ℕ) (F : Reserve n → ℤ) (i : Fin n) (v : ℕ) : Bool :=
  decide (∀ t : Fin 7, digit P v (P.w*t.val+l) = F (closeSource t.val,i))

theorem closeOK_site (l : ℕ) (F : Reserve n → ℤ) (s : State) (v : ℕ) :
    closeOK P e l F s (expected B s) v = closeSite P l F (e (finish s)) v := by
  rw [Bool.eq_iff_iff,closeOK,closeSite,decide_eq_true_eq,decide_eq_true_eq]
  refine forall_congr' fun t => ?_
  rw [Y8,source_eq B s t.val t.isLt]

/-- `stateWith` with the site and the word as its arguments. -/
def siteWith (top padding : ℕ) (i : Fin n) (v : ℕ) : Bool :=
  decide (v < top ∧ (v &&& padding) = 0) &&
    decide (∀ k, closeSite D.pack (D.idx.symm k).val
      (fun z => result (D.R k z) 60) i v = true) &&
    closeSite D.pack (2*D.m) (fun z => amount D.t (D.rows z)) i v

theorem state_site (top padding : ℕ) (s : State) :
    stateWith e B D top padding s =
      siteWith D top padding (e (finish s)) (D.pack.close s (expected B s)) := by
  simp only [stateWith,siteWith,atLane,atUp,closeOK_site]

/-- The close words come from a table of sites. For a plan defined by
`close := fun s _ => W (e (finish s))` this holds by `rfl`. -/
def Factors (W : Fin n → ℕ) : Prop :=
  ∀ s, D.pack.close s (expected B s) = W (e (finish s))

variable {P e B D} {W : Fin n → ℕ} {top padding : ℕ}

/-- The site stage discharges the state test at every state. -/
theorem state_free (h : Factors e B D W) (pass : ∀ i, siteWith D top padding i (W i) = true)
    (s : State) : stateWith e B D top padding s = true := by
  rw [state_site,h]
  exact pass _

/-- Without the site stage nothing is lost at the states of the walk: an accepted state
test passes the site test at its own finish site. -/
theorem site_of_state (h : Factors e B D W) {s : State}
    (ok : stateWith e B D top padding s = true) :
    siteWith D top padding (e (finish s)) (W (e (finish s))) = true := by
  rw [state_site,h] at ok
  exact ok

/-- Two states that finish at one site cannot have different close words under a factored
plan. This is the condition a producer has to meet. -/
theorem factor_agrees (h : Factors e B D W) {s u : State} (same : finish s = finish u) :
    D.pack.close s (expected B s) = D.pack.close u (expected B u) := by
  rw [h,h,same]

/-! ### One equality per site

`Growth1324.Upper.Check.Contours.Close.CloseFields` proves the one-equality test at a state. Its
theorems hold for every numbering of the sites. `aim` renumbers so that a given state finishes at
site `i`, and the state theorems then speak about site `i`. The renumbering occurs in proofs only. -/

/-- The value required at position `j` for site `i`. -/
def needAt (D : Tier n) (i : Fin n) (j : ℕ) : ℤ :=
  laneF D (j % D.pack.w) (closeSource (j / D.pack.w),i)

def rangeAt (D : Tier n) (i : Fin n) : Bool :=
  decide (∀ j : Fin (D.pack.w*7), laneSel D (j.val % D.pack.w) = true →
    0 ≤ needAt D i j.val + D.pack.bias ∧
      needAt D i j.val + D.pack.bias < (2^(30+D.pack.a) : ℕ))

def wordAt (D : Tier n) (i : Fin n) : ℕ :=
  Packed.digits (30+D.pack.a) (D.pack.w*7) fun j =>
    if laneSel D (j % D.pack.w) = true then (needAt D i j + D.pack.bias).toNat else 0

/-- One bound, one padding test, one range test and one selected-word equality. The
required word is computed here and is not stored. -/
def siteFast (D : Tier n) (mask top padding : ℕ) (i : Fin n) (v : ℕ) : Bool :=
  decide (v < top ∧ (v &&& padding) = 0) &&
    (rangeAt D i && decide ((v &&& mask) = wordAt D i))

def aim (e : Site ≃ Fin n) (s : State) (i : Fin n) : Site ≃ Fin n :=
  e.trans (Equiv.swap (e (finish s)) i)

theorem aim_at (e : Site ≃ Fin n) (s : State) (i : Fin n) : aim e s i (finish s) = i := by
  rw [aim,Equiv.trans_apply,Equiv.swap_apply_left]

theorem need_aim (e : Site ≃ Fin n) (D : Tier n) (s : State) (i : Fin n) :
    closeAt D.pack (aim e s i) (laneF D) s = needAt D i := by
  funext j
  rw [closeAt,aim_at,needAt]

/-- When 2*D.m < D.pack.w, the tests agree at every site and word. The proof alone uses e, B and s. -/
theorem site_fast (e : Site ≃ Fin n) (B : Book) (s : State) (hw : 2*D.m < D.pack.w)
    (padding : ℕ) (i : Fin n) (v : ℕ) :
    siteWith D (limit D.pack.a (D.pack.w*7)) padding i v =
      siteFast D (laneMask D.pack (laneSel D)) (limit D.pack.a (D.pack.w*7)) padding i v := by
  have move (l : ℕ) (F : Reserve n → ℤ) : closeSite D.pack l F i v =
      closeOK D.pack (aim e s i) l F s (expected B s) v := by
    rw [closeOK_site,aim_at]
  have range : rangeOK D.pack (aim e s i) (laneSel D) (laneF D) s = rangeAt D i := by
    rw [rangeOK,need_aim]
    rfl
  have word : siteWord D.pack (aim e s i) (laneSel D) (laneF D) s = wordAt D i := by
    rw [siteWord,need_aim]
    rfl
  rw [Bool.eq_iff_iff]
  simp only [siteWith,siteFast,move,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hv,hk⟩,hu⟩
    have all := (state_lanes (aim e s i) s D hw _).mp ⟨hk,hu⟩
    have g := (close_word D.pack (aim e s i) B (laneSel D) (laneF D) s hv.1).mp all
    rw [range,word] at g
    exact ⟨hv,g⟩
  · rintro ⟨hv,g⟩
    rw [← range,← word] at g
    have all := (close_word D.pack (aim e s i) B (laneSel D) (laneF D) s hv.1).mpr g
    obtain ⟨hk,hu⟩ := (state_lanes (aim e s i) s D hw _).mpr all
    exact ⟨⟨hv,hk⟩,hu⟩

end Fused

namespace TierWalk
open Contour Folded.Order GlobalCheck Sharded

variable {x : Input} {t : Bool} {N cap j : ℕ} {k out : Cursor}

def siteTest (x : Input) (t : Bool) (W : Fin x.data.n → ℕ) (i : Fin x.data.n) : Bool :=
  let D := x.data.tiers t
  Fused.siteWith D (Fused.limit D.pack.a (D.pack.w*7)) (Fused.highMask D.pack.a (D.pack.w*7))
    i (W i)

/-- The receipts of the site stage: five windows of at most 4096 sites for each tier. -/
structure SiteOrder (x : Input) (t : Bool) (W : Fin x.data.n → ℕ) : Prop where
  factors : Fused.Factors x.data.e (book x.data) (x.data.tiers t) W
  sites : PayTab.Five x (siteTest x t W)

/-- The site receipts from the one-equality test, with a literal lane mask. -/
theorem sites_fast {W : Fin x.data.n → ℕ} {mask : ℕ} (s : State)
    (hw : 2*(x.data.tiers t).m < (x.data.tiers t).pack.w)
    (hm : mask = Fused.laneMask (x.data.tiers t).pack (Fused.laneSel (x.data.tiers t)))
    (pass : PayTab.Five x fun i => Fused.siteFast (x.data.tiers t) mask
      (Fused.limit (x.data.tiers t).pack.a ((x.data.tiers t).pack.w*7))
      (Fused.highMask (x.data.tiers t).pack.a ((x.data.tiers t).pack.w*7)) i (W i)) :
    PayTab.Five x (siteTest x t W) := by
  subst hm
  refine (PayTab.five_iff x _).mpr fun i => ?_
  exact (Fused.site_fast x.data.e (book x.data) s hw _ i (W i)).trans
    ((PayTab.five_iff x _).mp pass i)

/-- A walk window that tests boundary words only. -/
def lightWindow (x : Input) (t : Bool) (N cap j : ℕ) (k : Cursor) : Option Cursor :=
  if 0 < cap ∧ j*cap < N then
    run (next8 (x.data.tiers t).pack) (Fused.atSite x.data.e (x.data.tiers t).word)
      (span N cap j) k
  else none

theorem light_test {W : Fin x.data.n → ℕ} (h : SiteOrder x t W) :
    checkState x.data.e (book x.data) (x.data.tiers t)
        (Fused.limit (x.data.tiers t).pack.a ((x.data.tiers t).pack.w*7))
        (Fused.highMask (x.data.tiers t).pack.a ((x.data.tiers t).pack.w*7)) =
      Fused.atSite x.data.e (x.data.tiers t).word := by
  funext a v
  have ok := Fused.state_free h.factors ((PayTab.five_iff x _).mp h.sites) a
  rw [checkState,ok,Bool.and_true]

/-- Equality of results, so a rejected window stays rejected and every output cursor is
the same. -/
theorem window_light {W : Fin x.data.n → ℕ} (h : SiteOrder x t W) (N cap j : ℕ) (k : Cursor) :
    window x t N cap j k = lightWindow x t N cap j k := by
  unfold window lightWindow
  dsimp only
  rw [light_test h]

/-- Light results give the unchanged tickets, so `Chain` and its clients do not change. -/
theorem ticket_light {W : Fin x.data.n → ℕ} (h : SiteOrder x t W) :
    Ticket x t N cap j k out ↔ lightWindow x t N cap j k = some out := by
  rw [← window_light h]
  exact ⟨Ticket.result,Ticket.mk⟩

/-- The site stage costs nothing in strength at the sites that some walk state finishes
at. Other sites are tested by this stage and not by the walk. -/
theorem reached {W : Fin x.data.n → ℕ}
    (h : Fused.Factors x.data.e (book x.data) (x.data.tiers t) W) {s : State} {v : ℕ}
    (ok : test x t s v = true) : siteTest x t W (x.data.e (finish s)) = true := by
  have g := (Bool.and_eq_true_iff.mp ok).2
  exact Fused.site_of_state h g

end TierWalk
