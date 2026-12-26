module

public import Growth1324.Lower.Finite.Bills.BillTest
public import Growth1324.Lower.Finite.Sites.Replay.LinearWords

/-! # The bill test at eighty sites at once

The cuts, the runs and the budgets of a row are the same at every site. So one product of a packed word and a
run serves eighty sites, and a successful guarded comparison certifies the inequality at all sites. The words and tests
are those of `PackedSite.Form`.

A signed column is a difference of two forms. If `h = p-n` with `p` and `n` not negative and `x ≤ y`, then
`upperZ h x y ≤ p*y-n*x`, and both sides agree when one of the parts is zero. So a negative bill needs no case
distinction. `lanes_sound` turns the packed test into `billsOk` at each site, and nothing else is changed. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.BillTest
open Rule PackedSite
noncomputable section

/-- A signed value in each lane. -/
structure Signed where
  pos : Form
  neg : Form

namespace Signed

def at' (x : Signed) (a : Fin 80) : ℤ := Form.read a x.pos-Form.read a x.neg

def zero : Signed := ⟨.scalar 0,.scalar 0⟩

theorem zero_at (a : Fin 80) : zero.at' a = 0 := rfl

end Signed

theorem lane_nn (a : Fin 80) (x : Form) : 0 ≤ Form.read a x := Int.natCast_nonneg _
theorem lane_plus (a : Fin 80) (x y : Form) : Form.read a (.plus x y) = Form.read a x+Form.read a y :=
  Nat.cast_add _ _
theorem lane_times (a : Fin 80) (x : Form) (c : ℕ) : Form.read a (.times x c) = Form.read a x*(c : ℤ) :=
  Nat.cast_mul _ _
theorem lane_scalar (a : Fin 80) (c : ℕ) : Form.read a (.scalar c) = (c : ℤ) := rfl

/-- The columns of all sites. An entry that is not stored reads as `none`. -/
structure BillLanes where
  discount : ℕ → Option Form
  lo : ℕ → Option Signed
  hi : ℕ → Option Signed
  seedLo : Signed
  seedHi : Signed

namespace BillLanes
variable (W : BillLanes)

/-- The columns of one site. -/
def site (a : Fin 80) : BillColumns where
  discount q := (W.discount q).map (Form.read a)
  lo j := (W.lo j).map (·.at' a)
  hi j := (W.hi j).map (·.at' a)
  seedLo := W.seedLo.at' a
  seedHi := W.seedHi.at' a

def entry (c : Cut) : Option (Signed × Signed) :=
  bif Nat.beq c.k 0 then some (W.seedLo,W.seedHi) else
    match W.lo c.place, W.hi c.place with
    | some l, some h => some (l,h)
    | _, _ => none

theorem entry_site {c : Cut} {l h : Signed} (e : W.entry c = some (l,h)) (a : Fin 80) :
    (W.site a).entry c = some (l.at' a,h.at' a) := by
  rw [entry] at e
  rw [BillColumns.entry]
  cases z : Nat.beq c.k 0 with
  | true =>
    rw [z,Bool.cond_true,Option.some.injEq,Prod.mk.injEq] at e
    rw [Bool.cond_true,← e.1,← e.2]
    rfl
  | false =>
    rw [z,Bool.cond_false] at e
    rw [Bool.cond_false]
    split at e
    · rename_i x y hx hy
      rw [Option.some.injEq,Prod.mk.injEq] at e
      simp only [site,hx,hy,Option.map_some,e.1,e.2]
    · contradiction

end BillLanes

/-- Both sums of a row in all lanes. The ends of a run must be in order and not negative. -/
def laneOwed (W : BillLanes) : List Cut → Signed → Signed → Option (Signed × Signed)
  | [], up, down => some (up,down)
  | c::cs, up, down =>
    match W.entry c, c.left, c.right with
    | some (l,h), .ofNat x, .ofNat y =>
      bif Nat.ble x y then
        laneOwed W cs ⟨.plus up.pos (.times h.pos y),.plus up.neg (.times h.neg x)⟩
          ⟨.plus down.pos (.times l.pos x),.plus down.neg (.times l.neg y)⟩
      else none
    | _, _, _ => none

/-- The three inequalities of row `j` at all sites. -/
def BillRow.paidLanes (W : BillLanes) (j : ℕ) (r : BillRow) : Bool :=
  match W.discount r.source, W.lo j, W.hi j, laneOwed W r.cuts .zero .zero, r.budget, r.keep with
  | some w, some l, some h, some (up,down), .ofNat b, .ofNat k =>
    Form.le (.plus (.times l.pos (10^16)) up.pos) (.plus (.plus (.times w b) (.times l.neg (10^16))) up.neg) &&
    Form.le (.plus (.plus (.times w b) (.times h.neg (10^16))) down.neg)
      (.plus (.times h.pos (10^16)) down.pos) &&
    Form.le l.neg (.plus (.scalar k) l.pos)
  | _, _, _, _, _, _ => false

/-- The test of `n` rows from `j` on, at all sites. -/
def lanesOk (W : BillLanes) (rows : ℕ → Option BillRow) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, j =>
    (match rows j with
      | some r => r.paidLanes W j
      | none => false) && lanesOk W rows n (j+1)

theorem top_le {p n x y : ℤ} (hp : 0 ≤ p) (hn : 0 ≤ n) (xy : x ≤ y) : upperZ (p-n) x y ≤ p*y-n*x := by
  have u := mul_le_mul_of_nonneg_left xy hp
  have v := mul_le_mul_of_nonneg_left xy hn
  unfold upperZ
  split <;> rw [sub_mul] <;> omega

theorem low_ge {p n x y : ℤ} (hp : 0 ≤ p) (hn : 0 ≤ n) (xy : x ≤ y) : p*x-n*y ≤ lowerZ (p-n) x y := by
  have u := mul_le_mul_of_nonneg_left xy hp
  have v := mul_le_mul_of_nonneg_left xy hn
  unfold lowerZ
  split <;> rw [sub_mul] <;> omega

variable {W : BillLanes} {rows : ℕ → Option BillRow}

theorem laneOwed_sound (a : Fin 80) {l : List Cut} {up down up' down' : Signed}
    (h : laneOwed W l up down = some (up',down')) (u d : ℤ) :
    ∃ p q, owed (W.site a) l u d = some (p,q) ∧ p-u ≤ up'.at' a-up.at' a ∧ down'.at' a-down.at' a ≤ q-d := by
  induction l generalizing up down u d with
  | nil =>
    rw [laneOwed,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨u,d,rfl,by rw [h.1]; omega,by rw [h.2]; omega⟩
  | cons c cs ih =>
    rw [laneOwed] at h
    split at h
    · rename_i lo hi x y e hx hy
      cases xy : Nat.ble x y with
      | false => simp [xy] at h
      | true =>
        rw [xy,Bool.cond_true] at h
        have xy : (Int.ofNat x) ≤ Int.ofNat y := Int.ofNat_le.mpr (Nat.le_of_ble_eq_true xy)
        obtain ⟨p,q,eq,hp,hq⟩ := ih h (u+topZ (hi.at' a) c.left c.right) (d+topZ (lo.at' a) c.right c.left)
        refine ⟨p,q,?_,?_,?_⟩
        · rw [owed,W.entry_site e a]
          exact eq
        · have t := top_le (lane_nn a hi.pos) (lane_nn a hi.neg) xy
          rw [topZ_eq,hx,hy] at hp
          simp only [Signed.at',lane_plus,lane_times] at hp ⊢
          simp only [Int.ofNat_eq_natCast] at hp t
          omega
        · have t := low_ge (lane_nn a lo.pos) (lane_nn a lo.neg) xy
          rw [topZ_low,hx,hy] at hq
          simp only [Signed.at',lane_plus,lane_times] at hq ⊢
          simp only [Int.ofNat_eq_natCast] at hq t
          omega
    · contradiction

theorem BillRow.paidLanes_sound {j : ℕ} {r : BillRow} (ok : r.paidLanes W j = true) (a : Fin 80) :
    r.paid (W.site a) j = true := by
  unfold paidLanes at ok
  split at ok
  · rename_i w l h up down b k hw hl hh hs hb hk
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨low,high⟩,safe⟩ := ok
    have low := Form.le_sound low a
    have high := Form.le_sound high a
    have safe := Form.le_sound safe a
    obtain ⟨p,q,eq,hp,hq⟩ := laneOwed_sound a hs 0 0
    simp only [lane_plus,lane_times,lane_scalar] at low high safe
    rw [Signed.zero_at] at hp hq
    have unit : unit16 = ((10^16 : ℕ) : ℤ) := by decide
    have pay : Form.read a w*(b : ℤ) = (b : ℤ)*Form.read a w := mul_comm _ _
    have w' : (W.site a).discount r.source = some (Form.read a w) := congrArg (Option.map (Form.read a)) hw
    have l' : (W.site a).lo j = some (l.at' a) := congrArg (Option.map fun x : Signed ↦ x.at' a) hl
    have h' : (W.site a).hi j = some (h.at' a) := congrArg (Option.map fun x : Signed ↦ x.at' a) hh
    simp only [BillRow.paid,w',l',h',eq,Bool.and_eq_true,Int.ble'_eq_true,hb,hk,Int.ofNat_eq_natCast,unit,
      Signed.at',sub_mul]
    simp only [Signed.at'] at hp hq
    refine ⟨⟨?_,?_⟩,?_⟩ <;> omega
  · contradiction

/-- **One packed page is a page at each of the eighty sites.** -/
theorem lanes_sound {n j : ℕ} (ok : lanesOk W rows n j = true) (a : Fin 80) :
    billsOk (W.site a) rows n j = true := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [lanesOk,Bool.and_eq_true] at ok
    rw [billsOk,Bool.and_eq_true]
    refine ⟨?_,ih ok.2⟩
    have now := ok.1
    split at now
    · rename_i r hr
      rw [hr]
      exact r.paidLanes_sound now a
    · contradiction

end
end Domino.Motif.Bind.BillTest
