module

public import Growth1324.Lower.Finite.Prices.Cuts.CutDigits

/-! # Reading the checked chart

A row specifies all prefix indices and clipped suffix indices. A
column specifies both factors at each cut. The only row alias needed
is the empty axis, which uses symmetry and the column-zero totals.
-/
@[expose] public section
namespace Domino.Checker.Direct.Chart
open Finset

namespace Grid
variable {g : Grid} {h : Params} {i j k v : ℕ}

structure Valid (g : Grid) (h : Params) : Prop where
  height : 0 < g.height
  breadth : 0 < g.breadth
  zeroRow : (g.row 0).key = []
  zeroCol : (g.col 0).key = []
  rows : ∀ i < g.height, ((g.row i).key = [] ↔ i = 0) ∧ g.rowOk (g.row i) = true
  cols : ∀ j < g.breadth, g.colOk j = true
  bound : fits (g.data 0 0) = true
  root : g.data 0 0 = ⟨h.root,h.root⟩
  cells : ∀ i < g.height, i ≠ 0 → ∀ j < g.breadth,
    fits (g.data i j) = true ∧ g.data i j = g.result h i j

theorem agrees_eq {x y : Entry} (a : agrees x y = true) : x = y := by
  rcases x with ⟨⟨_,_⟩,⟨_,_⟩⟩
  rcases y with ⟨⟨_,_⟩,⟨_,_⟩⟩
  simpa only [agrees,Bool.and_eq_true,Nat.beq_eq,Entry.mk.injEq,Box.mk.injEq,and_assoc] using a

theorem every_iff {n : ℕ} {f : ℕ → Bool} : every n f = true ↔ ∀ k < n, f k = true := by
  simp [every,List.all_eq_true]

theorem valid (test : g.verify h = true) : g.Valid h := by
  simp only [verify,layout,Bool.and_eq_true,Nat.blt_eq,List.isEmpty_iff,every_iff,
    atNat_eq,cell] at test
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,r⟩,s⟩,t⟩ := test
  refine ⟨a,b,c,d,?_,f,r,agrees_eq s,?_⟩
  · intro i hi
    obtain ⟨x,y⟩ := e i hi
    refine ⟨?_,y⟩
    simpa only [beq_iff_eq,List.isEmpty_iff] using Iff.of_eq (congrArg (· = true) (beq_iff_eq.mp x))
  intro i hi ne j hj
  cases i with
  | zero => contradiction
  | succ n =>
    obtain ⟨u,w⟩ := t n (by omega) j hj
    exact ⟨u,agrees_eq w⟩

namespace Valid
variable (d : g.Valid h)
include d

theorem row (hi : i < g.height) :
    (g.row i).key.length ≤ 18 ∧ Normal (g.row i).key ∧
      ∀ k ≤ (g.row i).key.length, (g.row i).x k < g.height ∧ (g.row i).y k < g.height ∧
        (g.row ((g.row i).x k)).key = (g.row i).key.take k ∧
        (g.row ((g.row i).y k)).key =
          part (g.row i).key (max ((g.row i).key.length-k)
            ((g.row i).key.length-width (g.row i).key (g.row i).key.length)) (g.row i).key.length := by
  simpa only [rowOk,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,beq_iff_eq,Normal,
    every_iff,Nat.lt_succ_iff,and_assoc] using (d.rows i hi).2

theorem col (hj : j < g.breadth) :
    (g.col j).key.length ≤ 18 ∧ g.axis j < g.height ∧ (g.row (g.axis j)).key = (g.col j).key ∧
      ∀ v ≤ (g.col j).key.length, (g.col j).x v < g.breadth ∧ (g.col j).y v < g.breadth ∧
        (g.col ((g.col j).x v)).key = part (g.col j).key v (g.col j).key.length ∧
        (g.col ((g.col j).y v)).key = part (g.col j).key (v-width (g.col j).key v) v := by
  simpa only [colOk,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,beq_iff_eq,
    every_iff,Nat.lt_succ_iff,and_assoc] using d.cols j hj

theorem stored (hi : i < g.height) (hj : j < g.breadth) :
    Bound (g.get i j).total ∧ Bound (g.get i j).last := by
  have bound : fits (g.get i j) = true := by
    rw [get]
    split
    · have e : fits (g.data (g.axis j) 0) = true := by
        by_cases h' : g.axis j = 0
        · rw [h']
          exact d.bound
        exact (d.cells _ (d.col hj).2.1 h' _ d.breadth).1
      simp only [fits,Bool.and_eq_true] at *
      exact ⟨⟨e.1.1,e.1.1.1⟩,e.1.1.2⟩
    · rename_i he
      exact (d.cells i hi (by simpa using he) j hj).1
  simpa only [fits,Bound,Nat.blt_eq,Bool.and_eq_true,and_assoc] using bound

omit d in
private theorem trim_bound {f : ℕ → Box} {n : ℕ} (b : Bound (f k)) :
    Bound (trim f n k) := by
  unfold trim
  split
  · exact b
  exact ⟨by decide,by decide⟩

theorem x_bound (hi : i < g.height) (hj : j < g.breadth)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    Bound (g.X i j v k) := by
  rw [X]
  apply trim_bound
  exact (d.stored ((d.row hi).2.2 k hk).1 ((d.col hj).2.2.2 v hv).1).2

theorem y_bound (hi : i < g.height) (hj : j < g.breadth)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    Bound (g.Y i j v k) := by
  rw [Y]
  apply trim_bound
  exact (d.stored ((d.row hi).2.2 k hk).2.1 ((d.col hj).2.2.2 v hv).2.1).1

variable {w : Values} {r : ℝ}

/-- The induction hypothesis applies to a read, including a flipped
empty axis. Neither table order nor address uniqueness is required. -/
def Earlier (g : Grid) (w : Values) (i j : ℕ) :=
  ∀ ⦃a b⦄, a < g.height → b < g.breadth →
    (g.row a).key.length + (g.col b).key.length < (g.row i).key.length + (g.col j).key.length →
      (g.get a b).Holds w (g.row a).key (g.col b).key

theorem term_ok (hi : i < g.height) (hj : j < g.breadth) (prior : Earlier g w i j)
    (hv : v ≤ (g.col j).key.length) (hk : k ≤ (g.row i).key.length) :
    ((g.X i j v k).mul (g.Y i j v ((g.row i).key.length-k))).Holds
      (w.product (g.row i).key (g.col j).key k v) := by
  obtain ⟨ax,_,axk,_⟩ := (d.row hi).2.2 k hk
  obtain ⟨_,ay,_,ayk⟩ := (d.row hi).2.2 _ (Nat.sub_le (g.row i).key.length k)
  obtain ⟨bx,by',bxk,byk⟩ := (d.col hj).2.2.2 v hv
  rw [Nat.sub_sub_self hk] at ayk
  have full := (d.row hi).2.1.bound
  simp only [Values.product,X,Y,trim,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,and_assoc]
  by_cases excluded : (k = (g.row i).key.length ∧ v = 0) ∨
      ((g.row i).key.length - width (g.row i).key (g.row i).key.length = 0 ∧ k = 0 ∧
        v = (g.col j).key.length)
  · rw [ite_eq_left excluded]
    rcases excluded with ⟨kl,vz⟩|⟨hz,kz,vl⟩
    · rw [ite_eq_left vz,ite_eq_right (by omega : ¬ k < (g.row i).key.length)]
      simp [Box.Holds,Box.mul]
    · rw [ite_eq_left (show width (g.row i).key (g.row i).key.length =
          (g.row i).key.length ∧ v = (g.col j).key.length from ⟨by omega,vl⟩),
        ite_eq_right (by omega : ¬ (g.row i).key.length-k < (g.row i).key.length)]
      simp [Box.Holds,Box.mul]
  · rw [ite_eq_right excluded]
    rw [ite_eq_left (by split <;> omega : k < if v = 0 then
          (g.row i).key.length else (g.row i).key.length+1),
      ite_eq_left (by split <;> omega : (g.row i).key.length-k <
        if width (g.row i).key (g.row i).key.length = (g.row i).key.length ∧
          v = (g.col j).key.length then (g.row i).key.length else (g.row i).key.length+1)]
    have left := prior ax bx (by rw [axk,bxk,List.length_take,length_part]; omega)
    have right := prior ay by' (by rw [ayk,byk,length_part,length_part]; omega)
    rw [axk,bxk] at left
    rw [ayk,byk] at right
    exact left.2.mul right.1

theorem sum_ok (hi : i < g.height) (hj : j < g.breadth) (prior : Earlier g w i j) :
    (g.extracted i j).Holds (w.rest (g.row i).key (g.col j).key) := by
  have e := g.extracted_ok i j (d.row hi).1 (d.col hj).1
    (fun _ hv _ hk ↦ d.x_bound hi hj hv hk) (fun _ hv _ hk ↦ d.y_bound hi hj hv hk)
  rw [Box.Holds,e Box.lo (.inl rfl),e Box.hi (.inr rfl), Values.rest, sum_comm
    (f := fun k v ↦ w.product (g.row i).key (g.col j).key k v)]
  simp only [Nat.cast_sum,Nat.cast_mul]
  constructor
  · refine sum_le_sum fun v hv ↦ sum_le_sum fun k hk ↦ ?_
    have t := (d.term_ok hi hj prior (Nat.le_of_lt_succ (mem_range.mp hv))
      (Nat.le_of_lt_succ (mem_range.mp hk))).1
    simpa only [Box.mul,Nat.cast_mul] using t
  refine sum_le_sum fun v hv ↦ sum_le_sum fun k hk ↦ ?_
  have t := (d.term_ok hi hj prior (Nat.le_of_lt_succ (mem_range.mp hv))
    (Nat.le_of_lt_succ (mem_range.mp hk))).2
  simpa only [Box.mul,Nat.cast_mul] using t

theorem step_ok (law : Recurrence w h.g r) (hr : h.Valid r)
    (hi : i < g.height) (nz : i ≠ 0) (hj : j < g.breadth) (prior : Earlier g w i j) :
    (g.data i j).Holds w (g.row i).key (g.col j).key := by
  let a := (g.row i).key
  let b := (g.col j).key
  have ne : a ≠ [] := mt (d.rows i hi).1.mp nz
  obtain ⟨hx,_,ex,_⟩ := (d.row hi).2.2 _ (Nat.sub_le a.length 1)
  change (g.row ((g.row i).x (a.length-1))).key = prev a at ex
  have p := prior hx hj (by rw [ex]; exact Nat.add_lt_add_right (prev_short ne) _)
  rw [ex] at p
  have q := d.sum_ok hi hj prior
  have hd := hr.den (width a a.length == a.length)
  rw [(d.cells i hi nz j hj).2,Entry.Holds,law.accum a b ne,law.diff a b ne]
  suffices ∀ z : Box, z = (if width a a.length == a.length then
      (g.extracted i j).add ((g.get ((g.row i).x (a.length-1)) j).total.mul h.root)
      else g.extracted i j) →
      (z.quot (h.den (width a a.length == a.length))).Holds (w.step h.g r a b) by
    exact ⟨p.1.add (this _ rfl),this _ rfl⟩
  rintro _ rfl
  rw [Values.step_as_sum]
  refine Box.Holds.quot ?_ hd.1 hd.2
  split
  · exact q.add (p.1.mul hr.holds)
  exact q

theorem get_ok (law : Recurrence w h.g r) (hr : h.Valid r)
    (hi : i < g.height) (hj : j < g.breadth) :
    (g.get i j).Holds w (g.row i).key (g.col j).key := by
  induction m : (g.row i).key.length + (g.col j).key.length using Nat.strong_induction_on
      generalizing i j with
  | ind n ih =>
    have earlier (u z : ℕ) (e : (g.row u).key.length + (g.col z).key.length = n) :
        Earlier g w u z := by
      intro a b ha hb lt
      exact ih _ (lt.trans_eq e) ha hb rfl
    by_cases nz : i = 0
    · subst i
      obtain ⟨_,ha,ea,_⟩ := d.col hj
      have q : (g.data (g.axis j) 0).total.Holds (w.total (g.col j).key []) := by
        by_cases h0 : g.axis j = 0
        · rw [h0,d.zeroRow] at ea
          rw [h0,d.root,← ea,law.init]
          exact hr.holds
        have u := d.step_ok law hr ha h0 d.breadth (earlier _ _ (by
          rw [ea,d.zeroCol,Nat.add_comm]
          rw [d.zeroRow] at m
          exact m))
        rw [ea,d.zeroCol] at u
        exact u.1
      rw [get,ite_eq_left (by decide),d.zeroRow,Entry.Holds,law.null,law.flip]
      exact ⟨q,q⟩
    rw [get,ite_eq_right (by simpa using nz)]
    exact d.step_ok law hr hi nz hj (earlier _ _ m)

end Valid

theorem safe {w : Values} {r : ℝ} (law : Recurrence w h.g r) (hr : h.Valid r)
    (checked : g.verify h = true) (x y : Code → ℕ) : Safe w (g.cache x y) := by
  intro a b e he
  unfold cache at he
  split at he
  · rename_i key
    obtain ⟨hi,hj,ha,hb⟩ := key
    have d := (valid checked).get_ok law hr hi hj
    rw [ha,hb,Option.some.inj he] at d
    exact d
  contradiction

end Grid
end Domino.Checker.Direct.Chart
