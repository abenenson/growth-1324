module

public import Growth1324.Lower.JoiningCell.Integers.Enclosure

/-! # The triangular table checker encloses real recurrence solutions

Read the first column by symmetry for an empty first coordinate.
Induct on total input length, independently of the order and uniqueness
of the proposed entries. Both endpoints of each box are checked.
-/
@[expose] public section
namespace Domino.Checker.Direct
noncomputable section

structure Values where
  total : Code → Code → ℝ
  last : Code → Code → ℝ

def Values.product (w : Values) (a b : Code) (i v : ℕ) : ℝ :=
  let m := a.length
  let n := b.length
  let z := m-width a m
  if (i == m && v == 0) || (z == 0 && i == 0 && v == n) then 0 else
    w.last (a.take i) (part b v n) *
      w.total (part a (max i z) m) (part b (v-width b v) v)

def prev (a : Code) := a.take (a.length-1)

def Values.step (w : Values) (g : ℕ) (r : ℝ) (a b : Code) :=
  let full := width a a.length == a.length
  let s := ((List.range (a.length+1)).map fun i ↦
    ((List.range (b.length+1)).map (w.product a b i)).sum).sum
  (if full then s + w.total (prev a) b * r else s) / divisor g r full

structure Recurrence (w : Values) (g : ℕ) (r : ℝ) : Prop where
  init : w.total [] [] = r
  flip (b : Code) : w.total [] b = w.total b []
  null (b : Code) : w.last [] b = w.total [] b
  diff (a b : Code) : a ≠ [] → w.last a b = w.step g r a b
  accum (a b : Code) : a ≠ [] → w.total a b = w.total (prev a) b + w.last a b

def Entry.Holds (e : Entry) (w : Values) (a b : Code) :=
  e.total.Holds (w.total a b) ∧ e.last.Holds (w.last a b)

def Safe (w : Values) (db : Cache) := ∀ ⦃a b e⦄, db a b = some e → e.Holds w a b

variable {w : Values} {h : Params} {db : Cache} {r : ℝ}
  {a b : Code} {e : Entry} {u : Box}

theorem Safe.read_ok (ok : Safe w db) (law : Recurrence w h.g r)
    (he : read db a b = some e) : e.Holds w a b := by
  cases a with
  | nil =>
    simp [read,Option.bind_eq_some_iff] at he
    obtain ⟨t,ht,rfl⟩ := he
    rw [Entry.Holds,law.null,law.flip]
    exact ⟨(ok ht).1,(ok ht).1⟩
  | cons => exact ok he

theorem Safe.term_ok (ok : Safe w db) (law : Recurrence w h.g r)
    {i v : ℕ} (he : term db a b i v = some u) : u.Holds (w.product a b i v) := by
  unfold term at he
  unfold Values.product
  dsimp only at he ⊢
  split
  · rename_i hc
    simp [hc] at he
    subst u
    simp [Box.Holds]
  · rename_i hc
    simp [hc,Option.bind_eq_some_iff] at he
    obtain ⟨x,hx,y,hy,rfl⟩ := he
    exact (ok.read_ok law hx).2.mul (ok.read_ok law hy).1

private theorem fold_ok (k : ℕ) (f : ℕ → Option Box) (F : ℕ → ℝ)
    (hf : ∀ i t, f i = some t → t.Holds (F i)) (he : foldBox k f = some u) :
    u.Holds (((List.range k).map F).sum) := by
  suffices ∀ (l : List ℕ) (t : Box) (x : ℝ), t.Holds x →
      l.foldlM (fun v i ↦ do return Box.add v (← f i)) t = some u →
      u.Holds (x + (l.map F).sum) by
    simpa using this _ ⟨0,0⟩ 0 (by simp [Box.Holds]) he
  intro l
  induction l with
  | nil =>
    intro t x hx ht
    simp at ht
    simpa [← ht]
  | cons i l ih =>
    intro t x hx ht
    simp [List.foldlM_cons,Option.bind_eq_some_iff] at ht
    obtain ⟨v,hv,h⟩ := ht
    simpa [add_assoc] using ih _ _ (hx.add (hf i v hv)) h

theorem Safe.build_ok (ok : Safe w db) (law : Recurrence w h.g r)
    (hr : h.Valid r) (ha : a ≠ []) (he : build h db a b = some e) :
    e.Holds w a b := by
  simp only [build,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨x,hx,t,ht,rfl⟩ := he
  have hp := (ok.read_ok law hx).1
  have ht' := fold_ok _ _ (fun i ↦ ((List.range (b.length+1)).map (w.product a b i)).sum)
    (fun i v hv ↦ fold_ok _ _ _ (fun j z hz ↦ ok.term_ok law hz) hv) ht
  have hd := hr.den (width a a.length == a.length)
  rw [Entry.Holds, law.accum a b ha,law.diff a b ha]
  suffices ∀ z : Box, z = (if width a a.length == a.length then t.add (x.total.mul h.root)
      else t) → (z.quot (h.den (width a a.length == a.length))).Holds (w.step h.g r a b) by
    exact ⟨hp.add (this _ rfl),this _ rfl⟩
  rintro _ rfl
  unfold Values.step
  dsimp only
  refine Box.Holds.quot ?_ hd.1 hd.2
  split
  · exact ht'.add (hp.mul hr.holds)
  · exact ht'

theorem checked_entry {band : Band} (ok : verify h db band = true)
    (he : (b,e) ∈ band.2) :
    build h (fun x y ↦ if x.length+y.length < band.1.length+b.length then db x y else none)
      band.1 b = some e := by
  have hi := List.all_eq_true.mp ok (b,e) he
  dsimp only at hi
  split at hi
  · contradiction
  · rename_i u hu
    simp only [Bool.and_eq_true,beq_iff_eq] at hi
    rw [hu]
    congr 1
    rcases u with ⟨⟨_,_⟩,⟨_,_⟩⟩
    rcases e with ⟨⟨_,_⟩,⟨_,_⟩⟩
    simp_all only [and_assoc]

theorem table_safe {rs : List Band} (law : Recurrence w h.g r) (hr : h.Valid r)
    (ok : rs.all (verify h (lookup h rs)) = true) : Safe w (lookup h rs) := by
  intro a b e he
  induction m : a.length + b.length using Nat.strong_induction_on generalizing a b e with
  | ind m ih =>
    by_cases ha : a = []
    · subst a
      simp [lookup,start] at he
      obtain ⟨rfl,rfl⟩ := he
      rw [Entry.Holds,law.null,law.init]
      exact ⟨hr.holds,hr.holds⟩
    simp [lookup,ha,Option.bind_eq_some_iff] at he
    obtain ⟨p,row,hb,q,ht⟩ := he
    have ha' : p = a := by simpa using List.find?_some hb
    have hb' : q = b := by simpa using List.find?_some ht
    subst p q
    have hb0 := List.all_eq_true.mp ok (a,row) (List.mem_of_find?_eq_some hb)
    have step := checked_entry hb0 (b := b) (e := e) (List.mem_of_find?_eq_some ht)
    apply Safe.build_ok _ law hr ha step
    intro x y u hx
    dsimp only at hx
    split at hx
    · rename_i hlt
      exact ih _ (hlt.trans_eq m) hx rfl
    · contradiction
/-- A passing score test yields a computed left side bounding the real budget product times the exponential of the scaled dot product. -/
theorem test_sound {p q : Code × Mark} (ok : test h db p q = true) :
    ∃ v, lhs h db p.1 q.1 = some v ∧
      ((p.2.budget:ℝ)/scale) * ((q.2.budget:ℝ)/scale) *
      Real.exp ((dot p.2 q.2 : ℝ)/scale) ≤ (v:ℝ)/scale := by
  unfold test at ok
  split at ok
  · contradiction
  · rename_i v hv
    rw [fastPair_eq] at ok
    exact ⟨v,hv,pair_sound ok⟩

end
end Domino.Checker.Direct
