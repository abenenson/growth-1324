import Growth1324.Upper.Check.Payments.Sites.PacketFields

/-! Refusals on real data. The swaps change one chunk at a time. The
identity swaps pass at each window end. `walk_next` tests the penultimate site.

The first part is for the packet's own tests and needs no sample: at every site any walk other
than the stored one is refused, whatever the difference. -/
open Lean Elab Command in
run_cmd do
  if autoImplicit.get (← getOptions) then throwError "autoImplicit is on"

namespace PaySites
open PacketJoin ExactGap FreeRound
open P9Leaf (field each)

noncomputable section

/-! ### The packet's own tests -/

section
variable {X Y : PacketJoin.Tables}

/-- Given `Loaded bank Y`, every walk different from the stored one fails at its site. -/
theorem other_walk (L : Loaded bank Y) (i : Fin 16796) (w : PayWalk.Walk 16796)
    (ne : w ≠ walkOf i (walkRec bank i.val)) :
    PayWalk.walkOK SiteIndex.numbering (q (real Y)) i w = false := by
  have five := (PayTab.five_iff (input (real Y))
    (PayTab.walkOK (input (real Y)) (cache (real Y)))).mp (walks_field L) i
  have here := present_walks L i
  obtain ⟨v,e,_,same⟩ := walk_stored (X := real Y) (i := i) here
  have stored : walkRec bank i.val ≠ 0 := by
    intro z
    have f := (real_loaded L).walk i.val i.isLt
    rw [walkO,dite_eq_left i.isLt,ite_eq_left z] at f
    exact absurd (e.symm.trans f) (Option.some_ne_none v)
  have f := (real_loaded L).walk i.val i.isLt
  rw [walkO,dite_eq_left i.isLt,ite_eq_right stored] at f
  obtain rfl := Option.some.inj (e.symm.trans f)
  have c : PayWalk.walkOK SiteIndex.numbering (q (real Y)) i
      (PayTab.walkAt (input (real Y)) (cache (real Y)) i) = true := five
  rw [same] at c
  refine Bool.eq_false_iff.mpr fun d => ne ?_
  exact ((PayWalk.walk_iff _ _ _ _).mp d).trans ((PayWalk.walk_iff _ _ _ _).mp c).symm

/-- A changed origin, with the right eleven cells. -/
theorem other_origin (L : Loaded bank Y) (i j : Fin 16796) (ne : j ≠ i) :
    PayWalk.walkOK SiteIndex.numbering (q (real Y)) i
      ⟨j,(walkOf i (walkRec bank i.val)).cells⟩ = false :=
  other_walk L i _ fun h => ne (congrArg PayWalk.Walk.origin h)

/-- A changed last weight. -/
theorem other_weight (L : Loaded bank Y) (i : Fin 16796) (v : ℤ)
    (ne : v ≠ ((walkOf i (walkRec bank i.val)).cells[10]).2) :
    PayWalk.walkOK SiteIndex.numbering (q (real Y)) i
      ⟨i,(walkOf i (walkRec bank i.val)).cells.set 10
        (((walkOf i (walkRec bank i.val)).cells[10]).1,v)⟩ = false := by
  refine other_walk L i _ fun h => ne ?_
  have c := congrArg (fun w : PayWalk.Walk 16796 => (w.cells[10]).2) h
  dsimp only at c
  rwa [Vector.getElem_set_self] at c

/-- The walk of another site, even with its origin. -/
theorem other_site (L : Loaded bank Y) (i j : Fin 16796) (ne : j ≠ i) :
    PayWalk.walkOK SiteIndex.numbering (q (real Y)) i
      (walkOf j (walkRec bank j.val)) = false :=
  other_walk L i _ fun h => ne (congrArg PayWalk.Walk.origin h)

/-- A missing walk, for any tables. -/
theorem missing_walk (i : Fin 16796) (h : find X.walks 15 i.val = none) :
    walkHere X.walks 15 i = false := by
  unfold walkHere
  rw [h]

/-- A walk under the wrong key, for any tables. -/
theorem wrong_key (i : Fin 16796) {w : PayWalk.Walk 16796}
    (h : find X.walks 15 i.val = some w) (ne : w.origin ≠ i) :
    walkHere X.walks 15 i = false := by
  unfold walkHere
  rw [h]
  exact decide_eq_false ne

/-- Feature 0 other than `2^40`. -/
theorem other_unit {φ : Vec} (ne : φ 0 ≠ U) : basisOK φ 2 = false :=
  decide_eq_false fun h => ne h.1

/-- A negative feature among 20 to 25. -/
theorem negative {φ : Vec} (j : Fin 26) (hj : 20 ≤ j.val) (ne : φ j < 0) : basisOK φ 2 = false :=
  decide_eq_false fun h => absurd (h.2.1 j hj) (not_le.mpr ne)

/-- Label 1 replaced by zero. -/
theorem no_label (φ : Vec) : PayCheck.bangOK (dot (fun _ => 0) φ) = false := by
  refine decide_eq_false fun h => ?_
  have z : dot (fun _ => 0) φ = 0 := Finset.sum_eq_zero fun j _ => zero_mul _
  rw [z] at h
  exact absurd h (by decide)

end

/-! ### Altered banks -/

/-- `b` with `f` applied to the row at key `k`. -/
def swap (b : Route.Bank) (k : ℕ) (f : ℕ → ℕ) : Route.Bank :=
  cond (Nat.beq k 0) (.fork 0 (.slot 0 (f (b.get 0 0))) b)
    (.fork k (.fork (Nat.pred k) b (.slot k (f (b.get 0 k)))) b)

/-- The chunk of walk `i` changed. The argument of `f` is the first bit of the record. -/
def walkBy (i : ℕ) (f : ℕ → ℕ → ℕ) : Raw :=
  { bank with walks := swap bank.walks (Nat.div i 128) (f (Nat.mul 704 (Nat.mod i 128))) }

def nodeBy (r : ℕ) (f : ℕ → ℕ → ℕ) : Raw :=
  { bank with nodes := swap bank.nodes (Nat.div r 128) (f (Nat.mul 704 (Nat.mod r 128))) }

def rankBy (x : ℕ) (f : ℕ → ℕ → ℕ) : Raw :=
  { bank with ranks := swap bank.ranks (Nat.div x 1024) (f (Nat.mul 16 (Nat.mod x 1024))) }

/-- Unchanged. -/
def same (_ w : ℕ) : ℕ := w
/-- One more at bit `o` of the record. -/
def more (o s w : ℕ) : ℕ := Nat.add w (Nat.pow 2 (Nat.add s o))
/-- `b` bits of zeros at the record. -/
def wipe (b s w : ℕ) : ℕ :=
  Nat.sub w (Nat.mul (Nat.mod (Nat.shiftRight w s) (Nat.pow 2 b)) (Nat.pow 2 s))
/-- Every record of the chunk replaced by the next one. -/
def next (_ w : ℕ) : ℕ := Nat.shiftRight w 704

/-- The window that ends with site `e`, its last sites, number `x` and rank `r` of its state. -/
structure Case where
  e : ℕ
  r : ℕ
  x : ℕ

def cases : List Case :=
  [⟨4095,12765,122466⟩,⟨8191,20452,252474⟩,⟨12287,19566,128572⟩,⟨16383,101,1045124⟩,
    ⟨16795,11,1048064⟩]

/-- The record put back unchanged is accepted, by all three swaps. -/
theorem walk_honest : cases.all (fun c =>
    siteOK (walkBy c.e same) c.e && (siteOK (nodeBy c.r same) c.e &&
      siteOK (rankBy c.x same) c.e)) = true := by decide +kernel

/-- The last of the eleven weights is one too large. -/
theorem walk_last_weight : cases.all (fun c =>
    Bool.not (siteOK (walkBy c.e (more 672)) c.e)) = true := by decide +kernel

/-- The first closing site is one too large. -/
theorem walk_first_site : cases.all (fun c =>
    Bool.not (siteOK (walkBy c.e (more 0)) c.e)) = true := by decide +kernel

/-- The site before the last holds the walk of the last. That record is stored, so only the walk
test can refuse it here. -/
theorem walk_next : cases.all (fun c =>
    hereOK (walkBy (c.e-1) next) (c.e-1) &&
      Bool.not (siteOK (walkBy (c.e-1) next) (c.e-1))) = true := by decide +kernel

/-- The walk is missing. Both tests refuse. -/
theorem walk_missing : cases.all (fun c =>
    Bool.not (siteOK (walkBy c.e (wipe 704)) c.e) &&
      Bool.not (hereOK (walkBy c.e (wipe 704)) c.e)) = true := by decide +kernel

/-- **The weight comes from the state table:** one more there, with the true walk, is refused. -/
theorem state_weight : cases.all (fun c =>
    Bool.not (siteOK (nodeBy c.r (more 0)) c.e)) = true := by decide +kernel

/-- A missing record and a missing rank are refused. -/
theorem state_missing : cases.all (fun c =>
    Bool.not (siteOK (nodeBy c.r (wipe 704)) c.e) &&
      Bool.not (siteOK (rankBy c.x (wipe 16)) c.e)) = true := by decide +kernel

/-- **The last site is not skipped.** The last four sites of each window, the last walk missing. -/
theorem walk_last_site : cases.all (fun c =>
    sweep (upto 16796 (siteOK bank)) 2 (c.e-3) &&
      Bool.not (sweep (upto 16796 (siteOK (walkBy c.e (wipe 704)))) 2 (c.e-3))) = true := by
  decide +kernel

/-- The same for the presence test on the whole last window, and what a wrong end would hide. -/
theorem here_last_site :
    sweep (upto 16796 (hereOK (walkBy 16795 (wipe 704)))) 12 16384 = false ∧
      sweep (upto 16795 (hereOK (walkBy 16795 (wipe 704)))) 12 16384 = true := by
  constructor <;> decide +kernel

/-! ### Altered rows of features and an altered label -/

/-- The test of row `w` with label row `l`. -/
def rowTest (l w : ℕ) : Bool :=
  P9Leaf.force (Decode.bias l) fun u => P9Leaf.force (tally (field 64 u) 26) fun A => rowOK u A w

def rowOf (i : ℕ) : ℕ := field 1144 whole i

theorem base_honest : cases.all (fun c => rowTest labelRow (rowOf c.e)) = true := by
  decide +kernel

/-- Feature 0 one more and one less. -/
theorem base_unit : cases.all (fun c =>
    Bool.not (rowTest labelRow (Nat.add (rowOf c.e) 1)) &&
      Bool.not (rowTest labelRow (Nat.sub (rowOf c.e) 1))) = true := by decide +kernel

/-- Feature 20 is -1. -/
theorem base_negative : cases.all (fun c => Bool.not (rowTest labelRow
    (Nat.add (wipe 44 880 (rowOf c.e)) (Nat.mul 4398046511103 (Nat.pow 2 880))))) = true := by
  decide +kernel

/-- The same edit with 0 for -1 is accepted, so the sign alone decides. -/
theorem base_zero : cases.all (fun c => rowTest labelRow
    (Nat.add (wipe 44 880 (rowOf c.e)) (Nat.mul 4398046511104 (Nat.pow 2 880)))) = true := by
  decide +kernel

/-- Label 1 is zero. -/
theorem base_label : cases.all (fun c => Bool.not (rowTest 0 (rowOf c.e))) = true := by
  decide +kernel

/-- **The last site is not skipped:** the last four rows of each window, the last one missing. -/
theorem base_last_site : cases.all (fun c =>
    P9Leaf.force (Decode.bias labelRow) fun u => P9Leaf.force (tally (field 64 u) 26) fun A =>
      P9Leaf.force (field 4576 whole (Nat.div c.e 4)) fun w =>
        halves (baseOK u A) 2 (c.e-3) w &&
          Bool.not (halves (baseOK u A) 2 (c.e-3) (wipe 1144 3432 w))) = true := by decide +kernel

end

#print axioms other_walk
#print axioms other_origin
#print axioms other_weight
#print axioms other_site
#print axioms missing_walk
#print axioms wrong_key
#print axioms other_unit
#print axioms negative
#print axioms no_label
#print axioms walk_honest
#print axioms walk_last_weight
#print axioms walk_first_site
#print axioms walk_next
#print axioms walk_missing
#print axioms state_weight
#print axioms state_missing
#print axioms walk_last_site
#print axioms here_last_site
#print axioms base_honest
#print axioms base_unit
#print axioms base_negative
#print axioms base_zero
#print axioms base_label
#print axioms base_last_site
end PaySites
