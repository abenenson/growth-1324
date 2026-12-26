import Tests.Support.Upper.SyntheticBank

/-! Wrong inputs and the test that refuses each one. Where the obvious test accepts the wrong
input, that is stated too. -/
namespace Base.Refuse
open Intake Assembly Graph.Binding Graph.Binding.KeyPack
open PayTab (Tab)

/-- The tests on a source received from outside, apart from its store. -/
def received (x : Source) : Bool := pinned x && !x.strict

theorem received_iff (x : Source) :
    received x = true ↔ (∀ t, x.shapes t = shape t) ∧ x.strict = false := by
  rw [received,Bool.and_eq_true,pinned_iff,Bool.not_eq_true']

theorem received_source (B : Bank) (R : RowSide shape) : received (sourceWith B R) = true :=
  (received_iff _).mpr ⟨fun _ => rfl,rfl⟩

/-! ### Rank 14 on the coarse tier -/

/-- Fourteen projections, 94 lanes and identity lists: consistent, and wrong. -/
def rank14 (t : Bool) : Shape :=
  bif t then ⟨10,14,94,48,List.range 10,List.range 94,List.range 94⟩ else shape false

theorem rank14_valid : ∀ t, (rank14 t).valid = true := by decide +kernel

/-- **`indexOK` accepts it for every bank, and the pin refuses it.** -/
theorem rank14_refused (B : Bank) (R : RowSide rank14) :
    (sourceOf rank14 B R).indexOK = true ∧ pinned (sourceOf rank14 B R) = false := by
  refine ⟨decide_eq_true ⟨rfl,rank14_valid⟩,?_⟩
  change (shapeOK (shape false) (rank14 false) && shapeOK (shape true) (rank14 true)) = false
  decide +kernel

/-! ### A repeated lane -/

/-- Lane 1 is given the index of lane 0. -/
def repeated (t : Bool) : Shape :=
  bif t then shape true
  else ⟨20,14,174,48,List.range 20,(List.range 174).set 1 0,List.range 174⟩

theorem repeated_refused (B : Bank) (R : RowSide repeated) :
    (sourceOf repeated B R).indexOK = false ∧ (sourceOf repeated B R).decode = none := by
  have bad : (repeated false).valid = false := by decide +kernel
  have no : (sourceOf repeated B R).indexOK = false := by
    refine decide_eq_false fun h => ?_
    exact Bool.false_ne_true (bad.symm.trans (h.2 false))
  refine ⟨no,Option.isNone_iff_eq_none.mp ?_⟩
  rw [← Option.not_isSome,Source.decoded,no]
  rfl

/-- The same on the coarse tier, and with a repeated feature column. -/
theorem repeated_shapes :
    (⟨10,12,92,48,List.range 10,(List.range 92).set 91 0,List.range 92⟩ : Shape).valid = false ∧
    (⟨10,12,92,48,(List.range 10).set 9 0,List.range 92,List.range 92⟩ : Shape).valid = false := by
  decide +kernel

/-! ### The optional order test switched on -/

def switched (B : Bank) (R : RowSide shape) : Source := { sourceWith B R with strict := true }

theorem strict_refused (B : Bank) (R : RowSide shape) (J : Joint) :
    received (switched B R) = false ∧ ¬ Joined (switched B R) J := by
  refine ⟨?_,fun h => Bool.noConfusion h.loose⟩
  change (pinned (switched B R) && false) = false
  exact Bool.and_false _

/-! ### Graph from one store, masks from another -/

/-- The masks of `B` with the graph of `J`. -/
def mixed (B : Bank) (R : RowSide shape) (J : Joint) : Source :=
  { sourceWith B R with d := tables J.store }

/-- One differing use byte refuses the store of the graph. -/
theorem masks_refused (B : Bank) (R : RowSide shape) (J : Joint) (b : ℕ) (hb : b < 392348)
    (ne : Word22.tagBits (B.joint.row b) 0 % 2^8 ≠ Word22.tagBits (J.row b) 0 % 2^8) :
    ¬ Joined (mixed B R J) J :=
  fun h => ne (h.linked.use b hb)

/-- One differing row refuses the store of the masks. -/
theorem graph_refused (B : Bank) (R : RowSide shape) (J : Joint) (b : ℕ) (hb : b < 392348)
    (ne : rowList (J.store.row b) ≠ rowList (B.joint.store.row b)) :
    ¬ Joined (mixed B R J) B.joint :=
  fun h => ne (h.agree.rows b hb)

/-- The toy store with its rows moved by one block. -/
def other : Joint := load (Tab.fill (fun i => i+3) 19 0)
  (Tab.fill (fun a => Packed.digits 22 8 fun r => a+r+1000) 19 0)
  (Tab.fill (fun b => Toy.rowWord (b+1)) 19 0)

/-- Neither store fits the mixed packet, and the shape and strict tests do not see it. -/
theorem mixed_refused :
    let x := mixed Toy.toy (blank shape) other
    received x = true ∧ ¬ Joined x Toy.toy.joint ∧ ¬ Joined x other := by
  refine ⟨(received_iff _).mpr ⟨fun _ => rfl,rfl⟩,?_,?_⟩
  · exact graph_refused _ _ _ 2 (by decide) (by decide +kernel)
  · exact masks_refused _ _ _ 2 (by decide) (by decide +kernel)

/-! ### A feature row of 25 entries -/

/-- Row 7 loses its last entry. -/
def short : Bank :=
  { Toy.toy with features := Tab.fill (fun i =>
      (List.range (if i = 7 then 25 else 26)).map fun j => 2^42+100*i+j) 15 0 }

/-- **`rowOK` accepts the short row, as both sides are short.** The length test refuses it.
The missing entry is read as zero, so the field is `-2^42`. -/
theorem short_refused :
    PayTab.rowOK (input short (blank shape)) (cache short (blank shape)) (7 : Fin 16796) = true ∧
    wide short 7 = false ∧ wide short 6 = true ∧ wide Toy.toy 7 = true ∧
    short.phi 7 25 = -2^42 :=
  ⟨rows_ok short _ _,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

/-- A cache with its own copy of the rows has no such guarantee: here it is refused at site 7. -/
theorem copy_refused :
    PayTab.rowOK (input Toy.toy (blank shape))
      ⟨short.features,Toy.toy.mat,Toy.toy.walks⟩ (7 : Fin 16796) = false := by
  refine decide_eq_false ?_
  change short.features.get [] 15 7 ≠ Toy.toy.row (SiteIndex.rank (SiteIndex.unrank 7)).val
  rw [SiteIndex.rankUnrank]
  decide +kernel

/-! ### Scalars -/

/-- Constants that are too narrow. -/
def narrow : Packing :=
  { layout with fold := { layout.fold with a := 109 }, side := { layout.side with t := 64 } }

theorem narrow_refused : narrow.ok = false ∧
    Packing.ok { layout with copy := { layout.copy with beta := 42 } } = false ∧
    Packing.ok { layout with side := { layout.side with u := 139 } } = false ∧
    Packing.ok { layout with offset := 3 } = false := by
  decide +kernel

/-- The threshold `3Q/4` reads as zero and the value one below is preserved. -/
def heavy : Bank :=
  { Toy.toy with stateNode := Tab.ofList [] 15 [[805306368,1],[805306367,1],[1,1]] }

theorem heavy_zero : (heavy.q Folded.Order.ao).val = 0 ∧
    (heavy.q (Contour.advance (Contour.enter Contour.start))).val = 805306367 := by
  decide +kernel

end Base.Refuse
