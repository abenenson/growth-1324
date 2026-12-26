module

public import Growth1324.Lower.Check.AssembledRecord
public import Growth1324.Lower.Finite.Sources.PackedRanges

/-! # The premises `inside` and `pay` of the finite record

`finite80_of_parts` asks for the ranges of the sources once and for their payments at each of the eighty sites.
Both premises are stated here exactly as they stand there and are proved from the packed columns. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SourceMarks
open Checker (Mark)
open Checker.Direct (Code)
open Assembly (SiteData)

variable {ps : List (Code × Mark)} {X Y : Column}

/-- What one site stores for its sources. -/
structure SiteColumns where
  power : ℕ
  point : Column
  expo : Column
  discount : Column

/-- The site reads its three source columns from these pages. -/
structure Reads {n : ℕ} (D : SiteData n) (C : SiteColumns) : Prop where
  power : D.power = C.power
  point : ∀ i, D.point i = C.point.get i
  expo : ∀ i, D.expo i = C.expo.get i
  discount : ∀ i, D.discount i = C.discount.get i

/-- The same site with its source columns read from pages. It satisfies `Reads` by definition. -/
def SiteColumns.fill {n : ℕ} (C : SiteColumns) (D : SiteData n) : SiteData n :=
  { D with power := C.power, point := fun i ↦ C.point.get i, expo := fun i ↦ C.expo.get i,
           discount := fun i ↦ C.discount.get i }

theorem SiteColumns.fill_reads {n : ℕ} (C : SiteColumns) (D : SiteData n) : Reads (C.fill D) C :=
  ⟨rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl⟩

/-- All sources of one site are paid. -/
def SiteColumns.Pays (C : SiteColumns) (ps : List (Code × Mark)) (a : Fin 80) : Prop :=
  ∀ i : Fin ps.length, PayLaw C.power (shift (ps.get i).2.x (ps.get i).2.y a) (C.point.get i) (C.expo.get i)
    (C.discount.get i)

theorem SiteColumns.pays_of {C : SiteColumns} {a : Fin 80} {q : ℕ} (c : Coords ps X Y) (size : ps.length ≤ 64*q)
    (h : payPages ps.length 0 q C.power a X Y C.point C.expo C.discount = true) : C.Pays ps a :=
  (paid_of le_rfl c h).all size

/-- **The premise `inside`.** -/
theorem inside_premise {q : ℕ} (c : Coords ps X Y) (size : ps.length ≤ 64*q)
    (h : rangePages ps.length 0 q X Y = true) :
    ∀ i : Fin ps.length, RangeLaw (ps.get i).2.x (ps.get i).2.y := (inside_of le_rfl c h).all size

/-- **The premise `pay`**, from one accepted table for each site. -/
theorem pay_premise {D : Fin 80 → SiteData ps.length} {C : Fin 80 → SiteColumns}
    (reads : ∀ a, Reads (D a) (C a)) (h : ∀ a, (C a).Pays ps a) :
    ∀ a, ∀ i : Fin ps.length, PayLaw (D a).power (shift (ps.get i).2.x (ps.get i).2.y a)
      ((D a).point i) ((D a).expo i) ((D a).discount i) := fun a i ↦ by
  rw [(reads a).power,(reads a).point,(reads a).expo,(reads a).discount]
  exact h a i

end Domino.Motif.Bind.SourceMarks
