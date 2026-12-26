module

public import Growth1324.Lower.Finite.Sources.SharedList
public import Growth1324.Lower.Data.Facts.Sources.Part000
public import Growth1324.Lower.Data.Facts.Sources.Part001
public import Growth1324.Lower.Data.Facts.Sources.Part002
public import Growth1324.Lower.Data.Facts.Sources.Part003
public import Growth1324.Lower.Data.Facts.Sources.Part004
public import Growth1324.Lower.Data.Facts.Sources.Part005
public import Growth1324.Lower.Data.Facts.Sources.Part006
public import Growth1324.Lower.Data.Facts.Sources.Part007
public import Growth1324.Lower.Data.Facts.Sources.Part008
public import Growth1324.Lower.Data.Facts.Sources.Part009

/-! # The premises `inside` and `pay` of `finite80_of_parts`, for all sources and all eighty sites

Ten blocks of eight sites cover every site once. `pay` holds for every family of site data that reads these
tables, and `reads` gives one for any choice of the other fields. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.SourceMarks.Full
open Assembly (SiteData)

/-! ## Block and place of a site -/

def blockOf (a : Fin 80) : Fin 10 :=
  if h : a.val < 40 then ⟨a.val/4,by omega⟩ else ⟨(79-a.val)/4,by omega⟩

def placeOf (a : Fin 80) : Fin 8 :=
  if h : a.val < 40 then ⟨a.val%4,by omega⟩ else ⟨4+a.val%4,by omega⟩

/-- Every site has its place in one block. -/
theorem siteAt_place : ∀ a, siteAt (blockOf a) (placeOf a) = a := by decide +kernel

theorem place_siteAt : ∀ b s, blockOf (siteAt b s) = b ∧ placeOf (siteAt b s) = s := by decide +kernel

/-! ## The tables of a site -/

noncomputable def points : Fin 10 → ℕ
  | 0 => Block0.points
  | 1 => Block1.points
  | 2 => Block2.points
  | 3 => Block3.points
  | 4 => Block4.points
  | 5 => Block5.points
  | 6 => Block6.points
  | 7 => Block7.points
  | 8 => Block8.points
  | 9 => Block9.points

noncomputable def expos : Fin 10 → ℕ
  | 0 => Block0.expos
  | 1 => Block1.expos
  | 2 => Block2.expos
  | 3 => Block3.expos
  | 4 => Block4.expos
  | 5 => Block5.expos
  | 6 => Block6.expos
  | 7 => Block7.expos
  | 8 => Block8.expos
  | 9 => Block9.expos

/-- The 2,400 points of a site. -/
noncomputable def point (a : Fin 80) : ℕ := columnOf 2400 (points (blockOf a)) (placeOf a).val

/-- The 2,400 exponents of a site. -/
noncomputable def expo (a : Fin 80) : ℕ := columnOf 2400 (expos (blockOf a)) (placeOf a).val

theorem blocks : ∀ (b : Fin 10) (s : Fin 8) (i : Fin Ticks.Real.ps.length),
    Settled Ticks.Real.ps 49 (siteAt b s) SiteWords.Real.fees.get (columnOf 2400 (points b) s.val)
      (columnOf 2400 (expos b) s.val) i
  | 0 => Block0.all
  | 1 => Block1.all
  | 2 => Block2.all
  | 3 => Block3.all
  | 4 => Block4.all
  | 5 => Block5.all
  | 6 => Block6.all
  | 7 => Block7.all
  | 8 => Block8.all
  | 9 => Block9.all

/-- **All 2,400 sources are stored and paid at all eighty sites**, at power 49. -/
theorem settled (a : Fin 80) (i : Fin Ticks.Real.ps.length) :
    Settled Ticks.Real.ps 49 a SiteWords.Real.fees.get (point a) (expo a) i := by
  have h := blocks (blockOf a) (placeOf a) i
  rw [siteAt_place] at h
  exact h

/-! ## The two premises -/

/-- The site data read the tables of their site. -/
abbrev Reads (D : Fin 80 → SiteData Ticks.Real.ps.length) : Prop :=
  ∀ a, Draws (D a) 49 a SiteWords.Real.fees.get (point a) (expo a)

/-- Any other fields may be combined with these tables. -/
theorem reads (D : Fin 80 → SiteData Ticks.Real.ps.length) :
    Reads fun a ↦ drawn (D a) 49 a SiteWords.Real.fees.get (point a) (expo a) :=
  fun a ↦ drawn_draws (D a) 49 a SiteWords.Real.fees.get (point a) (expo a)

/-- **The premise `inside`**, as it stands in `finite80_of_parts`. -/
theorem inside : ∀ i : Fin Ticks.Real.ps.length,
    RangeLaw (Ticks.Real.ps.get i).2.x (Ticks.Real.ps.get i).2.y := Shared.inside

/-- **The premise `pay`**, as it stands in `finite80_of_parts`. -/
theorem pay {D : Fin 80 → SiteData Ticks.Real.ps.length} (h : Reads D) :
    ∀ a, ∀ i : Fin Ticks.Real.ps.length, PayLaw (D a).power
      (shift (Ticks.Real.ps.get i).2.x (Ticks.Real.ps.get i).2.y a) ((D a).point i) ((D a).expo i)
      ((D a).discount i) := fun a i ↦ (h a).pays (settled a i)

end Domino.Motif.Bind.SourceMarks.Full
