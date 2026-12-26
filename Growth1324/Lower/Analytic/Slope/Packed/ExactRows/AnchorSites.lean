module

public import Growth1324.Lower.Analytic.Slope.Rows.ChosenDataTests
public import Growth1324.Lower.Data.Facts.Constants.UnitLengths
public import Growth1324.Lower.Data.Facts.Constants.DivisorLengths
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.Scalars
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.LastTable
public import Growth1324.Lower.Data.Facts.Constants.RedRoot.WholeTable
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.Scalars
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.LastTable
public import Growth1324.Lower.Data.Facts.Constants.UndepthedZero.WholeTable
public import Growth1324.Lower.Data.Facts.Constants.DepthedZero.Scalars
public import Growth1324.Lower.Data.Facts.Constants.DepthedZero.EmptyLabel

/-! # The literal constants of the three anchor sites enclose what they stand for

`env_rel` is the statement about the literals. `label_exact` applies it to every suffix
of every label with at most 18 vertices without a depth. `env_rel` requires `scaleData.check 18 = true` and `PackLaws`, the laws of packed
series. `label_exact` uses `ready18`. For depths 0 to 4, `label_depths` requires `SitesOk`, site restrictions and `NilsRel`, which says that the list of the
empty labels at the depths is sound. This module does not prove that premise. The axis line and the promoted rows are
not covered. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 8192

/-- The three sites of the literals: their lengths, the interval cells around the two zeros, the marker value at
the second zero, and every constant that an exact label uses. -/
structure SitesOk (S : Sites) : Prop where
  n : S.n = 19
  nf : S.nf = 19
  nd : S.nd = 1
  flatCell : Holds scaleData.flat.cell S.f
  deepCell : Holds scaleData.deep.cell S.d
  flatZero : siteDiv none τ S.f = 0
  deepZero : siteDiv (some 0) τ S.d = 0
  deepValue : Holds (hull scaleData.deep.mid) (markerValue τ S.d)
  rel : EnvRel S env

theorem env_sites (P : PackLaws) (ok : scaleData.check 18 = true) : ∃ S : Sites, SitesOk S := by
  simp only [Data.check,Bool.and_eq_true] at ok
  obtain ⟨_,_,rt,zf,_,ff,_,zd,fd,_⟩ := ok
  obtain ⟨s,hs,ha,z,_⟩ := Crossing.sound zf
  obtain ⟨d,hd,hda,zd',md⟩ := Crossing.sound zd
  have ff' := ff
  have fd' := fd
  simp only [frameOk,Bool.and_eq_true] at ff' fd'
  have R : FrameRel (Taylor (n := 19) 19 redAt) (rootFrame 19) := root_frame rt (by norm_num) le_rfl
  have F : FrameRel (Taylor (n := 19) 19 s) flatF :=
    frame_rel (serGerm (n := 19) le_rfl (by norm_num) ha) hs ff'.1
  have D : FrameRel (Taylor (n := 1) 1 d) deepF := frame_rel (serGerm (n := 1) le_rfl one_pos hda) hd fd'.1
  have T := deep_tests
  have I₂ := flat_inv
  have I₃ := deep_inv
  simp only [Bool.and_eq_true] at T
  simp only [farInv,Bool.and_eq_true] at I₂ I₃
  have rt' := rt
  simp only [rootTest,Bool.and_eq_true] at rt'
  have J₂ := inverse_rel P (by norm_num) F.red.div I₂.1 I₂.2
  have J₃ := inverse_rel P one_pos D.red.div I₃.1 I₃.2
  have H : EnvRel ⟨19,19,1,s,d⟩ env := {
    one := one_len
    r := kit_rel P (by norm_num) (by norm_num) rootC_sound R red_len red_base red_last red_whole
    f := kit_rel P (by norm_num) (by norm_num) ha F flat_len flat_base flat_last flat_whole
    d := kit_rel P one_pos (by norm_num) hda D deep_len deep_base T.1 T.2
    nr := unit_rel P (by norm_num) rootC_sound redAt_mem R red_unit
    nf := unit_rel P (by norm_num) ha hs F flat_unit
    nd := unit_rel P one_pos hda hd D deep_unit
    mf := hs
    md := hd
    zf := J₂.1
    zd := J₃.1
    root := root_factor P (by norm_num) R.red.div (safeB_iff.mp rt'.2.2.2) red_inv
    vf := J₂.2
    vd := J₃.2
    last := fun f ↦ ⟨look_same f _ _ rfl,look_same f _ _ rfl,look_same f _ _ rfl⟩
    whole := fun f ↦ ⟨look_same f _ _ rfl,look_same f _ _ rfl,look_same f _ _ rfl⟩ }
  exact ⟨⟨19,19,1,s,d⟩,rfl,rfl,rfl,ha,hda,z,zd',md,H⟩

/-- At some choice of the sites the literals enclose every constant that an exact label uses. -/
theorem env_rel (P : PackLaws) (ok : scaleData.check 18 = true) :
    ∃ S : Sites, S.n = 19 ∧ siteDiv none τ S.f = 0 ∧ siteDiv (some 0) τ S.d = 0 ∧ EnvRel S env := by
  obtain ⟨S,h⟩ := env_sites P ok
  exact ⟨S,h.n,h.flatZero,h.deepZero,h.rel⟩

/-- EVERY SUFFIX OF EVERY EXACT LABEL WITH AT MOST 18 VERTICES, without a depth. `mn` lists the sites. The call of `runs`
is the one of `label`. The suffix conclusion requires `mn.r = true`. -/
theorem label_exact (P : PackLaws) : ∃ S : Sites, SitesOk S ∧ ∀ (mn : Use) (u : Forest), nodes u ≤ 18 →
    let L := rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u
    forestOf L = u ∧ (mn.r = true → ∀ bs, Tails S mn none L (runs env mn (kid env mn .nil).T L bs)) := by
  obtain ⟨S,h⟩ := env_sites P ready18
  have n := h.n
  refine ⟨S,h,fun mn u le ↦ ?_⟩
  have lt : nodes u < S.n := by omega
  refine ⟨(roots_rel P h.rel ⟨true,mn.f,mn.d,mn.l⟩ rfl u lt).1,fun r bs ↦ ?_⟩
  exact (label_runs P h.rel mn r id id (nil_rel P h.rel mn).T u lt bs).2

/-- The same at the depths 0 to 4, IF the list of the empty labels is sound at the same sites. `m` lists the sites of
the states at a depth. -/
theorem label_depths (P : PackLaws) {S : Sites} (h : SitesOk S) (N : NilsRel S env) (mn m : Use) (r : m.r = true)
    (f : m.f = false) (hd : m.d = true → mn.d = true) (u : Forest) (le : nodes u ≤ 18) (e : ℕ) (he : e < 5)
    (bs : List Pk) : Tails S m (some e) (rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u)
      (runs env m (env.nils.getD e noQuad) (rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u) bs) := by
  have n := h.n
  have lt : nodes u < S.n := by omega
  exact (label_runs P h.rel m r (fun x ↦ (Bool.false_ne_true (f.symm.trans x)).elim) hd (N e he m f) u lt bs).2

end
end Domino.Motif.Eight.Arith.Pack
