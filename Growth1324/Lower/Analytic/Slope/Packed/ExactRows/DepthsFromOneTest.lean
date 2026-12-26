module

public import Growth1324.Lower.Analytic.Slope.Packed.ExactRows.AnchorSites
public import Growth1324.Lower.Data.Facts.Constants.EmptyLabels.FiveEntries

/-! # The depths 0 to 4, from one closed Boolean

`NilCheck` is a closed Boolean equation. It compares three inputs per site with
interval cells and repeats the packed steps over the depths. THIS MODULE DOES NOT PROVE IT. It is a visible premise of
every theorem here that mentions the depths. Both need `PackLaws`. `nils_of` also takes `scaleData.check 18 = true` and `SitesOk S`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
open Det Forest Weights Filter Topology Set Spatial Checker.Direct.Cuts
open Trajectory (actual)
noncomputable section
set_option maxRecDepth 8192

/-- The list `env.nils` is the result of the packed steps, from inputs that cover the interval cells. -/
def NilCheck : Prop :=
  nilOk (rootFrame 19) (rootJet 18 scaleData) deepF (Det.con (hull scaleData.deep.mid)) env = true

theorem nils_of (P : PackLaws) (ok : scaleData.check 18 = true) (g : NilCheck) {S : Sites} (h : SitesOk S) :
    NilsRel S env := by
  simp only [Data.check,Bool.and_eq_true] at ok
  obtain ⟨vr,jr,rt,_,_,_,_,_,fd,_⟩ := ok
  have V : Taylor 19 redAt (rootJet 18 scaleData) (markerValue τ) :=
    jet_sound rootC_sound redAt_mem (value_at rootC_sound redAt_mem (known_low redAt_mem) vr) 18 jr
  have R : FrameRel (Taylor (n := 19) 19 redAt) (rootFrame 19) := root_frame rt (by norm_num) le_rfl
  have fd' := fd
  have rt' := rt
  simp only [frameOk,Bool.and_eq_true] at fd'
  simp only [rootTest,Bool.and_eq_true] at rt'
  have T := deep_tests
  simp only [Bool.and_eq_true] at T
  obtain ⟨n,nf,nd,s,d⟩ := S
  have n₁ : n = 19 := h.n
  have n₃ : nd = 1 := h.nd
  subst n₁
  subst n₃
  have hd : d ∈ Ioo 0 actual.marker := h.rel.md
  have hda : Holds scaleData.deep.cell d := h.deepCell
  have D : FrameRel (Taylor (n := 1) 1 d) deepF := frame_rel (serGerm (n := 1) le_rfl one_pos hda) hd fd'.1
  have W : Taylor 1 d (Det.con (hull scaleData.deep.mid) : Ser 1 Num) (markerValue τ) :=
    jet_sound hda hd h.deepValue 0 rfl
  have N := g
  simp only [NilCheck,nilOk,useV_eq,Bool.and_eq_true] at N
  obtain ⟨⟨a,q,e⟩,⟨a',q',e'⟩,run⟩ := N
  exact nils_rel P h.rel nils_len
    (inputs_rel P (by norm_num) rootC_sound redAt_mem R V rt'.2.1 a q e)
    (inputs_rel P one_pos hda hd D W fd'.2 a' q' e')
    (gate_last P (by norm_num) rootC_sound R red_last) (gate_last P one_pos hda D T.1) run

/-- Assuming `NilCheck`, every suffix of every exact label with at most 18 vertices, without a depth and at depths
0 to 4. `mn` lists the sites of the undepthed states and `m` those of the states at a depth. The two calls of `runs` are
those of `label`. They require `mn.r` and `m.r`, respectively. The depth case disables `m.f` and requires `m.d → mn.d`. -/
theorem label_suffixes_of (P : PackLaws) (g : NilCheck) : ∃ S : Sites, S.n = 19 ∧ siteDiv none τ S.f = 0 ∧
    siteDiv (some 0) τ S.d = 0 ∧ EnvRel S env ∧ NilsRel S env ∧ ∀ (mn m : Use) (u : Forest), nodes u ≤ 18 →
      let L := rootsOf env ⟨true,mn.f,mn.d,mn.l⟩ u
      forestOf L = u ∧
        (mn.r = true → ∀ bs, Tails S mn none L (runs env mn (kid env mn .nil).T L bs)) ∧
          (m.r = true → m.f = false → (m.d = true → mn.d = true) → ∀ d < 5, ∀ bs,
            Tails S m (some d) L (runs env m (env.nils.getD d noQuad) L bs)) := by
  obtain ⟨S,h,r⟩ := label_exact P
  have N := nils_of P ready18 g h
  exact ⟨S,h.n,h.flatZero,h.deepZero,h.rel,N,fun mn m u le ↦
    ⟨(r mn u le).1,(r mn u le).2,fun x f hd e he bs ↦ label_depths P h N mn m x f hd u le e he bs⟩⟩

end
end Domino.Motif.Eight.Arith.Pack
