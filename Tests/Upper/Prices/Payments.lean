import Growth1324.Upper.Check.Guards.PaymentSound

open ExactGap FreeRound PayCheck RootBinding Contour
open Graph.Binding (Tables)
namespace PayTests

variable {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (d : Tables) (b : Book n)

theorem omittedCode (w : Graph.Word) (hw : w ∈ Graph.codes) (xs : List Graph.Word)
    (miss : w ∉ xs) :
    xs.all (fun u ↦ decide (u ≠ w)) = true ∧
    Graph.codes.all (fun u ↦ decide (u ≠ w)) ≠ true := by
  constructor
  · exact List.all_eq_true.mpr fun u hu ↦ decide_eq_true (fun he ↦ miss (he ▸ hu))
  intro h
  exact (of_decide_eq_true (List.all_eq_true.mp h w hw) : w ≠ w) rfl

theorem omittedSite (s : Site) (xs : List (Fin n)) (miss : e s ∉ xs) :
    xs.all (fun i ↦ decide (i ≠ e s)) = true ∧ every (fun i ↦ decide (i ≠ e s)) ≠ true := by
  constructor
  · exact List.all_eq_true.mpr fun i hi ↦ decide_eq_true (fun he ↦ miss (he ▸ hi))
  intro h
  exact (of_decide_eq_true (all_sites.mp h (e s)) : e s ≠ e s) rfl

theorem missingPrefix {u w : Graph.Word} (hu : Graph.Legal u) (hp : u <+: w)
    (ls : List ℕ) (miss : Graph.tag u ∉ ls) : tagsOK w ls ≠ true := by
  intro h
  exact miss ((tags_exact h _).mpr ⟨u,hu,hp,rfl⟩)

theorem wrongTag {u w : Graph.Word} (hu : Graph.Legal u) (hp : ¬ u <+: w)
    {ls : List ℕ} (bad : Graph.tag u ∈ ls) : tagsOK w ls ≠ true := by
  intro h
  obtain ⟨v,hv,pre,t⟩ := (tags_exact h _).mp bad
  exact hp (Graph.tag_inj hv hu t ▸ pre)

theorem badZero (w : Graph.Word) {ls : List ℕ} (bad : 0 ∈ ls) : tagsOK w ls ≠ true := by
  intro h
  obtain ⟨u,_,_,he⟩ := (tags_exact h _).mp bad
  exact (Graph.tag_pos u).ne' he

theorem oneVertex : prefixes [false,true] = [[],[false]] ∧
    tagsOK [false,true] [1] ≠ true := by
  constructor
  · decide
  intro h
  have e : [1] = (prefixes [false,true]).map Graph.tag := of_decide_eq_true h
  have hl := congrArg List.length e
  rw [List.length_map] at hl
  change 1 = 2 at hl
  contradiction

theorem emptyTags : tagsOK [] [1] = true ∧ tagsOK [] [] = false ∧ tagsOK [] [0] = false := by
  decide

theorem wrongUnit (h : b.h [] ≠ U) : codeOK e q d b [] ≠ true := by
  intro k
  have t := (Bool.and_eq_true_iff.mp k).2
  rw [ite_eq_left rfl,decide_eq_true_eq] at t
  exact h t

theorem missingAddress (w : Graph.Word) :
    atRoot e q b w none = false ∧ atRoot e q b w (some 0) = false ∧
      atRoot e q b w (some (-1)) = false := by
  exact ⟨rfl,rfl,rfl⟩

theorem badBang (s : Site) (h : dot (b.label 1) (b.φ (e s)) < U^2) :
    PayCheck.check e q d b ≠ true := by
  intro k
  exact h.not_ge (of_decide_eq_true (Bool.and_eq_true_iff.mp (actual_site e q d b k s)).2)

theorem underpayment {w u : Graph.Word} (hw : w ∈ Graph.codes) (ne : w ≠ [])
    (hu : Graph.Legal u) (hp : u <+: w) (s : Site)
    (bad : heightQ b w * tagQ b (Graph.tag u) (e s) <
      entry d (outputQ b) (bits w) (e s)) : PayCheck.check e q d b ≠ true := by
  intro k
  exact bad.not_ge ((payments e q d b k).charge w hw ne u hu hp (e s))

theorem signedLabels : labelOK (-2) U (-1) = true ∧ labelOK (-1) U (-2) = false ∧
    labelOK 1 U 1 = true ∧ labelOK 1 (U-1) 1 = false ∧
    bangOK (U^2-1) = false ∧ capOK (U+1) 1 = false := by
  decide

theorem negativeTie : near (-(U/2)) = 0 ∧ near (-(U/2)-1) = -1 ∧ near (U/2) = 1 := by
  decide

theorem mode (bf : ℤ) :
    rounded (fun _ ↦ 1) bf 0 = 1+bf ∧ rounded (fun _ ↦ 1) bf 19 = 0 ∧
    rounded (fun _ ↦ 1) bf 20 = 1 ∧ ce (-1) = 0 ∧ (-1 : ℤ)/U = -1 := by
  exact ⟨rfl,rfl,rfl,by decide,by decide⟩

theorem badCorrection (φ v : Vec) (bf : ℤ) (h : U * dot (rounded v (bf-1)) φ < dot v φ) :
    basisOK φ (bf-1) ≠ true := by
  exact fun k ↦ h.not_ge (FreeRound.upper v φ (bf-1) k)

theorem badGauge (m : MapF) (v : Vec) (g : ℤ) (h : (g*U)^2 < gaugeSq m v) :
    gaugeOK m v g ≠ true := by
  exact fun k ↦ h.not_ge (gauge_bound k).2

theorem stopTooSmall : stepOK 1 0 0 = false ∧ stepOK 0 1 0 = false ∧
    stepOK 0 0 0 = true := by
  decide

end PayTests
