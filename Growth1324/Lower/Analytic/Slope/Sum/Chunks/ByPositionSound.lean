module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.ByPosition
public import Growth1324.Lower.Analytic.Slope.Packed.PromotedLine.RecordTables

/-! # What the Boolean of a chunk by position proves

Given `PackLaws`, `Binds f t` and an accepted `placesOk`, `places_facts` gives `WideFacts` provided that the positions
hold different labels of the menu with at most 18 vertices, and that the rates read by position are those of the rate table. The constants are
any `E` with `LineData`, `LineBlocks` and `MarkLaw`, so the literals do not occur here. `Growth1324.Lower.Analytic.Slope.Sum.Chunks.LiteralConstants`
supplies them. No record is stored, and the seven anchors of a label are neither published nor compared. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Stored
open Det Forest Weights Filter Topology Set Spatial
open Trajectory (actual axisLine eventSource rowSix)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 4096

/-- The two rows of a label at every depth, for the steps that the Boolean evaluates. The proof is that of `rec_sound`. -/
theorem label_states (P : PackLaws) {E : Env} (D : LineData E) (B : LineBlocks E) (M : MarkLaw E 18) {u : Forest}
    (le : nodes u ≤ 18) {a : Root1} {l : List Root1} (e : rootsOf E useN u = a :: l) {st : List Step} {Ps : List Quad}
    {sg : List (List Pk)} {mk : List Pk}
    (o : prefixes E useN useP (kid E useN .nil).T (a :: l) (preTests E (a :: l)) (a :: l).length 1 [] [] [] [] [] [] =
      (st,Ps,sg,mk)) {d : ℕ} (hd : d < 5) {q : Quad} (en : E.nils[d]? = some q) {s : Step} {t : List Step}
    (er : runs E useD q (a :: l) [] = s :: t) :
    VecRel (Rel 2 2 actual.marker) (stopRow E a l q s t d) (lift fun y ↦ (rowL (some d) u y).K) ∧
    VecRel (Rel 2 2 actual.marker) (promRow E useQ a l (preTests E (a :: l)) Ps d q s t)
      (lift fun y ↦ rowSix 0 (axisLine y) d u) := by
  obtain ⟨S,hn,R,N,H,Q⟩ := D
  have lt : nodes u < S.n := by omega
  have A := roots_rel P R useN rfl u lt
  have W := roots_line P R H useN rfl u lt
  have hP := ready_line P R H B M (mn := useN) (mp := useP) rfl rfl rfl rfl rfl [] [] u lt le
  dsimp only at hP
  rw [show rootsOf E ⟨true,useN.f,useN.d,useN.l⟩ u = a :: l from e,o] at hP
  rw [e] at A W
  obtain ⟨name,hl⟩ := A
  have lt' : nodes (forestOf (a :: l)) < S.n := by rw [name]; exact lt
  have hq := N d hd useD rfl
  rw [List.getD_eq_getElem?_getD,en,Option.getD_some] at hq
  have hN : LRel useD q fun y ↦ (rowL (some d) .nil y).A.scale τ := fun _ ↦ Q d hd q en
  have hl' : ∀ a' ∈ a :: l, QRel S useD (nodes a'.c) a'.C fun y ↦ stateK none false a'.c y τ :=
    fun a' m ↦ (hl a' m).mono (fun _ ↦ rfl) (fun h ↦ (Bool.false_ne_true h).elim)
      fun h ↦ (Bool.false_ne_true h).elim
  have hc' : ∀ a' ∈ a :: l, LRel useD a'.C fun y ↦ (rowL none a'.c y).K :=
    fun a' m ↦ (W a' m).mono fun _ ↦ rfl
  have w := runs_line P R H useD rfl hq hN (a :: l) hl' hc' lt' []
  obtain ⟨s',z',e',v'⟩ := depth_line P R N H Q B (md := useD) (mq := useQ) rfl rfl rfl rfl hl' hc' lt' hP
    hd en []
  obtain ⟨rfl,rfl⟩ := List.cons.inj (er.symm.trans e')
  rw [er] at w
  have v := stop_line P R H useD rfl hN w
  rw [name] at v v'
  exact ⟨v,v'⟩

end
end Domino.Motif.Eight.Arith.Pack.Stored

namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack (rowL)
open Arith.Pack (nf_eq V6 Quad Root1 Rel strictV_eq cellAt runs rootsOf prefixes preTests kid promRow stopRow
  PackLaws Env MarkLaw LineData LineBlocks)
open Arith.Pack.Stored (Row useN useP useD useQ rowOk row_facts fitsV label_states darkC)
open Checker.Direct.Cuts (nodes)
noncomputable section
set_option maxRecDepth 8192

/-! ## 1. Forced numbers -/

theorem withRow_eq (V : V6) (k : Row → Bool) : withRow V k = k ⟨cellsV 0 V,cellsV 1 V⟩ := by
  obtain ⟨a,b,c,d,e,f⟩ := V
  unfold withRow
  rw [strictV_eq]
  simp only [sealV,sealCell_eq]
  rfl

theorem sealF_eq (u : Forest) (k : Forest → Bool) : sealF u k = k u := by
  induction u generalizing k with
  | nil => rfl
  | node c f hc hf => rw [sealF,hc,hf]

theorem small_flag {c : C20} (h : smallC c = true) : c.ok = true := by
  simp only [smallC,Bool.and_eq_true] at h
  exact h.1.1

theorem fits_self {c : C20} (h : smallC c = true) : Arith.Pack.fits c c = true := by
  simp only [Arith.Pack.fits,small_flag h,le_refl,decide_true,Bool.and_self]

/-- A computed row fits itself if its value and slope cells all pass `smallC`. -/
theorem row_self {V : V6} (h : (smallV (cellsV 0 V) && smallV (cellsV 1 V)) = true) :
    rowOk V ⟨cellsV 0 V,cellsV 1 V⟩ = true := by
  obtain ⟨a,b,c,d,e,f⟩ := V
  simp only [smallV,Bool.and_eq_true] at h
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,b₁,b₂,b₃,b₄,b₅,b₆⟩ := h
  unfold rowOk
  rw [strictV_eq]
  simp only [fitsV,Bool.and_eq_true]
  exact ⟨⟨fits_self a₁,fits_self a₂,fits_self a₃,fits_self a₄,fits_self a₅,fits_self a₆⟩,
    fits_self b₁,fits_self b₂,fits_self b₃,fits_self b₄,fits_self b₅,fits_self b₆⟩

theorem row_bounds {V : V6} {A : ℝ → Six} (h : VecRel (Rel 2 2 actual.marker) V (Arith.Det.lift A))
    (g : (smallV (cellsV 0 V) && smallV (cellsV 1 V)) = true) :
    ∀ k < 12, Bound (at12 ⟨cellsV 0 V,cellsV 1 V⟩ k) (num12 (fun y ↦ Eight.pack (A y)) k) :=
  row_twelve (row_facts h (row_self g))

/-- An accepted row has all its flags. -/
theorem part_small {a b : ℤ} {x : Row} {A R T : ℕ} {k : ℕ → ℕ → ℕ → Bool} (ok : addPart a b x A R T k = true) :
    (smallV x.v && smallV x.s) = true := by
  unfold addPart at ok
  split at ok
  · exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1
  exact absurd ok Bool.false_ne_true

/-! ## 2. One label -/

/-- The rows of the slope half as real functions. -/
def promAt (j : ℕ × Forest) : ℕ → ℝ := num12 (rowLine 0 j.1 j.2)
def stopAt (j : ℕ × Forest) : ℕ → ℝ := num12 (eventSource false j.2 j.1)

/-- The depths of one label, for rows that enclose the actual ones. -/
theorem states_sound {E : Env} {u : Forest} {a : Root1} {l : List Root1} {pre : List (Option Quad)} {Ps : List Quad}
    {w₀ w₁ w₂ : ℕ → ℕ} {toll adj : ℕ × Forest → ℝ}
    (rows : ∀ d < 5, ∀ q, E.nils[d]? = some q → ∀ s t, runs E useD q (a :: l) [] = s :: t →
      VecRel (Rel 2 2 actual.marker) (stopRow E a l q s t d) (Arith.Det.lift fun y ↦ (rowL (some d) u y).K) ∧
      VecRel (Rel 2 2 actual.marker) (promRow E useQ a l pre Ps d q s t) (Arith.Det.lift fun y ↦ rowSix 0 (axisLine y) d u))
    (ht : ∀ d < 5, toll (d,u) = Real.log (((Int.ofNat (w₀ d) : ℤ):ℝ)/((Int.ofNat (w₁ d) : ℤ):ℝ)))
    (ha : ∀ d < 5, adj (d,u) = Real.log (((Int.ofNat (w₂ d) : ℤ):ℝ)/((Int.ofNat (w₀ d) : ℤ):ℝ)))
    {ds : List ℕ} (lt : ∀ d ∈ ds, d < 5) {L : List (ℕ × Forest)} {A R T B Q U : ℕ}
    (h : Both toll adj promAt stopAt L A R T B Q U) {k : Next}
    (ok : addStates E a l pre Ps w₀ w₁ w₂ ds k A R T B Q U = true) :
    ∃ A R T B Q U, k A R T B Q U = true ∧ Both toll adj promAt stopAt (L++ds.map fun d ↦ (d,u)) A R T B Q U := by
  induction ds generalizing L A R T B Q U with
  | nil => exact ⟨A,R,T,B,Q,U,ok,by simpa using h⟩
  | cons d ds ih =>
    have hd := lt d List.mem_cons_self
    unfold addStates at ok
    split at ok
    · exact absurd ok Bool.false_ne_true
    rename_i q en
    split at ok
    · exact absurd ok Bool.false_ne_true
    rename_i s t er
    simp only [nf_eq,withRow_eq] at ok
    obtain ⟨v,w⟩ := rows d hd q en s t er
    obtain ⟨A₁,R₁,T₁,ok,h₁⟩ := part_sound (row_bounds w (part_small ok)) h.prom ok
    obtain ⟨B₁,Q₁,U₁,ok,h₂⟩ := part_sound (row_bounds v (part_small ok)) h.stop ok
    have n : (L++[(d,u)]).length = L.length+1 := by simp
    have s (g : ℕ × Forest → ℝ) : ((L++[(d,u)]).map g).sum = (L.map g).sum+g (d,u) := by simp
    have both : Both toll adj promAt stopAt (L++[(d,u)]) A₁ R₁ T₁ B₁ Q₁ U₁ := by
      refine ⟨?_,?_⟩
      · rw [n]
        simp only [s,ht d hd]
        exact h₁
      rw [n]
      simp only [s,ha d hd]
      exact h₂
    obtain ⟨A,R,T,B,Q,U,ok,z⟩ := ih (fun d hd ↦ lt d (List.mem_cons_of_mem _ hd)) both ok
    refine ⟨A,R,T,B,Q,U,ok,?_⟩
    rw [List.append_assoc] at z
    exact z

theorem label_sums (P : PackLaws) {E : Env} (D : LineData E) (G : LineBlocks E) (M : MarkLaw E 18)
    {u : Forest} (le : nodes u ≤ 18) {w₀ w₁ w₂ : ℕ → ℕ} {toll adj : ℕ × Forest → ℝ}
    (ht : ∀ d < 5, toll (d,u) = Real.log (((Int.ofNat (w₀ d) : ℤ):ℝ)/((Int.ofNat (w₁ d) : ℤ):ℝ)))
    (ha : ∀ d < 5, adj (d,u) = Real.log (((Int.ofNat (w₂ d) : ℤ):ℝ)/((Int.ofNat (w₀ d) : ℤ):ℝ)))
    {L : List (ℕ × Forest)} {A R T B Q U : ℕ} (h : Both toll adj promAt stopAt L A R T B Q U) {k : Next}
    (ok : addLabel E u w₀ w₁ w₂ k A R T B Q U = true) :
    ∃ A R T B Q U, k A R T B Q U = true ∧
      Both toll adj promAt stopAt (L++(List.range 5).map fun d ↦ (d,u)) A R T B Q U := by
  unfold addLabel at ok
  split at ok
  · exact absurd ok Bool.false_ne_true
  rename_i a l e
  split at ok
  rename_i st Ps sg mk o
  exact states_sound (fun d hd q en s t er ↦ label_states P D G M le e o hd en er) ht ha (by decide) h ok

/-! ## 3. A list of positions -/

/-- An entry with a label and nothing else. It only names the rows. -/
def bareEntry (u : Forest) : Entry := ⟨u,⟨darkC,[],darkC,[],[]⟩,[]⟩

theorem places_sums (P : PackLaws) {E : Env} (D : LineData E) (G : LineBlocks E) (M : MarkLaw E 18)
    {lab : ℕ → Forest} {rate : Bool → ℕ → ℕ → ℕ} {up : ℕ → ℕ} {toll adj : ℕ × Forest → ℝ}
    {I : List ℕ} (le : ∀ i ∈ I, nodes (lab i) ≤ 18)
    (ht : ∀ i ∈ I, ∀ d < 5, toll (d,lab i) =
      Real.log (((Int.ofNat (rate true i d) : ℤ):ℝ)/((Int.ofNat (rate true (up i) d) : ℤ):ℝ)))
    (ha : ∀ i ∈ I, ∀ d < 5, adj (d,lab i) =
      Real.log (((Int.ofNat (rate false i d) : ℤ):ℝ)/((Int.ofNat (rate true i d) : ℤ):ℝ)))
    {L : List (ℕ × Forest)} {A R T B Q U : ℕ} (h : Both toll adj promAt stopAt L A R T B Q U) {k : Next}
    (ok : addPlaces E lab rate up I k A R T B Q U = true) :
    ∃ A R T B Q U, k A R T B Q U = true ∧
      Both toll adj promAt stopAt (L++rowsOf (I.map fun i ↦ bareEntry (lab i))) A R T B Q U := by
  induction I generalizing L A R T B Q U with
  | nil => exact ⟨A,R,T,B,Q,U,ok,by simpa [rowsOf] using h⟩
  | cons i I ih =>
    unfold addPlaces at ok
    simp only [nf_eq,sealF_eq] at ok
    obtain ⟨A,R,T,B,Q,U,ok,z⟩ := label_sums P D G M (le i List.mem_cons_self) (ht i List.mem_cons_self)
      (ha i List.mem_cons_self) h ok
    obtain ⟨A,R,T,B,Q,U,ok,z⟩ := ih (fun i hi ↦ le i (List.mem_cons_of_mem _ hi))
      (fun i hi ↦ ht i (List.mem_cons_of_mem _ hi)) (fun i hi ↦ ha i (List.mem_cons_of_mem _ hi)) z ok
    refine ⟨A,R,T,B,Q,U,ok,?_⟩
    rw [List.append_assoc] at z
    exact z

/-- THE CHUNK. The positions `I` hold different labels of the menu with at most 18 vertices, and the rates read by position
are those of the table. One accepted Boolean gives enclosures for the twenty-five exact sums. -/
theorem places_facts (P : PackLaws) {E : Env} (D : LineData E) (G : LineBlocks E) (M : MarkLaw E 18)
    {m : Menu} {f : Frozen m} {t : Ticks} (hf : Binds f t) {lab : ℕ → Forest}
    {rate : Bool → ℕ → ℕ → ℕ} {up : ℕ → ℕ} {I : List ℕ} (listed : ∀ i ∈ I, lab i ∈ m.labels.erase .nil)
    (nd : (I.map lab).Nodup) (le : ∀ i ∈ I, nodes (lab i) ≤ 18)
    (own : ∀ i ∈ I, ∀ b, ∀ d < 5, t b (lab i) d = Int.ofNat (rate b i d))
    (parent : ∀ i ∈ I, ∀ d < 5, t true (promote (lab i)) d = Int.ofNat (rate true (up i) d)) {c : Wide}
    (ok : placesOk E lab rate up I c = true) : WideFacts f (Finset.range 5 ×ˢ (I.map lab).toFinset) c := by
  have lis (i) (hi : i ∈ I) (d) (hd : d < 5) : Listed f d (lab i) := ⟨Finset.mem_range.mpr hd,listed i hi⟩
  have start : Both (fun j ↦ (f.rates j.1).toll j.2) (fun j ↦ (f.rates j.1).adjust j.2) promAt stopAt [] 0 0 0 0 0 0 :=
    ⟨by simpa using Load.zero,by simpa using Load.zero⟩
  unfold placesOk at ok
  obtain ⟨A,R,T,B,Q,U,ok,h⟩ := places_sums P D G M le
    (fun i hi d hd ↦ by rw [← own i hi true d hd,← parent i hi d hd]; exact toll_log hf (lis i hi d hd))
    (fun i hi d hd ↦ by rw [← own i hi false d hd,← own i hi true d hd]; exact adjust_log hf (lis i hi d hd)) start ok
  rw [List.nil_append] at h
  obtain ⟨p,q⟩ := h
  rw [rows_length,List.length_map] at p q
  simp only [nf_eq,Bool.and_eq_true] at ok
  obtain ⟨a,b,s⟩ := ok
  have a := out_sound p a
  have b := out_sound q b
  have s := mass_sound p s
  have names : (I.map fun i ↦ bareEntry (lab i)).map Entry.u = I.map lab := by rw [List.map_map]; rfl
  have n : (rowsOf (I.map fun i ↦ bareEntry (lab i))).Nodup := rowsOf_nodup (by rw [names]; exact nd)
  have set : Finset.range 5 ×ˢ (I.map lab).toFinset = (rowsOf (I.map fun i ↦ bareEntry (lab i))).toFinset := by
    rw [rowsOf_finset,labelsOf,names]
  rw [set]
  refine ⟨fun k hk ↦ ?_,fun k hk ↦ ?_,?_⟩
  · rw [List.sum_toFinset _ n]
    exact a k hk
  · rw [List.sum_toFinset _ n]
    exact b k hk
  rw [List.sum_toFinset _ n]
  exact s

end
end Domino.Motif.Eight.Trajectory.SlopePage
