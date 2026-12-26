module

public import Growth1324.Lower.Analytic.Slope.Sum.Pages.FromChunks

/-! # Chunks and pages add up to the fourteen cells

The twenty-five cells of disjoint sets of rows add exactly. The twelve sums of the
stopped rows are contracted once, after the last addition, so the products with the fixed factors round once. -/
@[expose] public section
namespace Domino.Motif.Eight.Trajectory.SlopePage
open Forest Station Spatial Arith
open Arith.Pack.Stored (Rec Row RecFacts)
noncomputable section

/-! ## 1. Addition -/

section Add
variable {ι : Type}

def rowSum (I : Finset ι) (r : ι → Row) : Row :=
  ⟨⟨collect I fun i ↦ (r i).v.empty,collect I fun i ↦ (r i).v.single,collect I fun i ↦ (r i).v.val,
      collect I fun i ↦ (r i).v.l,collect I fun i ↦ (r i).v.tree,collect I fun i ↦ (r i).v.ll⟩,
    ⟨collect I fun i ↦ (r i).s.empty,collect I fun i ↦ (r i).s.single,collect I fun i ↦ (r i).s.val,
      collect I fun i ↦ (r i).s.l,collect I fun i ↦ (r i).s.tree,collect I fun i ↦ (r i).s.ll⟩⟩

theorem at_rowSum (I : Finset ι) (r : ι → Row) : ∀ k < 12, at12 (rowSum I r) k = collect I fun i ↦ at12 (r i) k := by
  intro k hk
  interval_cases k <;> rfl

def wideSum (I : Finset ι) (c : ι → Wide) : Wide :=
  ⟨rowSum I fun i ↦ (c i).prom,rowSum I fun i ↦ (c i).stop,collect I fun i ↦ (c i).mass⟩

variable {m : Menu} {f : Frozen m}

theorem WideFacts.total {rows : Finset (ℕ × Forest)} {I : Finset ι} {R : ι → Finset (ℕ × Forest)} {c : ι → Wide}
    (v : Pages rows I R) (h : ∀ i ∈ I, WideFacts f (R i) (c i)) : WideFacts f rows (wideSum I c) := by
  have s (g : ℕ × Forest → ℝ) : ∑ j ∈ rows, g j = ∑ i ∈ I, ∑ j ∈ R i, g j := by
    rw [v.cover]
    exact Finset.sum_biUnion v.apart
  refine ⟨fun k hk ↦ ?_,fun k hk ↦ ?_,?_⟩
  · rw [s,show at12 (wideSum I c).prom k = _ from at_rowSum I _ k hk]
    exact collectBound fun i hi ↦ (h i hi).prom k hk
  · rw [s,show at12 (wideSum I c).stop k = _ from at_rowSum I _ k hk]
    exact collectBound fun i hi ↦ (h i hi).stop k hk
  rw [s]
  exact collectBound fun i hi ↦ (h i hi).mass

/-- Two parts of a page. -/
def rowAdd (x y : Row) : Row :=
  ⟨⟨x.v.empty+y.v.empty,x.v.single+y.v.single,x.v.val+y.v.val,x.v.l+y.v.l,x.v.tree+y.v.tree,x.v.ll+y.v.ll⟩,
    ⟨x.s.empty+y.s.empty,x.s.single+y.s.single,x.s.val+y.s.val,x.s.l+y.s.l,x.s.tree+y.s.tree,x.s.ll+y.s.ll⟩⟩

theorem at_rowAdd (x y : Row) : ∀ k < 12, at12 (rowAdd x y) k = at12 x k+at12 y k := by
  intro k hk
  interval_cases k <;> rfl

def wideAdd (a b : Wide) : Wide := ⟨rowAdd a.prom b.prom,rowAdd a.stop b.stop,a.mass+b.mass⟩

theorem WideFacts.join {R S : Finset (ℕ × Forest)} {a b : Wide} (h : WideFacts f R a) (k : WideFacts f S b)
    (d : Disjoint R S) : WideFacts f (R ∪ S) (wideAdd a b) := by
  refine ⟨fun i hi ↦ ?_,fun i hi ↦ ?_,?_⟩
  · rw [Finset.sum_union d,show at12 (wideAdd a b).prom i = _ from at_rowAdd _ _ i hi]
    exact (h.prom i hi).add (k.prom i hi)
  · rw [Finset.sum_union d,show at12 (wideAdd a b).stop i = _ from at_rowAdd _ _ i hi]
    exact (h.stop i hi).add (k.stop i hi)
  rw [Finset.sum_union d]
  exact h.mass.add k.mass
end Add

/-! ## 2. The fourteen cells -/

/-- The six factors of a value and the six factors of a slope in `contract6 seenFactors`. -/
def factV : Fin 6 → C20 := ![
  ⟨25876004487709525022,25876004491603531612,true⟩,
  ⟨7182982296679090754,7182982297740932816,true⟩,
  ⟨586380278080655421053,586380278168489815864,true⟩,
  ⟨62293649342133355859,62293649351162537677,true⟩,
  ⟨39552215103257324810,39552215108766017719,true⟩,
  ⟨21643745013319898727,21643745016399665179,true⟩]
def factS : Fin 6 → C20 := ![
  ⟨6048450058965019495,6048450058965019510,true⟩,
  ⟨1702829632978451643,1702829632978451650,true⟩,
  ⟨170936928313922255107,170936928313922255170,true⟩,
  ⟨15557114938021217608,15557114938021217627,true⟩,
  ⟨9698695660446238069,9698695660446238080,true⟩,
  ⟨5422287620625395865,5422287620625395874,true⟩]

theorem fact_read : ∀ i, SeenJoin.seenFactors.marker i+rescaleSpeed 8*SeenJoin.seenFactors.vertical i = factV i ∧
    SeenJoin.seenFactors.val i = factS i := by decide +kernel

/-- The cells of a row as terms. -/
def termsR (x : Row) : Terms 8 := ⟨slot x.v,slot x.s⟩

/-- The contraction of the stopped sums, with the fixed factors as literals. -/
def shutRow (x : Row) : C20 := addSix fun i ↦ factV i*slot x.v i+factS i*slot x.s i

theorem shut_eq (x : Row) : shutRow x = contract6 SeenJoin.seenFactors (termsR x) := by
  unfold shutRow contract6
  exact congrArg addSix (funext fun i ↦ by rw [(fact_read i).1,(fact_read i).2]; rfl)

/-- Twenty-five cells give fourteen. -/
def closeWide (c : Wide) : Cells := literal (slot c.prom.v) (slot c.prom.s) (shutRow c.stop) c.mass

variable {m : Menu} {f : Frozen m}

theorem WideFacts.close {R : Finset (ℕ × Forest)} {c : Wide} (h : WideFacts f R c) (sub : R ⊆ seenRows m) :
    SumFacts f R (closeWide c) := by
  have nz (j) (hj : j ∈ R) : j.2 ≠ .nil := (Finset.mem_erase.mp (Finset.mem_product.mp (sub hj)).2).1
  have diff (j) (hj : j ∈ R) : DifferentiableAt ℝ (eventSource false j.2 j.1) actual.marker :=
    eventDiffDirect false (nz j hj) j.1
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | val i =>
    fin_cases i
    exacts [h.prom 0 (by norm_num),h.prom 1 (by norm_num),h.prom 2 (by norm_num),h.prom 3 (by norm_num),
      h.prom 4 (by norm_num),h.prom 5 (by norm_num)]
  | slope i =>
    fin_cases i
    exacts [h.prom 6 (by norm_num),h.prom 7 (by norm_num),h.prom 8 (by norm_num),h.prom 9 (by norm_num),
      h.prom 10 (by norm_num),h.prom 11 (by norm_num)]
  | mass => exact h.mass
  | stopped =>
    let G : ℝ → Packed := fun r ↦ ∑ j ∈ R, (f.rates j.1).adjust j.2 • eventSource false j.2 j.1 r
    have e (i : Fin 6) : feed G i = fun r ↦ ∑ j ∈ R, (f.rates j.1).adjust j.2*feed (eventSource false j.2 j.1) i r :=
      funext fun r ↦ coord_sum _ _ _ i
    have k (i : Fin 6) : deriv (feed G i) actual.marker =
        ∑ j ∈ R, (f.rates j.1).adjust j.2*deriv (feed (eventSource false j.2 j.1) i) actual.marker := by
      rw [e]
      exact HasDerivAt.deriv (HasDerivAt.fun_sum fun j hj ↦
        (coordDiff (diff j hj) i).hasDerivAt.const_mul ((f.rates j.1).adjust j.2))
    have t : TermFacts (termsR c.stop) G := by
      refine ⟨fun i ↦ ?_,fun i ↦ ?_⟩
      · rw [e]
        fin_cases i
        exacts [h.stop 0 (by norm_num),h.stop 1 (by norm_num),h.stop 2 (by norm_num),h.stop 3 (by norm_num),
          h.stop 4 (by norm_num),h.stop 5 (by norm_num)]
      rw [k]
      fin_cases i
      exacts [h.stop 6 (by norm_num),h.stop 7 (by norm_num),h.stop 8 (by norm_num),h.stop 9 (by norm_num),
        h.stop 10 (by norm_num),h.stop 11 (by norm_num)]
    have d : DifferentiableAt ℝ G actual.marker :=
      DifferentiableAt.fun_sum fun j hj ↦ (diff j hj).fun_const_smul _
    have b := contractBound completedFactors t d
    rw [← shut_eq] at b
    have s := SeenJoin.slope_weighted (I := R) (c := fun j ↦ (f.rates j.1).adjust j.2)
      (A := fun j ↦ eventSource false j.2 j.1) diff
    rw [show (fun r ↦ responseMap (axisLine r,G r)) = fun r ↦ responseMap (axisLine r,
      ∑ j ∈ R, (f.rates j.1).adjust j.2 • eventSource false j.2 j.1 r) from rfl,s] at b
    exact b

end
end Domino.Motif.Eight.Trajectory.SlopePage

/-! ## 3. The slope half from chunks -/

namespace Domino.Motif.Bind
open Finset Forest Eight Eight.Arith Eight.Trajectory Eight.Trajectory.SlopePage Eight.Spatial
open Eight.Arith.Pack.Stored (RecFacts)
noncomputable section

variable {m : Menu} {P : LawPacket m} {ι : Type} {I : Finset ι} {E : ι → List Entry} {c : ι → Wide}
  {line head : Terms 8}

/-- THE SLOPE HALF FROM CHUNKS OF STORED ROWS. The chunks list every label of the menu except the empty one, once. Each
chunk has distinct keys, the rates of the table, sound records and one accepted Boolean. The last premise is one Boolean
over the published cells. -/
theorem rising_of_chunks (cover : Pages (m.labels.erase .nil) I fun k ↦ labelsOf (E k))
    (keys : ∀ k ∈ I, keysOk (E k) = true) (rates : ∀ k ∈ I, ratesOk P.rates.rate (E k) = true)
    (recs : ∀ k ∈ I, ∀ e ∈ E k, RecFacts e.u e.r) (sums : ∀ k ∈ I, chunkOk (E k) (c k) = true)
    (lineFacts : TermFacts line gammaLine) (headFacts : TermFacts head (tickHead P.rates.rate))
    (accepted : passes (tested (totalBox (wideSum I c).mass) (closeWide (wideSum I c)) line head) = true) :
    Join.Rising P.law := by
  have listed (k) (hk : k ∈ I) (e) (he : e ∈ E k) : e.u ∈ m.labels.erase .nil := by
    rw [cover.cover]
    exact mem_biUnion.mpr ⟨k,hk,List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,he,rfl⟩)⟩
  have w := WideFacts.total (labelPages cover) fun k hk ↦
    chunk_facts P.binds (listed k hk) (keys k hk) (rates k hk) (recs k hk) (sums k hk)
  exact rising_of_total (w.close (Finset.Subset.refl _)) lineFacts headFacts accepted

end
end Domino.Motif.Bind
