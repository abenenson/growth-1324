module

public import Growth1324.Lower.MaskedJoins.Synthesis

@[expose] public section

/-! # The first-cut equations

`FirstCut` lists the equations, and `ReadingMap.firstCut` proves them for every vector in the domain. `Paths` shows
that a path is the stream of exactly one list, and `PathSum` turns a sum over all lists into a sum over paths. The lower
bound uses `Data.alternative` of `MaskedJoins.Bound`. -/

namespace Growth1324.Lower.MaskedJoins
open TreeGaps BlockRenewal Automaton
open scoped ENNReal Classical
noncomputable section
variable {B : Library} [Finite (Index B)] {p : ℝ}

/-- Positive first-cut equations, at one vector and one price.
`properCuts` sums the positive prefix lengths. Its terms are identified
by `before`, `after` and `ordinary`. Zero is the empty Y suffix.
All weights are finite on the domain of `ReadingMap.firstCut`. -/
structure FirstCut (L : ReadingMap B) (hp : PriceOK (1-p)) (v : Values B) : Prop where
  paths : ∀ w : List (Token B), Path (.pre []) w ↔ ∃! J, w = stream J
  weighted : ∀ f : Series B, total v f = vol (Path (.pre [])) (fun w : List (Token B) =>
    pay (toll v) w * f (w.filterMap Prod.snd))
  finite : L.states.Finite
  start : [] ∈ L.states
  closed : ∀ {D S T}, S ∈ L.states → T ∉ L.states → L.transition v D S T = 0
  count : ∀ I e f S, act (L.matrixC v I e) f S =
    ∑' d : Choices I e, act (L.transition v d.2.val) f S
  promoteRoot : ∀ a A H, L.P v (1-p) (a::A) H =
    L.R v (1-p) (a::A) H + L.R v (1-p) (promote (a::A)) H
  active : ∀ a A H S, L.R v (1-p) (a::A) H S = ENNReal.ofReal (1-p) *
    (act (L.transition v []) (L.R v (1-p) (a::A) H + L.R v (1-p) (promote (a::A)) H) S +
      L.properCuts v (1-p) (a::A) H S)
  before : ∀ (A H : Forest) i, i < A.length → L.term v (1-p) A H i =
    act (L.matrixC v (A.take i) (A.take i).length) (L.P v (1-p) (A.drop i) H)
  after : ∀ A H, A ≠ [] → ∀ j, L.term v (1-p) A H (A.length+j) =
    act (L.matrixC v (A ++ H.take j) A.length) (L.V v (1-p) (H.drop j))
  ordinary : ∀ (F : Forest) (i : Fin F.length), L.term v (1-p) [] F (i.val+1) =
    act (L.matrixC v (F.take (i.val+1)) 1) (L.V v (1-p) (F.drop (i.val+1)))
  mask : ∀ H, L.V v (1-p) H [] = if H = [] then 1 else 0
  inside : ∀ H S, S ≠ [] → L.V v (1-p) H S = L.z v (1-p) H S
  finish : ∀ S, S ≠ [] → L.V v (1-p) [] S = act (L.transition v []) (L.V v (1-p) []) S
  initial : ∀ A H S, L.z v (1-p) (node A::H) S = ENNReal.ofReal (1-p)⁻¹ *
    L.R v (1-p) A H S + (act (L.transition v []) (L.V v (1-p) (node A::H)) S +
      L.properCuts v (1-p) [] (node A::H) S)
  eliminate : ∀ A H, L.Y v (1-p) A H [] =
    (if A = [] then 1 else ENNReal.ofReal (1 - discount (1-p) v)⁻¹) *
      ∑' i : Index B, nn v i * total v (L.peel (1-p) A H (L.forest i.val))
  bounded : ∀ A H S, L.R v (1-p) A H S ≠ ∞ ∧ L.P v (1-p) A H S ≠ ∞ ∧ L.z v (1-p) H S ≠ ∞
  record : ∀ i, L.num hp v i = (1-p)^i.val.length * (L.z v (1-p) (L.forest i.val) []).toReal
  exactSum : ∀ i, 0 ≤ L.num hp v i ∧ ENNReal.ofReal (L.num hp v i) = BlockRenewal.C L.test p v i
  trailing : ∀ i, L.alpha hp v i = L.num hp v i * (1 - U v)⁻¹

theorem ReadingMap.firstCut (L : ReadingMap B) (hp : PriceOK (1-p)) {v : Values B}
    (hv : Inside v) : FirstCut L hp v where
  paths := factorization
  weighted := total_paths v
  finite := L.states_finite
  start := L.origin
  closed := L.closed v
  count := L.c_action v
  promoteRoot := L.p_active v hp.1
  active := L.r_equation v hp.1
  before := L.before v
  after := L.after v hp.1
  ordinary := L.ordinary v hp.1
  mask := L.v_origin v
  inside := L.v_inside v
  finish := L.v_empty v hp.1
  initial := L.z_equation v hp.1
  eliminate A H := by
    rw [ReadingMap.Y,L.eliminate_zero hp.1,L.return_factor hp.1.le hp.2 hv.1 hv.2]
  bounded := L.finite_columns v hp hv
  record := L.real_record v hp hv
  exactSum := L.both_directions hp hv
  trailing _ := rfl

end
end Growth1324.Lower.MaskedJoins
