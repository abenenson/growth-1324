import Growth1324.Upper.Check.Contours.Rows.ContourBound
import Growth1324.Upper.Check.Packet.BlockPacket

/-! One set of graph, contour and payment data. The tree literals are checked reads. -/
open Graph.Binding Graph.Binding.Mask
namespace GlobalCheck

structure Packet where
  n : ℕ
  e : Contour.Site ≃ Fin n
  q : ExactGap.Weights
  gauge : Contour.State → ℕ
  features : Contour.Site → List ℕ
  tree : Folded.Order.Tree
  h : Graph.Word → ℤ
  out : ℕ → ℕ → FreeRound.Vec
  label : ℕ → FreeRound.Vec
  tags : Graph.Word → List ℕ
  freeGauge : Graph.Word → ℤ
  free : FreeRound.MapF
  d : Tables
  p : Plan
  strict : Bool
  u : Assembly.CopiesInt
  tiers : Bool → Assembly.Tier n
  rows : (c : Fin 392348) → Assembly.Block (tiers (p.coarse c.val))

variable (s : Packet)

def raw : Folded.Order.Book :=
  ⟨fun i => (s.q i).val, s.gauge, fun _ => 0, fun _ => none, s.features⟩

def prices (w : Graph.Word) := (s.h w).toNat
def book := ContourBinding.withPrices (raw s) (prices s)
def g := ContourBinding.g (book s) s.tree

/-- Decode the same 26 fields with signed subtraction. -/
def payBook : PayCheck.Book s.n :=
  ⟨fun i j => (Folded.Order.Arithmetic.literal s.e (Function.Embedding.refl _)
    (book s) i j : ℤ) - 2^42, s.out, s.label, s.h, s.tags, s.freeGauge, s.free⟩

def localOK := Assembly.assemblyOK s.e s.q (payBook s) s.d s.p s.u (book s)
  s.tree s.tiers s.rows

/-- The signed check precedes the use of natural prices. The graph scan includes seeds. -/
def accept : Bool :=
  (PayCheck.check s.e s.q s.d (payBook s) && ContourBinding.accept (book s) s.tree) &&
    (Graph.Binding.Mask.verify s.d s.p s.strict && localOK s)

theorem sameY : ContourBinding.y = ExactGap.y := by
  norm_num [ContourBinding.y,ContourBinding.N,ContourBinding.D,ContourBinding.A,
    Packed.Q,ExactGap.y,ExactGap.alpha,ExactGap.A,ExactGap.Q]

theorem signedFeature (i : Fin s.n) (j : Fin 26) :
    (payBook s).φ i j = ((s.features (s.e.symm i))[j.val]?.getD 0 : ℤ) - 2^42 := by
  rfl

variable (ok : accept s = true)
include ok

theorem payment : PayCheck.check s.e s.q s.d (payBook s) = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem contour : ContourBinding.accept (book s) s.tree = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2

theorem graph : Graph.Binding.Mask.verify s.d s.p s.strict = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).1

theorem assembly : Assembly.assemblyOK s.e s.q (payBook s) s.d s.p s.u (book s)
    s.tree s.tiers s.rows = true := by
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2).2

theorem common : Assembly.commonOK s.e s.q (payBook s) (book s) s.tree = true := by
  have a := assembly s ok
  unfold Assembly.assemblyOK at a
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1).1

theorem sharedBias : ExactGap.bias s.q = ContourBinding.bias (contour s ok) := by
  have a := common s ok
  unfold Assembly.commonOK at a
  exact (ContourBinding.common (contour s ok) _ (Bool.and_eq_true_iff.mp a).1).1

theorem positive {w : Graph.Word} (hw : w ∈ Graph.codes) : 0 < s.h w := by
  have c := PayCheck.all_codes s.e s.q s.d (payBook s) (payment s ok) hw
  unfold PayCheck.codeOK at c
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp c).1

theorem exactPrice {w : Graph.Word} (hw : w ∈ Graph.codes) :
    ((book s).H w : ℤ) = s.h w ∧ (prices s w : ℤ) = s.h w := by
  change (ContourBinding.extend (prices s) w : ℤ) = s.h w ∧ _
  rw [ContourBinding.on_graph _ hw]
  have t := Int.toNat_of_nonneg (positive s ok hw).le
  exact ⟨t,t⟩

theorem pricesOK : ContourBinding.pricesOK (book s) = true := by
  rw [ContourBinding.pricesOK,decide_eq_true_eq]
  intro w hw
  have h : (0 : ℤ) < (book s).H w := (exactPrice s ok hw).1.symm ▸ positive s ok hw
  exact_mod_cast h

theorem price_eq {w : Graph.Word} (hw : w ∈ Graph.codes) :
    PayCheck.heightQ (payBook s) w = ContourBinding.price (prices s) w := by
  change (s.h w : ℚ) / (ExactGap.U : ℚ) = (prices s w : ℚ) / ContourBinding.U
  rw [← (exactPrice s ok hw).2, Int.cast_natCast]
  norm_num [ExactGap.U,ContourBinding.U]

/-- Transfer only the graph reads that occur in Tests. Outside the code set the
signed and natural tables need not agree. -/
theorem tests :
    Charge.Tests (ExactGap.bias s.q) (PayCheck.heightQ (payBook s)) (g s) ExactGap.y := by
  have a := ContourBinding.original_prices (B := raw s) (P := prices s) (contour s ok)
  rw [sharedBias s ok,← sameY]
  have atState (i : Contour.State) :
      Charge.val (PayCheck.heightQ (payBook s)) i.val =
      Charge.val (ContourBinding.price (prices s)) i.val :=
    price_eq s ok (ContourBinding.current_member i)
  have nextState (i : Contour.State) :
      Charge.val (PayCheck.heightQ (payBook s)) (Contour.O i.val) =
      Charge.val (ContourBinding.price (prices s)) (Contour.O i.val) :=
    atState (Contour.advance i)
  refine ⟨a.positive,a.unit,a.pos,a.close,?_,?_⟩
  · intro i e
    rw [nextState i,atState i]
    exact a.ordinary i e
  intro i w e
  have due : ContourBinding.oldest i.val = some (RootBinding.bits w) := by
    rw [ContourBinding.oldest_eq,e,Option.map_some]
  rw [nextState i,atState i,price_eq s ok (ContourBinding.oldest_member i due).1]
  exact a.expiring i w e

end GlobalCheck
