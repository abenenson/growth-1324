import Growth1324.Shared.Radius
import Growth1324.Upper.Check.Production.Join.PacketTables
import Growth1324.Upper.Check.Packet.PacketBound

/-! # Section 3.1, the data of the upper bound and the conditions (U1), (U2) and (U3) -/

namespace PaperUpper
noncomputable section

def pkt : GlobalCheck.Packet := (PacketJoin.input (PacketJoin.real RealTables.Y)).data
def α : ℚ := 424128020 / 2^30
def x : ℚ := 1000 / 11999
def y : ℚ := x / (α * (1 - α))
def b : Scan.Bias := ExactGap.bias pkt.q
def wt : Contour.Stack → ℚ := GlobalCheck.g pkt
def H : Graph.Word → ℚ := PayCheck.heightQ (GlobalCheck.payBook pkt)
def D : Contour.Word → Fin pkt.n → ℝ :=
  RootBinding.D pkt.d (PayCheck.outputQ (GlobalCheck.payBook pkt))
def X : Contour.Word → Fin pkt.n → ℝ :=
  RootBinding.label (PayCheck.tagQ (GlobalCheck.payBook pkt))

def U1 : Prop :=
  (∀ s : Contour.State, 0 ≤ b.q s ∧ b.q s < 3/4 ∧ 0 < wt s.val) ∧
  (∀ w ∈ Graph.codes, 0 < H w) ∧ wt [] = 1 ∧ H [] = 1 ∧
  (∀ i, D [] i = 1) ∧ (∀ i, 1 ≤ X [] i)

def U2 : Prop :=
  (∀ s : Contour.State, s.val ≠ [] →
    wt (Contour.C s.val) ≤ (1 - b.q s) * wt s.val) ∧
  (∀ s : Contour.State, Contour.size (Contour.suffix s.val) ≤ 9 →
    y * Charge.val H (Contour.O s.val) * wt (Contour.O s.val) ≤
      b.q s * Charge.val H s.val * wt s.val) ∧
  (∀ s : Contour.State, Contour.size (Contour.suffix s.val) = 10 →
    y * H (RootBinding.bits ((Contour.suffix s.val).tail ++ [true])) *
      Charge.val H (Contour.O s.val) * wt (Contour.O s.val) ≤
      Charge.c b * b.q s * Charge.val H s.val * wt s.val)

def U3 : Prop :=
  RootStep.ShortBlock pkt.e b D α ∧
  RootStep.LongBlock pkt.e b D X α ∧
  RootStep.PrefixPay (RootBinding.height H) D X ∧
  RootStep.FreePay (RootBinding.height H) pkt.e b D α

def V (H : Graph.Word → ℚ) : StanleyWilf.Forest → ℝ :=
  RootStep.price (RootBinding.rate (RootBinding.height H))
def f (α : ℚ) (H : Graph.Word → ℚ) (F : StanleyWilf.Forest) : ℝ := V H F / (α : ℝ) ^ RootCut.vertices F
abbrev Output := {G : StanleyWilf.Forest // G ≠ .nil}
def A (F G : StanleyWilf.Forest) : ℕ := Charge.multiplicity F.mirror G.mirror
def summand (α x : ℚ) (H : Graph.Word → ℚ) (F : StanleyWilf.Forest) (G : Output) : ℝ :=
  (x : ℝ) ^ RootCut.vertices G.val * (A F G.val : ℝ) * f α H G.val

end
end PaperUpper
