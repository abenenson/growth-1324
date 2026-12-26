import Growth1324.Upper.Check.Contours.Cursor.Chunks
import Growth1324.Upper.Check.Packet.WindowBound

/-! Join exact, packet-indexed cursor boundaries without invoking any whole-tree check. -/
namespace ContourParts
open GlobalCheck Sharded Folded.Order StanleyWilf Filter Topology

structure Ticket (x : Input) (d : Directory) (cap i n : ℕ) (k out : Cursor) : Prop where
  result : chunk (book x.data) d cap i n k = some out

inductive Batch (x : Input) (d : Directory) (cap : ℕ) : ℕ → Cursor → List ℕ → Prop where
  | finish : Batch x d cap d.size [] []
  | join {i n k out ns} : Ticket x d cap i n k out → Batch x d cap (i+n) out ns →
      Batch x d cap i k (n :: ns)

structure PacketReceipts (x : Input) (d : Directory) (cap : ℕ) (ns : List ℕ) : Prop where
  base : header (book x.data) d = true
  batch : Batch x d cap 0 (beginTree x.data.tree) ns

variable {d : Directory} {cap i n : ℕ} {k out : Cursor} {ns : List ℕ}
variable (x : Input)

theorem batch_iff :
    Batch x d cap i k ns ↔ Chain (book x.data) d cap i k ns := by
  constructor
  · intro h
    induction h with
    | finish => exact .done
    | join a _ ih => exact .link ⟨a.result⟩ ih
  intro h
  induction h with
  | done => exact .finish
  | link a _ ih => exact .join ⟨a.verified⟩ ih

theorem packet_iff :
    PacketReceipts x d cap ns ↔ Receipts (book x.data) x.data.tree d cap ns := by
  exact ⟨fun r => ⟨r.base,(batch_iff x).mp r.batch⟩,
    fun r => ⟨r.base,(batch_iff x).mpr r.chain⟩⟩

theorem packet_accept_iff (pos : 0 < cap) :
    (∃ ns d, PacketReceipts x d cap ns) ↔
      ContourBinding.accept (book x.data) x.data.tree = true := by
  simp only [packet_iff]
  exact receipts_iff _ _ pos

theorem contour (r : PacketReceipts x d cap ns) :
    ContourBinding.accept (book x.data) x.data.tree = true := by
  exact sound ((packet_iff x).mp r)

/-- The packet already specifies the weights and signed feature reads definitionally. -/
theorem common (r : PacketReceipts x d cap ns) :
    Assembly.commonOK x.data.e x.data.q (payBook x.data) (book x.data) x.data.tree = true := by
  have a := ContourBinding.accepted (contour x r)
  rw [Assembly.commonOK,Bool.and_eq_true,alignedBook,decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨⟨a.1,a.2.1,fun s _ => ?_⟩,fun _ _ => rfl⟩
  change (ExactGap.num x.data.q s : ℚ) / (ExactGap.Q : ℚ) =
    ((x.data.q s).val : ℚ) / 2^30
  norm_num [ExactGap.num,ExactGap.Q]

/-- The remaining tier guards exclude commonOK. -/
def tiersLeft : Bool :=
  let s := x.data
  Coefficient.shared (payBook s) s.tiers x.policy x.expansion &&
    Coefficient.factor (payBook s) (x.policy true) x.transfer &&
    decide (∀ t : Bool, Assembly.packedOK s.e (book s) s.tree (s.tiers t) = true ∧
      Assembly.extraOK s.e s.q (s.tiers t) = true)

theorem tiers_iff (r : PacketReceipts x d cap ns) :
    tierGuards x = true ↔ tiersLeft x = true := by
  simp only [tierGuards,tiersLeft,common x r,Bool.true_and]

theorem guards_iff (pos : 0 < cap) :
    guards x = true ↔
      PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true ∧
      (∃ ns d, PacketReceipts x d cap ns) ∧
      Graph.Binding.Mask.seeds x.data.d x.data.p = true ∧ tiersLeft x = true := by
  simp only [guards,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨pay,ok⟩,seed⟩,tier⟩
    obtain ⟨ns,d,r⟩ := (packet_accept_iff x pos).mpr ok
    exact ⟨pay,⟨ns,d,r⟩,seed,(tiers_iff x r).mp tier⟩
  rintro ⟨pay,⟨ns,d,r⟩,seed,tier⟩
  exact ⟨⟨⟨pay,contour x r⟩,seed⟩,(tiers_iff x r).mpr tier⟩

theorem endpoint (r : PacketReceipts x d cap ns)
    (pay : PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true)
    (seed : Graph.Binding.Mask.seeds x.data.d x.data.p = true) (tier : tiersLeft x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  have shared : guards x = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨pay,contour x r⟩,seed⟩,(tiers_iff x r).mpr tier⟩
  exact Sharded.fromReceipts x shared keys masks rows copies tags

end ContourParts
