import Tests.Paper.ExactSurvival
import Tests.Paper.TreeSurvival
import Tests.Paper.UpperCriterion
import Growth1324.Upper.Check.Production.Join.PacketChecks
import Growth1324.Upper.Check.Production.Fields.WindowRows
import Growth1324.Upper.Check.Production.Fields.ExtraField
import Growth1324.Upper.Check.Payments.Ranges.RangesField
import Growth1324.Upper.Check.Production.Fields.CodeTables
import Growth1324.Upper.Check.Payments.Codes.RunsField
import Growth1324.Upper.Check.Keys.Production.Fields.OnePacket
import Growth1324.Upper.Check.Production.Fields.PaymentColumns
import Growth1324.Upper.Data.Facts.Rows.Files.Table

/-! # Section 3.6, Proposition 13, the data of the upper bound

Integer row, price and contour checks
give the three printed premises before the upper criterion is applied. -/

namespace PaperUpper
namespace Verification

open GlobalCheck

private structure Readings (s : Packet) : Prop where
  contour : Charge.Tests (ExactGap.bias s.q) (PayCheck.heightQ (payBook s)) (g s) ExactGap.y
  payment : RootBinding.Payments s.e (ExactGap.bias s.q) ExactGap.alpha s.d
    (PayCheck.outputQ (payBook s)) (PayCheck.tagQ (payBook s)) (PayCheck.heightQ (payBook s))
  short : RootStep.ShortBlock s.e (ExactGap.bias s.q)
    (RootBinding.D s.d (PayCheck.outputQ (payBook s))) ExactGap.alpha
  long : RootStep.LongBlock s.e (ExactGap.bias s.q)
    (RootBinding.D s.d (PayCheck.outputQ (payBook s)))
    (RootBinding.label (PayCheck.tagQ (payBook s))) ExactGap.alpha

/- Only prices at graph codes are used in the contour. Positivity
there permits the passage from signed to natural numerators. -/
private theorem contour_rows (z : Sharded.Input) {d : ContourParts.Directory} {cc : ℕ}
    {ns : List ℕ} (path : ContourParts.PacketReceipts z d cc ns)
    (pay : PayCheck.check z.data.e z.data.q z.data.d (payBook z.data) = true) :
    Charge.Tests (ExactGap.bias z.data.q) (PayCheck.heightQ (payBook z.data))
      (g z.data) ExactGap.y := by
  have read := ContourParts.contour z path
  have aligned := ContourParts.common z path
  unfold Assembly.commonOK at aligned
  have biasEq := (ContourBinding.common read _ (Bool.and_eq_true_iff.mp aligned).1).1
  have rows := ContourBinding.original_prices (B := raw z.data) (P := prices z.data) read
  have priceEq {w : Graph.Word} (hw : w ∈ Graph.codes) :
      PayCheck.heightQ (payBook z.data) w = ContourBinding.price (prices z.data) w := by
    have code := PayCheck.all_codes z.data.e z.data.q z.data.d (payBook z.data) pay hw
    unfold PayCheck.codeOK at code
    have pos : 0 < z.data.h w := of_decide_eq_true (Bool.and_eq_true_iff.mp code).1
    have cast : (prices z.data w : ℤ) = z.data.h w := Int.toNat_of_nonneg pos.le
    change (z.data.h w : ℚ) / (ExactGap.U : ℚ) =
      (prices z.data w : ℚ) / ContourBinding.U
    rw [← cast, Int.cast_natCast]
    norm_num [ExactGap.U, ContourBinding.U]
  have here (s : Contour.State) :
      Charge.val (PayCheck.heightQ (payBook z.data)) s.val =
        Charge.val (ContourBinding.price (prices z.data)) s.val :=
    priceEq (ContourBinding.current_member s)
  have opened (s : Contour.State) :
      Charge.val (PayCheck.heightQ (payBook z.data)) (Contour.O s.val) =
        Charge.val (ContourBinding.price (prices z.data)) (Contour.O s.val) :=
    here (Contour.advance s)
  rw [biasEq, ← GlobalCheck.sameY]
  refine ⟨rows.positive,rows.unit,rows.pos,rows.close,?_,?_⟩
  · intro s h
    rw [opened s,here s]
    exact rows.ordinary s h
  · intro s w h
    have due : ContourBinding.oldest s.val = some (RootBinding.bits w) := by
      rw [ContourBinding.oldest_eq,h,Option.map_some]
    rw [opened s,here s,priceEq (ContourBinding.oldest_member s due).1]
    exact rows.expiring s w h

/- The header and the individual row windows give the two block
inequalities. The code payments use the same cache and the same book. -/
private theorem interpret (p : Gauge.Packet) (k : Bool → BatchZ.TierK)
    (v : PayTab.TreeCache (Gauge.input p)) (c : PayShare.Columns)
    {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (h : GaugeMask.Evidence p k v c d cc cap ns) : Readings (Gauge.input p).data := by
  have work := ((GaugeMask.work_iff p k).mp h.work).2
  have hc := PayTab.receipts (Gauge.input p) v h.ready
  have hp := (PaySite.paid_iff (Gauge.input p) v c).mp h.paid
  have walks := (PayShare.bridge _ _ _ _ hc).mp hp
  have pass := ((PayWalk.pass_iff _ _ _ _ hc).mp walks).2
  have pay := (PayShard.paymentIff (Gauge.input p)).mp
    (PayPack.replace pass.1 pass.2.1 pass.2.2)
  have head : BasisHeader.Checked (Gauge.input p) v c (Gauge.tables p) (fun _ => 40) :=
    ⟨h.fixed,h.sites,h.packed,fun t => decide_eq_true (Gauge.shift p t (work.sides t)),h.extra⟩
  have once := ((BasisHeader.checked_iff _ _ _ _ _ h.paid.columns (Gauge.binds p)).mp head).2
  have tiers := (PayBranch.tiers_iff (Gauge.bundle p) v (d := d) (cap := cap)).mp
    ⟨once,h.ranges,h.chains⟩
  have tier := (Unified.tiers (Gauge.packet p) _ h.path h.pos hc).mp tiers
  obtain ⟨blocks,dest,labels⟩ := Unified.restore (Gauge.packet p) tier work
  have coeff := (Sharded.coefficient_iff (Gauge.input p)).mp ⟨tier,blocks,dest,labels⟩
  have graph := (Sharded.graph_iff (Gauge.input p)).mp
    ⟨h.keys,(PayShard.seedIff (Gauge.input p)).mp h.seed,h.masks⟩
  let z := Gauge.input p
  obtain ⟨copies,localRows⟩ := Coefficient.localRows z.data.e z.data.q (payBook z.data)
    z.data.d z.data.p z.data.u (book z.data) z.data.tree z.data.tiers z.data.rows
    z.policy z.expansion z.transfer coeff
  have both := RootBinding.blocks z.data.e (ExactGap.bias z.data.q)
    ExactGap.constants.1 ExactGap.constants.2.1.le graph copies localRows
  exact ⟨contour_rows z h.path pay,
    PayCheck.payments z.data.e z.data.q z.data.d (payBook z.data) pay,both.1,both.2⟩

section Data

open PacketJoin
open RealTables (Y)
open Growth1324.Upper.Check.Rows.Windows
open Growth1324.Upper.Data.RowWindows.Facts

/- Read the individual files in order. The last window has 156 rows.
Use the serving and arithmetic facts for the very same record files. -/
private theorem decoded_rows :
    ∀ i, i < 392348 → Decode.rowOK (real Y).files i = true := by
  have thru16 : FirstWindows 16 :=
    FirstWindows.nil |>.add Part000.facts |>.add Part001.facts |>.add Part002.facts |>.add Part003.facts
      |>.add Part004.facts |>.add Part005.facts |>.add Part006.facts |>.add Part007.facts
      |>.add Part008.facts |>.add Part009.facts |>.add Part010.facts |>.add Part011.facts
      |>.add Part012.facts |>.add Part013.facts |>.add Part014.facts |>.add Part015.facts
  have thru32 : FirstWindows 32 :=
    thru16 |>.add Part016.facts |>.add Part017.facts |>.add Part018.facts |>.add Part019.facts
      |>.add Part020.facts |>.add Part021.facts |>.add Part022.facts |>.add Part023.facts
      |>.add Part024.facts |>.add Part025.facts |>.add Part026.facts |>.add Part027.facts
      |>.add Part028.facts |>.add Part029.facts |>.add Part030.facts |>.add Part031.facts
  have thru48 : FirstWindows 48 :=
    thru32 |>.add Part032.facts |>.add Part033.facts |>.add Part034.facts |>.add Part035.facts
      |>.add Part036.facts |>.add Part037.facts |>.add Part038.facts |>.add Part039.facts
      |>.add Part040.facts |>.add Part041.facts |>.add Part042.facts |>.add Part043.facts
      |>.add Part044.facts |>.add Part045.facts |>.add Part046.facts |>.add Part047.facts
  have thru64 : FirstWindows 64 :=
    thru48 |>.add Part048.facts |>.add Part049.facts |>.add Part050.facts |>.add Part051.facts
      |>.add Part052.facts |>.add Part053.facts |>.add Part054.facts |>.add Part055.facts
      |>.add Part056.facts |>.add Part057.facts |>.add Part058.facts |>.add Part059.facts
      |>.add Part060.facts |>.add Part061.facts |>.add Part062.facts |>.add Part063.facts
  have thru80 : FirstWindows 80 :=
    thru64 |>.add Part064.facts |>.add Part065.facts |>.add Part066.facts |>.add Part067.facts
      |>.add Part068.facts |>.add Part069.facts |>.add Part070.facts |>.add Part071.facts
      |>.add Part072.facts |>.add Part073.facts |>.add Part074.facts |>.add Part075.facts
      |>.add Part076.facts |>.add Part077.facts |>.add Part078.facts |>.add Part079.facts
  have thru96 : FirstWindows 96 :=
    thru80 |>.add Part080.facts |>.add Part081.facts |>.add Part082.facts |>.add Part083.facts
      |>.add Part084.facts |>.add Part085.facts |>.add Part086.facts |>.add Part087.facts
      |>.add Part088.facts |>.add Part089.facts |>.add Part090.facts |>.add Part091.facts
      |>.add Part092.facts |>.add Part093.facts |>.add Part094.facts |>.add Part095.facts
  have thru112 : FirstWindows 112 :=
    thru96 |>.add Part096.facts |>.add Part097.facts |>.add Part098.facts |>.add Part099.facts
      |>.add Part100.facts |>.add Part101.facts |>.add Part102.facts |>.add Part103.facts
      |>.add Part104.facts |>.add Part105.facts |>.add Part106.facts |>.add Part107.facts
      |>.add Part108.facts |>.add Part109.facts |>.add Part110.facts |>.add Part111.facts
  have thru128 : FirstWindows 128 :=
    thru112 |>.add Part112.facts |>.add Part113.facts |>.add Part114.facts |>.add Part115.facts
      |>.add Part116.facts |>.add Part117.facts |>.add Part118.facts |>.add Part119.facts
      |>.add Part120.facts |>.add Part121.facts |>.add Part122.facts |>.add Part123.facts
      |>.add Part124.facts |>.add Part125.facts |>.add Part126.facts |>.add Part127.facts
  have thru144 : FirstWindows 144 :=
    thru128 |>.add Part128.facts |>.add Part129.facts |>.add Part130.facts |>.add Part131.facts
      |>.add Part132.facts |>.add Part133.facts |>.add Part134.facts |>.add Part135.facts
      |>.add Part136.facts |>.add Part137.facts |>.add Part138.facts |>.add Part139.facts
      |>.add Part140.facts |>.add Part141.facts |>.add Part142.facts |>.add Part143.facts
  have thru160 : FirstWindows 160 :=
    thru144 |>.add Part144.facts |>.add Part145.facts |>.add Part146.facts |>.add Part147.facts
      |>.add Part148.facts |>.add Part149.facts |>.add Part150.facts |>.add Part151.facts
      |>.add Part152.facts |>.add Part153.facts |>.add Part154.facts |>.add Part155.facts
      |>.add Part156.facts |>.add Part157.facts |>.add Part158.facts |>.add Part159.facts
  have thru176 : FirstWindows 176 :=
    thru160 |>.add Part160.facts |>.add Part161.facts |>.add Part162.facts |>.add Part163.facts
      |>.add Part164.facts |>.add Part165.facts |>.add Part166.facts |>.add Part167.facts
      |>.add Part168.facts |>.add Part169.facts |>.add Part170.facts |>.add Part171.facts
      |>.add Part172.facts |>.add Part173.facts |>.add Part174.facts |>.add Part175.facts
  have thru192 : FirstWindows 192 :=
    thru176 |>.add Part176.facts |>.add Part177.facts |>.add Part178.facts |>.add Part179.facts
      |>.add Part180.facts |>.add Part181.facts |>.add Part182.facts |>.add Part183.facts
      |>.add Part184.facts |>.add Part185.facts |>.add Part186.facts |>.add Part187.facts
      |>.add Part188.facts |>.add Part189.facts |>.add Part190.facts |>.add Part191.facts
  have thru208 : FirstWindows 208 :=
    thru192 |>.add Part192.facts |>.add Part193.facts |>.add Part194.facts |>.add Part195.facts
      |>.add Part196.facts |>.add Part197.facts |>.add Part198.facts |>.add Part199.facts
      |>.add Part200.facts |>.add Part201.facts |>.add Part202.facts |>.add Part203.facts
      |>.add Part204.facts |>.add Part205.facts |>.add Part206.facts |>.add Part207.facts
  have thru224 : FirstWindows 224 :=
    thru208 |>.add Part208.facts |>.add Part209.facts |>.add Part210.facts |>.add Part211.facts
      |>.add Part212.facts |>.add Part213.facts |>.add Part214.facts |>.add Part215.facts
      |>.add Part216.facts |>.add Part217.facts |>.add Part218.facts |>.add Part219.facts
      |>.add Part220.facts |>.add Part221.facts |>.add Part222.facts |>.add Part223.facts
  have thru240 : FirstWindows 240 :=
    thru224 |>.add Part224.facts |>.add Part225.facts |>.add Part226.facts |>.add Part227.facts
      |>.add Part228.facts |>.add Part229.facts |>.add Part230.facts |>.add Part231.facts
      |>.add Part232.facts |>.add Part233.facts |>.add Part234.facts |>.add Part235.facts
      |>.add Part236.facts |>.add Part237.facts |>.add Part238.facts |>.add Part239.facts
  have thru256 : FirstWindows 256 :=
    thru240 |>.add Part240.facts |>.add Part241.facts |>.add Part242.facts |>.add Part243.facts
      |>.add Part244.facts |>.add Part245.facts |>.add Part246.facts |>.add Part247.facts
      |>.add Part248.facts |>.add Part249.facts |>.add Part250.facts |>.add Part251.facts
      |>.add Part252.facts |>.add Part253.facts |>.add Part254.facts |>.add Part255.facts
  have thru272 : FirstWindows 272 :=
    thru256 |>.add Part256.facts |>.add Part257.facts |>.add Part258.facts |>.add Part259.facts
      |>.add Part260.facts |>.add Part261.facts |>.add Part262.facts |>.add Part263.facts
      |>.add Part264.facts |>.add Part265.facts |>.add Part266.facts |>.add Part267.facts
      |>.add Part268.facts |>.add Part269.facts |>.add Part270.facts |>.add Part271.facts
  have thru288 : FirstWindows 288 :=
    thru272 |>.add Part272.facts |>.add Part273.facts |>.add Part274.facts |>.add Part275.facts
      |>.add Part276.facts |>.add Part277.facts |>.add Part278.facts |>.add Part279.facts
      |>.add Part280.facts |>.add Part281.facts |>.add Part282.facts |>.add Part283.facts
      |>.add Part284.facts |>.add Part285.facts |>.add Part286.facts |>.add Part287.facts
  have thru304 : FirstWindows 304 :=
    thru288 |>.add Part288.facts |>.add Part289.facts |>.add Part290.facts |>.add Part291.facts
      |>.add Part292.facts |>.add Part293.facts |>.add Part294.facts |>.add Part295.facts
      |>.add Part296.facts |>.add Part297.facts |>.add Part298.facts |>.add Part299.facts
      |>.add Part300.facts |>.add Part301.facts |>.add Part302.facts |>.add Part303.facts
  have thru320 : FirstWindows 320 :=
    thru304 |>.add Part304.facts |>.add Part305.facts |>.add Part306.facts |>.add Part307.facts
      |>.add Part308.facts |>.add Part309.facts |>.add Part310.facts |>.add Part311.facts
      |>.add Part312.facts |>.add Part313.facts |>.add Part314.facts |>.add Part315.facts
      |>.add Part316.facts |>.add Part317.facts |>.add Part318.facts |>.add Part319.facts
  have thru336 : FirstWindows 336 :=
    thru320 |>.add Part320.facts |>.add Part321.facts |>.add Part322.facts |>.add Part323.facts
      |>.add Part324.facts |>.add Part325.facts |>.add Part326.facts |>.add Part327.facts
      |>.add Part328.facts |>.add Part329.facts |>.add Part330.facts |>.add Part331.facts
      |>.add Part332.facts |>.add Part333.facts |>.add Part334.facts |>.add Part335.facts
  have thru352 : FirstWindows 352 :=
    thru336 |>.add Part336.facts |>.add Part337.facts |>.add Part338.facts |>.add Part339.facts
      |>.add Part340.facts |>.add Part341.facts |>.add Part342.facts |>.add Part343.facts
      |>.add Part344.facts |>.add Part345.facts |>.add Part346.facts |>.add Part347.facts
      |>.add Part348.facts |>.add Part349.facts |>.add Part350.facts |>.add Part351.facts
  have thru368 : FirstWindows 368 :=
    thru352 |>.add Part352.facts |>.add Part353.facts |>.add Part354.facts |>.add Part355.facts
      |>.add Part356.facts |>.add Part357.facts |>.add Part358.facts |>.add Part359.facts
      |>.add Part360.facts |>.add Part361.facts |>.add Part362.facts |>.add Part363.facts
      |>.add Part364.facts |>.add Part365.facts |>.add Part366.facts |>.add Part367.facts
  have thru384 : FirstWindows 384 :=
    thru368 |>.add Part368.facts |>.add Part369.facts |>.add Part370.facts |>.add Part371.facts
      |>.add Part372.facts |>.add Part373.facts |>.add Part374.facts |>.add Part375.facts
      |>.add Part376.facts |>.add Part377.facts |>.add Part378.facts |>.add Part379.facts
      |>.add Part380.facts |>.add Part381.facts |>.add Part382.facts |>.add Part383.facts
  rw [RealTables.windows_files]
  exact rows_of_windows thru384

private theorem walks_at (j : Fin 5) :
    Sharded.window (PayTab.walkOK (PacketJoin.input (real Y)) (cache (real Y))) j.val = true :=
  RealTables.walks_blocks RealTables.supplied (by have := j.isLt; omega)
    (PaySites.five (p := PaySites.Blocks (PaySites.walkBlock PaySites.bank))
      PaySites.walk0 PaySites.walk1 PaySites.walk2 PaySites.walk3 PaySites.walk4 j.val j.isLt)

private theorem column_reads :
    PaySite.pre (PacketJoin.input (real Y)) (cache (real Y)) (real Y).columns = true :=
  FeatureColumns.real_pre RealTables.columns_eq PacketColumns.gaps

private theorem tier_chains (t : Bool) :
    TierWalk.Chain (PacketJoin.input (real Y)) t (bank (real Y)).dir.size (real Y).cap 0
      (TierWalk.startStack (PacketJoin.input (real Y)) t) := by
  have size : 0 < (real Y).cap := by
    rw [RealTables.form]
    exact RealPacket.pos (RealPacket.whole Y)
  apply PacketJoin.chain (real_wide Y) (real_kits Y) size t (RealPacket.cuts (RealPacket.whole Y) t)
  · rw [RealTables.form]
    exact RealPacket.first (RealPacket.whole Y) t
  · rw [RealTables.form]
    exact RealPacket.last (RealPacket.whole Y) t
  · rw [RealTables.form]
    exact RealPacket.step Y t

private theorem records_present : Stored (real Y) :=
  Stored.of_rows (Nat.le_refl _) decoded_rows

private theorem raw_tables : RawJoin.Raw (bank (real Y)) := by
  have cells := PacketFields.cells RealTables.cell_inputs
  refine {
    path := ?_
    pos := ?_
    ready := raw_ready cells
    fixed := ⟨PacketFields.header RealTables.head_inputs,copy_zeros (real Y)⟩
    sites := PacketFields.sites Y
    packed := RealTables.packed cells column_reads RealTables.thin_sizes
    extra := RealTables.extra_from_inputs RealTables.walk_at walks_at
    seed := PriceKey.seed_checked PriceKey.common_placed
    keys := PriceKey.keys_checked PriceKey.common_placed
    masks := raw_masks records_present
    work := ⟨SharedRead.real_sides Y,
      Bool.and_eq_true_iff.mpr ⟨SharedRead.real_copy Y,decide_eq_true fun _ => le_rfl⟩,
      fun _ => decide_eq_true rfl,
      SharedRead.real_destinations Y (RealTables.copy_files RealTables.real_files),
      SharedRead.real_labels Y (RealTables.label_files RealTables.real_files)⟩ }
  · rw [RealTables.form]
    exact RealPacket.path (RealPacket.whole Y)
  · rw [RealTables.form]
    exact RealPacket.pos (RealPacket.whole Y)

private theorem measured : Readings pkt := by
  have pin := pins (real_wide Y) records_present
  have rawData := raw_tables
  have windows : GaugeMask.Windows (packet (real Y)) (record (real Y)) :=
    Decode.windows (PacketJoin.rest (real Y)) (record (real Y))
      (fun i => graph_word (real Y) i.val) (pin.masks rawData.masks)
      (BatchZ.served_joint pin.graph.agree) (pin.records rawData.work.records)
      (fun t => (pin.sides t).trans (rawData.work.sides t))
      (fun i => decoded_rows i.val i.isLt)
  have paidRows := PacketJoin.paid walks_at column_reads (PaySites.base_field RealTables.label_row)
    (PayCodes.runs_real RealTables.codes_placed RealTables.price_tree)
  have later : RawJoin.Later (packet (real Y)) (bank (real Y)) :=
    ⟨paidRows,RealTables.full,tier_chains,windows.valid⟩
  exact interpret (packet (real Y)) (record (real Y)) (cache (real Y)) (real Y).columns
    (RawJoin.evidence_of_raw pin rawData later)

end Data

private theorem cap (q : ExactGap.Weights) (s : Contour.State) :
    (ExactGap.bias q).q s < 3/4 := by
  change (ExactGap.num q s : ℚ) / (ExactGap.Q : ℚ) < 3/4
  rw [div_lt_iff₀ ExactGap.posQ]
  have lt : (ExactGap.num q s : ℚ) < 805306368 := by
    unfold ExactGap.num
    exact_mod_cast (q s).isLt
  exact lt.trans_eq (by norm_num [ExactGap.Q])

private theorem no_expiry (s : Contour.Stack) (h : Contour.size (Contour.suffix s) ≤ 9) :
    Charge.expire s = none := by
  cases e : s.getLast? with
  | none => simp [Charge.expire,e]
  | some w =>
    have eq : Contour.suffix s = true :: w := by simp [Contour.suffix,e]
    rw [eq] at h
    have small : Contour.size w ≠ 9 := by
      simp [Contour.size] at h ⊢
      omega
    simp [Charge.expire,e,small]

private theorem expiry (s : Contour.Stack) (h : Contour.size (Contour.suffix s) = 10) :
    Charge.expire s = some ((Contour.suffix s).tail ++ [true]) := by
  cases e : s.getLast? with
  | none => simp [Contour.suffix,e,Contour.size] at h
  | some w =>
    have eq : Contour.suffix s = true :: w := by simp [Contour.suffix,e]
    rw [eq] at h ⊢
    have nine : Contour.size w = 9 := by
      simp [Contour.size] at h ⊢
      omega
    simp [Charge.expire,e,nine]

private theorem conditions (r : Readings pkt) : U1 ∧ U2 ∧ U3 := by
  have rate : ExactGap.alpha = α := PaymentClient.rates.1
  have stepSize : ExactGap.y = y := by
    simpa only [y,x,rate] using PaymentClient.rates.2.1
  have pay := r.payment
  have test := r.contour
  rw [stepSize] at test
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun s => ⟨b.lo s,cap pkt.q s,test.pos s⟩,pay.pos,test.unit,pay.unit,?_,?_⟩
    · exact RootBinding.empty pkt.d (PayCheck.outputQ (payBook pkt))
    · intro i
      rw [X,RootBinding.bang]
      exact_mod_cast pay.bang i
  · exact ⟨test.close,fun s h => test.ordinary s (no_expiry s.val h),
      fun s h => test.expiring s _ (expiry s.val h)⟩
  · unfold U3
    rw [← rate]
    exact ⟨r.short,r.long,RootBinding.prefixPayment pkt.e b pay,
      RootBinding.freePayment pkt.e b ExactGap.constants.1 ExactGap.constants.2.1.le pay⟩

end Verification

/-- The tabulated data satisfy all three conditions of the upper criterion. -/
theorem proposition13 : U1 ∧ U2 ∧ U3 ∧ Domino.stanleyWilf1324 ≤ 11999/1000 := by
  obtain ⟨h₁,h₂,h₃⟩ := Verification.conditions Verification.measured
  refine ⟨h₁,h₂,h₃,?_⟩
  have bound := (proposition4 h₁ h₂ h₃).2.2
  exact bound.trans_eq (by norm_num [x])

/-- (2), (eq:sandwich), for the data of the paper and without a hypothesis. For every plane forest F,
α^|F| (1 + (T_x f)(F)) ≤ S_F(7,∅) ≤ V(F), and the sum (T_x f)(F) converges. The first pair of
inequalities is for the record in {0,…,7}, and the second pair is for the exact rule of survival,
where the sum for the probability converges too. -/
theorem eq_sandwich_data (F : StanleyWilf.Forest) :
    Summable (summand α x H F) ∧ Summable (fun es : Partition.Run F ↦ exactTerm es) ∧
      ((α : ℝ)^RootCut.vertices F * (1 + ∑' G : Output, summand α x H F G) ≤
          ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) ∧
        ReturnLaw.survive pkt.e b α F 7 (pkt.e Contour.start) ≤ V H F) ∧
      (α : ℝ)^RootCut.vertices F * (1 + ∑' G : Output, summand α x H F G) ≤ exactSurvival F ∧
      exactSurvival F ≤ V H F := by
  obtain ⟨h₁,h₂,h₃,_⟩ := proposition13
  obtain ⟨sm,record⟩ := eq_sandwich h₁ h₂ h₃ F
  obtain ⟨_,converges,exact_rule⟩ := eq_sandwich_exact h₁ h₂ h₃ F
  exact ⟨sm,converges,record,exact_rule⟩

/-- info: 'PaperUpper.proposition13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms proposition13
/-- info: 'PaperUpper.eq_sandwich_data' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_sandwich_data

end PaperUpper
