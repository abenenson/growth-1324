import Growth1324.Upper.Check.Payments.Labels.PrefixRow

open GlobalCheck Graph.Binding Sharded
namespace PayShard

variable (x : Input)

def foundation := window (PayCheck.base (payBook x.data))
def headers := window fun i => scalar x.data.d (payBook x.data) (code i)
def starts := window fun i => seedAt x.data.d x.data.p (code i)
def sites (i : Fin 23714) (x : Input) :=
  tile x.data.e x.data.q x.data.d (payBook x.data) (code i)

def PaymentPass :=
  Complete x foundation (pieces x.data.n) ∧ Complete x headers 6 ∧
    ∀ i : Fin 23714, i.val ≠ 0 → Complete x (sites i) (pieces x.data.n)

theorem emptyIndex (i : Fin 23714) : code i = [] ↔ i.val = 0 := by
  have h (j : Fin 23714) (e : code j = []) : j.val = 0 := by
    have eq := (decode j).2
    rw [e] at eq
    exact eq.symm
  refine ⟨h i,fun e => ?_⟩
  obtain ⟨j,hj⟩ := (exactCodes []).mp PayCheck.empty_code
  exact (show i = j from Fin.ext (e.trans (h j hj).symm)).symm ▸ hj

theorem baseIff : Complete x foundation (pieces x.data.n) ↔
    PayCheck.every (PayCheck.base (payBook x.data)) = true := by
  exact Iff.trans ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩ (siteWindows _)

theorem six (p : Fin 23714 → Bool) :
    (∀ j, j < 6 → window p j = true) ↔ ∀ i, p i = true := by
  exact (windows_iff 6 p (fun j => by unfold Mask.start; omega)).trans PayCheck.all_sites

theorem seedIff : Complete x starts 6 ↔ Mask.seeds x.data.d x.data.p = true := by
  rw [Mask.seeds,allCodes]
  have eq (i : Fin 23714) := seedEq x.data.d x.data.p (PayShard.decode i).1
  simp only [← eq]
  exact Iff.trans ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩ (six _)

theorem headerIff : Complete x headers 6 ↔
    ∀ i, scalar x.data.d (payBook x.data) (code i) = true := by
  exact Iff.trans ⟨fun h j hj => (h j hj).success,fun h j hj => ⟨h j hj⟩⟩ (six _)

def perCode (i : Fin 23714) :=
  PayCheck.codeOK x.data.e x.data.q x.data.d (payBook x.data) (code i) = true

theorem perCodeIff (i : Fin 23714) : perCode x i ↔
    scalar x.data.d (payBook x.data) (code i) = true ∧
      (i.val ≠ 0 → Complete x (sites i) (pieces x.data.n)) := by
  rw [perCode,codeIff _ _ _ _ (PayShard.decode i).1,ne_eq,emptyIndex]
  exact and_congr_right fun _ =>
    ⟨fun h ne j hj => ⟨h ne j hj⟩,fun h ne j hj => (h ne j hj).success⟩
/-- Completing the payment windows is equivalent to passing the payment check. -/
theorem paymentIff : PaymentPass x ↔
    PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  rw [PaymentPass,baseIff,headerIff,PayCheck.check,Bool.and_eq_true,allCodes]
  apply and_congr_right
  intro _
  constructor
  · exact fun h i => (perCodeIff x i).mpr ⟨h.1 i,h.2 i⟩
  intro h
  exact ⟨fun i => ((perCodeIff x i).mp (h i)).1,fun i => ((perCodeIff x i).mp (h i)).2⟩

/-- Plug in any per-code checker once its local implication is proved. -/
theorem replaceRows (test : Input → Fin 23714 → Bool)
    (sound : ∀ i, test x i = true → perCode x i)
    (base : Complete x foundation (pieces x.data.n))
    (ok : Complete x (fun y => window (test y)) 6) : PaymentPass x := by
  have all := (six (test x)).mp fun j hj => (ok j hj).success
  have rows := fun i => (perCodeIff x i).mp (sound i (all i))
  exact ⟨base,(headerIff x).mpr fun i => (rows i).1,fun i => (rows i).2⟩

def ContourPass := ContourBinding.accept (book x.data) x.data.tree = true
/-- The guard check combines payment and contour checks, six seed windows and the tier guards. -/
theorem guardsIff : guards x = true ↔
    ((PaymentPass x ∧ ContourPass x) ∧ Complete x starts 6) ∧ tierGuards x = true := by
  simp only [guards,Bool.and_eq_true,paymentIff,seedIff,ContourPass]

open StanleyWilf Filter Topology
/-- Given payment, seed, contour, tier and window evidence, obtain `Bound 12` and a limit at most `11999/1000`. -/
theorem fromReceipts (payments : PaymentPass x) (seeds : Complete x starts 6)
    (contour : ContourPass x) (tiers : tierGuards x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  exact Sharded.fromReceipts x ((guardsIff x).mpr ⟨⟨⟨payments,contour⟩,seeds⟩,tiers⟩)
    keys masks rows copies tags

end PayShard
