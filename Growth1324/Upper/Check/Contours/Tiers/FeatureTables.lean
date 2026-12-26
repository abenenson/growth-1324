import Growth1324.Upper.Check.Contours.Tiers.ContourTiers

/-! Exact-sized arrays, checked one window at a time. The physical lane is
outermost, followed by the reserve and the active feature index. -/
namespace Hoist
open Sharded GlobalCheck Assembly Folded.Order.Arithmetic

variable {n : ℕ} (D : Tier n)

abbrev Features (n : ℕ) := Vector ℕ (n * 26)

def feature (v : Features n) (i : Fin n) (j : Fin 26) :=
  v.get (finProdFinEquiv (i,j))

abbrev count := D.m * (8 * D.k)

def slots : (Lane D.r D.k × Col D.k) ≃ Fin (count D) :=
  (D.idx.symm.prodCongr finProdFinEquiv).trans finProdFinEquiv

structure Matrix (D : Tier n) where
  weight : Vector ℤ (count D)
  rounded : Vector (ℤ × ℤ) (count D)

structure Cache (x : Input) where
  values : Features x.data.n
  matrices : (t : Bool) → Matrix (x.data.tiers t)

variable (M : Matrix D)

def weights (k : Lane D.r D.k) (q : Col D.k) :=
  M.weight.get (slots D (k,q))

def entry (k : Lane D.r D.k) (q : Col D.k) :=
  M.rounded.get (slots D (k,q))

def original := weightedTable D.H D.Z D.dual D.z back8

def pair (C : Table (Lane D.r D.k) (Col D.k)) (k : Lane D.r D.k) (q : Col D.k) :=
  let z := cross D.A C q k
  (Packed.rd (30+D.z) .nearest z,
    Packed.rd (30+D.z) .nearest (2^10 * (424128020 * C k q) - z))

def cell (pos : Fin (count D)) : Bool :=
  let (k,q) := (slots D).symm pos
  decide (M.weight.get pos = original D k q ∧ M.rounded.get pos = pair D (weights D M) k q)

def Exact : Prop :=
  weights D M = original D ∧ ∀ k q, entry D M k q =
    (closeCoeff D.A (original D) (30+D.z) q k, directCoeff D.A (original D) (30+D.z) q k)

theorem cells_iff : (∀ pos, cell D M pos = true) ↔ Exact D M := by
  constructor
  · intro h
    have eq (k : Lane D.r D.k) (q : Col D.k) :
        weights D M k q = original D k q ∧ entry D M k q = pair D (weights D M) k q := by
      have pass := h (slots D (k,q))
      simp only [cell,Equiv.symm_apply_apply] at pass
      exact of_decide_eq_true pass
    have w : weights D M = original D := funext fun k => funext fun q => (eq k q).1
    refine ⟨w,fun k q => ?_⟩
    rw [(eq k q).2,w]
    rfl
  intro h pos
  obtain ⟨⟨k,q⟩,rfl⟩ := (slots D).surjective pos
  simp only [cell,Equiv.symm_apply_apply,decide_eq_true_eq,h.1]
  exact ⟨congrFun (congrFun h.1 k) q,h.2 k q⟩

variable (x : Input) (c : Cache x)

def source := literal x.data.e (Function.Embedding.refl _) (book x.data)

def site (p : Fin (x.data.n * 26)) : Bool :=
  let (i,j) := finProdFinEquiv.symm p
  decide (c.values.get p = source x i j)

theorem sites_iff : (∀ pos, site x c pos = true) ↔ feature c.values = source x := by
  constructor
  · intro h
    funext i j
    have pass := h (finProdFinEquiv (i,j))
    simp only [site,Equiv.symm_apply_apply] at pass
    exact of_decide_eq_true pass
  intro h p
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective p
  simp only [site,Equiv.symm_apply_apply,decide_eq_true_eq]
  exact congrFun (congrFun h i) j

/-- None selects the shared site table. Some t selects the paired tier checks. -/
def size : Option Bool → ℕ
  | none => x.data.n * 26
  | some t => count (x.data.tiers t)

def test : (tag : Option Bool) → Fin (size x tag) → Bool
  | none => site x c
  | some t => cell (x.data.tiers t) (c.matrices t)

structure Ticket (x : Input) (c : Cache x) (tag : Option Bool) (j : ℕ) : Prop where
  success : window (test x c tag) j = true

def Receipts : Prop :=
  ∀ tag j, Graph.Binding.Mask.start j < size x tag → Ticket x c tag j

theorem covered : Receipts x c ↔ ∀ tag p, test x c tag p = true := by
  constructor
  · intro h tag p
    have b := (ownership (j := p.val / 4096)).mpr ⟨p.isLt,rfl⟩
    have ok := h tag _ (lt_of_le_of_lt b.1 p.isLt)
    exact ((window_iff _).mp ok.success).2 p rfl
  exact fun h tag j b => ⟨(window_iff _).mpr ⟨b,fun p _ => h tag p⟩⟩

theorem receipts_iff : Receipts x c ↔ feature c.values = source x ∧
    ∀ t, Exact (x.data.tiers t) (c.matrices t) := by
  rw [covered]
  constructor
  · exact fun h => ⟨(sites_iff x c).mp (h none),fun t => (cells_iff _ _).mp (h (some t))⟩
  rintro ⟨s,m⟩ tag
  cases tag
  · exact (sites_iff x c).mpr s
  exact (cells_iff _ _).mpr (m _)

theorem selected (h : Receipts x c) (t : Bool) (i : Fin x.data.n) :
    (fun j => feature c.values i ((x.data.tiers t).pick j)) =
      literal x.data.e (x.data.tiers t).pick (book x.data) i := by
  rw [((receipts_iff x c).mp h).1]
  rfl

end Hoist
