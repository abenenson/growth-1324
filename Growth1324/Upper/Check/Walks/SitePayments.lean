import Growth1324.Upper.Check.Walks.TableTree

namespace PaySite
open PayTab Sharded Contour ExactGap GlobalCheck

def accumS (q : Weights) (g : Site → ℤ) : ℕ → State → ℤ
  | 0, s => g (finish s)
  | k+1, s => (Q-num q s)*g (finish s)*Q^k + num q s * accumS q g k (advance s)

theorem accum_eq {n : ℕ} (e : Site ≃ Fin n) (q : Weights) (f : Fin n → ℤ) (k : ℕ) (s : State) :
    accum e q f k s = accumS q (f ∘ e) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [accum,accumS,ih]; rfl

variable (x : Input) (T : TreeCache x) (C : PayShare.Columns)

def phiS (s : Site) (j : Fin 26) : ℤ := ((x.data.features s)[j.val]?.getD 0 : ℤ) - 2^42

theorem phi_comp (j : Fin 26) :
    (fun i => (payBook x.data).φ i j) ∘ x.data.e = fun s => phiS x s j := by
  funext s
  change ((x.data.features (x.data.e.symm (x.data.e s)))[j.val]?.getD 0 : ℤ) - 2^42 = _
  rw [Equiv.symm_apply_apply]
  rfl

def psiS (i : Fin x.data.n) (j : Fin 26) : ℤ :=
  Q*Q^10 * phiS x (x.data.e.symm i) j -
    (Q-A)*accumS x.data.q (fun s => phiS x s j) 10 (Scan.init x.data.e i)

theorem psiS_eq : psiS x = PayPack.psiAt x.data.e x.data.q (payBook x.data) := by
  funext i j
  rw [PayPack.psiAt,accum_eq,phi_comp]
  rfl

def psi (i : Fin x.data.n) := PayWalk.psiFrom (signed x T) i (walkAt x T i)

theorem psi_eq : psi x T = PayWalk.psi x (cache x T) (table x T) := by
  funext i
  rw [PayWalk.psi,signed_eq,table,Vector.getElem_ofFn]
  rfl

def pre := PayShare.group C (signed x T) (psi x T)
def fallback := PayShare.multiply C (signed x T) (psi x T)
def direct := PayShare.group C (signed x T) (psiS x)

theorem pre_eq : pre x T C = PayShare.pre x (cache x T) (table x T) C := by
  rw [PayShare.pre,signed_eq,← psi_eq]
  rfl

theorem fallback_eq : fallback x T C = pre x T C := (PayShare.fallback _ _ _).symm

theorem direct_eq (h : Ready x T) (hw : Five x (walkOK x T)) :
    direct x T C = pre x T C := by
  have eq := PayWalk.psi_eq x (cache x T) (table x T) (receipts x T h) ((walk_iff x T).mp hw)
  rw [direct,pre,psi_eq,eq,psiS_eq]

structure Paid (x : Input) (T : TreeCache x) (C : PayShare.Columns) : Prop where
  walks : Five x (walkOK x T)
  columns : pre x T C = true
  base : Complete x PayShard.foundation 5
  codes : ∀ i, PayShare.code x C i = true
/-- The site payment checks are equivalent to the shared payment checks on the cache and walk table of `T`. -/
theorem paid_iff : Paid x T C ↔ PayShare.Payment x (cache x T) (table x T) C := by
  constructor
  · exact fun h => ⟨(walk_iff x T).mp h.walks,(pre_eq x T C).symm.trans h.columns,h.base,h.codes⟩
  exact fun h => ⟨(walk_iff x T).mpr h.walks,(pre_eq x T C).trans h.columns,h.base,h.codes⟩

theorem scalar_iff (h : Ready x T) : Paid x T C ↔ Five x (walkOK x T) ∧ pre x T C = true ∧
    (∀ i, PayShare.roomAt x C i = true) ∧
    PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  rw [paid_iff,PayShare.scalar_iff _ _ _ _ (receipts x T h),walk_iff,pre_eq]

end PaySite
