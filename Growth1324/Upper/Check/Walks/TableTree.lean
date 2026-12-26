import Growth1324.Upper.Check.Walks.SharedColumns

namespace PayTab

inductive Tab (α : Type) where
  | leaf : α → Tab α
  | node : Tab α → Tab α → Tab α

variable {α : Type}

def Tab.get (d : α) : Tab α → ℕ → ℕ → α
  | .leaf a, 0, i => if i = 0 then a else d
  | .node l r, h+1, i =>
    let k := 2^h
    if i < k then l.get d h i else r.get d h (i-k)
  | _, _, _ => d

def Tab.fill (f : ℕ → α) : ℕ → ℕ → Tab α
  | 0, a => .leaf (f a)
  | h+1, a => .node (fill f h a) (fill f h (a+2^h))
/-- Reading a tree filled from `a` returns `f (a+i)` for `i < 2^h` and the default `d` otherwise. -/
theorem Tab.read (d : α) (f : ℕ → α) (h a i : ℕ) :
    (Tab.fill f h a).get d h i = if i < 2^h then f (a+i) else d := by
  induction h generalizing a i with
  | zero => cases i <;> simp [Tab.fill,Tab.get]
  | succ h ih =>
    rw [Tab.fill,Tab.get,pow_succ]
    split
    · rw [ih,ite_eq_left (by omega),ite_eq_left (by omega)]
    · rw [ih]
      split
      · rw [ite_eq_left (by omega),Nat.add_assoc,Nat.add_sub_of_le (by omega)]
      · rw [ite_eq_right (by omega)]

def Tab.ofList (d : α) (h : ℕ) (xs : List α) := Tab.fill (fun i => xs.getD i d) h 0

theorem Tab.get_ofList (d : α) (h : ℕ) (xs : List α) (len : xs.length ≤ 2^h) (i : ℕ) :
    (Tab.ofList d h xs).get d h i = xs.getD i d := by
  rw [Tab.ofList,Tab.read,Nat.zero_add]
  split
  · rfl
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
  rfl

open Sharded GlobalCheck Assembly

structure Mat where
  weights : Tab ℤ
  rounded : Tab (ℤ × ℤ)

structure TreeCache (x : Input) where
  rows : Tab (List ℕ)
  mats : Bool → Mat
  walks : Tab (PayWalk.Walk x.data.n)

variable {n : ℕ} (D : Tier n) (M : Mat)

def depth := Nat.log2 (Hoist.count D) + 1
def weight (p : Fin (Hoist.count D)) := M.weights.get 0 (depth D) p.val
def rounded (p : Fin (Hoist.count D)) := M.rounded.get (0,0) (depth D) p.val

def matrix : Hoist.Matrix D := ⟨Vector.ofFn (weight D M),Vector.ofFn (rounded D M)⟩

theorem get_vec {k : ℕ} (f : Fin k → α) (p : Fin k) : (Vector.ofFn f).get p = f p := by
  change (Vector.ofFn f)[p.val] = _
  rw [Vector.getElem_ofFn]

def matOK (p : Fin (Hoist.count D)) :=
  let (k,q) := (Hoist.slots D).symm p
  decide (weight D M p = Hoist.original D k q ∧
    rounded D M p = Hoist.pair D (fun a b => weight D M (Hoist.slots D (a,b))) k q)

theorem mat_eq (p : Fin (Hoist.count D)) :
    matOK D M p = Hoist.cell D (matrix D M) p := by
  have w : Hoist.weights D (matrix D M) = fun a b => weight D M (Hoist.slots D (a,b)) := by
    funext a b
    exact get_vec _ _
  unfold Hoist.cell
  rw [w]
  simp only [matrix,get_vec,matOK]

variable (x : Input) (T : TreeCache x)

def rowAt (i : Fin x.data.n) := T.rows.get [] 15 i.val
def rowOK (i : Fin x.data.n) := decide (rowAt x T i = x.data.features (x.data.e.symm i))
def value (i : Fin x.data.n) (j : Fin 26) := (rowAt x T i)[j.val]?.getD 0
def signed (i : Fin x.data.n) (j : Fin 26) : ℤ := (value x T i j : ℤ) - 2^42

def cache : Hoist.Cache x :=
  ⟨Vector.ofFn (fun p => let (i,j) := finProdFinEquiv.symm p
                         value x T i j),fun t => matrix (x.data.tiers t) (T.mats t)⟩

theorem feature_eq : Hoist.feature (cache x T).values = value x T := by
  funext i j
  simp only [Hoist.feature,cache,get_vec,Equiv.symm_apply_apply]

theorem signed_eq : Hoist.signed (cache x T).values = signed x T := by
  funext i j
  rw [Hoist.signed,feature_eq]
  rfl

def walkAt (i : Fin x.data.n) : PayWalk.Walk x.data.n :=
  T.walks.get ⟨i,Vector.replicate 11 (i,0)⟩ 15 i.val

def table : PayWalk.Table x.data.n := Vector.ofFn (walkAt x T)

def walkOK (i : Fin x.data.n) := PayWalk.walkOK x.data.e x.data.q i (walkAt x T i)

theorem walk_eq : walkOK x T = PayWalk.point x (table x T) := by
  funext i
  rw [PayWalk.point,table,Vector.getElem_ofFn]
  rfl

def Five (f : Fin x.data.n → Bool) := ∀ j : Fin 5, window f j.val = true

theorem five_iff (f : Fin x.data.n → Bool) : Five x f ↔ ∀ i, f i = true := by
  rw [← PayCheck.all_sites,← windows_iff 5 f (PayWalk.live x)]
  exact ⟨fun h j hj => h ⟨j,hj⟩,fun h j => h _ j.isLt⟩

theorem walk_iff : Five x (walkOK x T) ↔ PayWalk.Full x (table x T) := by
  rw [five_iff,walk_eq,PayWalk.all_iff]

structure Ready (x : Input) (T : TreeCache x) : Prop where
  rows : Five x (rowOK x T)
  cells : ∀ t, SliceGuard.Runs (matOK (x.data.tiers t) (T.mats t))
/-- Passing the tree row and matrix checks gives the cache receipts for `cache x T`. -/
theorem receipts (h : Ready x T) : Hoist.Receipts x (cache x T) := by
  apply (Hoist.receipts_iff _ _).mpr
  constructor
  · rw [feature_eq]
    funext i j
    have eq := of_decide_eq_true ((five_iff x _).mp h.rows i)
    rw [value,eq]
    rfl
  intro t
  apply (Hoist.cells_iff _ _).mp
  intro p
  exact (mat_eq _ _ _).symm.trans (SliceGuard.runs_iff.mp (h.cells t) p)

theorem treeSigned_eq (h : Ready x T) : signed x T = (payBook x.data).φ :=
  (signed_eq x T).symm.trans (PayWalk.phi_eq _ _ (receipts x T h))

def treeBook : PayCheck.Book x.data.n :=
  ⟨signed x T,x.data.out,x.data.label,x.data.h,x.data.tags,x.data.freeGauge,x.data.free⟩

theorem book_eq : treeBook x T = Hoist.cachedBook x (cache x T) := by
  unfold treeBook Hoist.cachedBook
  rw [signed_eq]

end PayTab
