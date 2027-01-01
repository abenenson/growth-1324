module

public import Growth1324.Lower.MaskedJoins.Numerator
public import Growth1324.Lower.PositiveCircuit

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal AlignedTransfer
open scoped Classical NNReal
noncomputable section

abbrev Parameter (B : Library) := ℝ≥0 ⊕ Key B

/-- The two permitted geometric series are distinguished by a flag.
True denotes the discounted series and false denotes the trailing series. -/
inductive Expr (B : Library)
  | input (i : Index B)
  | param (a : Parameter B)
  | add (a b : Expr B)
  | mul (a b : Expr B)
  | geom (discounted : Bool)

variable {B : Library} {p h : ℝ}

def coeff (t : Table B) : Parameter B → ℝ := Sum.elim (fun a => a.val) t
def arg (h : ℝ) (v : Values B) (b : Bool) := if b then discount h v else U v

namespace Expr
def value (h : ℝ) (t : Table B) (v : Values B) : Expr B → ℝ
  | .input i => v i
  | .param a => coeff t a
  | .add a b => value h t v a + value h t v b
  | .mul a b => value h t v a * value h t v b
  | .geom b => (1-arg h v b)⁻¹

def lit (x : ℝ≥0) : Expr B := .param (.inl x)

def collect {α : Type} (f : α → Expr B) : List α → Expr B
  | [] => lit 0
  | x::xs => .add (f x) (collect f xs)

def sum {α : Type} [Finite α] (f : α → Expr B) :=
  let := Fintype.ofFinite α
  collect f Finset.univ.toList

variable (h : ℝ) (t : Table B) (v : Values B)

theorem value_collect {α : Type} (f : α → Expr B) (xs : List α) :
    value h t v (collect f xs) = (xs.map (fun i => value h t v (f i))).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [collect,value,ih,List.map_cons,List.sum_cons]

theorem value_sum {α : Type} [Finite α] (f : α → Expr B) :
    value h t v (sum f) = ∑' i, value h t v (f i) := by
  let := Fintype.ofFinite α
  rw [sum,value_collect,Finset.sum_map_toList,tsum_fintype]

def translate : Formula B → Expr B
  | .lit x ok => lit ⟨x,ok⟩
  | .input i => .input i
  | .add a b => .add (translate a) (translate b)
  | .mul a b => .mul (translate a) (translate b)
  | .factor => .geom true

theorem translated (e : Formula B) : value h t v (translate e) = e.eval h v := by
  induction e with
  | add _ _ a b | mul _ _ a b => simp only [translate,value,a,b,Formula.eval]
  | _ => rfl

def cell (d a : B.shape) : Expr B :=
  if hd : Used B d then
    if ha : Used B a then .param (.inr (⟨d,hd⟩,⟨a,ha⟩)) else lit 0
  else lit 0

def aligned : List B.shape → List B.shape → Expr B
  | [], [] => lit 1
  | d::J, a::I => .mul (cell d a) (aligned J I)
  | _, _ => lit 0

theorem aligned_eq (J I : List B.shape) :
    value h t v (aligned J I) = tensor (entry t) J I := by
  induction J generalizing I with
  | nil => cases I <;> rfl
  | cons d J ih =>
    cases I with
    | nil => rfl
    | cons a I =>
      rw [aligned,value,ih,tensor]
      unfold cell entry
      split
      · split <;> rfl
      · rfl

end Expr

namespace ReadingMap
variable [Finite (Index B)] (L : ReadingMap B) (hp : PriceOK (1-p))

def step (t : Table B) (v : Values B) := applyKernel (tensor (entry t)) (L.alpha hp v)

def output (J : Index B) : Expr B :=
  Expr.sum fun I : Index B =>
    .mul (Expr.aligned J.val I.val) (.mul (Expr.translate (L.code hp I)) (.geom false))

theorem output_eq (t : Table B) (v : Values B) (J : Index B) :
    Expr.value (1-p) t v (L.output hp J) = L.step hp t v J := by
  simp only [output,Expr.value_sum,Expr.value,Expr.aligned_eq,Expr.translated]
  rfl

end ReadingMap
end
end Growth1324.Lower.MaskedJoins
