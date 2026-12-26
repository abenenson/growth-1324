import Growth1324.Upper.Check.Payments.Codes.FastTest
import Growth1324.Upper.Check.Payments.Codes.FreeMap
import Growth1324.Upper.Data.Payments.Columns.AllColumns

/-! The fixed coefficients of the production tables as lists of numerals.

`ints%`, `rows%` and `cells%` take a list of integers, of rows of integers or of packed cells and
write down the numerals that the kernel finds for it. `agrees` then proves that these are the
coefficients of the tables, so nothing rests on the elaborators. -/
namespace PayFold
open Lean Meta Elab Term
open PayOrig (free columns)

/-- Weak head normal form in the kernel. -/
def headK (e : Expr) : MetaM Expr := do
  ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

def litN (e : Expr) : MetaM Expr := do
  match ← headK e with
  | .lit (.natVal n) => return mkRawNatLit n
  | .const ``Nat.zero _ => return mkRawNatLit 0
  | r => throwError "no numeral: {r}"

def litZ (e : Expr) : MetaM Expr := do
  let r ← headK e
  match r.getAppFn.constName?, r.getAppArgs with
  | some ``Int.ofNat, #[m] => return .app (.const ``Int.ofNat []) (← litN m)
  | some ``Int.negSucc, #[m] => return .app (.const ``Int.negSucc []) (← litN m)
  | _, _ => throwError "no integer: {r}"

/-- A packed cell keeps the name of its word. -/
def litC (e : Expr) : MetaM Expr := do
  let r ← headK e
  match r.getAppFn.constName?, r.getAppArgs with
  | some ``Prod.mk, #[a,b,x,y] =>
    return mkAppN r.getAppFn #[a,b,← headK x,← litZ y]
  | _, _ => throwError "no cell: {r}"

partial def litL (f : Expr → MetaM Expr) (e : Expr) : MetaM Expr := do
  let r ← headK e
  match r.getAppFn.constName?, r.getAppArgs with
  | some ``List.nil, _ => return r
  | some ``List.cons, #[a,x,xs] => return mkAppN r.getAppFn #[a,← f x,← litL f xs]
  | _, _ => throwError "no list: {r}"

elab "ints% " t:term : term => do
  let e ← elabTermEnsuringType t (some (← elabType (← `(List ℤ))))
  synthesizeSyntheticMVarsNoPostponing
  litL litZ (← instantiateMVars e)

elab "rows% " t:term : term => do
  let e ← elabTermEnsuringType t (some (← elabType (← `(List (List ℤ)))))
  synthesizeSyntheticMVarsNoPostponing
  litL (litL litZ) (← instantiateMVars e)

elab "cells% " t:term : term => do
  let e ← elabTermEnsuringType t (some (← elabType (← `(List PayPack.Cell))))
  synthesizeSyntheticMVarsNoPostponing
  litL litC (← instantiateMVars e)

noncomputable def hfL : List (List ℤ) :=
  rows% (List.finRange 20).map fun i => (List.finRange 20).map fun j => free.hf i j
noncomputable def sigmaL : List ℤ := ints% (List.finRange 20).map free.sigma
noncomputable def trL : List (List ℤ) :=
  rows% (List.finRange 26).map fun k => free.vf k ::
    ((List.finRange 20).map (fun j => free.tf j k) ++ (List.finRange 6).map fun j => free.wf j k)
noncomputable def wideL : List PayPack.Cell := cells% (List.finRange 26).map columns.phiWide
noncomputable def thinL : List PayPack.Cell := cells% (List.finRange 26).map columns.phiThin
noncomputable def psiL : List PayPack.Cell := cells% (List.finRange 26).map columns.psi

/-- The production coefficients. -/
noncomputable def lists : Lists := ⟨hfL,sigmaL,trL,wideL,thinL,psiL⟩

theorem agrees : Agrees lists columns free where
  hf := by decide +kernel
  sigma := by decide +kernel
  tr := by decide +kernel
  wide := by decide +kernel
  thin := by decide +kernel
  psi := by decide +kernel

end PayFold
