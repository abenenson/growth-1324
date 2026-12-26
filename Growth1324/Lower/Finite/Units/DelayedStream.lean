module

public import Growth1324.Lower.Finite.Units.ManyUnits

/-! # A reverse-pairing stream with an independent initial delay

The history records the delay and all colors and coin outcomes before
the current draw. Exhausted streams give zero and remain centered.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset
noncomputable section

variable {α ι : Type} [Fintype α] [Fintype ι] {w : Batch α ι} (hm : 0 < w.mean)

abbrev Delayed (m : ℕ) := Fin (w.source hm).cap × (Fin m → α)

variable {m : ℕ}

def skip (x : Delayed hm m) := (w.source hm).cap - x.1.val

def pm (x : Delayed hm m) := (w.source hm).delay x.1.val * w.law x.2

def history (i : ℕ) (x : Delayed hm m) := (x.1,(w.tape x.2).take (skip hm x+i))

def encode (x : Fin (w.source hm).cap × List (ι × Bool)) : ℕ :=
  (Countable.exists_injective_nat _).choose x

theorem encode_inj : Function.Injective (encode hm) := (Countable.exists_injective_nat _).choose_spec

theorem delayed_avg (F : (Fin m → α) → ℝ) :
    ∑ x : Delayed hm m, pm hm x * F x.2 = ∑ v, w.law v * F v := by
  rw [Fintype.sum_prod_type]
  simp only [pm,mul_assoc,← mul_sum,← sum_mul]
  rw [Fin.sum_univ_eq_sum_range (w.source hm).delay,Reverse.Words.delay_total,one_mul]

theorem pm_total (m : ℕ) : ∑ x : Delayed hm m, pm hm x = 1 := by
  simpa only [mul_one,law_norm] using delayed_avg hm (m := m) (fun _ ↦ 1)

theorem past_eq {x y : Delayed hm m} {i : ℕ}
    (h : encode hm (history hm (i+1) x) = encode hm (history hm (i+1) y)) :
    (w.tape x.2)[skip hm x + i]? = (w.tape y.2)[skip hm y + i]? := by
  have e := encode_inj hm h
  have eq : skip hm x = skip hm y := congrArg (fun z ↦ (w.source hm).cap - z.1.val) e
  have a := congrArg Prod.snd e
  simp only [history,eq] at a
  rw [eq,← List.getElem?_take_of_lt (show skip hm y + i < skip hm y + (i+1) by omega),
    a,List.getElem?_take_of_lt (by omega)]

def stream (m k : ℕ) : Reverse.Stream (Delayed hm m) k where
  mass := pm hm
  nonneg _ := mul_nonneg ((w.source hm).delay_nonneg _) (w.law_nn _)
  total := pm_total hm m
  past i x := encode hm (history hm i x)
  refine := by
    intro a b x y hab h
    have e := encode_inj hm h
    have eq : skip hm x = skip hm y := congrArg (fun z ↦ (w.source hm).cap - z.1.val) e
    have ef := congrArg Prod.fst e
    refine congrArg (encode hm) (Prod.ext ef ?_)
    have t := congrArg (fun z ↦ z.2.take (skip hm y+a)) e
    simpa only [history,eq,List.take_take,min_eq_left (Nat.add_le_add_left hab (skip hm y))] using t
  draw i x := onMark (rounded w.z) (w.tape x.2) (skip hm x+i)
  visible := by
    intro i x y _ h
    unfold onMark
    rw [past_eq hm h]
  bounds := by
    intro i _ x
    unfold onMark
    split
    · norm_num
    exact Grid.bounds _
  center := by
    intro i _ b
    rw [sum_filter,Fintype.sum_prod_type]
    refine sum_eq_zero fun j _ ↦ ?_
    let d := (w.source hm).cap - j.val
    have e := w.quiet m (d+i) (fun u ↦ if encode hm (j,u) = b then 1 else 0)
    have t := congrArg ((w.source hm).delay j.val * ·) e
    simpa [pm,history,skip,d,mul_sum,mul_assoc] using t

theorem padded_sample (F : ι × Bool → ℝ) (m i : ℕ) :
    (∑ x : Delayed hm m, pm hm x * onMark F (w.tape x.2) (skip hm x+i)) =
      (w.source hm).padded (fun a t ↦ onMark F (w.word a) t) m ((w.source hm).cap+i) := by
  rw [Fintype.sum_prod_type,Reverse.Words.padded,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ (w.source hm).delay j * (w.source hm).obs
      (fun a t ↦ onMark F (w.word a) t) m ((w.source hm).cap+i-j))]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [pm,skip,mul_assoc,← mul_sum,samples w hm]
  rw [show (w.source hm).cap-j.val+i = (w.source hm).cap+i-j.val by omega]

end
end Domino.Transport.Batch
