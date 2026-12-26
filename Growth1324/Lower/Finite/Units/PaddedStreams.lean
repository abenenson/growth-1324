module

public import Growth1324.Lower.Finite.Units.DelayedStream
public import Growth1324.Lower.Finite.Blocks.Colors.SingleJoinBound

/-! # Reversed expected scores of the two mixed streams

For a missing position the class is zero, so the density is one.
Both the score and its entropy correction vanish. The remaining
terms coincide exactly with the two delayed observations.
-/
@[expose] public section
namespace Domino.Transport.Batch
open Finset Real Motif.Column Checker.Direct.Cuts Checker.Direct.Cuts.Jump
noncomputable section

variable {α ι κ : Type} [Fintype α] [Fintype ι] {w : Batch α ι} (hm : 0 < w.mean)

def delayedPair (F : ι × Bool → ι × Bool → ℝ) {m : ℕ} (i j : ℕ)
    (a b : Delayed hm m) :=
  onMark (fun s ↦ onMark (F s) (w.tape b.2) (skip hm b+j)) (w.tape a.2) (skip hm a+i)

def view {γ : Type} {m : ℕ} (key : (Fin m → α) → γ) (pick : ι → κ)
    (credit : (Fin m → α) → ℝ) : View (Delayed hm m) γ κ where
  key a := key a.2
  word a := (w.tape a.2).map fun i ↦ pick i.1
  delay := skip hm
  credit a := credit a.2

theorem padded_zero (m j : ℕ) :
    (w.source hm).padded (fun _ _ ↦ 0) m ((w.source hm).cap+j) = 0 := by
  have z (v : List (ι × Bool)) (t : ℕ) : onMark (fun _ ↦ 0) v t = 0 := by
    unfold onMark
    split <;> rfl
  simpa only [z,mul_zero,sum_const_zero] using
    (padded_sample hm (fun _ ↦ 0) m j).symm

theorem delayed_pair_eq (F : ι × Bool → ι × Bool → ℝ) (m i j : ℕ) :
    (∑ a : Delayed hm m, pm hm a * ∑ b, pm hm b * delayedPair hm F i j a b) =
      (w.source hm).pair (w.pairAt F) m ((w.source hm).cap+i) ((w.source hm).cap+j) := by
  let G (s : ι × Bool) :=
    (w.source hm).padded (fun b t ↦ onMark (F s) (w.word b) t) m ((w.source hm).cap+j)
  have eq (a : α) (t : ℕ) :
      (w.source hm).padded (w.pairAt F a t) m ((w.source hm).cap+j) =
        onMark G (w.word a) t := by
    unfold pairAt onMark
    cases (w.word a)[t]? with
    | some s => rfl
    | none => exact padded_zero hm m j
  simp only [Reverse.Words.pair,eq]
  rw [← padded_sample hm G m i]
  refine sum_congr rfl fun a _ ↦ congrArg (pm hm a * ·) ?_
  unfold delayedPair onMark
  cases (w.tape a.2)[skip hm a+i]? with
  | none => simp
  | some s => exact padded_sample hm (F s) m j

variable {m n k : ℕ} {δ : Type}

theorem visible (key : (Fin m → α) → Row δ n) (pick : ι → κ)
    (credit : (Fin m → α) → ℝ) :
    (view hm key pick credit).Visible (stream hm m k) := by
  intro i _ a b h
  simp only [view,List.getElem?_map,past_eq hm (x := a) (y := b) (i := i) h]

theorem revenue_eq (B : Prices κ) (pick : ι → κ) (x y : ι → ℝ)
    (score : ∀ i j, B.score (pick i) (pick j) = x i*x j + y i*y j)
    (f g : (Fin m → α) → δ) (L R : (Fin m → α) → ℝ) (k : ℕ) (c : ℝ) :
    Reverse.revenue (stream hm m k) (stream hm m k) c
      (directScore (view hm f pick L) (view hm g pick R) B k) =
      (w.source hm).window (w.pairAt (w.gain x y c)) m k := by
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← delayed_pair_eq hm (w.gain x y c) m i (k-1-i)]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [stream,Reverse.factor,directScore,view,scoreAt,List.getElem?_map,delayedPair,onMark]
  cases (w.tape a.2)[skip hm a+i]? <;> cases (w.tape b.2)[skip hm b+(k-1-i)]? <;>
    simp [gain,density,score,mul_assoc]

end
end Domino.Transport.Batch
