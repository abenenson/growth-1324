import Growth1324.Upper.Prices.Letters.SingleUse

open Contour StanleyWilf RootCut Scan Placement
noncomputable section
namespace Charge

def nextState (i : State) (a : Bool) : State := ⟨_,step i.property a⟩

def chance (b : Bias) (i : State) (a : Bool) : ℚ := if a then b.q i else 1 - b.q i

def letters (b : Bias) (i : State) : Word → ℚ
  | [] => 1
  | a::w => chance b i a * letters b (nextState i a) w

def scale (o c : ℝ) (a : Bool) := if a then o else c

structure LocalLaw (b : Bias) (v : Word → ℝ) (o c : ℝ) (h : Stack → ℝ) : Prop where
  unit : h [] = 1
  positive : ∀ i : State, 0 < h i.val
  pos : ∀ (i : State) a, 0 ≤ scale o c a * toll v i.val a
  row : ∀ (i : State) a, scale o c a * toll v i.val a * h (nextState i a).val ≤
    (chance b i a : ℝ) * h i.val

variable {b : Bias} {v : Word → ℝ} {o c : ℝ} {h : Stack → ℝ}

theorem probPos (b : Bias) (i : State) (w : Word) : 0 ≤ (letters b i w : ℝ) := by
  induction w generalizing i with
  | nil => simp [letters]
  | cons a w ih =>
    rw [letters,Rat.cast_mul]
    refine mul_nonneg (Rat.cast_nonneg.mpr ?_) (ih _)
    cases a
    · exact sub_nonneg.mpr (b.hi i).le
    exact b.lo i

theorem pathBound (law : LocalLaw b v o c h) (i : State) (w : Word) :
    o ^ w.count true * c ^ w.count false * ((charges i.val w).map v).prod *
      h (ForestScan.finalStack i.val w) ≤ (letters b i w : ℝ) * h i.val := by
  induction w generalizing i with
  | nil => simp [charges,letters,ForestScan.finalStack]
  | cons a w ih =>
    let j := nextState i a
    have t := mul_le_mul_of_nonneg_left (ih j) (law.pos i a)
    have u := mul_le_mul_of_nonneg_left (law.row i a) (probPos b j w)
    rw [letters,Rat.cast_mul,charges,List.map_append,List.prod_append]
    refine le_trans (le_of_eq ?_) (t.trans (le_trans (le_of_eq ?_) (u.trans (le_of_eq ?_))))
    · change _ * h (ForestScan.finalStack j.val w) = _
      cases a <;> simp [scale,pow_succ,toll,j,nextState] <;> ac_rfl
    · ac_rfl
    · ac_rfl

theorem closes (f : Forest) : f.path.count false = vertices f := by
  induction f with
  | nil => rfl
  | node c d i j => simp [Forest.path,i,j,countNode,Nat.add_assoc]

theorem reflected (f : Forest) : vertices f.mirror = vertices f := by
  induction f with
  | nil => rfl
  | node c d i j =>
    rw [Forest.mirror,countJoin,countNode,countNode,i,j]
    change _ + (_ + 0 + 1) = _
    omega

theorem telescope (law : LocalLaw b v o c h) (f : Forest) :
    (o*c)^vertices f * RootStep.price v f ≤ (letters b (enter start) f.path : ℝ) := by
  have t := pathBound law (enter start) f.path
  rw [show (enter start).val = [] from rfl,(paidOnce f).1,law.unit,mul_one,mul_one,
    conservation,closes] at t
  rw [mul_pow]
  exact t

theorem token (b : Bias) (i : State) (t : ℕ) (w : Word) :
    letters b i (block t ++ w) =
      weight b i t * letters b (enter (finish (advance^[t] i))) w := by
  induction t generalizing i with
  | zero =>
    simp only [block,List.replicate_zero,List.nil_append,List.singleton_append,
      letters,weight,Finset.prod_range_zero,one_mul]
    rfl
  | succ t ih =>
    rw [show block (t+1) = true :: block t by simp [block,List.replicate_succ],
      List.cons_append,letters,ih]
    change b.q i * (weight b (advance i) t * _) = _
    have e : weight b i (t+1) = b.q i * weight b (advance i) t := by
      rw [weight,weight,Finset.prod_range_succ',mul_comm _ (b.q (advance^[0] i)),mul_assoc]
      rfl
    rw [e,mul_assoc]
    rfl

variable {n : ℕ} (e : Site ≃ Fin n)

theorem historyWeight (b : Bias) (α : ℚ) (es : History) (i : Fin n) :
    probability e b α es i =
      α ^ (input es).count true * (1-α) ^ (output es).count false *
      letters b (init e i) (output es) := by
  induction es generalizing i with
  | nil => simp [probability,input,output,letters]
  | cons ev es ih =>
    cases ev with
    | back =>
      simpa [probability,input,output] using ih i
    | stop =>
      rw [probability,ih,show input (.stop::es) = true::input es from rfl,
        List.count_cons_self,pow_succ]
      rw [show output (.stop::es) = output es from rfl]
      rw [mul_comm (α ^ _) α,← mul_assoc,← mul_assoc]
    | emit t =>
      have a : (block t).count false = 1 := by simp [block,List.count_replicate]
      have z : init e (arrive e i t) = enter (finish (advance^[t] (init e i))) := by
        simp [init,arrive]
      rw [probability,ih,z,show output (.emit t::es) = block t ++ output es from rfl,
        List.count_append,a,Nat.add_comm 1,pow_succ,token,
        show input (.emit t::es) = input es from rfl]
      ac_rfl

theorem exactSource (b : Bias) (α : ℚ) (x : SourceOrder.Source) :
    probability e b α (SourceOrder.run x) (e start) =
      α ^ vertices x.first * (1-α) ^ vertices x.second *
      letters b (enter start) x.second.mirror.path := by
  obtain ⟨_,_,u,w⟩ := readback x.order
  rw [historyWeight,SourceOrder.run,u,w,closes,reflected,
    show x.first.mirror.path.count true = vertices x.first from reflected _,
    init,e.symm_apply_apply]

theorem lower (law : LocalLaw b v o c h) {α : ℚ} (a : 0 ≤ α) (d : α ≤ 1)
    (f : Forest) (x : Bounds.Inputs f) :
    (α : ℝ)^vertices f * (((1-(α : ℝ))*(o*c))^vertices x.val.second *
      RootStep.price v x.val.second.mirror) ≤
    (probability e b α (SourceOrder.run x.val) (e start) : ℝ) := by
  have r := telescope law x.val.second.mirror
  rw [reflected] at r
  rw [exactSource,x.property,Rat.cast_mul,Rat.cast_mul,Rat.cast_pow,Rat.cast_pow,
    Rat.cast_sub,Rat.cast_one,mul_pow,mul_assoc ((1-(α : ℝ)) ^ _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left r (mul_nonneg (pow_nonneg (Rat.cast_nonneg.mpr a) _)
    (pow_nonneg (sub_nonneg.mpr (show (α : ℝ) ≤ 1 by exact_mod_cast d)) _))

end Charge
