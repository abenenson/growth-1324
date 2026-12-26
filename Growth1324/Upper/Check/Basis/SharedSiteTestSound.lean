import Growth1324.Upper.Check.Basis.SharedSiteTest

/-! The shared site test implies the unchanged `ExtraZ.siteOK` at shift 40. -/
namespace ExtraShare
open ExactGap ExtraWalk Contour PayWalk FreeRound

-- The elaborator may evaluate powers up to 2^330 here. The kernel does not read this option.
set_option exponentiation.threshold 512

theorem castQ: (1073741824 : ℤ) = Q := by norm_num [Q]

theorem castGap : (649613804 : ℤ) = Q - A := by norm_num [Q,A]

theorem castStep : (466333689655611883520 : ℤ) = A * 2^40 := by norm_num [A]

theorem powQ (k : ℕ) : (2 : ℤ)^(30*k) = Q^k := by
  rw [pow_mul]
  norm_num [Q]

theorem pow30 (k : ℕ) : ((Nat.pow 2 (Nat.mul 30 k) : ℕ) : ℤ) = Q^k := by
  rw [Nat.pow_eq,Nat.mul_eq,Nat.cast_pow,Nat.cast_ofNat,powQ]

theorem biasMul (q : ℕ) : ((Nat.mul 9223372036854775808 q : ℕ) : ℤ) = 2^63 * (q : ℤ) := by
  rw [Nat.mul_eq,Nat.cast_mul]
  norm_num

/-- Eleven closes in the nested form of `accumR`. -/
def nest (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 : ℤ) (z : Fin 11 → ℤ) : ℤ :=
  (Q-z 0)*c0*Q^9 + z 0*((Q-z 1)*c1*Q^8 + z 1*((Q-z 2)*c2*Q^7 + z 2*((Q-z 3)*c3*Q^6 +
    z 3*((Q-z 4)*c4*Q^5 + z 4*((Q-z 5)*c5*Q^4 + z 5*((Q-z 6)*c6*Q^3 + z 6*((Q-z 7)*c7*Q^2 +
      z 7*((Q-z 8)*c8*Q^1 + z 8*((Q-z 9)*c9*Q^0 + z 9*c10)))))))))

/-- The destination reserve of every step, for each starting reserve. -/
def sums (y : Fin 8 → Fin 11 → ℤ) (z : Fin 11 → ℤ) : ℕ → ℤ
  | 0 => nest 0 (y 0 1) (y 1 2) (y 2 3) (y 3 4) (y 4 5) (y 5 6) (y 7 7) (y 7 8) (y 7 9) (y 7 10) z
  | 1 => nest (y 0 0) (y 1 1) (y 2 2) (y 3 3) (y 4 4) (y 5 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | 2 => nest (y 1 0) (y 2 1) (y 3 2) (y 4 3) (y 5 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | 3 => nest (y 2 0) (y 3 1) (y 4 2) (y 5 3) (y 7 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | 4 => nest (y 3 0) (y 4 1) (y 5 2) (y 7 3) (y 7 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | 5 => nest (y 4 0) (y 5 1) (y 7 2) (y 7 3) (y 7 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | 6 => nest (y 5 0) (y 7 1) (y 7 2) (y 7 3) (y 7 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z
  | _ => nest (y 7 0) (y 7 1) (y 7 2) (y 7 3) (y 7 4) (y 7 5) (y 7 6) (y 7 7) (y 7 8) (y 7 9)
      (y 7 10) z

variable {n l : ℕ}

/-- The saturated increment and the step down, read off from `Floor` for all eight reserves. The
states are abstract here, so nothing of the walk is unfolded. -/
theorem path_sums {S : Type} (ν : S → ℤ) (next : S → S) (g : Fin 8 → S → ℤ)
    (acc : ℕ → Floor.R × S → ℤ)
    (h0 : ∀ z, acc 0 z = (Floor.dec z.1).elim 0 (fun r => g r z.2))
    (hs : ∀ k z, acc (k+1) z = (Q-ν z.2) * (Floor.dec z.1).elim 0 (fun r => g r z.2) * Q^k +
      ν z.2 * acc k (Floor.inc z.1,next z.2)) (r : Fin 8) (s : S) :
    acc 10 (r,s) = sums (fun w t => g w (next^[t.val] s)) (fun t => ν (next^[t.val] s)) r.val := by
  fin_cases r <;> (simp only [hs,h0]; rfl)

theorem close_elim (e : Site ≃ Fin n) (f : Signed.Reserve n → ℤ) (z : Floor.R × State) :
    close e f z = (Floor.dec z.1).elim 0 (fun r => f (r,e (finish z.2))) := by
  unfold close
  cases Floor.dec z.1 <;> rfl

theorem accum_sums (e : Site ≃ Fin n) (q : Weights) (f : Signed.Reserve n → ℤ) (r : Fin 8)
    (s : State) : accumR e q f 10 (r,s) =
      sums (fun w t => f (w,e (finish (advance^[t.val] s)))) (fun t => num q (advance^[t.val] s))
        r.val :=
  path_sums (num q) advance (fun w z => f (w,e (finish z))) (accumR e q f)
    (fun z => by rw [accumR,close_elim]) (fun k z => by rw [accumR,close_elim]) r s

theorem column_cell {s : Frame} {e : Entry} (h : column s e = true) (r : Fin 8) :
    cell s e (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 (Nat.mul 30 10)))
      (s.x.get e.axis)) r.val (e.row r) (if r.val = 0 then s.k0 else s.k1) = true := by
  simp only [column,Bool.and_eq_true] at h
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := h
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

section Rows
variable {x : Row} {D : Fin 11 → Row} {a : Fin 11 → ℕ} {E : Entry} {v : Fin 8 → Vec}
  {ψ : Fin 11 → Vec}

theorem coef (ha : ∀ t, a t ≤ 1073741824) (t : Fin 11) (p k : ℕ) :
    ((Nat.mul 649613804 (Nat.mul p (Nat.mul (Nat.sub 1073741824 (a t))
      (Nat.pow 2 (Nat.mul 30 k)))) : ℕ) : ℤ) = (Q-A) * (p * ((Q-a t) * Q^k)) := by
  simp only [Nat.mul_eq,Nat.sub_eq,Nat.pow_eq]
  push_cast [Nat.cast_sub (ha t)]
  rw [powQ,castQ,castGap]

theorem mass_part (ha : ∀ t, a t ≤ 1073741824) (t : Fin 11) (p k : ℕ) :
    ((part D a p k t).mass : ℤ) = (Q-A) * (p * ((Q-a t) * Q^k)) * (D t).mass := by
  rw [part,Row.mass_scale,Nat.cast_mul,coef ha]

theorem gapMul (p : ℕ) : ((Nat.mul 649613804 p : ℕ) : ℤ) = (Q-A) * p := by
  rw [Nat.mul_eq,Nat.cast_mul,Nat.cast_ofNat,castGap]

theorem mass_last (p : ℕ) :
    (((D 10).scale (Nat.mul 649613804 p)).mass : ℤ) = (Q-A) * p * (D 10).mass := by
  rw [Row.mass_scale,Nat.cast_mul,gapMul]

theorem dot_part (ha : ∀ t, a t ≤ 1073741824) (hE : ∀ w, Holds (E.row w) (2^63) (v w))
    (hv : ∀ w, Sparse (v w)) (hD : ∀ t, Holds (D t) 0 (ψ t)) (w : Fin 8) (t : Fin 11)
    (p k : ℕ) : ((E.row w).dot (part D a p k t) : ℤ) =
      (Q-A) * (p * ((Q-a t) * Q^k)) * (FreeRound.dot (v w) (ψ t) + 2^63 * (D t).mass) := by
  rw [part,Row.dot_scale,Nat.cast_mul,coef ha,dot_row (hE w) (hD t) (hv w)]

theorem dot_last (hE : ∀ w, Holds (E.row w) (2^63) (v w)) (hv : ∀ w, Sparse (v w))
    (hD : ∀ t, Holds (D t) 0 (ψ t)) (w : Fin 8) (p : ℕ) :
    ((E.row w).dot ((D 10).scale (Nat.mul 649613804 p)) : ℤ) =
      (Q-A) * p * (FreeRound.dot (v w) (ψ 10) + 2^63 * (D 10).mass) := by
  rw [Row.dot_scale,Nat.cast_mul,dot_row (hE w) (hD 10) (hv w),gapMul]

-- Eight polynomial identities of eleven steps each.
set_option maxHeartbeats 2000000 in
/-- Each reserve gets exactly its sum, plus the bias times the mass of the rows in use. -/
theorem walked_eq (ha : ∀ t, a t ≤ 1073741824) (hE : ∀ w, Holds (E.row w) (2^63) (v w))
    (hv : ∀ w, Sparse (v w)) (hD : ∀ t, Holds (D t) 0 (ψ t)) (r : ℕ) (hr : r < 8) :
    ((walked (frame x D a) E r : ℕ) : ℤ) =
      (Q-A) * sums (fun w t => FreeRound.dot (v w) (ψ t)) (fun t => (a t : ℤ)) r +
        ((if r = 0 then (frame x D a).k0 else (frame x D a).k1 : ℕ) : ℤ) := by
  have m := mass_part (D := D) ha
  have z := mass_last (D := D)
  have d := dot_part ha hE hv hD
  have d0 : ∀ t p k, (E.r0.dot (part D a p k t) : ℤ) = _ := d 0
  have d1 : ∀ t p k, (E.r1.dot (part D a p k t) : ℤ) = _ := d 1
  have d2 : ∀ t p k, (E.r2.dot (part D a p k t) : ℤ) = _ := d 2
  have d3 : ∀ t p k, (E.r3.dot (part D a p k t) : ℤ) = _ := d 3
  have d4 : ∀ t p k, (E.r4.dot (part D a p k t) : ℤ) = _ := d 4
  have d5 : ∀ t p k, (E.r5.dot (part D a p k t) : ℤ) = _ := d 5
  have d7 : ∀ t p k, (E.r7.dot (part D a p k t) : ℤ) = _ := d 7
  have dz : ∀ p, (E.r7.dot ((D 10).scale (Nat.mul 649613804 p)) : ℤ) = _ :=
    dot_last hE hv hD 7
  have c : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  on_goal 1 => rw [ite_eq_left rfl]
  on_goal 2 => rw [ite_eq_right (by decide)]
  on_goal 3 => rw [ite_eq_right (by decide)]
  on_goal 4 => rw [ite_eq_right (by decide)]
  on_goal 5 => rw [ite_eq_right (by decide)]
  on_goal 6 => rw [ite_eq_right (by decide)]
  on_goal 7 => rw [ite_eq_right (by decide)]
  on_goal 8 => rw [ite_eq_right (by decide)]
  all_goals
    (simp only [walked,frame,sums,nest,Nat.add_eq,Row.dot_plus,Row.mass_plus,Nat.cast_add,biasMul]
     simp only [d0,d1,d2,d3,d4,d5,d7,dz,m,z]
     simp only [Nat.mul_eq,Nat.cast_mul,Nat.cast_one]
     ring)

/-- `own_eq` with both factors as variables, so that no large power is evaluated. -/
theorem own_general {c p : ℕ} {C G : ℤ} (hc : (c : ℤ) = C) (hp : (p : ℤ) = G) (o r y : ℕ) :
    ((cond (Nat.beq o r) (Nat.mul (Nat.mul c p) y) 0 : ℕ) : ℤ) =
      C * G * ((cond (Nat.beq o r) y 0 : ℕ) : ℤ) := by
  cases Nat.beq o r
  · simp only [Bool.cond_false,Nat.cast_zero,mul_zero]
  · simp only [Bool.cond_true,Nat.mul_eq,Nat.cast_mul,hc,hp]

theorem castStepNat : ((466333689655611883520 : ℕ) : ℤ) = A * 2^40 := by
  rw [Nat.cast_ofNat,castStep]

theorem own_eq (o r y : ℕ) :
    ((cond (Nat.beq o r) (Nat.mul (Nat.mul 466333689655611883520 (Nat.pow 2 (Nat.mul 30 10))) y)
      0 : ℕ) : ℤ) = A * 2^40 * Q^10 * ((cond (Nat.beq o r) y 0 : ℕ) : ℤ) :=
  have z := own_general castStepNat (pow30 10) o r y
  z

theorem cell_sound {o W f y k : ℕ} {X Y acc m c g : ℤ} (h : o + (W + f) ≤ y + k)
    (ho : (o : ℤ) = A * 2^40 * Q^10 * c) (hX : X ≤ c) (hW : (W : ℤ) = (Q-A) * acc + m)
    (hk : (k : ℤ) = m) (hf : (f : ℤ) = g) (hy : (y : ℤ) = Q * Q^10 * Y + g) :
    ExtraZ.entry 40 X Y acc = true := by
  rw [ExtraZ.entry,decide_eq_true_eq]
  have p : (0 : ℤ) ≤ A * 2^40 * Q^10 := by
    have := posQ
    have q : (0 : ℤ) < Q := by exact_mod_cast this
    have b : (0 : ℤ) ≤ A := by norm_num [A]
    positivity
  have u := mul_le_mul_of_nonneg_left hX p
  have t : (o : ℤ) + (W + f) ≤ y + k := by exact_mod_cast h
  rw [ho,hW,hk,hf,hy] at t
  have s : A * Q^10 * (X * 2^40) = A * 2^40 * Q^10 * X := by ring
  rw [s]
  linarith

theorem column_sound {φ : Vec} (hx : Holds x 0 φ) (ha : ∀ t, a t ≤ 1073741824)
    (hE : ∀ w, Holds (E.row w) (2^63) (v w)) (hv : ∀ w, Sparse (v w))
    (hD : ∀ t, Holds (D t) 0 (ψ t)) (h : column (frame x D a) E = true) (r : Fin 8) {X : ℤ}
    (hX : X ≤ ((cond (Nat.beq E.owner r.val) (x.get E.axis) 0 : ℕ) : ℤ)) :
    ExtraZ.entry 40 X (FreeRound.dot (v r) φ)
      (sums (fun w t => FreeRound.dot (v w) (ψ t)) (fun t => (a t : ℤ)) r.val) = true := by
  have c := Nat.le_of_ble_eq_true (column_cell h r)
  have o := own_eq E.owner r.val ((frame x D a).x.get E.axis)
  have b : X ≤ ((cond (Nat.beq E.owner r.val) ((frame x D a).x.get E.axis) 0 : ℕ) : ℤ) := hX
  refine cell_sound c o b (walked_eq ha hE hv hD r.val r.isLt) rfl
    (g := 2^63 * (Q * Q^10 * (x.mass : ℤ))) ?_ ?_
  · change ((Nat.mul 9223372036854775808 (x.scale (Nat.pow 2 (Nat.mul 30 11))).mass : ℕ) : ℤ) = _
    rw [biasMul,Row.mass_scale,Nat.cast_mul,pow30]
    ring
  change ((E.row r).dot (x.scale (Nat.pow 2 (Nat.mul 30 11))) : ℤ) = _
  rw [Row.dot_scale,Nat.cast_mul,pow30,dot_row (hE r) hx (hv r)]
  ring

end Rows

variable {e : Site ≃ Fin n} {q : Weights} {T : BasisZ.Tables n l} {φ : Fin n → Vec}
  {u : Fin n → Row} {P : ℕ → Entry}

/-- The result for one site. The walk is only used through its own check. -/
theorem site_sound (h : Source T φ u P) {i : Fin n} {w : Walk n} (hw : walkOK e q i w = true)
    (ok : site u P l i w = true) : ExtraZ.siteOK e q T 40 i = true := by
  rw [site,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨oi,od,oc⟩ := ok
  have c := cell_eq e q w hw
  have a (t : Fin 11) : (weight w t : ℤ) = num q (advance^[t.val] (Scan.init e i)) := by
    rw [weight,c t]
    exact Int.toNat_of_nonneg (Int.natCast_nonneg _)
  have le (t : Fin 11) : weight w t ≤ 1073741824 := by
    have b := (q (advance^[t.val] (Scan.init e i))).isLt
    have z : (weight w t : ℤ) = ((q (advance^[t.val] (Scan.init e i))).val : ℤ) := a t
    omega
  have D (t : Fin 11) : Holds (feat u w t) 0
      (φ (e (finish (advance^[t.val] (Scan.init e i))))) := by
    have z := lift_holds (h.feature w.cells[t.val].1)
      (List.all_eq_true.mp od t (List.mem_finRange t))
    rw [c t] at z
    rw [feat,c t]
    exact z
  unfold ExtraZ.siteOK
  apply decide_eq_true
  intro r j
  have col := List.all_eq_true.mp oc j.val (List.mem_range.mpr j.isLt)
  rw [Function.comp_apply] at col
  have k := column_sound (x := (u i).lift) (D := feat u w) (a := weight w) (E := P j.val)
    (v := fun r => T.R r j) (φ := φ i)
    (ψ := fun t => φ (e (finish (advance^[t.val] (Scan.init e i)))))
    (lift_holds (h.feature i) oi) le (h.basis · j) (h.sparse · j) D col r (h.numer r j i)
  rw [accum_sums,h.product]
  simp only [h.product,← a]
  exact k

/-- Every site, from the walk table that the payment part already checks. -/
theorem every_sound (h : Source T φ u P) (W : Fin n → Walk n)
    (hw : ∀ i, walkOK e q i (W i) = true) (ok : ∀ i, site u P l i (W i) = true) :
    PayCheck.every (ExtraZ.siteOK e q T 40) = true :=
  PayCheck.all_sites.mpr fun i => site_sound h (hw i) (ok i)

theorem check_sound (h : Source T φ u P) (W : Fin n → Walk n)
    (hw : ∀ i, walkOK e q i (W i) = true) (ok : ∀ i, site u P l i (W i) = true)
    (hσ : T.σF + 40 = T.σR) : ExtraZ.check e q T 40 = true := by
  rw [ExtraZ.check,Bool.and_eq_true]
  exact ⟨decide_eq_true hσ,every_sound h W hw ok⟩

/-- `Source.product` is a consequence of the packed basis check. -/
theorem product_of_check {b : PayCheck.Book n} {C : PayShare.Columns} (hc : BasisZ.Source C b)
    (h : BasisZ.check T C = true) (r : Fin 8) (j : Fin l) (i : Fin n) :
    T.Y r j i = FreeRound.dot (T.R r j) (b.φ i) := by
  simp only [BasisZ.check,PayCheck.all_sites,Bool.and_eq_true] at h
  have z := (h r j).2
  rw [BasisZ.column,BasisPack.check_iff hc.1 (PayPack.mixSpec hc.1 hc.2 _)] at z
  have y := z.2 i.val i.isLt
  rw [PayPack.atIndex,BasisZ.extendZ,dite_eq_left i.isLt] at y
  exact y.symm

end ExtraShare
