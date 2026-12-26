import Growth1324.Upper.Check.Walks.TableTree

/-! One stored row of 26 free-gap entries for each site.

`PayWalk.psiFrom` reads its walk and twelve feature rows again for each of the 26 columns. Here
each feature row is read once. Every step of the walk gives one weight, and the eleven weighted
rows are added to the stored row. The sum must be `Q^11` times the row of the site itself plus a
constant. All terms are naturals. The stored entry is the free gap plus `gapOffset`, as in the
packed column. The walk is taken as it is stored. Whether it is the true walk is the separate
check `PayWalk.walkOK`. -/
namespace GapRow
open PayWalk PayPack ExactGap

-- The elaborator may evaluate powers up to 2^374 here. The kernel does not read this option.
set_option exponentiation.threshold 512

variable {n : ℕ}

/-- The body of `PayTab.signed`, for any table of feature rows. -/
def signed (row : Fin n → List ℕ) (i : Fin n) : FreeRound.Vec :=
  fun j => (((row i)[j.val]?.getD 0 : ℕ) : ℤ) - 2^42

/-- The body of `PaySite.psi`, for any tables of rows and walks. -/
def psi (row : Fin n → List ℕ) (walk : Fin n → Walk n) (i : Fin n) : FreeRound.Vec :=
  psiFrom (signed row) i (walk i)

/-- Add `w` times a feature row to a running row. -/
def mix (w : ℕ) : List ℕ → List ℕ → List ℕ
  | f::fs, s::ss => Nat.add (Nat.mul w f) s :: mix w fs ss
  | _, _ => []

/-- The first `k` entries of the running row are `p` times the feature plus `c`. -/
def meet (p c : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | k+1, s::ss, f::fs => Nat.beq s (Nat.add (Nat.mul p f) c) && meet p c k ss fs
  | _+1, _, _ => false

/-- A step with continuation weight `z` and closing weight `Q-z` after incoming mass `p`, with `k` powers of `Q` still to
go. 649613804 is `Q-A`. -/
def step (z p k : ℕ) : ℕ :=
  Nat.mul 649613804 (Nat.mul p (Nat.mul (Nat.sub 1073741824 z) (Nat.pow 2 (Nat.mul 30 k))))

/-- The last cell closes with all the mass that is left. -/
def last (p : ℕ) : ℕ := Nat.mul 649613804 p

/-- `Q^11`. -/
def scale : ℕ := Nat.pow 2 (Nat.mul 30 11)

/-- `gapOffset` less the share `A*Q^10` of the feature bias `2^42`. -/
def level : ℕ := Nat.sub (Nat.pow 2 374)
  (Nat.mul 4398046511104 (Nat.mul 424128020 (Nat.pow 2 (Nat.mul 30 10))))

/-- The stored row `g` plus the eleven weighted rows. -/
def load (r : Fin 11 → List ℕ) (z : Fin 11 → ℕ) (g : List ℕ) : List ℕ :=
  let p1 := z 0
  let p2 := Nat.mul p1 (z 1)
  let p3 := Nat.mul p2 (z 2)
  let p4 := Nat.mul p3 (z 3)
  let p5 := Nat.mul p4 (z 4)
  let p6 := Nat.mul p5 (z 5)
  let p7 := Nat.mul p6 (z 6)
  let p8 := Nat.mul p7 (z 7)
  let p9 := Nat.mul p8 (z 8)
  let p10 := Nat.mul p9 (z 9)
  mix (step (z 0) 1 9) (r 0) (mix (step (z 1) p1 8) (r 1) (mix (step (z 2) p2 7) (r 2)
    (mix (step (z 3) p3 6) (r 3) (mix (step (z 4) p4 5) (r 4) (mix (step (z 5) p5 4) (r 5)
      (mix (step (z 6) p6 3) (r 6) (mix (step (z 7) p7 2) (r 7) (mix (step (z 8) p8 1) (r 8)
        (mix (step (z 9) p9 0) (r 9) (mix (last p10) (r 10) g))))))))))

/-- One entry of `load`, with the eleven feature entries `F` and the stored entry `s`. -/
def total (F z : Fin 11 → ℕ) (s : ℕ) : ℕ :=
  let p1 := z 0
  let p2 := Nat.mul p1 (z 1)
  let p3 := Nat.mul p2 (z 2)
  let p4 := Nat.mul p3 (z 3)
  let p5 := Nat.mul p4 (z 4)
  let p6 := Nat.mul p5 (z 5)
  let p7 := Nat.mul p6 (z 6)
  let p8 := Nat.mul p7 (z 7)
  let p9 := Nat.mul p8 (z 8)
  let p10 := Nat.mul p9 (z 9)
  step (z 0) 1 9 * F 0 + (step (z 1) p1 8 * F 1 + (step (z 2) p2 7 * F 2 +
    (step (z 3) p3 6 * F 3 + (step (z 4) p4 5 * F 4 + (step (z 5) p5 4 * F 5 +
      (step (z 6) p6 3 * F 6 + (step (z 7) p7 2 * F 7 + (step (z 8) p8 1 * F 8 +
        (step (z 9) p9 0 * F 9 + (last p10 * F 10 + s))))))))))

/-- A stored weight is from 0 to `Q`, so natural subtraction loses nothing. -/
def fair (z : ℤ) : Bool := decide (0 ≤ z) && Nat.ble z.toNat 1073741824

def fairs (a : Walk n) : Bool := (List.finRange 11).all fun t => fair a.cells[t.val].2

def dest (a : Walk n) (t : Fin 11) : Fin n := a.cells[t.val].1
def mass (a : Walk n) (t : Fin 11) : ℕ := a.cells[t.val].2.toNat

/-- The check of one stored row `g` at site `i` with stored walk `a`. -/
def rowOK (row : Fin n → List ℕ) (i : Fin n) (a : Walk n) (g : List ℕ) : Bool :=
  fairs a && meet scale level 26 (load (fun t => row (dest a t)) (mass a) g) (row i)

/-! ## Reading the lists -/

theorem mix_nil (w : ℕ) (s : List ℕ) : mix w [] s = [] := rfl

theorem mix_stop (w : ℕ) (f : List ℕ) : mix w f [] = [] := by cases f <;> rfl

theorem mix_cons (w x y : ℕ) (f s : List ℕ) :
    mix w (x::f) (y::s) = (w * x + y) :: mix w f s := rfl

/-- An entry of the sum exists only if both lists have one, so no default is ever added. -/
theorem mix_get {w v j : ℕ} {f s : List ℕ} (h : (mix w f s)[j]? = some v) :
    ∃ t, f[j]? = some (f[j]?.getD 0) ∧ s[j]? = some t ∧ v = w * (f[j]?.getD 0) + t := by
  induction j generalizing f s with
  | zero =>
    rcases f with _|⟨x,f⟩
    · rw [mix_nil] at h
      simp at h
    rcases s with _|⟨y,s⟩
    · rw [mix_stop] at h
      simp at h
    rw [mix_cons,List.getElem?_cons_zero] at h
    exact ⟨y,rfl,rfl,(Option.some.inj h).symm⟩
  | succ j ih =>
    rcases f with _|⟨x,f⟩
    · rw [mix_nil] at h
      simp at h
    rcases s with _|⟨y,s⟩
    · rw [mix_stop] at h
      simp at h
    rw [mix_cons,List.getElem?_cons_succ] at h
    rw [List.getElem?_cons_succ,List.getElem?_cons_succ]
    exact ih h

theorem meet_get {p c k : ℕ} {s f : List ℕ} (h : meet p c k s f = true) {j : ℕ} (hj : j < k) :
    f[j]? = some (f[j]?.getD 0) ∧ s[j]? = some (p * (f[j]?.getD 0) + c) := by
  induction k generalizing s f j with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    rcases s with _|⟨y,s⟩
    · exact absurd h Bool.false_ne_true
    rcases f with _|⟨x,f⟩
    · exact absurd h Bool.false_ne_true
    have z : (Nat.beq y (Nat.add (Nat.mul p x) c) && meet p c k s f) = true := h
    rw [Bool.and_eq_true] at z
    rcases j with _|j
    · exact ⟨rfl,congrArg some (Nat.eq_of_beq_eq_true z.1)⟩
    rw [List.getElem?_cons_succ,List.getElem?_cons_succ]
    exact ih z.2 (Nat.lt_of_succ_lt_succ hj)

theorem load_get {r : Fin 11 → List ℕ} {z : Fin 11 → ℕ} {g : List ℕ} {j v : ℕ}
    (h : (load r z g)[j]? = some v) :
    ∃ s, (∀ t, (r t)[j]? = some ((r t)[j]?.getD 0)) ∧ g[j]? = some s ∧
      v = total (fun t => (r t)[j]?.getD 0) z s := by
  obtain ⟨_,h0,k0,e0⟩ := mix_get h
  obtain ⟨_,h1,k1,e1⟩ := mix_get k0
  obtain ⟨_,h2,k2,e2⟩ := mix_get k1
  obtain ⟨_,h3,k3,e3⟩ := mix_get k2
  obtain ⟨_,h4,k4,e4⟩ := mix_get k3
  obtain ⟨_,h5,k5,e5⟩ := mix_get k4
  obtain ⟨_,h6,k6,e6⟩ := mix_get k5
  obtain ⟨_,h7,k7,e7⟩ := mix_get k6
  obtain ⟨_,h8,k8,e8⟩ := mix_get k7
  obtain ⟨_,h9,k9,e9⟩ := mix_get k8
  obtain ⟨s,h10,k10,e10⟩ := mix_get k9
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  refine ⟨s,fun t => ?_,k10,rfl⟩
  fin_cases t
  exacts [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10]

/-! ## The arithmetic -/

theorem castQ : (1073741824 : ℤ) = Q := by norm_num [Q]

theorem castGap : (649613804 : ℤ) = Q - A := by norm_num [Q,A]

theorem powQ (k : ℕ) : (2 : ℤ)^(30*k) = Q^k := by
  rw [pow_mul]
  norm_num [Q]

theorem cast_step {z : ℕ} (h : z ≤ 1073741824) (p k : ℕ) :
    ((step z p k : ℕ) : ℤ) = (Q-A) * (p * ((Q-z) * Q^k)) := by
  simp only [step,Nat.mul_eq,Nat.sub_eq,Nat.pow_eq]
  push_cast [Nat.cast_sub h]
  rw [powQ,castQ,castGap]

theorem cast_last (p : ℕ) : ((last p : ℕ) : ℤ) = (Q-A) * p := by
  rw [last,Nat.mul_eq,Nat.cast_mul,Nat.cast_ofNat,castGap]

theorem cast_scale : ((scale : ℕ) : ℤ) = Q * Q^10 := by decide +kernel

theorem cast_level : ((level : ℕ) : ℤ) = gapOffset - 2^42 * (A * Q^10) := by decide +kernel

/-- Eleven closes in the nested form of `accumFrom`. -/
def nest (c z : Fin 11 → ℤ) : ℤ :=
  (Q-z 0)*c 0*Q^9 + z 0*((Q-z 1)*c 1*Q^8 + z 1*((Q-z 2)*c 2*Q^7 + z 2*((Q-z 3)*c 3*Q^6 +
    z 3*((Q-z 4)*c 4*Q^5 + z 4*((Q-z 5)*c 5*Q^4 + z 5*((Q-z 6)*c 6*Q^3 + z 6*((Q-z 7)*c 7*Q^2 +
      z 7*((Q-z 8)*c 8*Q^1 + z 8*((Q-z 9)*c 9*Q^0 + z 9*c 10)))))))))

theorem accum_step (a : Walk n) (f : Fin n → ℤ) (k t : ℕ) (h : t+(k+1) < 11) :
    accumFrom a f (k+1) t h = (Q-a.cells[t].2)*f a.cells[t].1*Q^k +
      a.cells[t].2*accumFrom a f k (t+1) (by omega) := by
  rw [← power_eq k (by omega)]
  rfl

theorem psi_nest (φ : Fin n → FreeRound.Vec) (i : Fin n) (a : Walk n) (j : Fin 26) :
    psiFrom φ i a j = Q*Q^10*φ i j -
      (Q-A)*nest (fun t => φ a.cells[t.val].1 j) (fun t => a.cells[t.val].2) := by
  unfold psiFrom
  rw [power_eq,accum_step,accum_step,accum_step,accum_step,accum_step,accum_step,accum_step,
    accum_step,accum_step,accum_step]
  rfl

-- One polynomial identity of eleven steps.
set_option maxHeartbeats 1000000 in
/-- An accepted entry is the free gap. The feature biases leave `2^42*A*Q^10`, since the masses of
all eleven closes add up to `Q^10` for any weights. -/
theorem entry_sound {F z : Fin 11 → ℕ} {f s : ℕ} (hz : ∀ t, z t ≤ 1073741824)
    (h : total F z s = scale * f + level) :
    Q*Q^10*((f : ℤ)-2^42) - (Q-A)*nest (fun t => (F t : ℤ)-2^42) (fun t => (z t : ℤ)) =
      (s : ℤ) - gapOffset := by
  have w := fun t => cast_step (hz t)
  have t : ((total F z s : ℕ) : ℤ) = ((scale * f + level : ℕ) : ℤ) := congrArg Nat.cast h
  simp only [total,Nat.mul_eq,Nat.cast_add,Nat.cast_mul,w,cast_last,cast_scale,cast_level,
    Nat.cast_one] at t
  simp only [nest]
  linear_combination (-1 : ℤ) * t

theorem fair_sound {z : ℤ} (h : fair z = true) :
    ((z.toNat : ℕ) : ℤ) = z ∧ z.toNat ≤ 1073741824 := by
  rw [fair,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨Int.toNat_of_nonneg h.1,Nat.le_of_ble_eq_true h.2⟩

/-- All 26 entries of an accepted row are the values of the unchanged `PayWalk.psiFrom`, for the
walk `a` as stored. No premise about the walk is needed. -/
theorem row_sound {row : Fin n → List ℕ} {i : Fin n} {a : Walk n} {g : List ℕ}
    (ok : rowOK row i a g = true) (j : Fin 26) :
    psiFrom (signed row) i a j = ((g[j.val]?.getD 0 : ℕ) : ℤ) - gapOffset := by
  rw [rowOK,Bool.and_eq_true] at ok
  have all : ((List.finRange 11).all fun t => fair a.cells[t.val].2) = true := ok.1
  have weight (t : Fin 11) := fair_sound (List.all_eq_true.mp all t (List.mem_finRange t))
  have eq : (fun t : Fin 11 => a.cells[t.val].2) = fun t => ((mass a t : ℕ) : ℤ) :=
    funext fun t => (weight t).1.symm
  obtain ⟨s,_,hs,e⟩ := load_get (meet_get ok.2 j.isLt).2
  have b := entry_sound (fun t => (weight t).2) e.symm
  rw [psi_nest,hs,eq]
  exact b

/-- Every entry the check adds is present: in the row of the site, in the rows of all eleven cells
and in the stored row. A missing row reads as the empty list, so it is refused and not read as
zero. -/
theorem row_present {row : Fin n → List ℕ} {i : Fin n} {a : Walk n} {g : List ℕ}
    (ok : rowOK row i a g = true) (j : Fin 26) :
    ((row i)[j.val]?).isSome = true ∧
      (∀ t, ((row (dest a t))[j.val]?).isSome = true) ∧ (g[j.val]?).isSome = true := by
  have here {o : Option ℕ} {v : ℕ} (h : o = some v) : o.isSome = true := by
    rw [h]
    rfl
  rw [rowOK,Bool.and_eq_true] at ok
  have own := meet_get ok.2 j.isLt
  obtain ⟨s,cells,hs,_⟩ := load_get own.2
  exact ⟨here own.1,fun t => here (cells t),here hs⟩

end GapRow
