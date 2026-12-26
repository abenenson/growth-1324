module

public import Growth1324.Lower.Analytic.Slope.Packed.Cells.StagedComparison
public import Growth1324.Lower.Data.Slope.RedSeries
public import Growth1324.Lower.Analytic.Slope.Rows.ChosenDataTests

/-! # The check of the empty labels, with the red root in strict arithmetic

`nilOk` reads its three vectors at the red root only through their coefficients below
the length. `Strict` finds these coefficients exactly. So `nilOk` follows from closed Booleans of four kinds: the orders
of the value series, the three vectors against literals, the packed vectors around the literals, and the packed steps
over the depths. The Boolean `nilOk` and its arguments are unchanged. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack.Nil
open Det Forest Strict
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. `nilOk` depends on the coefficients below the length -/

section Length
variable {n : ℕ}

def Same (a b : Ser n Num) : Prop := ∀ k < n, a.co k = b.co k

theorem gatherZ_same {f g : ℕ → ℤ} : ∀ {m : ℕ}, (∀ k < m, f k = g k) → gatherZ f m = gatherZ g m
  | 0, _ => rfl
  | m+1, h => by
    simp only [gatherZ]
    rw [gatherZ_same fun k hk ↦ h k (Nat.lt_succ_of_lt hk),h m (Nat.lt_succ_self m)]

theorem gatherN_same {f g : ℕ → ℕ} : ∀ {m : ℕ}, (∀ k < m, f k = g k) → gatherN f m = gatherN g m
  | 0, _ => rfl
  | m+1, h => by
    simp only [gatherN]
    rw [gatherN_same fun k hk ↦ h k (Nat.lt_succ_of_lt hk),h m (Nat.lt_succ_self m)]

theorem roundS_same {a b : Ser n Num} (h : Same a b) : roundS n a = roundS n b := by
  have c : gatherZ (fun k ↦ roundC (a.co k)) n = gatherZ (fun k ↦ roundC (b.co k)) n :=
    gatherZ_same fun k hk ↦ congrArg roundC (h k hk)
  have r : gatherN (fun k ↦ roundR (a.co k)) n = gatherN (fun k ↦ roundR (b.co k)) n :=
    gatherN_same fun k hk ↦ congrArg roundR (h k hk)
  have g : gatherN (fun k ↦ (roundC (a.co k)).natAbs) n = gatherN (fun k ↦ (roundC (b.co k)).natAbs) n :=
    gatherN_same fun k hk ↦ congrArg (fun x ↦ (roundC x).natAbs) (h k hk)
  rw [roundS,roundS,c,r,g]

theorem covers_same {l m : ℕ} {a b : ℕ → Num} {P : Pk} (h : ∀ k < m, a k = b k) : covers l m a P = covers l m b P := by
  unfold covers
  congr 2
  funext k
  by_cases le : m ≤ k
  · simp only [decide_eq_true le,Bool.true_or]
  rw [h k (Nat.lt_of_not_le le)]

variable {V W : Vec (Ser n Num)} (h : VecRel Same V W)
include h

theorem roundV_same : roundV n V = roundV n W := by
  rw [roundV,roundV,roundS_same h.empty,roundS_same h.single,roundS_same h.val,roundS_same h.l,roundS_same h.tree,
    roundS_same h.ll]

theorem coversV_same (p : V6) : coversV n n V p = coversV n n W p := by
  rw [coversV,coversV,covers_same h.empty,covers_same h.single,covers_same h.val,covers_same h.l,covers_same h.tree,
    covers_same h.ll]
end Length

/-- The part of `nilOk` at the first site that compares the packed vectors with their cells. -/
def nilCov (n : ℕ) (T Q L : Vec (Ser n Num)) : Bool :=
  useV (roundV n T) fun a ↦ useV (roundV n Q) fun q ↦ useV (roundV n L) fun e ↦
    coversV n n T a && (coversV n n Q q && coversV n n L e)

/-- The rest: the same comparison at the second site, and the packed steps over the depths. -/
def nilRest {n l : ℕ} (T Q L : Vec (Ser n Num)) (G : Frame (Ser l Num)) (w : Ser l Num) (E : Env) : Bool :=
  useV (roundV n T) fun a ↦ useV (roundV n Q) fun q ↦ useV (roundV n L) fun e ↦
    useV (roundV l ((G.fullA w).scale G.t)) fun a' ↦ useV (roundV l (G.fullQ w)) fun q' ↦
      useV (roundV l (G.last (lastCells (gateFour 0)))) fun e' ↦
        (coversV l l ((G.fullA w).scale G.t) a' && (coversV l l (G.fullQ w) q' &&
          coversV l l (G.last (lastCells (gateFour 0))) e')) &&
            nilRun E ⟨e,zeroV,e',zeroV⟩ ⟨a,zeroV,a',zeroV⟩ 0 ⟨q,zeroV,q',zeroV⟩ E.nils

theorem nilOk_same {n l : ℕ} {F : Frame (Ser n Num)} {u : Ser n Num} {T Q L : Vec (Ser n Num)} {G : Frame (Ser l Num)}
    {w : Ser l Num} {E : Env} (hT : VecRel Same ((F.fullA u).scale F.t) T) (hQ : VecRel Same (F.fullQ u) Q)
    (hL : VecRel Same (F.last (lastCells (gateFour 0))) L) (c : nilCov n T Q L = true)
    (r : nilRest T Q L G w E = true) : nilOk F u G w E = true := by
  simp only [nilCov,useV_eq] at c
  simp only [nilRest,useV_eq] at r
  simp only [nilOk,useV_eq]
  rw [roundV_same hT,roundV_same hQ,roundV_same hL,coversV_same hT,coversV_same hQ,coversV_same hL,c,Bool.true_and]
  exact r

/-! ## 2. Strict series against literal pairs -/

theorem lit_at (M : List (ℤ × ℤ)) (k : ℕ) :
    (litN M).getD k 0 = cell (M.getD k (0,0)).1 (M.getD k (0,0)).2 := by
  rw [litN,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases M[k]? <;> rfl

/-- Compare both ends at indices below `n`, using `(0,0)` for missing literal pairs. -/
def agreeL (n : ℕ) (l : List Cl) (M : List (ℤ × ℤ)) : Bool :=
  Nat.rec (motive := fun _ ↦ Bool) true (fun k ih ↦ ih && (decide ((at' l k).lo = (M.getD k (0,0)).1) &&
    decide ((at' l k).hi = (M.getD k (0,0)).2))) n

theorem agreeL_eq {n : ℕ} {l : List Cl} {M : List (ℤ × ℤ)} (h : agreeL n l M = true) :
    ∀ k < n, (at' l k).num = (litN M).getD k 0 := by
  induction n with
  | zero => exact fun k hk ↦ absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨c,d⟩ := (Bool.and_eq_true _ _).mp b
    have c := of_decide_eq_true c
    have d := of_decide_eq_true d
    intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|e
    · exact ih a k lt
    rw [e,lit_at,Cl.num,c,d]

section Compare
variable {n : ℕ}

/-- The strict series is evaluated once. -/
def agree (x : SSer n) (M : List (ℤ × ℤ)) : Bool :=
  SSer.rec (motive := fun _ ↦ Bool) (fun l ↦ agreeL n l M) x
def agreeV (V : Vec (SSer n)) (M : Vec (List (ℤ × ℤ))) : Bool :=
  agree V.empty M.empty && (agree V.single M.single && (agree V.val M.val && (agree V.l M.l &&
    (agree V.tree M.tree && agree V.ll M.ll))))

/-- The interval vector of a literal. -/
def serV (n : ℕ) (M : Vec (List (ℤ × ℤ))) : Vec (Ser n Num) :=
  ⟨⟨litN M.empty⟩,⟨litN M.single⟩,⟨litN M.val⟩,⟨litN M.l⟩,⟨litN M.tree⟩,⟨litN M.ll⟩⟩

theorem agree_same {x : SSer n} {y : Ser n Num} {M : List (ℤ × ℤ)} (r : RS x y) (h : agree x M = true) :
    Same y ⟨litN M⟩ := by
  obtain ⟨l⟩ := x
  exact fun k hk ↦ (r.co k hk).trans (agreeL_eq h k hk)

theorem agreeV_same {V : Vec (SSer n)} {W : Vec (Ser n Num)} {M : Vec (List (ℤ × ℤ))} (r : VecRel RS V W)
    (h : agreeV V M = true) : VecRel Same W (serV n M) := by
  simp only [agreeV,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨agree_same r.empty h₀,agree_same r.single h₁,agree_same r.val h₂,agree_same r.l h₃,agree_same r.tree h₄,
    agree_same r.ll h₅⟩
end Compare

/-! ## 3. The red root -/

/-- The strict frame at the red root. -/
def rootS : Frame (SSer 19) := frameOf conS (varS rootC)

def redTOk : Bool := lits redL fun l ↦ agreeV ((rootS.fullA ⟨l⟩).scale rootS.t) redT
def redQOk : Bool := lits redL fun l ↦ agreeV (rootS.fullQ ⟨l⟩) redQ
def redZOk : Bool := agreeV (rootS.last (lastCells (gateFour 0))) redZ
def redCov : Bool := nilCov 19 (serV 19 redT) (serV 19 redQ) (serV 19 redZ)
def redRest : Bool :=
  nilRest (serV 19 redT) (serV 19 redQ) (serV 19 redZ) deepF (Det.con (hull scaleData.deep.mid)) env

/-- The value series at the red root is the literal list. -/
theorem jet_lit (h : ∀ j < 18, orderS rootC j redL = true) : rootJet 18 scaleData = ⟨litN redL⟩ ∧ Ord redL :=
  jet_strict (holds_good rootC_sound) ⟨rfl,by decide⟩ rfl 18 ready_jet h

/-- THE CHECK OF THE EMPTY LABELS, as it was stated, from the strict evaluations. -/
theorem nil_ok_of (h : ∀ j < 18, orderS rootC j redL = true) (t : redTOk = true) (q : redQOk = true)
    (z : redZOk = true) (c : redCov = true) (g : redRest = true) :
    nilOk (rootFrame 19) (rootJet 18 scaleData) deepF (Det.con (hull scaleData.deep.mid)) env = true := by
  obtain ⟨e,o⟩ := jet_lit h
  obtain ⟨l,ev,r⟩ := lits_rel 19 o
  rw [← e] at r
  have rt := ready_root
  simp only [rootTest,Bool.and_eq_true] at rt
  have H := serHom (n := 19) (by norm_num) (holds_good rootC_sound)
  have f : FrameHom RS rootS (rootFrame 19) := frame_hom H rt.1
  have s := solves_hom H f r rt.2.1
  have Z := last_hom H f (local_good plain_sound)
  have C := whole_hom H f (local_good plain_sound)
  have A := H.sound.vscale f.t (H.sound.vrestore f.K.y f.t r (completeRel H.sound f.K f.t f.u r Z C s))
  have Q := fullRel H.sound f.K f.t f.u r Z C s
  have t' : agreeV ((rootS.fullA ⟨l⟩).scale rootS.t) redT = true :=
    (ev Bool fun l ↦ agreeV ((rootS.fullA ⟨l⟩).scale rootS.t) redT).symm.trans t
  have q' : agreeV (rootS.fullQ ⟨l⟩) redQ = true :=
    (ev Bool fun l ↦ agreeV (rootS.fullQ ⟨l⟩) redQ).symm.trans q
  exact nilOk_same (agreeV_same A t') (agreeV_same Q q')
    (agreeV_same (last_hom H f (local_good (last_sound (gate_reads 0)))) z) c g

end
end Domino.Motif.Eight.Arith.Pack.Nil
