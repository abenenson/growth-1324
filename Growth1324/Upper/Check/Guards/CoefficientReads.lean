import Growth1324.Upper.Check.Guards.CoefficientRounding

open Assembly FreeRound Graph.Binding Graph.Binding.Mask
namespace Coefficient

variable {n : ℕ} (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ)

/-- In the payment layout the six auxiliary coordinates occupy indices 20 through 25. -/
def get (x : ℤ) : Option Vec :=
  if x = 0 then some unitRow
  else if x < 0 then
    if p.coarse c then u.label (-x).toNat else some (b.label (-x).toNat)
  else
    let t := (x.toNat - 1)/8
    let s := (x.toNat - 1)%8
    if p.coarse c = true ∧ p.coarse t = false then u.dest t s else some (b.out t s)

def narrow (x : ℤ) :=
  p.coarse c || (decide (0 < x) && p.coarse ((x.toNat - 1)/8))

def padded (width : ℕ) (w : Vec) :=
  decide (∀ j : Field, width ≤ j.val → j.val < 20 → w j = 0)

def same (width : ℕ) (a : Row) : Option Vec → Bool
  | none => false
  | some w => padded width w && PayCheck.every (fun j => decide (a j = unpack w j))

theorem get_read (x : ℤ) (i : Fin n) (one : unpack (b.φ i) 0 = 1) :
    eval (unpack (b.φ i)) (unpack ((get b p u c x).getD (fun _ => 0))) =
      RootBinding.read p (decodedData b u) c x i := by
  unfold get RootBinding.read
  by_cases hz : x = 0
  · rw [ite_eq_left hz,ite_eq_left hz]
    exact eval_unit _ one
  rw [ite_eq_right hz,ite_eq_right hz,eval_word]
  by_cases hn : x < 0
  · rw [ite_eq_left hn,ite_eq_left hn]
    split <;> rfl
  rw [ite_eq_right hn,ite_eq_right hn]
  dsimp only
  split <;> rfl

theorem same_exact {width : ℕ} {a : Row} {w : Option Vec} (h : same width a w = true) :
    a = unpack (w.getD (fun _ => 0)) := by
  cases w with
  | none => contradiction
  | some w =>
    rw [same,Bool.and_eq_true] at h
    change a = unpack w
    funext j
    have hj := PayCheck.all_sites.mp h.2 j
    exact of_decide_eq_true hj

variable (P : Bool → Policy) (D : Tier n) (v : Block D) (E : Expansion D)

def reads :=
  PayCheck.every fun r : Fin 8 =>
    same (P (narrow p c (v.code r))).width (input D v E r) (get b p u c (v.code r))

theorem reading (hs : sites b (P (p.coarse c)) = true) (hb : basis b D E = true)
    (h : reads b p u c P D v E = true) :
    readOK b D v p u c = true := by
  apply decide_eq_true
  intro r i
  have site : siteOK (P (p.coarse c)) (unpack (b.φ i)) = true := PayCheck.all_sites.mp hs i
  unfold siteOK at site
  rw [← eval_input b D v E hb,same_exact (PayCheck.all_sites.mp h r)]
  exact (get_read b p u c _ i (of_decide_eq_true site).2.2.1).symm

def smallBlock (d : Tables) :=
  routeOK d p c v.coarse v.code && coeffOK D v && reads b p u c P D v E &&
    store b (P (p.coarse c)) D v E p c
/-- With the site and basis checks, the small block test implies the full block guard. -/
theorem original (d : Tables) (hs : sites b (P (p.coarse c)) = true)
    (hb : basis b D E = true) (h : smallBlock b p u c P D v E d = true) :
    blockGuard b D v d p u c = true := by
  simp only [smallBlock,Bool.and_eq_true] at h
  simp only [blockGuard,Bool.and_eq_true]
  exact ⟨⟨h.1.1,reading b p u c P D v E hs hb h.1.2⟩,
    storage b _ D v E p c hs hb h.2⟩

end Coefficient
