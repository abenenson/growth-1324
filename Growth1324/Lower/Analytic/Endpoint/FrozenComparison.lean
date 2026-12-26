module

public import Growth1324.Lower.Analytic.Labels.Equations.InitialStates

/-! # First-order comparison with a frozen model at the turn -/
@[expose] public section
namespace Domino.Motif.Eight
open Forest Weights Filter Topology Set
noncomputable section


variable {w : ℝ} {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A left-hand observable and a model agree to first order. The actual
observable need not be defined by a convergent sum at the endpoint. -/
def Tracks (w : ℝ) (f g : ℝ → E) :=
  ∃ l d, f =ᶠ[𝓝[<] w] l ∧ l w = g w ∧
    HasDerivWithinAt l d (Iio w) w ∧ HasDerivAt g d w

variable {f g : ℝ → E} {a b : ℝ → F}

theorem tracks_const (c : E) : Tracks w (fun _ ↦ c) (fun _ ↦ c) := by
  exact ⟨_,_,EventuallyEq.rfl,rfl,(hasDerivAt_const w c).hasDerivWithinAt,hasDerivAt_const w c⟩

theorem Tracks.congr (h : Tracks w f g) {r : ℝ → E} (e : r =ᶠ[𝓝[<] w] f) :
    Tracks w r g := by
  obtain ⟨l,d,p,u,v,h⟩ := h
  exact ⟨l,d,e.trans p,u,v,h⟩

theorem Tracks.pair (h : Tracks w f g) (k : Tracks w a b) :
    Tracks w (fun x ↦ (f x,a x)) (fun x ↦ (g x,b x)) := by
  obtain ⟨l,d,p,u,v,h⟩ := h
  obtain ⟨r,e,q,i,j,k⟩ := k
  exact ⟨_,_,(p.and q).mono fun _ z ↦ Prod.ext z.1 z.2,Prod.ext u i,v.prodMk j,h.prodMk k⟩

theorem Tracks.map (h : Tracks w f g) {P : E → F} (d : DifferentiableAt ℝ P (g w)) :
    Tracks w (fun x ↦ P (f x)) (fun x ↦ P (g x)) := by
  obtain ⟨l,u,p,e,a,h⟩ := h
  exact ⟨_,_,p.fun_comp P,congrArg P e,d.hasFDerivAt.comp_hasDerivWithinAt_of_eq w a e.symm,
    d.hasFDerivAt.comp_hasDerivAt w h⟩

theorem Tracks.add (h : Tracks w f g) {a b : ℝ → E} (k : Tracks w a b) :
    Tracks w (fun x ↦ f x + a x) (fun x ↦ g x + b x) := by
  exact (h.pair k).map (P := fun z ↦ z.1+z.2) (by fun_prop)

theorem Tracks.limit (h : Tracks w f g) : Tendsto f (𝓝[<] w) (𝓝 (g w)) := by
  obtain ⟨l,d,p,e,v,_⟩ := h
  rw [← e]
  exact v.continuousWithinAt.tendsto.congr' p.symm

theorem Tracks.sum {ι : Type} {I : Finset ι} {a b : ι → ℝ → E}
    (h : ∀ i ∈ I, Tracks w (a i) (b i)) :
    Tracks w (fun x ↦ ∑ i ∈ I, a i x) (fun x ↦ ∑ i ∈ I, b i x) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tracks_const _
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

variable {r u t v : ℝ → ℝ}

theorem Tracks.mul (h : Tracks w r u) (k : Tracks w t v) :
    Tracks w (fun x ↦ r x * t x) (fun x ↦ u x * v x) := by
  exact (h.pair k).map (P := fun z ↦ z.1*z.2) (by fun_prop)

theorem Tracks.sub (h : Tracks w r u) (k : Tracks w t v) :
    Tracks w (fun x ↦ r x - t x) (fun x ↦ u x - v x) := by
  exact (h.pair k).map (P := fun z ↦ z.1-z.2) (by fun_prop)

theorem Tracks.div (h : Tracks w r u) (k : Tracks w t v) (nz : v w ≠ 0) :
    Tracks w (fun x ↦ r x / t x) (fun x ↦ u x / v x) := by
  exact (h.pair k).map (P := fun z ↦ z.1/z.2) (by fun_prop (disch := exact nz))

theorem tracks_id : Tracks w id id := by
  exact ⟨_,_,EventuallyEq.rfl,rfl,(hasDerivAt_id w).hasDerivWithinAt,hasDerivAt_id w⟩

theorem tracks_flat (h : HasDerivWithinAt f 0 (Iio w) w) :
    Tracks w f (fun _ ↦ f w) := by
  exact ⟨_,_,EventuallyEq.rfl,rfl,h,hasDerivAt_const _ _⟩

variable {A B C L : ℝ → Six}

def Follows (w : ℝ) (A B : ℝ → Six) :=
  Tracks w (fun x ↦ pack (A x)) (fun x ↦ pack (B x))

theorem follows_const (c : Six) : Follows w (fun _ ↦ c) (fun _ ↦ c) := by
  exact tracks_const _

theorem Follows.congr (h : Follows w A B) (e : C =ᶠ[𝓝[<] w] A) : Follows w C B := by
  exact Tracks.congr h (e.fun_comp pack)

theorem Follows.plus (h : Follows w A B) (k : Follows w C L) :
    Follows w (fun x ↦ (A x).plus (C x)) (fun x ↦ (B x).plus (L x)) := by
  exact Tracks.add h k

theorem Follows.scale (h : Follows w A B) (k : Tracks w r u) :
    Follows w (fun x ↦ (A x).scale (r x)) (fun x ↦ (B x).scale (u x)) := by
  exact (k.pair h).map (P := fun z ↦ z.1 • z.2) (by fun_prop)

theorem Follows.cat (h : Follows w A B) (k : Follows w C L) :
    Follows w (fun x ↦ (A x).cat (C x)) (fun x ↦ (B x).cat (L x)) := by
  exact (Tracks.pair h k).map (P := fun z ↦ pack ((unpack z.1).cat (unpack z.2)))
    (by dsimp only [pack,Six.cat,unpack]; fun_prop)

theorem Follows.restore (h : Follows w A B) (k : Tracks w t v) (j : Tracks w r u) :
    Follows w (fun x ↦ Eight.restore (t x) (r x) (A x))
      (fun x ↦ Eight.restore (v x) (u x) (B x)) := by
  exact (k.pair (j.pair h)).map
    (P := fun z ↦ pack (Eight.restore z.1 z.2.1 (unpack z.2.2)))
    (by dsimp only [pack,Eight.restore,unpack]; fun_prop)

theorem follows_sum {ι : Type} {I : Finset ι} {a b : ℝ → ι → Six}
    (h : ∀ i ∈ I, Follows w (fun x ↦ a x i) (fun x ↦ b x i)) :
    Follows w (fun x ↦ sumSix I (a x)) (fun x ↦ sumSix I (b x)) := by
  exact Tracks.sum (a := fun i x ↦ pack (a x i)) (b := fun i x ↦ pack (b x i)) h

theorem Follows.empty (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).empty) (fun x ↦ (B x).empty) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).empty) (by unfold unpack; fun_prop)

theorem Follows.single (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).single) (fun x ↦ (B x).single) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).single) (by unfold unpack; fun_prop)

theorem Follows.val (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).val) (fun x ↦ (B x).val) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).val) (by unfold unpack; fun_prop)

theorem Follows.l (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).l) (fun x ↦ (B x).l) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).l) (by unfold unpack; fun_prop)

theorem Follows.tree (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).tree) (fun x ↦ (B x).tree) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).tree) (by unfold unpack; fun_prop)

theorem Follows.ll (h : Follows w A B) :
    Tracks w (fun x ↦ (A x).ll) (fun x ↦ (B x).ll) := by
  exact Tracks.map h (P := fun z ↦ (unpack z).ll) (by unfold unpack; fun_prop)

theorem follows_mk
    (h0 : Tracks w (fun x ↦ (A x).empty) (fun x ↦ (B x).empty))
    (h1 : Tracks w (fun x ↦ (A x).single) (fun x ↦ (B x).single))
    (h2 : Tracks w (fun x ↦ (A x).val) (fun x ↦ (B x).val))
    (h3 : Tracks w (fun x ↦ (A x).l) (fun x ↦ (B x).l))
    (h4 : Tracks w (fun x ↦ (A x).tree) (fun x ↦ (B x).tree))
    (h5 : Tracks w (fun x ↦ (A x).ll) (fun x ↦ (B x).ll))
    : Follows w A B := by
  exact (h0.pair (h1.pair h2)).pair (h3.pair (h4.pair h5))

theorem Tracks.cs (k : Tracks w t v) (hw : 0 < w) :
    Tracks w (fun x ↦ chosen.cs x (t x)) (fun x ↦ chosen.cs x (v x)) := by
  exact ((tracks_const chosen.x).mul k).mul ((tracks_const 1).add
    ((tracks_const 1).div tracks_id hw.ne'))

theorem Tracks.h (k : Tracks w t v) :
    Tracks w (fun x ↦ chosen.H x (t x)) (fun x ↦ chosen.H x (v x)) := by
  exact (tracks_id.pair k).map (P := fun z ↦ chosen.H z.1 z.2)
    (by unfold H dl dt dll leafExtra treeExtra twoExtra; fun_prop)

theorem Tracks.red (k : Tracks w t v) (hw : 0 < w) :
    Tracks w (fun x ↦ redDiv (t x) x) (fun x ↦ redDiv (v x) x) := by
  exact k.h.sub (k.cs hw)

theorem Follows.linear (h : Follows w A B) (k : Tracks w t v) :
    Tracks w (fun x ↦ chosen.J x (t x) (A x)) (fun x ↦ chosen.J x (v x) (B x)) := by
  exact (tracks_id.pair (k.pair h)).map
    (P := fun z ↦ chosen.J z.1 z.2.1 (unpack z.2.2))
    (by dsimp only [J,unpack,dl,dt,dll,leafExtra,treeExtra,twoExtra]; fun_prop)

theorem Follows.reroot (h : Follows w A B) (k : Tracks w t v) (j : Tracks w r u)
    (hw : 0 < w) (nz : redDiv (v w) w ≠ 0) :
    Follows w (fun x ↦ Eight.reroot x (t x) (r x) (A x))
      (fun x ↦ Eight.reroot x (v x) (u x) (B x)) := by
  exact h.restore k (((h.linear k).sub ((k.cs hw).mul j)).div (k.red hw) nz)

theorem Tracks.ne {a : E} (h : Tracks w f g) (e : g w ≠ a) :
    ∀ᶠ x in 𝓝[<] w, f x ≠ a := by
  exact h.limit.eventually (isOpen_ne.mem_nhds e)

end
end Domino.Motif.Eight
