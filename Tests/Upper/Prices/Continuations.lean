import Growth1324.Upper.Prices.SignedSum
import Tests.Upper.Reader

open StanleyWilf RootCut RootBinding Scan Signed.Gap.RealGap
open Graph.Binding Graph.Binding.Mask
open Contour (Site Word)
noncomputable section
namespace BindingControls

def leaf := Graph.Forest.n .z .z

theorem reversed : Graph.rootKey [true,false] = none ∧
    Graph.rootKey (bits [true,false]) = some (Graph.shortKey leaf) := by
  exact ⟨rfl,rfl⟩

theorem noEmptyRoot (d : Tables) : Graph.rootKey (bits []) = none ∧
    readRoot d (bits []) = some 0 ∧ readRoot d (bits []) ≠ some (finish 1) := by
  exact ⟨rfl,rfl,by change (some (0 : ℤ)) ≠ some (-1); decide⟩

theorem noSwap {c : Forest} {u v : Word} (m : RootStep.Matches c u)
    (r : RootStep.Matches c v) (hne : u ≠ v) :
    Graph.tag (bits u) ≠ Graph.tag (bits v) := by
  intro h
  have t := congrArg bits (Graph.tag_inj (legal m) (legal r) h)
  rw [undo,undo] at t
  exact hne t

theorem noClose : ¬ Graph.Legal (bits [true,false]) ∧ ¬ Graph.Legal (bits [false,true]) := by
  constructor
  · intro h
    rcases h.2.1 with q | q <;> simp [bits,Graph.LastOpen] at q
  · intro h
    have := h.1
    contradiction

theorem bareStop (p : Graph.Forest) (u : Word) (a : Fin 8) (hp : p = .z) :
    Graph.stop (Graph.longKey p (bits u)) a.val = .done (Graph.tag (bits u)) ∧
    Graph.stop (Graph.longKey p (bits u)) a.val ≠ .done 0 := by
  subst p
  exact ⟨rfl,fun h ↦ (Graph.tag_pos _).ne' (Graph.Next.done.inj h)⟩

theorem childZero (l : ℕ) (st : Graph.Stack) (a : Fin 8) (h : a.val ≠ 0) :
    Graph.stop ⟨l,.n leaf leaf,st⟩ a.val = .go ⟨l,leaf,(leaf,a.val)::st⟩ 0 ∧
    Graph.stop ⟨l,.n leaf leaf,st⟩ a.val ≠ .go ⟨l,leaf,(leaf,a.val)::st⟩ a.val := by
  exact ⟨rfl,fun bad ↦ h (Graph.Next.go.inj bad).2.symm⟩

theorem compressed (l s : ℕ) (a : Fin 8) (st : Graph.Stack) :
    Graph.stop ⟨l,.n leaf .z,(leaf,s)::st⟩ a.val =
      .go ⟨l,leaf,(leaf,min 7 (s+a.val))::st⟩ 0 := by
  rfl

theorem older (l s : ℕ) (a : Fin 8) (st : Graph.Stack) (h : 7 < s+a.val) :
    Graph.stop ⟨l,leaf,(leaf,s)::st⟩ a.val = .go ⟨l,leaf,st⟩ 7 ∧
    Graph.stop ⟨l,leaf,(leaf,s)::st⟩ a.val ≠ .go ⟨l,leaf,st⟩ (s+a.val) := by
  change Graph.Next.go ⟨l,leaf,st⟩ (min 7 (s+a.val)) = _ ∧
    Graph.Next.go ⟨l,leaf,st⟩ (min 7 (s+a.val)) ≠ _
  rw [min_eq_left h.le]
  exact ⟨rfl,fun bad ↦ h.ne (Graph.Next.go.inj bad).2⟩

theorem missingCopy {p : Plan} {c t s : ℕ} (hc : p.coarse c = true)
    (ht : p.coarse t = false) (hu : (p.usc t).testBit s = false) :
    ¬ Required p (p.coarse c) t s := by
  intro r
  have he := (r.2 hc ht).2
  rw [hu] at he
  contradiction

theorem carry (p : Plan) (c : ℕ) :
    jump c 8 = jump (c+1) 0 ∧ ¬ Used p c 8 := by
  constructor
  · unfold jump
    omega
  · exact fun h ↦ Nat.lt_irrefl _ h.2.1

variable {n : ℕ} (p : Plan) (T : Data n) (i : Fin n)

theorem unitOnly (c : ℕ) (h : T.tag 0 i ≠ 1) :
    read p T c (finish 0) i ≠ T.tag 0 i := by
  exact h.symm

theorem badCopy {t s : ℕ} (hs : Used p t s) (ht : p.coarse t = false)
    (hu : p.usc t < 256) (hm : (p.usc t).testBit s = true)
    (h : T.copy t s i < T.out t s i) : ¬ Copies p T := by
  exact fun k ↦ h.not_ge (k.target t s hs ht hu hm i)

theorem badLabel {l : ℕ} (hl : 0 < l) (hu : l ≤ 6918) (hm : p.labc l = true)
    (h : T.coarseTag l i < T.tag l i) : ¬ Copies p T := by
  exact fun k ↦ h.not_ge (k.label l hl hu hm i)

variable (e : Site ≃ Fin n) (b : Bias)

theorem lowBang {α : ℚ} {d : Tables} {H : Graph.Word → ℚ}
    (h : T.tag 1 i < 1) : ¬ Payments e b α d T.out T.tag H := by
  exact fun q ↦ h.not_ge (q.bang i)

theorem signedBang (h : T.tag 1 i < 0) :
    sol e b 1 (terminal T.tag) (Graph.longKey .z []) 0 i < 0 ∧
    sol e b 1 (terminal T.tag) (Graph.shortKey leaf) 0 i = 1 := by
  have one (X : Signed.Reserve n → ℝ) :
      value 1 (B e b) X (0,i) = X (0,i) := by
    rw [realEquation (reserveLaw e b zero_lt_one le_rfl),update]
    simp
  have a (l : ℕ) :
      sol e b 1 (terminal T.tag) ⟨l,leaf,[]⟩ 0 i = terminal T.tag l i := by
    change ReturnLaw.eval e b 1 (.node .nil .nil) (frames e b 1 (terminal T.tag) l []) (0,i) = _
    rw [ReturnLaw.node e b zero_lt_one le_rfl,one]
    rfl
  change sol e b 1 (terminal T.tag) ⟨1,leaf,[]⟩ 0 i < 0 ∧
    sol e b 1 (terminal T.tag) ⟨0,leaf,[]⟩ 0 i = 1
  rw [a,a]
  refine ⟨?_,rfl⟩
  change (T.tag 1 i : ℝ) < 0
  exact_mod_cast h

theorem noSignedRelease {α : ℚ} (ha : 0 < α) (hb : α < 1) :
    value α (G e b) (fun _ ↦ -1) i < value α (B e b) (fun _ ↦ -1) (0,i) := by
  exact ContinuationTests.negative e b ha hb.le hb i

end BindingControls
