module

public import Growth1324.Lower.DecoratedStacks.Runs
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A chain of h edges starts at F and ends at the empty row. Thus a
complete height H stack is a chain of H+1 edges starting at the empty row. -/
namespace Growth1324.Lower.DecoratedStacks
open Growth1324.Forest.Trace TreeGaps
noncomputable section

variable {h H : ℕ} {F G : Forest}

inductive Chain : ℕ → Forest → Type
  | last : Chain 0 []
  | step {h : ℕ} {F G : Forest} (s : Shuffle F G) (tail : Chain h G) : Chain (h+1) F

abbrev Stack (H : ℕ) := Chain (H+1) []

def N : {h : ℕ} → {F : Forest} → Chain h F → ℕ
  | _, _, .last => 0
  | _, F, .step _ t => size F + N t

def d : {h : ℕ} → {F : Forest} → Chain h F → ℕ
  | _, _, .last => 0
  | _, F, .step (G := G) s t => k F G s.val + d t

def Decoration : {h : ℕ} → {F : Forest} → Chain h F → Type
  | _, _, .last => Unit
  | _, F, .step (G := G) s t => Runs (k F G s.val) × Decoration t

def b : {h : ℕ} → {F : Forest} → (c : Chain h F) → Decoration c → ℕ
  | _, _, .last, _ => 0
  | _, F, .step (G := G) s t, q => (entries (k F G s.val) q.1).sum + b t q.2

def push (x w : Bits) (T : Tracks (h+1)) : Tracks (h+2) := fun i =>
  if i.val = 0 then x else if i.val = 1 then w else Growth1324.Forest.Cuts.raw T (i.val - 2)

theorem push_zero (x w : Bits) (T : Tracks (h+1)) :
    Growth1324.Forest.Cuts.raw (push x w T) 0 = x := by
  rw [Growth1324.Forest.Cuts.raw_eq _ _ (by omega)]
  rfl

theorem push_one (x w : Bits) (T : Tracks (h+1)) :
    Growth1324.Forest.Cuts.raw (push x w T) 1 = w := by
  rw [Growth1324.Forest.Cuts.raw_eq _ _ (by omega)]
  rfl

theorem push_rest (x w : Bits) (T : Tracks (h+1)) (i : ℕ) :
    Growth1324.Forest.Cuts.raw (push x w T) (i+2) = Growth1324.Forest.Cuts.raw T i := by
  by_cases hi : i < 2*(h+1)-1
  · rw [Growth1324.Forest.Cuts.raw_eq _ _ (by omega)]
    simp [push]
  · simp [Growth1324.Forest.Cuts.raw, hi, show ¬ i+2 < 2*(h+2)-1 by omega]

theorem push_inj {x w y v : Bits} {T U : Tracks (h+1)}
    (e : push x w T = push y v U) : x = y ∧ w = v ∧ T = U := by
  refine ⟨by rw [← push_zero x w T, e, push_zero],
    by rw [← push_one x w T, e, push_one], ?_⟩
  funext i
  have a : Growth1324.Forest.Cuts.raw T i.val = Growth1324.Forest.Cuts.raw U i.val := by
    rw [← push_rest x w T, e, push_rest]
  rwa [Growth1324.Forest.Cuts.raw_eq _ _ i.isLt, Growth1324.Forest.Cuts.raw_eq _ _ i.isLt] at a

theorem push_mass (x w : Bits) (T : Tracks (h+1)) :
    Growth1324.Forest.Cuts.mass (push x w T) = x.length + Growth1324.Forest.Cuts.mass T := by
  unfold Growth1324.Forest.Cuts.mass
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.mul_zero, push_zero, Fin.val_succ, Nat.mul_add, Nat.mul_one,
    push_rest]

theorem push_mem {x w : Bits} {T : Tracks (h+1)} {m : ℕ}
    (mem : T ∈ Growth1324.Forest.Cuts.B (h+1) m) (test : Growth1324.Forest.Bundle.PartialTest ⟨x, Growth1324.Forest.Cuts.raw T 0, w⟩) :
    push x w T ∈ Growth1324.Forest.Cuts.B (h+2) (x.length + m) := by
  obtain ⟨mass, ok⟩ := Growth1324.Forest.Cuts.mem_B.mp mem
  apply Growth1324.Forest.Cuts.mem_B.mpr
  refine ⟨by rw [push_mass, mass], ?_⟩
  intro i hi
  cases i with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add, push_zero, push_one,
      show Growth1324.Forest.Cuts.raw (push x w T) 2 = Growth1324.Forest.Cuts.raw T 0 from push_rest _ _ _ 0] using test
  | succ i =>
    rw [show 2*(i+1) = 2*i+2 by omega, show 2*i+2+1 = 2*i+1+2 by omega,
      push_rest, push_rest, push_rest]
    exact ok i (by omega)

def encode : {h : ℕ} → {F : Forest} → (c : Chain h F) → Decoration c → Tracks (h+1)
  | _, _, .last, _ => fun _ => []
  | _, _, .step s t, q => push ((paint s).even q.1) ((paint s).odd q.1) (encode t q.2)

theorem head_marks (c : Chain h F) (q : Decoration c) :
    Growth1324.Forest.Cuts.marks false (Growth1324.Forest.Cuts.raw (encode c q) 0) = Growth1324.Forest.Cuts.marks false (row F) ∧
    Growth1324.Forest.Cuts.clean (Growth1324.Forest.Cuts.marks true (Growth1324.Forest.Cuts.raw (encode c q) 0)) = Growth1324.Forest.Cuts.marks true (row F) := by
  cases c with
  | last => exact ⟨rfl, rfl⟩
  | step s t =>
    rw [encode, push_zero]
    have a := ((paint s).draws q.1).sound
    exact ⟨a.closes, a.opens⟩

theorem encode_mem (c : Chain h F) (q : Decoration c) :
    encode c q ∈ Growth1324.Forest.Cuts.B (h+1) (2*N c + b c q) := by
  induction c with
  | last =>
    apply Growth1324.Forest.Cuts.mem_B.mpr
    exact ⟨by simp [Growth1324.Forest.Cuts.mass, Growth1324.Forest.Cuts.raw, encode, N, b], fun _ hi => by omega⟩
  | @step h F G s t ih =>
    have a := ((paint s).draws q.1).sound
    have ht := plain_test a.test (head_marks t q.2).1
    have mem := push_mem (ih q.2) ht
    rw [a.length] at mem
    rw [encode, N, b, show 2*(size F + N t) + ((entries (k F G s.val) q.1).sum + b t q.2)
      = 2*size F + (entries (k F G s.val) q.1).sum + (2*N t + b t q.2) by omega]
    exact mem

theorem head_recovery {c : Chain h F} {t : Chain h G} {q : Decoration c} {r : Decoration t}
    (e : encode c q = encode t r) : F = G := by
  have a := head_marks c q
  rw [e] at a
  have z := head_marks t r
  exact row_injective (Growth1324.Forest.Cuts.recover_row (a.2.symm.trans z.2) (a.1.symm.trans z.1))

theorem encode_recovery (c t : Chain h F) (q : Decoration c) (r : Decoration t)
    (e : encode c q = encode t r) :
    (⟨c, q⟩ : Σ z : Chain h F, Decoration z) = ⟨t, r⟩ := by
  induction c with
  | last =>
    cases t
    have eq : q = r := @Subsingleton.elim Unit _ q r
    rw [eq]
  | @step h F G s c ih =>
    cases t with
    | @step _ _ J u t =>
      rw [encode, encode] at e
      obtain ⟨hx, hw, tail⟩ := push_inj e
      have gj := head_recovery tail
      subst J
      have ds := (paint s).draws q.1
      rw [hx, hw] at ds
      have su : s = u := Subtype.ext (recover ds ((paint u).draws r.1)).2.1
      subst u
      have eq := paint_injective s hx hw
      have et := ih t q.2 r.2 tail
      have ct := congrArg Sigma.fst et
      change c = t at ct
      subst t
      have er := (Sigma.mk.inj et).2
      have qr : q = r := Prod.ext eq (eq_of_heq er)
      rw [qr]

abbrev Decorated (H : ℕ) := Σ c : Stack H, Decoration c

def tracks (a : Decorated H) : Tracks (H+2) := encode a.1 a.2

theorem tracks_mem (a : Decorated H) :
    tracks a ∈ Growth1324.Forest.Cuts.B (H+2) (2*N a.1 + b a.1 a.2) := encode_mem a.1 a.2

theorem tracks_injective (H : ℕ) : Function.Injective (tracks (H := H)) :=
  fun a z e => encode_recovery a.1 z.1 a.2 z.2 e

end
end Growth1324.Lower.DecoratedStacks
