import Growth1324.Upper.Check.Contours.Production.Chunks.ContourWalk
import Growth1324.Upper.Check.Contours.Close.SiteOrder

/-! The walk of the checkpoint words over one packed state table.

A pending state is a pair: its number and the word of its parent. `f i u` is the word of state `i`
when its parent has the word `u`, and `g i v` is the test of the word `v` at state `i`. Every cursor
is reconstructed from the table, the step function and a supplied root word. No cursor table is needed. -/
namespace RealPacket
open Contour Folded.Order Word22 RealWalk
open TableCodec (Bank)

variable (t : Table) (F : Bank) (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ → Bool)

abbrev Pending := List (ℕ × ℕ)

noncomputable def wframe (a : ℕ × ℕ) : TierWalk.Frame :=
  ⟨decide (a.1 = 0),a.2,read t a.1,lit t F a.1,tail t F a.1 (kidOf (t.node a.1)),
    tail t F a.1 (nextOf (t.node a.1))⟩

noncomputable def wframes (k : Pending) : TierWalk.Cursor := k.map (wframe t F)

def growW (u i c : ℕ) (k : Pending) : Pending :=
  strict c fun c => if i < c ∧ c < N then (c,u) :: k else k

theorem push_growW (u i c : ℕ) (k : Pending) :
    TierWalk.push u (tail t F i c) (wframes t F k) = wframes t F (growW u i c k) := by
  rw [growW,strict_eq,tail]
  by_cases h : i < c
  · rw [ite_eq_left h,tree_eq]
    by_cases n : c < N
    · rw [ite_eq_left n,ite_eq_left ⟨h,n⟩]
      simp only [TierWalk.push,wframes,List.map_cons,wframe,show c ≠ 0 by omega,decide_false]
    · rw [ite_eq_right n,ite_eq_right (fun e => n e.2)]
      rfl
  · rw [ite_eq_right h,ite_eq_right (fun e => h e.1)]
    rfl

/-- `n` states from state `i`. The head has to be state `i`, and its word has to pass. -/
def hopW : ℕ → ℕ → Pending → Option Pending
  | 0, _, k => some k
  | _+1, _, [] => none
  | n+1, i, a :: k => strict i fun i =>
    if a.1 = i then strict (cond (Nat.beq i 0) a.2 (f i a.2)) fun v =>
      cond (g i v) (strict (t.node i) fun w =>
        hopW n (i+1) (growW v i (kidOf w) (growW a.2 i (nextOf w) k))) none
    else none

/-- Reconstruct a word and pending siblings by following at most n parent links, using r at the root or when the budget runs out. -/
def upto (r : ℕ) : ℕ → ℕ → ℕ × Pending
  | 0, _ => (r,[])
  | n+1, a => strict a fun a => cond (Nat.beq a 0) (r,[]) (strict (t.node a) fun w =>
    match upto r n (upOf w) with
    | (u,k) => strict (f a u) fun v => (v,growW u a (nextOf w) k))

/-- The cursor before state `i`, from the table and the word `r` of the root. -/
def cutW (r i : ℕ) : Pending :=
  if i < N then match upto t f r 24 (upOf (t.node i)) with
    | (u,k) => (i,u) :: k
  else []

variable {t F f g}

theorem hopW_add {m n i : ℕ} {k a b : Pending} (x : hopW t f g m i k = some a)
    (y : hopW t f g n (i+m) a = some b) : hopW t f g (m+n) i k = some b := by
  induction m generalizing i k with
  | zero =>
    rw [hopW,Option.some.injEq] at x
    subst x
    rw [Nat.zero_add]
    exact y
  | succ m ih =>
    cases k with
    | nil => simp [hopW] at x
    | cons c k =>
      rw [Nat.succ_add,hopW,strict_eq]
      rw [hopW,strict_eq] at x
      split at x
      · next e =>
        rw [ite_eq_left e]
        rw [strict_eq] at x ⊢
        cases h : g i (cond (Nat.beq i 0) c.2 (f i c.2)) with
        | false => rw [h] at x; simp at x
        | true =>
          rw [h,Bool.cond_true,strict_eq] at x
          rw [Bool.cond_true,strict_eq]
          exact ih x (by rw [show i+1+m = i+(m+1) by omega]; exact y)
      · contradiction

/-- A successful walk on pairs yields the original run when the steps agree and passing g implies passing p throughout the interval. -/
theorem run_words {P : Plan} {p : TierWalk.Test} {n i : ℕ} {k out : Pending}
    (walk : hopW t f g n i k = some out)
    (step : ∀ j, i ≤ j → j < i+n → ∀ u, next8 P (read t j) (lit t F j) u = f j u)
    (site : ∀ j, i ≤ j → j < i+n → ∀ v, g j v = true → p (read t j) v = true) :
    TierWalk.run (next8 P) p n (wframes t F k) = some (wframes t F out) := by
  induction n generalizing i k with
  | zero =>
    rw [hopW,Option.some.injEq] at walk
    rw [walk]
    rfl
  | succ n ih =>
    cases k with
    | nil => simp [hopW] at walk
    | cons a k =>
      rw [hopW,strict_eq] at walk
      split at walk
      swap
      · contradiction
      next e =>
      obtain ⟨j,u⟩ := a
      dsimp only at e walk
      subst e
      rw [strict_eq] at walk
      have val : TierWalk.value (next8 P) (wframe t F (j,u)) =
          cond (Nat.beq j 0) u (f j u) := by
        change (if decide (j = 0) = true then u else next8 P (read t j) (lit t F j) u) = _
        rw [step j le_rfl (by omega) u]
        by_cases z : j = 0
        · rw [ite_eq_left (decide_eq_true z),z]
          rfl
        · rw [ite_eq_right (by simpa using z),
            show Nat.beq j 0 = false from Bool.eq_false_of_not_eq_true fun h =>
              z (Nat.eq_of_beq_eq_true h)]
          rfl
      generalize cond (Nat.beq j 0) u (f j u) = v at walk val
      cases h : g j v with
      | false => rw [h] at walk; simp at walk
      | true =>
        rw [h,Bool.cond_true,strict_eq] at walk
        change TierWalk.run _ _ (n+1) (wframe t F (j,u) :: wframes t F k) = _
        rw [TierWalk.run]
        rw [val,ite_eq_left (show p (wframe t F (j,u)).state v = true from
          site j le_rfl (by omega) v h)]
        have next : TierWalk.resume (wframe t F (j,u)) v (wframes t F k) =
            wframes t F (growW v j (kidOf (t.node j)) (growW u j (nextOf (t.node j)) k)) := by
          rw [← push_growW,← push_growW]
          rfl
        rw [next]
        exact ih walk (fun i a b => step i (by omega) (by omega))
          (fun i a b => site i (by omega) (by omega))

/-- A boundary state passes when its word is the word of its site. Other states have no test. -/
theorem site_ok {word : Fin 16796 → ℕ} {q₀ j v : ℕ} (a : Facts (F := F) t q₀ j)
    (h : kOf (t.node j) = 0 → v = word ⟨rOf (t.node j),a.site⟩) :
    Fused.atSite SiteIndex.numbering word (read t j) v = true := by
  rw [Fused.atSite_iff]
  intro i s
  by_cases k : kOf (t.node j) = 0
  · have e : read t j = enter (SiteIndex.unrank ⟨rOf (t.node j),a.site⟩) := by
      rw [RealWalk.read,k]
      exact st_site a.site
    rw [e] at s
    have u : SiteIndex.unrank ⟨rOf (t.node j),a.site⟩ = SiteIndex.unrank i :=
      Subtype.ext (congrArg (fun z : State => z.val) s :)
    have r := congrArg SiteIndex.rank u
    rw [SiteIndex.rankUnrank,SiteIndex.rankUnrank] at r
    rw [h k,r]
  · refine absurd ?_ (not_boundary (rOf (t.node j)) _ a.site k)
    change Boundary (read t j).val
    rw [s]
    exact stopPreserves _

end RealPacket
