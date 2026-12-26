import Growth1324.Upper.Check.SiteWalk.WordCursor
import Growth1324.Upper.Check.Contours.Tiers.SharedFeatures

/-! A ticket checks one window from its supplied stack. Only the chain
connects these local checks to the root and the terminal empty stack. -/
namespace TierWalk
open Contour Folded.Order GlobalCheck Sharded

variable (x : Input) (t : Bool)

def update : Update := next8 (x.data.tiers t).pack

def checkState {n : ℕ} (e : Site ≃ Fin n) (B : Book) (D : Assembly.Tier n)
    (top padding : ℕ) (a : State) (v : ℕ) :=
  Fused.atSite e D.word a v && Fused.stateWith e B D top padding a

def test : Test :=
  let s := x.data
  let D := s.tiers t
  checkState s.e (book s) D (Fused.limit D.pack.a (D.pack.w*7))
    (Fused.highMask D.pack.a (D.pack.w*7))

def startStack := initial x.data.tree (x.data.tiers t).pack.root

def span (N cap j : ℕ) := min cap (N - j*cap)

def window (N cap j : ℕ) (k : Cursor) : Option Cursor :=
  if 0 < cap ∧ j*cap < N then
    let s := x.data
    let D := s.tiers t
    let top := Fused.limit D.pack.a (D.pack.w*7)
    let padding := Fused.highMask D.pack.a (D.pack.w*7)
    run (next8 D.pack) (checkState s.e (book s) D top padding) (span N cap j) k
  else none

structure Ticket (N cap j : ℕ) (k out : Cursor) : Prop where
  result : window x t N cap j k = some out

inductive Chain (x : Input) (t : Bool) (N cap : ℕ) : ℕ → Cursor → Prop where
  | done {j} : N ≤ j*cap → Chain x t N cap j []
  | link {j k out} : Ticket x t N cap j k out → Chain x t N cap (j+1) out → Chain x t N cap j k

variable {x t} {N cap j i : ℕ} {k out : Cursor}

theorem ticket_iff :
    Ticket x t N cap j k out ↔ (0 < cap ∧ j*cap < N) ∧
      run (update x t) (test x t) (span N cap j) k = some out := by
  refine Iff.trans (b := window x t N cap j k = some out) ⟨Ticket.result,Ticket.mk⟩ ?_
  unfold window
  split <;> simp_all [update,test]

theorem progress (a : Ticket x t N cap j k out) :
    0 < span N cap j ∧ span N cap j ≤ cap ∧
    N - (j+1)*cap < N - j*cap ∧
    (stream (update x t) out).length < (stream (update x t) k).length := by
  obtain ⟨⟨pos,lt⟩,ok⟩ := ticket_iff.mp a
  have len := (suffix_exact ok).2
  unfold span at *
  rw [Nat.add_one_mul]
  omega

theorem partition_size (N cap j : ℕ) :
    N - j*cap = span N cap j + (N - (j+1)*cap) := by
  rw [span,Nat.add_one_mul]
  omega

theorem owner (pos : 0 < cap) :
    (j*cap ≤ i ∧ i < j*cap + span N cap j) ↔ i < N ∧ i / cap = j := by
  unfold span
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨by omega,Nat.div_eq_of_lt_le lo (by rw [Nat.add_one_mul]; omega)⟩
  rintro ⟨lt,rfl⟩
  have lo := (Nat.le_div_iff_mul_le pos).mp (le_refl (i / cap))
  have hi := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (i / cap))
  rw [Nat.add_one_mul] at hi
  omega

theorem chain_sound (h : Chain x t N cap j k) :
    run (update x t) (test x t) (N - j*cap) k = some [] := by
  induction h with
  | done le => rw [Nat.sub_eq_zero_of_le le]; rfl
  | link a _ ih =>
    rw [partition_size,run_add,(ticket_iff.mp a).2]
    exact ih

theorem chain_complete {j : ℕ} {k : Cursor} (pos : 0 < cap)
    (ok : run (update x t) (test x t) (N - j*cap) k = some []) :
    Chain x t N cap j k := by
  by_cases le : N ≤ j*cap
  · rw [Nat.sub_eq_zero_of_le le,run,Option.some.injEq] at ok
    subst k
    exact .done le
  rw [partition_size,run_add] at ok
  cases h : run (update x t) (test x t) (span N cap j) k with
  | none => simp [h] at ok
  | some out =>
    rw [h,Option.bind_some] at ok
    exact .link (ticket_iff.mpr ⟨⟨pos,by omega⟩,h⟩) (chain_complete (j := j+1) (k := out) pos ok)
termination_by N - j*cap
decreasing_by rw [Nat.add_one_mul]; omega

/-- The prefix equality is a consequence of joining receipts. It is never
an extra input to a ticket. -/
theorem locate (h : Chain x t N cap i k) (le : i ≤ j) (lt : j*cap < N) :
    ∃ a b, run (update x t) (test x t) (j*cap - i*cap) k = some a ∧
      Ticket x t N cap j a b ∧ Chain x t N cap (j+1) b := by
  induction h with
  | @done i stop =>
    exact False.elim (not_lt_of_ge (stop.trans (Nat.mul_le_mul_right cap le)) lt)
  | @link i k out a tail ih =>
    by_cases eq : i = j
    · subst i
      exact ⟨k,out,by rw [Nat.sub_self]; rfl,a,tail⟩
    have next : (i+1)*cap ≤ j*cap := Nat.mul_le_mul_right cap (by omega)
    obtain ⟨u,v,hp,hq,rest⟩ := ih (by omega)
    refine ⟨u,v,?_,hq,rest⟩
    have len : j*cap - i*cap = span N cap i + (j*cap - (i+1)*cap) := by
      unfold span
      rw [Nat.add_one_mul] at next ⊢
      omega
    rw [len,run_add,(ticket_iff.mp a).2]
    exact hp

end TierWalk

namespace TierWalk
open GlobalCheck Folded.Order Sharded

variable {x : Input} {t : Bool} {N cap j : ℕ} {a b : Cursor}

def Joined (x : Input) (t : Bool) (N cap j : ℕ) (a b : Cursor) : Prop :=
  run (update x t) (test x t) (j*cap) (startStack x t) = some a ∧ Ticket x t N cap j a b

theorem covered (h : Chain x t N cap 0 (startStack x t)) (pos : 0 < cap) (i : Fin N) :
    ∃! j, (j*cap ≤ i.val ∧ i.val < j*cap + span N cap j) ∧
      ∃ a b, Joined x t N cap j a b := by
  have range := (owner (j := i.val / cap) pos).mpr ⟨i.isLt,rfl⟩
  obtain ⟨a,b,hp,hq,_⟩ := locate h (Nat.zero_le _) (lt_of_le_of_lt range.1 i.isLt)
  rw [Nat.zero_mul,Nat.sub_zero] at hp
  exact ⟨_,⟨range,a,b,hp,hq⟩,fun _ e => ((owner pos).mp e.1).2.symm⟩

theorem exact_boundary (ok : Joined x t N cap j a b) :
    let l := trace x.data.tree (fun _ => (x.data.tiers t).pack.root) (update x t)
    stream (update x t) a = l.drop (j*cap) ∧
    stream (update x t) b = l.drop (j*cap + span N cap j) ∧
    ∀ z ∈ (l.drop (j*cap)).take (span N cap j), test x t z.1 z.2 = true := by
  have before := (suffix_exact ok.1).1
  rw [startStack,begin_trace] at before
  obtain ⟨l,len,eq,all⟩ := split_run (ticket_iff.mp ok.2).2
  refine ⟨before.symm,?_,?_⟩
  · rw [← List.drop_drop,before]
    exact (suffix_exact (ticket_iff.mp ok.2).2).1.symm
  rw [before,eq,← len,List.take_left]
  exact all

end TierWalk
