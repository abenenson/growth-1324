module

public import Growth1324.Lower.Law.FirstChildren
public import Growth1324.Lower.Law.DisjointStops

/-! # Charging four first-child descents on actual ordered forests -/
@[expose] public section
namespace Domino.Motif
open Forest Checker.Direct.Cuts Real Finset
noncomputable section

def firstDepth : Forest → ℕ
  | .nil => 0
  | .node c _ => firstDepth c + 1

def lastDepth (f : Forest) := firstDepth f.mirror

/-- An additive observation at each vertex of a blue forest.
Its arguments are the child forest and all following siblings. -/
def events (φ : Forest → Forest → ℝ) : Forest → ℝ
  | .nil => 0
  | .node c f => φ c f + events φ c + events φ f

namespace Frozen
variable {m : Menu} (t : Frozen m)

def bonus (f : Forest) (d : ℕ) := log (t.actual f d) - log t.base

def pending (s : Record) : ℕ → ℝ
  | 0 => 0
  | n+1 => t.bonus s.trigger (s.depth+1) + pending s.advance n

def charge (f : Forest) (n : ℕ) :=
  t.bonus f 0 + t.pending ⟨f,0⟩ n

def book (p : Forest) : Forest → ℝ
  | .nil => 0
  | .node c f => t.charge p (firstDepth c) +
      book .nil c + book (p.join (.node c .nil)) f

/-- Sum the logarithms of the rates in traversal order. -/
def scanLog (s : Record) : List Forest → ℝ
  | [] => 0
  | g::l => log (t.actual (s.next g).trigger (s.next g).depth) + scanLog (s.next g) l

theorem no_trigger (n : ℕ) : t.bonus .nil n = 0 := by
  rw [bonus,(t.known m.empty).1,t.virtual,sub_self]

theorem pending_zero (n d : ℕ) : t.pending ⟨.nil,d⟩ n = 0 := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [pending,t.no_trigger,zero_add]
    exact ih _

theorem charge_nil (n : ℕ) : t.charge .nil n = 0 := by
  rw [charge,t.no_trigger,t.pending_zero,zero_add]

theorem scan_append (s : Record) (l r : List Forest) :
    t.scanLog s (l++r) =
      t.scanLog s l + t.scanLog (l.foldl Record.next s) r := by
  induction l generalizing s with
  | nil => simp [scanLog]
  | cons a l ih => simp only [List.cons_append,scanLog,List.foldl_cons,ih,add_assoc]

/-- The pending part goes down only the first-child path before the
next nonempty gap. At the next sibling the preceding forest is nonempty. -/
theorem account (s : Record) (p f : Forest) :
    t.scanLog s ((Context.scan true p f).map Prod.snd) =
      nodes f * log t.base + t.book p f +
      (if p = .nil then t.pending s (firstDepth f) else 0) := by
  induction f generalizing s p with
  | nil => simp [nodes,Context.scan,scanLog,book,firstDepth,pending]
  | node c f hc hf =>
    have ne : p.join (.node c .nil) ≠ .nil := by cases p <;> simp [join]
    rw [Context.scan,List.map_cons,List.map_append,Context.forget _ c,scanLog,
      t.scan_append,hc,hf,ite_eq_left rfl,ite_eq_right ne,book,nodes,firstDepth]
    push_cast
    by_cases h : p = .nil
    · subst p
      rw [ite_eq_left rfl,t.charge_nil,pending]
      simp only [Record.next,ite_true,Record.advance,bonus]
      ring
    · rw [ite_eq_right h,charge]
      simp only [Record.next,ite_eq_right h,bonus]
      ring

theorem book_join (p f g : Forest) :
    t.book p (f.join g) = t.book p f + t.book (p.join f) g := by
  induction f generalizing p with
  | nil => simp [join,book]
  | node c f _ ih => simp [join,book,ih,join_assoc,add_assoc]

/-- Reversing sibling lists identifies the charged first-child paths
with last-child paths on the blue side. -/
theorem reflect (f : Forest) :
    t.book .nil f.mirror = events (fun c p ↦ t.charge p.mirror (lastDepth c)) f := by
  induction f with
  | nil => rfl
  | node c f hc hf =>
    rw [Forest.mirror,t.book_join,book,book,hc,hf,events]
    unfold lastDepth
    simp only [join]
    ring

def initial : Record := ⟨.nil,0⟩
/-- The mirrored traversal log equals the baseline per vertex plus charges on the original forest's last-child paths. -/
theorem log_rates (f : Forest) :
    t.scanLog initial (Context.gaps f.mirror) =
      nodes f * log t.base + events (fun c p ↦ t.charge p.mirror (lastDepth c)) f := by
  rw [Context.gaps,Context.trace,t.account,ite_eq_left rfl,t.reflect,nodes_mirror]
  rw [initial,t.pending_zero,add_zero]

theorem bonus_tail (f : Forest) {d : ℕ} (h : 4 < d) : t.bonus f d = 0 := by
  rw [bonus,actual,t.tail _ _ (m.label_spec f).1 d h,sub_self]

theorem depth_sum (f : Forest) (n : ℕ) :
    t.charge f n = ∑ d ∈ range (n+1), t.bonus f d := by
  have eq (k i : ℕ) : t.pending ⟨f,i⟩ k = ∑ d ∈ range k, t.bonus f (i+1+d) := by
    induction k generalizing i with
    | zero => simp [pending]
    | succ k ih =>
      rw [pending,sum_range_succ',add_comm _ (t.bonus _ _)]
      simp only [Record.advance,ih,add_zero,Nat.add_assoc,Nat.add_comm 1]
  rw [charge,eq,sum_range_succ',add_comm (t.bonus _ 0)]
  simp only [zero_add,Nat.add_comm 1]
/-- Only depths 0 through 4 contribute to the charge, and a depth contributes only if it is at most `n`. -/
theorem five (f : Forest) (n : ℕ) :
    t.charge f n = ∑ d ∈ range 5, if d ≤ n then t.bonus f d else 0 := by
  rw [depth_sum,← sum_filter]
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hd).2)
  intro d hd he
  have a := Nat.le_of_lt_succ (mem_range.mp hd)
  exact t.bonus_tail f (by simp only [mem_filter,mem_range] at he; omega)

/-- Difference of the exact stop and all one-step extensions is taken
only after the complete rate has been identified. -/
theorem bonus_disjoint (f : Forest) (d : ℕ) :
    t.bonus f d = (t.rates d).disjoint (fun v ↦ Rates.exactMark v f)
      (fun v ↦ Rates.censored v f) := by
  have z : (t.rates d).T .nil = t.base := by
    change t.rate true (m.label .nil) d = _
    rw [m.exact_label m.empty,t.virtual]
  have h : (t.rates d).r .nil = (t.rates d).T .nil := by
    rw [z]
    change t.rate false (m.label .nil) d = _
    rw [m.exact_label m.empty,t.virtual]
  rw [bonus,t.actual_eq,← (t.rates d).disjoint_rate h,z]
  ring

end Frozen
end
end Domino.Motif
