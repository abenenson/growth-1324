module

public import Growth1324.Lower.Finite.Prefixes.LocalInequalities

/-! # Recovering the record inside a retained label

At the left edge only a lower bound on depth is available. A later
nonempty gap identifies a trigger up to promotion. The last four
payments use this trigger even if earlier roots were hidden.
-/
@[expose] public section
namespace Domino.Motif
open Forest Frozen Checker.Direct.Cuts
noncomputable section

variable {m : Menu} {t : Frozen m}

inductive Hint where
  | initial (depth : ℕ)
  | seen (hidden : Bool) (p : Forest) (depth : ℕ)

namespace Hint

def advance : Hint → Hint
  | .initial d => .initial (d+1)
  | .seen h p d => .seen h p (d+1)

def read (mode : Bool) (p : Forest) : ℕ → Hint
  | 0 => .initial (if mode then 0 else 1)
  | k+1 =>
    let e := (Context.trace p)[k+1]?.getD (false,.nil)
    if e.2 = .nil then (read mode p k).advance else .seen (mode && e.1) e.2 0

def Valid (m : Menu) (s : Record) : Hint → Prop
  | .initial d => d ≤ s.depth ∧ (s.depth = 0 → s.trigger ≠ .nil)
  | .seen masked p d => s.depth = d ∧ s.trigger ≠ .nil ∧ Promotes (m.label s.trigger) p ∧
    (masked = false → m.label s.trigger = p ∧ m.hidden s.trigger = false)

def cap (t : Frozen m) : Hint → ℝ
  | .initial d => if d ≤ 4 then t.cap .nil d else t.base
  | .seen masked p d =>
    if d ≤ 4 then (if masked then t.upper p d else t.rate false p d) else t.base

def stored (c : Chain t) : Hint → ℝ
  | .initial d => if d = 0 then min (c.z 1) (t.lower .nil 0) else c.z d
  | .seen masked p d =>
    if d ≤ 4 then
      let a := if masked then t.lower p d else t.slack false p d
      if d = 0 then a else max a (c.z d)
    else c.z 4

variable {s : Record} {a : Hint} {mode : Bool} {p f G : Forest} {k j o : ℕ}

theorem Valid.advance (v : a.Valid m s) : a.advance.Valid m s.advance := by
  cases a with
  | initial d =>
    exact ⟨Nat.succ_le_succ v.1,fun h ↦ False.elim (Nat.succ_ne_zero _ h)⟩
  | seen b p d => exact ⟨congrArg Nat.succ v.1,v.2⟩

theorem Valid.floor (c : Chain t) (v : a.Valid m s) : a.stored c ≤ c.floor s := by
  cases a with
  | initial d =>
    rw [stored]
    split
    · exact c.first s true (by simp) v.2
    · exact c.universal s (by omega) v.1
  | seen b p d =>
    obtain ⟨hd,ne,h,eq⟩ := v
    rw [stored]
    split
    · rename_i small
      have le : (if b then t.lower p d else t.slack false p d) ≤ c.floor s := by
        rw [Chain.floor,ite_eq_left (show s.trigger ≠ .nil ∧ s.depth ≤ 4 from
          ⟨ne,hd ▸ small⟩),hd]
        cases b
        · rw [certified,(eq rfl).1,(eq rfl).2]; exact le_rfl
        · exact (t.context h small).2.2
      dsimp only
      split
      · exact le
      exact max_le le (c.universal s (by omega) hd.ge)
    · rw [Chain.floor,ite_eq_right (by omega)]

theorem Valid.upper (t : Frozen m) (v : a.Valid m s) (later : a ≠ .initial 0) :
    t.actual s.trigger s.depth ≤ a.cap t := by
  cases a with
  | initial d =>
    have h : 0 < d := Nat.pos_of_ne_zero fun e ↦ later (by rw [e])
    exact t.unknown _ h v.1
  | seen b p d =>
    obtain ⟨hd,_,h,eq⟩ := v
    rw [hd,cap]
    split
    · rename_i small
      cases b
      · rw [actual,(eq rfl).1,(eq rfl).2]; exact le_rfl
      · exact (t.context h small).1
    · rw [actual,t.tail _ _ (m.label_spec _).1 _ (by omega)]

theorem later (mode : Bool) (p : Forest) (hk : 0 < k) :
    read mode p k ≠ .initial 0 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [read]
    split
    · cases read mode p k <;> simp [advance]
    simp

theorem state {i : ℕ} (e : (Context.gaps f ++ [f])[i+1]? = some G) :
    stateAt f (i+1) = (stateAt f i).next G := by
  obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp e
  rw [List.length_append,Context.gap_length,List.length_singleton] at h
  have hi : i < (visits f).length := by rw [visits_length]; omega
  rw [state_step f hi,Option.some.inj ((visited f hi).symm.trans e)]

theorem entry (m : Menu) (e : (Context.gaps f ++ [f])[j]? = some G)
    (offset : o + nodes (m.label G) = j) (hk : k < nodes (m.label G)) :
    ∃ (x : Context.Entry) (q : Forest),
      (Context.trace (m.label G))[k]? = some x ∧
      (Context.gaps f ++ [f])[o+k]? = some q ∧
      Promotes (m.label q) x.2 ∧
      (m.hidden G = false ∨ x.1 = false → q = x.2 ∧ m.hidden q = false) := by
  obtain ⟨x,y,hx,hy,_,pr,eq⟩ := m.reconstruct G hk
  obtain ⟨u,len,hu⟩ := Context.contained f e
  have le := (m.label_spec G).2.1.le
  refine ⟨x,y.2,hx,?_,pr,?_⟩
  · rw [← List.getElem?_take_of_lt (show o+k < j by omega),hu,
      List.getElem?_append_right (by omega),
      show o+k-u.length = nodes G-nodes (m.label G)+k by omega,
      Context.gaps,List.getElem?_map,hy]
    rfl
  intro h
  obtain ⟨a,b⟩ := eq h
  have mem : y.2 ∈ m.labels := by simpa [Menu.hidden] using b
  exact ⟨(m.exact_label mem).symm.trans a,b⟩

/-- A later retained root has all preceding retained vertices as siblings,
with promotion. It can never present an empty description. -/
theorem exact_empty {x : Context.Entry} (hx : (Context.trace p)[k+1]? = some x)
    (empty : x.2 = .nil) : x.1 = false := by
  obtain ⟨b,q⟩ := x
  cases b with
  | false => rfl
  | true =>
    have h := (Context.root_entry hx).2
    change q = .nil at empty
    simp [empty,nodes] at h

theorem origin (m : Menu) (e : (Context.gaps f ++ [f])[j]? = some G)
    (offset : o + nodes (m.label G) = j) (h : 0 < nodes (m.label G)) :
    (read (m.hidden G) (m.label G) 0).Valid m (stateAt f o) := by
  obtain ⟨x,q,hx,hq,_,eq⟩ := entry m e offset h
  have a : x.2 = .nil := by
    cases hg : m.label G with
    | nil => rw [hg,nodes] at h; omega
    | node =>
      rw [hg] at hx
      simp [Context.trace,Context.scan] at hx
      rw [← hx]
  rw [Nat.add_zero] at hq
  cases o with
  | zero => simp [read,Valid,stateAt,Record.advance]; split <;> decide
  | succ o =>
    rw [state hq,read,Valid,Record.next]
    by_cases b : q = .nil
    · simp [b,Record.advance]; split <;> omega
    have ne : m.hidden G ≠ false := fun z ↦ b ((eq (.inl z)).1.trans a)
    simp [b,Bool.eq_true_of_not_eq_false ne]

theorem trigger {q p : Forest} (h : Promotes q p) (ne : p ≠ .nil) : q ≠ .nil := by
  intro e
  have le := h.le
  rw [e,nodes] at le
  cases p with
  | nil => contradiction
  | node => simp [nodes] at le

/-- A single scan gives a valid hint. It bounds the floor below without a restriction on depth.
The upper rate bound also requires the hint to differ from `.initial 0`. -/
theorem valid (m : Menu) (e : (Context.gaps f ++ [f])[j]? = some G)
    (offset : o + nodes (m.label G) = j) (hk : k < nodes (m.label G)) :
    (read (m.hidden G) (m.label G) k).Valid m (stateAt f (o+k)) := by
  induction k with
  | zero => exact origin m e offset hk
  | succ k ih =>
    obtain ⟨x,q,hx,hq,hp,eq⟩ := entry m e offset hk
    rw [← Nat.add_assoc] at hq ⊢
    rw [state hq,read,hx]
    by_cases h : x.2 = .nil
    · have b := (eq (.inr (exact_empty hx h))).1.trans h
      simp only [Option.getD_some,h,ite_true,b,Record.next]
      exact (ih (by omega)).advance
    have ne := trigger ((m.label_spec q).2.1.trans hp) h
    simp only [Option.getD_some,h,ite_false,Record.next,ne,Valid]
    refine ⟨trivial,ne,hp,?_⟩
    intro mask
    have disj : m.hidden G = false ∨ x.1 = false := by
      cases b : m.hidden G
      · exact Or.inl rfl
      · exact Or.inr (by simpa [b] using mask)
    obtain ⟨a,b⟩ := eq disj
    have mem : q ∈ m.labels := by simpa [Menu.hidden] using b
    exact ⟨(m.exact_label mem).trans a,b⟩

end Hint
end
end Domino.Motif
