import Growth1324.Upper.Reader.States

open Contour Sites
namespace Ledger

/-- Stop extending the code immediately after the tenth opening. -/
def extend (w : Word) (b : Bool) := if size w < 10 then w ++ [b] else w
def code (w : Word) : Word := w.foldl extend []

theorem snoc (w : Word) (b : Bool) : code (w ++ [b]) = extend (code w) b := by
  simp [code]

theorem sizeCode (w : Word) : size (code w) = min (size w) 10 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    rw [snoc, extend, ih]
    split <;> cases b <;> simp only [sizeO, sizeC, ih] <;> omega

theorem short {w : Word} (h : size w < 10) : code w = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    have u : size w < 10 := by
      cases b <;> simp only [sizeO,sizeC] at h <;> omega
    rw [snoc, ih u, extend, ite_eq_left u]

theorem frozen {w : Word} (h : 10 ≤ size w) (b : Bool) : code (w ++ [b]) = code w := by
  rw [snoc, extend, sizeCode, ite_eq_right (by omega)]
/-- For a word with at least ten openings, the code ends exactly at the tenth opening. -/
theorem firstTen (w : Word) (h : 10 ≤ size w) :
    ∃ p t, size p = 9 ∧ w = p ++ true::t ∧ code w = p ++ [true] := by
  induction w using List.reverseRecOn with
  | nil => exact False.elim (Nat.not_succ_le_zero _ h)
  | append_singleton w b ih =>
    by_cases g : 10 ≤ size w
    · obtain ⟨p,t,k,l,m⟩ := ih g
      refine ⟨p,t ++ [b],k,?_,(frozen g b).trans m⟩
      rw [l,List.append_assoc,List.cons_append]
    have e : b = true := by
      cases b
      · rw [sizeC] at h
        omega
      rfl
    subst b
    rw [sizeO] at h
    refine ⟨w,[],by omega,rfl,?_⟩
    rw [snoc, short (by omega), extend, ite_eq_left (by omega)]

variable (P : Word → ℕ)

/-- Test an arbitrary code multiplicity. On reachable states the sum has at most
one nonzero term, at the oldest retained frame. -/
def onOpen : Stack → ℕ
  | [] => 0
  | w::s => (if size w = 9 then P (w ++ [true]) else 0) + onOpen s

def onClose : Stack → ℕ
  | [] => 0
  | w::_ => P w

theorem ordinary {s : Stack} (h : ∀ w ∈ s, size w < 9) :
    onOpen P s = 0 ∧ O s = push s := by
  have f : age s = grow true s := by
    apply List.filter_eq_self.mpr
    intro w hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    exact decide_eq_true (by rw [sizeO]; exact Nat.succ_lt_succ (h _ hu))
  refine ⟨?_,congrArg ([] :: ·) f⟩
  clear f
  induction s with
  | nil => rfl
  | cons w s ih =>
    rw [onOpen, ite_eq_right (h w List.mem_cons_self).ne, zero_add]
    exact ih (fun u hu ↦ h u (List.mem_cons_of_mem _ hu))

theorem openAppend (a b : Stack) :
    onOpen P (a ++ b) = onOpen P a + onOpen P b := by
  induction a with
  | nil => simp [onOpen]
  | cons w a ih => rw [List.cons_append,onOpen,onOpen,ih,add_assoc]

theorem expiration {a : Stack} {w : Word} (p : (a ++ [w]).Pairwise Younger)
    (h : size w = 9) :
    onOpen P (a ++ [w]) = P (w ++ [true]) ∧ O (a ++ [w]) = push a := by
  have low : ∀ u ∈ a, size u < 9 := by
    intro u hu
    rw [← h]
    exact ((List.pairwise_append.mp p).2.2 u hu w List.mem_cons_self).1
  obtain ⟨z,e⟩ := ordinary P low
  have t : age [w] = [] := by simp [age,keep,grow,sizeO,h]
  rw [openAppend,z,onOpen,onOpen,ite_eq_left h,zero_add,add_zero,
    O,ageAppend,t,List.append_nil]
  exact ⟨rfl,e⟩
/-- At a reachable stack, an opening either pushes without charge or charges the oldest frame of size nine and replaces it by pushing onto the remaining stack. -/
theorem openCases {s} (h : Reach s) :
    (onOpen P s = 0 ∧ O s = push s) ∨
    ∃ a w, s = a ++ [w] ∧ size w = 9 ∧ onOpen P s = P (w ++ [true]) ∧ O s = push a := by
  obtain ⟨u,g,_,rfl⟩ := represent h
  have p : (keep u).Pairwise Younger := g.1.filter _
  by_cases h9 : ∀ w ∈ keep u, size w < 9
  · exact Or.inl (ordinary P h9)
  push Not at h9
  obtain ⟨w,hw,hw9⟩ := h9
  have small (v) (hv : v ∈ keep u) : size v < 10 :=
    of_decide_eq_true (List.mem_filter.mp hv).2
  have x := small w hw
  have y : size w = 9 := by omega
  obtain ⟨a,t,e,_⟩ := List.eq_append_cons_of_mem hw
  have empty : t = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hv
    have q := p
    rw [e] at q
    have l := ((List.pairwise_cons.mp (List.pairwise_append.mp q).2.1).1 v hv).1
    have m := small v (by rw [e]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hv))
    omega
  subst t
  refine Or.inr ⟨a,w,e,y,?_⟩
  rw [e] at p ⊢
  exact expiration P p y

/-- In the full stack, these pending frames already paid at expiration. -/
def paid : Stack → ℕ
  | [] => 0
  | w::s => (if size w < 10 then 0 else P (code w)) + paid s

theorem paidOpen (s : Stack) : paid P s + onOpen P (keep s) = paid P (push s) := by
  have e : paid P s + onOpen P (keep s) = paid P (grow true s) := by
    induction s with
    | nil => rfl
    | cons w s ih =>
      change _ = paid P ((w ++ [true]) :: grow true s)
      rw [paid, paid, sizeO, ← ih]
      by_cases h : size w < 10
      · rw [show keep (w::s) = w::keep s by simp [keep,h],onOpen,ite_eq_left h,
          snoc,short h,extend,ite_eq_left h]
        by_cases k : size w = 9
        · rw [ite_eq_left k,ite_eq_right (by omega)]
          omega
        rw [ite_eq_right k,ite_eq_left (by omega)]
        omega
      rw [show keep (w::s) = keep s by simp [keep,h],ite_eq_right h,
        ite_eq_right (by omega), frozen (by omega)]
      omega
  change _ = paid P ([] :: grow true s)
  rw [paid, ite_eq_left (show size [] < 10 by decide),zero_add,e]

theorem paidGrow (s : Stack) : paid P (grow false s) = paid P s := by
  induction s with
  | nil => rfl
  | cons w s ih =>
    change paid P ((w ++ [false]) :: grow false s) = _
    rw [paid,paid,sizeC,ih]
    by_cases h : size w < 10
    · rw [ite_eq_left h,ite_eq_left h]
    rw [frozen (by omega)]

def due : Stack → ℕ
  | [] => 0
  | w::_ => P (code w)

theorem paidClose {s} (g : Good s) :
    paid P s + onClose P (keep s) = paid P (pop s) + due P s := by
  cases s with
  | nil => rfl
  | cons w s =>
    change _ = paid P (grow false s) + P (code w)
    rw [paidGrow,paid]
    by_cases h : size w < 10
    · rw [show keep (w::s) = w::keep s by simp [keep,h], onClose, short h, ite_eq_left h,
        zero_add]
    rw [show keep (w::s) = keep s by simp [keep,h],noYoung g.1 h,onClose,ite_eq_right h]
    omega

end Ledger
