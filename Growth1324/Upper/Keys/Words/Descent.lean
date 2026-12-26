module
prelude
public import Growth1324.Upper.Keys.Words.WordTraversal

@[expose] public section
namespace Graph
open Forest

def mass : Stack → Nat
  | [] => 0
  | (f,_)::st => vertices f + mass st

def size (k : Key) := vertices k.active + mass k.saved
def weight (k : Key) := size k + k.saved.length

/-- For a nonzero label, the bottom forest must end with a bare leaf.
It is the active forest exactly when the stack is empty. -/
def Proper (l : Nat) : Forest → Stack → Prop
  | f, [] => f ≠ z ∧ (l = 0 ∨ ∃ p, f = crossing p)
  | f, (g,s)::st => f ≠ z ∧ s < 8 ∧ Proper l g st

def Budget (l t : Nat) :=
  (l = 0 ∧ t ≤ 9) ∨ (∃ u, Legal u ∧ l = tag u ∧ t + opens u ≤ 10)

def Valid (k : Key) := Proper k.label k.active k.saved ∧ Budget k.label (weight k)

def StepSpec (k : Key) : Next → Prop
  | .done l => l = k.label ∧ k.active = n z z ∧ k.saved = [] ∧ size k = 1
  | .go t s => Valid t ∧ t.label = k.label ∧ s < 8 ∧ size t + 1 = size k ∧
      weight t ≤ weight k

variable {k t : Key} {s l : Nat} {x y : Forest} {st : Stack}

theorem proper_active (h : Proper l x st) : x ≠ z := by
  cases st with
  | nil => exact h.1
  | cons a st => cases a; exact h.1

theorem vertices_pos (h : x ≠ z) : 0 < vertices x := by
  cases x with
  | z => contradiction
  | n a b => exact Nat.succ_pos _

theorem size_pos (h : Valid k) : 0 < size k := by
  have := vertices_pos (proper_active h.1)
  unfold size
  omega

theorem budget_down {a b : Nat} (h : Budget l b) (le : a ≤ b) : Budget l a := by
  rcases h with ⟨e,h⟩ | ⟨u,hu,e,h⟩
  · exact .inl ⟨e,Nat.le_trans le h⟩
  · exact .inr ⟨u,hu,e,by omega⟩

theorem root_valid {w : Word} (h : rootKey w = some k) : Valid k := by
  rcases root_iff.mp h with ⟨f,hn,hs,_,rfl⟩ | ⟨p,u,hu,he,_,rfl⟩
  · exact ⟨⟨hn,.inl rfl⟩,.inl ⟨rfl,Nat.le_of_lt_succ hs⟩⟩
  · have hn : crossing p ≠ z := by cases p <;> simp [crossing,joinF]
    refine ⟨⟨hn,.inr ⟨p,rfl⟩⟩,.inr ⟨u,hu,rfl,?_⟩⟩
    change vertices (crossing p) + opens u ≤ 10
    rw [cross_size,he]
    exact Nat.le_refl _

theorem sibling (h : Proper l (n x y) st) (hy : y ≠ z) : Proper l y st := by
  cases st with
  | nil =>
    refine ⟨hy,?_⟩
    rcases h.2 with hz | ⟨p,hp⟩
    · exact .inl hz
    · cases p with
      | z => exact False.elim (hy (Forest.n.inj hp).2)
      | n a b => exact .inr ⟨b,(Forest.n.inj hp).2⟩
  | cons a st => cases a; exact ⟨hy,h.2⟩

theorem unary_unit (h : Proper l (n x z) []) (hx : x ≠ z) : l = 0 := by
  rcases h.2 with h | ⟨p,h⟩
  · exact h
  · cases p with
    | z => exact False.elim (hx (Forest.n.inj h).1)
    | n a b =>
      have e : z = crossing b := (Forest.n.inj h).2
      cases b <;> contradiction

theorem step_go (hk : Valid k) (ht : Proper k.label t.active t.saved)
    (hl : t.label = k.label) (hs : s < 8) (hm : size t + 1 = size k)
    (hd : t.saved.length ≤ k.saved.length + 1) :
    StepSpec k (.go t s) := by
  have le : weight t ≤ weight k := by unfold weight; omega
  refine ⟨?_,hl,hs,hm,le⟩
  unfold Valid
  rw [hl]
  exact ⟨ht,budget_down hk.2 le⟩

theorem next_spec (hk : Valid k) (r : Fin 8) : StepSpec k (stop k r.val) := by
  rcases k with ⟨l,f,st⟩
  cases f with
  | z => exact False.elim (proper_active hk.1 rfl)
  | n x y =>
    have hp : Proper l (n x y) st := hk.1
    cases y with
    | n a b =>
      have hy := sibling hp (by simp)
      cases x with
      | z =>
        simp only [stop,save,resume]
        exact step_go hk hy rfl r.isLt (by simp [size,vertices]; omega) (by simp)
      | n c d =>
        simp only [stop,save,resume]
        exact step_go hk ⟨by simp,r.isLt,hy⟩ rfl (by decide)
          (by simp only [size,mass,vertices]; omega) (by simp)
    | z =>
      cases st with
      | nil =>
        cases x with
        | z => exact ⟨rfl,rfl,rfl,rfl⟩
        | n a b =>
          have hl := unary_unit hp (by simp)
          simp only [stop,save,resume]
          exact step_go hk ⟨by simp,.inl hl⟩ rfl (by decide) rfl (by simp)
      | cons fr rest =>
        obtain ⟨g,s⟩ := fr
        have hs : min 7 (s+r.val) < 8 := Nat.lt_succ_of_le (Nat.min_le_left _ _)
        cases x with
        | z =>
          simp only [stop,save,resume]
          exact step_go hk hp.2.2 rfl hs (by simp only [size,vertices,mass]; omega) (by simp; omega)
        | n a b =>
          simp only [stop,save,resume]
          exact step_go hk ⟨by simp,hs,hp.2.2⟩ rfl (by decide)
            (by simp only [size,vertices,mass]; omega) (by simp)

theorem next_size (hk : Valid k) (r : Fin 8) (h : stop k r.val = .go t s) :
    size t + 1 = size k := by
  have e := next_spec hk r
  rw [h] at e
  exact e.2.2.2.1
/-- A nonterminal choice at a valid key preserves validity and label, returns a reserve below eight and does not increase weight. -/
theorem next_valid (hk : Valid k) (r : Fin 8) (h : stop k r.val = .go t s) :
    Valid t ∧ s < 8 ∧ t.label = k.label ∧ weight t ≤ weight k := by
  have e := next_spec hk r
  rw [h] at e
  exact ⟨e.1,e.2.2.1,e.2.1,e.2.2.2.2⟩

theorem terminal (hk : Valid k) (r : Fin 8) :
    stop k r.val = .done l ↔ l = k.label ∧ size k = 1 := by
  have e := next_spec hk r
  cases h : stop k r.val with
  | done u =>
    rw [h] at e
    simp [e.1,e.2.2.2,eq_comm]
  | go t s =>
    have pos := size_pos (next_valid hk r h).1
    have := next_size hk r h
    simp [show size k ≠ 1 by omega]
/-- Every key reachable from the prescribed roots is valid. -/
theorem reach_valid (h : Reach roots k) : Valid k := by
  induction h with
  | start h =>
    obtain ⟨_,e⟩ := root_mem.mp h
    exact root_valid e
  | advance _ r e ih => exact (next_valid ih r e).1

theorem follow_exact (hk : Valid k) (pick : Choose) (entry : Nat) (past : History) :
    ∃ tr : History, tr.length = past.length + size k ∧
      ∀ fuel, follow pick fuel k entry past =
        if size k ≤ fuel then some (tr,k.label) else none := by
  induction m : size k using Nat.strongRecOn generalizing k entry past with
  | ind m ih =>
    let r := pick past entry
    let after := (entry,r.val)::past
    have pos := size_pos hk
    cases he : stop k r.val with
    | done u =>
      obtain ⟨hl,hs⟩ := (terminal hk r).mp he
      refine ⟨after,by simp [after,← m,hs],?_⟩
      intro fuel
      cases fuel with
      | zero => simp [follow, ← m, Nat.not_le_of_gt pos]
      | succ fuel =>
        simp only [follow, ← show r = pick past entry from rfl, he, hl, ← m, hs]
        simp [after]
    | go t s =>
      obtain ⟨ht,_,hl,_⟩ := next_valid hk r he
      have hs := next_size hk r he
      obtain ⟨tr,htl,hr⟩ := ih (size t) (by omega) ht s after rfl
      refine ⟨tr,?_,?_⟩
      · simp only [after,List.length_cons] at htl
        omega
      intro fuel
      cases fuel with
      | zero => simp [follow, ← m, Nat.not_le_of_gt pos]
      | succ fuel =>
        simp only [follow, ← show r = pick past entry from rfl, he, ← m, ← hs,
          Nat.succ_le_succ_iff]
        exact (hr fuel).trans (by rw [hl])

end Graph
