module
prelude
public import Growth1324.Upper.Keys.Words.ShortAndLong

@[expose] public section
namespace Graph
open Forest

/-- Short and long words have disjoint tags. Crossing is cancellable even
when the complete leading forest itself ends with a leaf. -/
theorem root_inj {w v : Word} {k : Key} (h : rootKey w = some k)
    (e : rootKey v = some k) : w = v := by
  rcases root_iff.mp h with ⟨f,_,_,rfl,rfl⟩ | ⟨p,u,hu,_,rfl,rfl⟩
  · rcases root_iff.mp e with ⟨g,_,_,rfl,hg⟩ | ⟨q,v,_,_,rfl,eq⟩
    · exact congrArg spell (congrArg Key.active hg).symm
    · exact False.elim (Nat.ne_of_gt (tag_pos v) (congrArg Key.label eq))
  · rcases root_iff.mp e with ⟨g,_,_,rfl,hg⟩ | ⟨q,v,hv,_,rfl,eq⟩
    · exact False.elim (Nat.ne_of_gt (tag_pos u) (congrArg Key.label hg).symm)
    · have a : q = p := cross_inj (congrArg Key.active eq)
      have b : v = u := tag_inj hv hu (congrArg Key.label eq)
      rw [a,b]

theorem roots_unique : roots.Nodup := by
  apply List.Pairwise.filterMap rootKey _ codes_unique
  rintro w v hn k hw _ hv rfl
  exact hn (root_inj hw hv)

/-- Complete a label for ranking within its own size class. Tag order is
lexicographic over all lengths and is independent of this forest digit. -/
def labelForest (u : Word) :=
  (parse (u ++ List.replicate (2 * opens u - u.length) true)).front

theorem label_digit {u : Word} (h : Legal u) :
    vertices (labelForest u) = opens u ∧ through (opens u) (spell (labelForest u)) = u := by
  let v := List.replicate (2 * opens u - u.length) true
  have hn := h.1
  have hb := word_bound u
  have hv : need v = 2 * opens u - u.length ∧ opens v = 0 := close_count _
  have hl : v.length = 2 * opens u - u.length := List.length_replicate
  have ht : need (u ++ v) = 0 := by rw [need_append]; omega
  have ho : opens (u ++ v) = opens u := by rw [opens_append,hv.2,Nat.add_zero]
  obtain ⟨f,e⟩ := balanced_form ht (by rw [List.length_append,ho]; omega)
  have x := (forest_stats f).1
  rw [e,ho] at x
  have small : vertices f < 10 := x ▸ h.2.2
  have ef : labelForest u = f := by
    change (parse (u ++ v)).front = _
    rw [← e,(short_spell small).2]
  rw [ef,e]
  refine ⟨x.symm,?_⟩
  rcases h.2.1 with rfl | last
  · exact through_zero _
  · exact through_end last v

theorem label_inj {u v : Word} (hu : Legal u) (hv : Legal v)
    (e : labelForest u = labelForest v) : u = v := by
  obtain ⟨a,b⟩ := label_digit hu
  obtain ⟨c,d⟩ := label_digit hv
  rw [e,c] at a
  rw [← a,e,d] at b
  exact b.symm

theorem rank_bottom (l : Nat) (f : Forest) :
    Valid ⟨l,f,[]⟩ ↔
      (l = 0 ∧ f ≠ z ∧ vertices f ≤ 9) ∨
      (∃ u p, Legal u ∧ l = tag u ∧ f = crossing p ∧ vertices p + 1 + opens u ≤ 10) := by
  simp only [Valid,Proper,Budget,weight,size,mass,List.length_nil,Nat.add_zero]
  constructor
  · rintro ⟨⟨hn,hb⟩,⟨hl,hw⟩ | ⟨u,hu,hl,hw⟩⟩
    · exact .inl ⟨hl,hn,hw⟩
    · rcases hb with hz | ⟨p,rfl⟩
      · exact False.elim (Nat.ne_of_gt (tag_pos u) (hl.symm.trans hz))
      · rw [cross_size] at hw
        exact .inr ⟨u,p,hu,hl,rfl,hw⟩
  · rintro (⟨hl,hn,hw⟩ | ⟨u,p,hu,hl,rfl,hw⟩)
    · exact ⟨⟨hn,.inl hl⟩,.inl ⟨hl,hw⟩⟩
    · have hn : crossing p ≠ z := by cases p <;> simp [crossing,joinF]
      exact ⟨⟨hn,.inr ⟨p,rfl⟩⟩,.inr ⟨u,hu,hl,by rw [cross_size]; exact hw⟩⟩

theorem frame_weight (l : Nat) (x y : Forest) (s : Nat) (st : Stack) :
    weight ⟨l,x,(y,s)::st⟩ = vertices x + weight ⟨l,y,st⟩ + 1 := by
  simp only [weight,size,mass,List.length_cons]
  omega

theorem rank_frame (l : Nat) (x y : Forest) (s : Nat) (st : Stack) :
    Valid ⟨l,x,(y,s)::st⟩ ↔ x ≠ z ∧ s < 8 ∧ Valid ⟨l,y,st⟩ ∧
      Budget l (vertices x + weight ⟨l,y,st⟩ + 1) := by
  unfold Valid
  rw [frame_weight,Proper]
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    exact ⟨a,b,⟨c,budget_down d (by omega)⟩,d⟩
  · rintro ⟨a,b,⟨c,_⟩,d⟩
    exact ⟨⟨a,b,c⟩,d⟩

/-- Changing the nearest saved digit never changes the class or weight. -/
theorem vary_digit {l s : Nat} {x y : Forest} {st : Stack}
    (h : Valid ⟨l,x,(y,s)::st⟩) (r : Fin 8) :
    Valid ⟨l,x,(y,r.val)::st⟩ ∧
      weight ⟨l,x,(y,r.val)::st⟩ = weight ⟨l,x,(y,s)::st⟩ := by
  obtain ⟨hx,_,ht,hb⟩ := (rank_frame ..).mp h
  exact ⟨(rank_frame ..).mpr ⟨hx,r.isLt,ht,hb⟩,rfl⟩

/-- Four shapes suffice. The varying argument is either the entrance
reserve or the least significant saved digit. -/
inductive Window where
  | finish (l : Nat)
  | fixed (t : Key)
  | entry (t : Key) (base : Nat)
  | digit (l : Nat) (x y : Forest) (tail : Stack) (base : Nat)

def Window.atReserve (r : Fin 8) : Window → Next
  | .finish l => .done l
  | .fixed t => .go t 0
  | .entry t s => .go t (min 7 (s + r.val))
  | .digit l x y st s => .go ⟨l,x,(y,min 7 (s + r.val))::st⟩ 0

def Window.base : Window → Nat
  | .entry _ s | .digit _ _ _ _ s => s
  | _ => 0

def window (k : Key) : Window :=
  match k.active, k.saved with
  | z, _ | n z z, [] => .finish k.label
  | n z z, (g,s)::st => .entry ⟨k.label,g,st⟩ s
  | n z (n a b), st => .entry ⟨k.label,n a b,st⟩ 0
  | n (n a b) z, [] => .fixed ⟨k.label,n a b,[]⟩
  | n (n a b) z, (g,s)::st => .digit k.label (n a b) g st s
  | n (n a b) (n c d), st => .digit k.label (n a b) (n c d) st 0
/-- Reading the window at any of the eight reserves gives exactly the corresponding stop transition. -/
theorem window_stop (k : Key) (r : Fin 8) :
    (window k).atReserve r = stop k r.val := by
  have cap : min 7 (0 + r.val) = r.val := by
    rw [Nat.zero_add,Nat.min_eq_right (Nat.le_of_lt_succ r.isLt)]
  rcases k with ⟨l,f,st⟩
  cases f with
  | z => rfl
  | n x y =>
    cases y with
    | n a b =>
      cases x <;> simp only [window,Window.atReserve,stop,resume,save,cap]
    | z =>
      cases st with
      | nil => cases x <;> rfl
      | cons a st => cases a; cases x <;> rfl
/-- A valid key has window base below eight, and every reserve choice satisfies `StepSpec`. -/
theorem window_bound {k : Key} (h : Valid k) :
    (window k).base < 8 ∧ ∀ r, StepSpec k ((window k).atReserve r) := by
  refine ⟨?_,fun r => by rw [window_stop]; exact next_spec h r⟩
  rcases k with ⟨l,f,st⟩
  cases f with
  | z => exact Nat.zero_lt_succ _
  | n x y =>
    cases y with
    | n a b => cases x <;> exact Nat.zero_lt_succ _
    | z =>
      cases st with
      | nil => cases x <;> exact Nat.zero_lt_succ _
      | cons a st =>
        cases a
        cases x <;> exact h.1.2.1

/-- Checks on the input bundle are the only premises. -/
def checkRoots (g : Bundle) := assemble roots g

theorem client {g : Bundle} (ok : checkRoots g = true) :
    SoundGraph roots g ∧ ∀ k, Reach roots k →
      Valid k ∧ Source g k (g.dict (code k)) ∧ ∀ r : Fin 8, StepSpec k (stop k r.val) := by
  have soundness := assembly_sound (roots := roots) (g := g) ok
  refine ⟨soundness,?_⟩
  intro k hr
  have hv := reach_valid hr
  exact ⟨hv,(soundness.reachable k hr).1,next_spec hv⟩

theorem run_root {g : Bundle} (ok : checkRoots g = true) {w : Word} {k : Key}
    (h : rootKey w = some k) (pick : Choose) :
    let b := g.dict (code k)
    ∃ tr : History, tr.length = size k ∧
      follow pick (size k) k 0 [] = some (tr,k.label) ∧
      walk g pick (b+1) b 0 [] = some (tr,k.label) := by
  let b := g.dict (code k)
  have hr : Reach roots k := .start (root_mem.mpr ⟨w,h⟩)
  obtain ⟨t,ht⟩ := (((client ok).1.reachable k hr).2 pick 0 [])
  obtain ⟨u,len,hu⟩ := follow_exact (root_valid h) pick 0 []
  have both := (ht (b + size k + 1) (by unfold b; omega)).2
  rw [hu, ite_eq_left (by omega : size k ≤ b + size k + 1)] at both
  have e : u = t := congrArg Prod.fst (Option.some.inj both)
  subst t
  refine ⟨u,by simpa using len,?_,(ht (b+1) (Nat.lt_succ_self b)).1⟩
  rw [hu,ite_eq_left (Nat.le_refl _)]

end Graph
