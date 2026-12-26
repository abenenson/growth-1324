module
prelude
public import Growth1324.Upper.Keys.Words.Descent

@[expose] public section
namespace Graph
open Forest

/-- Stop immediately after the requested opening, or take the entire shorter list. -/
def through : Nat → Word → Word
  | _, [] => []
  | 0, _ :: _ => []
  | d+1, false :: w => false :: through d w
  | d+1, true :: w => true :: through (d+1) w

def visible (f : Forest) := through 10 (spell f)

theorem need_append (w v : Word) :
    need (w ++ v) = max (need w) (need v + w.length - 2 * opens w) := by
  induction w with
  | nil => simp [need,opens]
  | cons b w ih =>
    cases b <;> simp only [List.cons_append, List.length_cons, need, opens, ih] <;> omega

theorem close_count (i : Nat) :
    need (List.replicate i true) = i ∧ opens (List.replicate i true) = 0 := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih => simp [List.replicate_succ,need,opens,ih]

theorem opens_append (w v : Word) : opens (w ++ v) = opens w + opens v := by
  induction w with
  | nil => simp [opens]
  | cons b w ih => cases b <;> simp [opens,ih,Nat.add_right_comm]

theorem balanced_form {w : Word} (hn : need w = 0) (hl : w.length = 2 * opens w) :
    ∃ f, spell f = w := by
  obtain ⟨a,b,c⟩ := parse_spec w
  cases e : parse w with
  | mk f fs t =>
    rw [e] at a b c
    have emp : fs = [] := List.eq_nil_of_length_eq_zero (a.trans hn)
    subst fs
    cases t with
    | none =>
      change spell f ++ [] = w at b
      exact ⟨f, by simpa using b⟩
    | some u =>
      change spell f ++ false :: u = w at b
      obtain ⟨x,y,_⟩ := sizes f (false :: u)
      rw [b, opens] at x
      rw [b, List.length_cons] at y
      have le := word_bound u
      have hu := c u rfl
      omega

theorem completion {u : Word} (h : need u = 0) :
    ∃ f v, spell f = u ++ v ∧ vertices f = opens u := by
  let v := List.replicate (2 * opens u - u.length) true
  have hb := word_bound u
  have hv : need v = 2 * opens u - u.length ∧ opens v = 0 := close_count _
  have hl : v.length = 2 * opens u - u.length := List.length_replicate
  have hn : need (u ++ v) = 0 := by rw [need_append]; omega
  have ho : opens (u ++ v) = opens u := by rw [opens_append,hv.2,Nat.add_zero]
  obtain ⟨f,e⟩ := balanced_form hn (by rw [List.length_append,ho]; omega)
  have x := (sizes f []).1
  rw [List.append_nil,e,ho,opens,Nat.add_zero] at x
  exact ⟨f,v,e,x.symm⟩

theorem through_zero (w : Word) : through 0 w = [] := by
  cases w <;> rfl

theorem through_short {d : Nat} {w : Word} (h : opens w < d) : through d w = w := by
  induction w generalizing d with
  | nil => rfl
  | cons b w ih =>
    cases d with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ d =>
      cases b <;> rw [through] <;> rw [opens] at h <;> rw [ih (by omega)]

theorem through_end {w : Word} (h : LastOpen w) (v : Word) :
    through (opens w) (w ++ v) = w := by
  suffices 0 < opens w ∧ through (opens w) (w ++ v) = w from this.2
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases w with
    | nil =>
      cases b with
      | false => simp [opens,through,through_zero]
      | true => simp [LastOpen] at h
    | cons c w =>
      have hl : LastOpen (c::w) := by simpa [LastOpen] using h
      obtain ⟨hp,e⟩ := ih hl
      cases b with
      | false =>
        rw [opens,List.cons_append,through,e]
        exact ⟨Nat.succ_pos _,rfl⟩
      | true =>
        cases eq : opens (c::w) with
        | zero => omega
        | succ d =>
          rw [eq] at e
          rw [opens,eq,List.cons_append,through,e]
          exact ⟨Nat.succ_pos _,rfl⟩

theorem through_spec {d : Nat} {w : Word} (hp : 0 < d) (hd : d ≤ opens w) :
    opens (through d w) = d ∧ need (through d w) ≤ need w ∧ LastOpen (through d w) ∧
    ∃ v, w = through d w ++ v := by
  induction w generalizing d with
  | nil => rw [opens] at hd; omega
  | cons b w ih =>
    have push (c : Bool) {v : Word} (h : LastOpen v) : LastOpen (c::v) := by
      unfold LastOpen at *
      simp [List.getLast?_cons,h]
    cases d with
    | zero => omega
    | succ d =>
      cases b with
      | false =>
        rw [opens] at hd
        cases d with
        | zero =>
          rw [through,through_zero]
          exact ⟨rfl,Nat.zero_le _,rfl,w,rfl⟩
        | succ d =>
          obtain ⟨a,c,e,v,hv⟩ := ih (d := d+1) (by omega) (by omega)
          rw [through,opens,need,need]
          exact ⟨by omega,by omega,push _ e,v,congrArg (List.cons false) hv⟩
      | true =>
        rw [opens] at hd
        obtain ⟨a,c,e,v,hv⟩ := ih hp hd
        rw [through,opens,need,need]
        exact ⟨a,by omega,push _ e,v,congrArg (List.cons true) hv⟩

theorem through_append {d : Nat} {w : Word} (h : opens w < d) (v : Word) :
    through d (w ++ v) = w ++ through (d - opens w) v := by
  induction w generalizing d with
  | nil => simp [opens]
  | cons b w ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases b <;> rw [opens] at h <;>
        rw [List.cons_append,through,opens,ih (by omega),List.cons_append]
      rw [Nat.succ_sub_succ_eq_sub]

theorem forest_stats (f : Forest) :
    opens (spell f) = vertices f ∧ need (spell f) = 0 := by
  have h := sizes f []
  simp only [List.append_nil,opens,need,Nat.add_zero] at h
  exact ⟨h.1,h.2.2⟩

theorem join_spell (f g : Forest) : spell (joinF f g) = spell f ++ spell g := by
  induction f with
  | z => rfl
  | n x y _ ih => simp [joinF,spell,ih]

theorem crossing_tree {d : Nat} {f : Forest} (hd : 0 < d) (hf : d ≤ vertices f) :
    ∃ p x y, f = joinF p (n x y) ∧ vertices p < d ∧ d ≤ vertices p + 1 + vertices x := by
  induction f generalizing d with
  | z => rw [vertices] at hf; omega
  | n x y _ ih =>
    rw [vertices] at hf
    by_cases h : d ≤ vertices x + 1
    · exact ⟨z,x,y,rfl,hd,by rw [vertices]; omega⟩
    · obtain ⟨p,a,b,e,hp,hx⟩ := ih (d := d - (vertices x + 1)) (by omega) (by omega)
      exact ⟨n x p,a,b,congrArg (n x) e,by rw [vertices]; omega,by rw [vertices]; omega⟩

theorem actual_long {f : Forest} (h : 10 ≤ vertices f) :
    ∃ p x y u, f = joinF p (n x y) ∧ Legal u ∧ vertices p + 1 + opens u = 10 ∧
      (∃ v, spell x = u ++ v) ∧ visible f = spell p ++ false :: u ∧
      rootKey (visible f) = some (longKey p u) := by
  obtain ⟨p,x,y,e,hp,hx⟩ := crossing_tree (by decide) h
  let d := 9 - vertices p
  have bound : d ≤ opens (spell x) := by rw [(forest_stats x).1]; unfold d; omega
  have block : ∃ u v, Legal u ∧ opens u = d ∧ spell x = u ++ v := by
    by_cases hz : d = 0
    · exact ⟨[],spell x,⟨rfl,.inl rfl,by decide⟩,hz.symm,rfl⟩
    obtain ⟨a,b,c,v,hv⟩ := through_spec (by omega) bound
    rw [(forest_stats x).2] at b
    exact ⟨_,v,⟨Nat.eq_zero_of_le_zero b,.inr c,by rw [a]; unfold d; omega⟩,a,hv⟩
  obtain ⟨u,v,hu,a,b⟩ := block
  have eq : vertices p + 1 + opens u = 10 := by unfold d at a; omega
  have hl := (long_spell hu eq).1
  have cut := through_end hl.2.1 (v ++ true :: spell y)
  rw [hl.2.2] at cut
  have hv : visible f = spell p ++ false :: u := by
    rw [visible,e,join_spell,spell,b]
    simpa only [List.append_assoc,List.cons_append] using cut
  exact ⟨p,x,y,u,e,hu,eq,⟨v,b⟩,hv,by rw [hv,long_root hu eq]⟩

theorem actual_codes {w : Word} : w ∈ codes ↔ ∃ f, visible f = w := by
  rw [codes_mem]
  constructor
  · rintro (hs | hl)
    · obtain ⟨f,rfl,hf,_⟩ := short_form hs
      exact ⟨f,through_short (by rw [(forest_stats f).1]; exact hf)⟩
    · obtain ⟨f,v,e,_⟩ := completion hl.1
      refine ⟨f,?_⟩
      rw [visible,e,← hl.2.2,through_end hl.2.1]
  · rintro ⟨f,rfl⟩
    by_cases h : vertices f < 10
    · left
      rw [visible,through_short (by rw [(forest_stats f).1]; exact h)]
      exact (short_spell h).1
    · obtain ⟨p,_,_,u,_,hu,hp,_,e,_⟩ := actual_long (f := f) (by omega)
      rw [e]
      exact .inr (long_spell hu hp).1

theorem actual_roots {k : Key} :
    k ∈ roots ↔ ∃ f, f ≠ z ∧ rootKey (visible f) = some k := by
  constructor
  · intro h
    obtain ⟨w,hw,e⟩ := List.mem_filterMap.mp h
    obtain ⟨f,rfl⟩ := actual_codes.mp hw
    refine ⟨f,?_,e⟩
    rintro rfl
    change none = some k at e
    cases e
  · rintro ⟨f,_,h⟩
    exact root_mem.mpr ⟨_,h⟩

end Graph
