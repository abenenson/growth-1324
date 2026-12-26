import Growth1324.Upper.Check.Production.Raw.RawTables
import Growth1324.Upper.Check.Rows.Decode.Bytes

/-! The eleven states of a walk as arithmetic on the letters of its site. No table occurs here.

Site `i` has pending words from `frames (readIndex 18 9 0 i)`, empty for the empty word. After `t` opens
a word of size `k` survives exactly if `k + t < 10`. So the state after `t` opens is spelled by the
oldest survivor followed by `t` opens, or by the fresh stack if none survives. Closing can leave an empty stack.
Both numbers follow from four numbers of that word: its spelling, the opens it has left, its height
and its own site number. `trail` proves this for every site and every `t` up to 10. -/

namespace PaySites
open Contour SiteIndex

/-! ### Stacks after `t` opens -/

def opens (t : ℕ) : Word := List.replicate t true

theorem opens_succ (t : ℕ) : opens (t+1) = opens t ++ [true] := List.replicate_succ'

theorem size_append (u v : Word) : size (u ++ v) = size u + size v := List.count_append

theorem size_opens (t : ℕ) : size (opens t) = t := List.count_replicate_self

/-- The words that survive `t` opens, each with `t` opens behind it. -/
theorem aged_eq (s : Stack) (small : ∀ w ∈ s, size w < 10) (t : ℕ) :
    age^[t] s = (s.filter fun w => decide (size w + t < 10)).map fun w => w ++ opens t := by
  induction t with
  | zero =>
    have e : s.filter (fun w => decide (size w + 0 < 10)) = s :=
      List.filter_eq_self.mpr fun w m => decide_eq_true (small w m)
    rw [e]
    simp [opens]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold age grow keep
    rw [List.map_map,List.filter_map,List.filter_filter]
    have f : ((fun w : Word => w ++ [true]) ∘ fun w => w ++ opens t) =
        fun w => w ++ opens (t+1) := by
      funext w
      simp only [Function.comp_apply,List.append_assoc,opens_succ]
    rw [f]
    refine congrArg (List.map _) (List.filter_congr fun w _ => ?_)
    rw [Function.comp_apply,size_append,size_opens,← Bool.decide_and]
    exact decide_eq_decide.mpr ⟨fun h => by omega,fun h => by omega⟩

/-- The words that the opens themselves push. -/
theorem fresh_eq : ∀ t, t ≤ 10 → O^[t] [] = (List.range t).map opens := by
  have all : ∀ t : Fin 11, O^[t.val] [] = (List.range t.val).map opens := by decide +kernel
  exact fun t h => all ⟨t,by omega⟩

/-- The last word pushed is the youngest. A close drops it. -/
theorem fresh_tail : ∀ t, t ≤ 9 → (O^[t+1] []).tail = (List.range t).map fun k => opens (k+1) := by
  have all : ∀ t : Fin 10, (O^[t.val+1] []).tail =
      (List.range t.val).map fun k => opens (k+1) := by decide +kernel
  exact fun t h => all ⟨t,by omega⟩

/-- The oldest word of the list `F`, oldest first, that survives `t` opens. -/
def alive (F : List Word) (t : ℕ) : Option Word := F.find? fun w => decide (size w + t < 10)

theorem last_alive (F : List Word) (t : ℕ) :
    ((F.reverse.filter fun w => decide (size w + t < 10)).map fun w => w ++ opens t).getLast? =
      (alive F t).map fun w => w ++ opens t := by
  rw [List.getLast?_map,List.filter_reverse,List.getLast?_reverse,List.head?_filter]
  rfl

/-- The oldest word after `t` opens. -/
theorem last_open {F : List Word} (small : ∀ w ∈ F, size w < 10) {t : ℕ} (h : t ≤ 10) :
    (O^[t] F.reverse).getLast? = ((alive F t).map fun w => w ++ opens t).or
      (if t = 0 then none else some (opens (t-1))) := by
  rw [transient,aged_eq _ (fun w m => small w (List.mem_reverse.mp m)),List.getLast?_append,
    last_alive,fresh_eq t h,List.getLast?_map,List.getLast?_range]
  split <;> rfl

/-- The oldest word after `t+1` opens and one close. -/
theorem last_close {F : List Word} (small : ∀ w ∈ F, size w < 10) {t : ℕ} (h : t ≤ 9) :
    (C (O^[t+1] F.reverse)).getLast? =
      (((alive F (t+1)).map fun w => w ++ opens (t+1)).or
        (if t = 0 then none else some (opens t))).map fun w => w ++ [false] := by
  have ne : O^[t+1] ([] : Stack) ≠ [] := by
    rw [Function.iterate_succ_apply']
    exact List.cons_ne_nil _ _
  unfold C pop grow
  rw [transient,aged_eq _ (fun w m => small w (List.mem_reverse.mp m)),
    List.tail_append_of_ne_nil ne,List.getLast?_map,List.getLast?_append,last_alive,
    fresh_tail t h,List.getLast?_map,List.getLast?_range]
  cases t with
  | zero => rfl
  | succ t => rfl

/-- A close without an open keeps the oldest word unless it is the only one. -/
theorem last_pop (f : Word) (F : List Word) :
    (C (f::F).reverse).getLast? = if F = [] then none else some (f ++ [false]) := by
  unfold C pop grow
  rw [List.getLast?_map,List.reverse_cons]
  cases F using List.reverseRecOn with
  | nil => rfl
  | append_singleton F g =>
    rw [List.reverse_append]
    change (((F.reverse ++ [f]).getLast?).map fun w => w ++ [false]) = _
    rw [List.getLast?_append]
    simp

/-! ### Numbers of a word -/

/-- Opens left, height and site number after the letters of a word. -/
def run : Word → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | [], a, h, n => (a,h,n)
  | false::w, a, h, n => run w a (h-1) (n+1)
  | true::w, a, h, n => run w (a-1) (h+1) (n + left a h)

theorem run_index (w v : Word) (a h n : ℕ) :
    n + index a h (w ++ v) = (run w a h n).2.2 + index (run w a h n).1 (run w a h n).2.1 v := by
  induction w generalizing a h n with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [List.cons_append,index,run,← ih]
      omega
    · rw [List.cons_append,index,run,← ih]
      omega

theorem run_room (w : Word) (a h n : ℕ) : (run w a h n).1 = a - size w := by
  induction w generalizing a h n with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [run,ih]
      simp [size]
    · rw [run,ih]
      simp only [size,List.count_cons_self]
      omega

/-- What `t` opens add to the site number. -/
def rise : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t+1, a, h => left a h + rise t (a-1) (h+1)

theorem rise_index (t a h : ℕ) : index a h (opens t ++ [false]) = rise t a h + 1 := by
  induction t generalizing a h with
  | zero => rfl
  | succ t ih =>
    change index a h (true :: (opens t ++ [false])) = _
    rw [index,ih,rise]
    omega

/-- The site number of a word with `t` opens and one close behind it. -/
theorem close_index (w : Word) (t : ℕ) : index 9 0 (w ++ opens t ++ [false]) =
    (run w 9 0 0).2.2 + rise t (run w 9 0 0).1 (run w 9 0 0).2.1 + 1 := by
  have e := run_index w (opens t ++ [false]) 9 0 0
  rw [Nat.zero_add,rise_index] at e
  rw [List.append_assoc,e]
  omega

theorem number_open (w : Word) : Base.number (w ++ [true]) = 2*Base.number w + 1 := by
  simp only [Base.number,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem number_opens (w : Word) (t : ℕ) :
    Base.number (w ++ opens t) = 2^t*(Base.number w + 1) - 1 := by
  have h : Base.number (w ++ opens t) + 1 = 2^t*(Base.number w + 1) := by
    induction t with
    | zero => simp [opens]
    | succ t ih =>
      rw [opens_succ,← List.append_assoc,number_open,pow_succ]
      calc 2*Base.number (w ++ opens t) + 1 + 1 = 2*(Base.number (w ++ opens t) + 1) := by omega
        _ = _ := by rw [ih]; ring
  omega

/-! ### Frames -/

/-- Pending words, oldest first: spelling with its own open, opens left, height, site number. -/
inductive Frames where
  | nil
  | cons (x a h n : ℕ) (rest : Frames)

def enc : List Word → Frames
  | [] => .nil
  | f::F => .cons (Base.number (true::f)) (run f 9 0 0).1 (run f 9 0 0).2.1 (run f 9 0 0).2.2 (enc F)

def Frames.none : Frames → Bool
  | .nil => true
  | .cons .. => false

theorem enc_none (F : List Word) : (enc F).none = true ↔ F = [] := by
  cases F <;> simp [enc,Frames.none]

/-- Number of the state after `t` opens, and the site it closes to. -/
def pick {α : Type} (t : ℕ) (K : ℕ → ℕ → α) : Frames → α
  | .nil => K (2^(t+1)-1) (if t ≤ 1 then 0 else rise (t-1) 9 0 + 1)
  | .cons x a h n r =>
    if t ≤ a then K (2^t*(x+1)-1) (if t = 0 ∧ r.none = true then 0 else n + rise t a h + 1)
    else pick t K r

/-- The number of the oldest word, and the site number of a stack from its oldest word. -/
def spelled (o : Option Word) : ℕ := Base.number (o.elim [] (true :: ·))
def placed (o : Option Word) : ℕ := index 9 0 (o.getD [])

theorem spelled_opens (t : ℕ) :
    spelled (if t = 0 then none else some (opens (t-1))) = 2^(t+1)-1 := by
  have e : spelled (if t = 0 then none else some (opens (t-1))) = Base.number ([] ++ opens t) := by
    cases t with
    | zero => rfl
    | succ t => rfl
  rw [e,number_opens]
  change 2^t*(1+1)-1 = _
  rw [pow_succ]

theorem placed_opens (t : ℕ) : placed ((if t = 0 then none else some (opens t)).map
    fun w => w ++ [false]) = if t = 0 then 0 else rise t 9 0 + 1 := by
  cases t with
  | zero => rfl
  | succ t => exact rise_index (t+1) 9 0

/-- The scan of the frames finds the oldest surviving word. -/
theorem pick_alive {α : Type} {F : List Word} (small : ∀ w ∈ F, size w < 10) (t : ℕ)
    (pos : 0 < t) (K : ℕ → ℕ → α) :
    pick t K (enc F) = K
      (spelled (((alive F t).map fun w => w ++ opens t).or
        (if t = 0 then none else some (opens (t-1)))))
      (placed ((((alive F t).map fun w => w ++ opens t).or
        (if t-1 = 0 then none else some (opens (t-1)))).map fun w => w ++ [false])) := by
  induction F with
  | nil =>
    change K _ _ = K (spelled (if t = 0 then none else some (opens (t-1)))) _
    rw [spelled_opens]
    change _ = K _ (placed ((if t-1 = 0 then none else some (opens (t-1))).map _))
    rw [placed_opens]
    refine congrArg _ (if_congr ⟨fun h => by omega,fun h => by omega⟩ rfl rfl)
  | cons f F ih =>
    have s := small f List.mem_cons_self
    rw [enc,pick,run_room,alive,List.find?_cons]
    by_cases h : size f + t < 10
    · rw [ite_eq_left (show t ≤ 9 - size f by omega),decide_eq_true h,
        ite_eq_right (show ¬(t = 0 ∧ (enc F).none = true) by omega)]
      change _ = K (Base.number ((true::f) ++ opens t)) (index 9 0 (f ++ opens t ++ [false]))
      rw [number_opens,close_index,run_room]
    · rw [ite_eq_right (show ¬t ≤ 9 - size f by omega),decide_eq_false h]
      exact ih fun w m => small w (List.mem_cons_of_mem _ m)

/-! ### Sites -/

/-- Pending words of a site from its oldest one. -/
def frames (w : Word) : List Word := if w.isEmpty then [] else w :: (collect w).2

theorem stack_frames (w : Word) : stack w = (frames w).reverse := by
  unfold stack frames
  split <;> rfl

theorem frames_small {w : Word} (p : Path 9 0 w) : ∀ u ∈ frames w, size u < 10 := by
  have k := ((pathIff _ _ _).mp p).2.1
  intro u m
  unfold frames at m
  split at m
  · cases m
  · rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := (tails m).2
      omega

theorem start_value (i : Fin 16796) :
    (Scan.init numbering i).val = (frames (readIndex 18 9 0 i.val)).reverse :=
  stack_frames _

theorem site_path (i : Fin 16796) : Path 9 0 (readIndex 18 9 0 i.val) :=
  (SiteIndex.decode 18 9 0 i.val (by decide) (by decide) i.isLt).1

/-- **State `t` of the walk of site `i`:** its number in the rank table and the site it closes
to, from the letters of the site. -/
theorem trail {α : Type} (i : Fin 16796) {t : ℕ} (h : t ≤ 10) (K : ℕ → ℕ → α) :
    pick t K (enc (frames (readIndex 18 9 0 i.val))) =
      K (Base.number (suffix (advance^[t] (Scan.init numbering i)).val))
        (numbering (finish (advance^[t] (Scan.init numbering i)))).val := by
  have small := frames_small (site_path i)
  have val : (advance^[t] (Scan.init numbering i)).val =
      O^[t] (frames (readIndex 18 9 0 i.val)).reverse := by
    rw [advanceVal,start_value]
  have num : Base.number (suffix (advance^[t] (Scan.init numbering i)).val) =
      spelled (O^[t] (frames (readIndex 18 9 0 i.val)).reverse).getLast? := by
    rw [val]
    rfl
  have site : (numbering (finish (advance^[t] (Scan.init numbering i)))).val =
      placed (C (O^[t] (frames (readIndex 18 9 0 i.val)).reverse)).getLast? := by
    rw [← val]
    rfl
  rw [num,site]
  generalize frames (readIndex 18 9 0 i.val) = F at small
  cases t with
  | zero =>
    cases F with
    | nil => rfl
    | cons f F =>
      rw [last_open small h,Function.iterate_zero_apply,last_pop,alive,List.find?_cons,
        decide_eq_true (show size f + 0 < 10 from small f List.mem_cons_self),enc,pick,
        ite_eq_left (Nat.zero_le _)]
      refine congrArg₂ K ?_ ?_
      · change _ = Base.number ((true::f) ++ opens 0)
        rw [number_opens]
      · by_cases e : F = []
        · rw [ite_eq_left ⟨rfl,(enc_none F).mpr e⟩,ite_eq_left e]
          rfl
        · rw [ite_eq_right (fun c => e ((enc_none F).mp c.2)),ite_eq_right e]
          have g := close_index f 0
          rw [show f ++ opens 0 = f from List.append_nil f] at g
          exact g.symm
  | succ t =>
    rw [last_open small h,last_close small (by omega),pick_alive small (t+1) (Nat.succ_pos t)]
    rfl

end PaySites
