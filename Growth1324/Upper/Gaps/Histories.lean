import Growth1324.Upper.Gaps.SignedSums

open Function Signed Signed.Gap Signed.Gap.RealGap ScanToken
noncomputable section
namespace GapHistory

/-- The only compression premise concerns iteration of opens within one token. -/
structure Engine (S I : Type) where
  M : Machine S I
  start : I → S
  fuel : ℕ
  fixed : ∀ i, Stable M fuel (start i)

variable {S I : Type} (E : Engine S I) {α : ℚ}

def kernel : Kernel I := fun i ↦ edges E.M E.fuel (E.start i)

theorem valid (ha : 0 < α) (hb : α ≤ 1) : Law α (kernel E) :=
  law E.M ha hb E.fuel E.start

def dest (i : I) (t : ℕ) := E.M.dest (E.M.up^[t] (E.start i))

/-- One raw coordinate for each first close. A forbidden close zeroes the branch. -/
def walk (α : ℚ) (X : I → ℝ) : List ℕ → I → ℝ
  | [],i => X i
  | t::w,i => (1-(α : ℝ)) * term E.M (walk α X w) (E.start i) t

def endpoint : List ℕ → I → Option I
  | [],i => some i
  | t::w,i => (dest E i t).bind (endpoint w)

def product : List ℕ → I → ℚ
  | [],_ => 1
  | t::w,i => first E.M (E.start i) t * (dest E i t).elim 0 (product w)

def stopped (α : ℚ) (X : I → ℝ) (i : I) (w : List ℕ) := walk E α (stop α X) w i

theorem exactWeight (α : ℚ) (X : I → ℝ) (i : I) (w : List ℕ) :
    stopped E α X i w = (α : ℝ) * (1-(α : ℝ))^w.length *
      (product E w i : ℝ) * pay X (endpoint E w i) := by
  unfold stopped
  induction w generalizing i with
  | nil => simp [walk,stop,endpoint,product,pay]
  | cons t w ih =>
    rw [walk,term,endpoint,product,List.length_cons,pow_succ,Rat.cast_mul]
    unfold dest pay
    cases E.M.dest (E.M.up^[t] (E.start i)) with
    | none => simp
    | some j =>
      simp only [Option.elim_some,Option.bind_some,ih,pay]
      ac_rfl

theorem append (α : ℚ) (X : I → ℝ) (u v : List ℕ) (i : I) :
    walk E α X (u++v) i = walk E α (walk E α X v) u i := by
  induction u generalizing i with
  | nil => rfl
  | cons t u ih => rw [List.cons_append,walk,walk,funext ih]

theorem firstNonneg (i : I) (t : ℕ) : (0 : ℝ) ≤ first E.M (E.start i) t := by
  apply Rat.cast_nonneg.mpr
  rw [first,ScanToken.product]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ E.M.lo _) (sub_nonneg.mpr (E.M.hi _).le)

theorem absoluteWalk (hb : α ≤ 1) (X : I → ℝ) (w : List ℕ) (i : I) :
    |walk E α X w i| = walk E α (fun j ↦ |X j|) w i := by
  have q : 0 ≤ 1-(α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hb)
  induction w generalizing i with
  | nil => rfl
  | cons t w ih =>
    rw [walk,walk,term,term,abs_mul,abs_of_nonneg q,abs_mul,abs_of_nonneg (firstNonneg E i t)]
    unfold pay
    cases E.M.dest (E.M.up^[t] (E.start i)) <;> simp [ih]

def labels (w : List ℕ) := w.map (fun t ↦ min t E.fuel)

abbrev Item (I : Type) := List ℕ × Path I

def prepend (α : ℚ) (e : ℕ × (I × ℚ)) (p : Item I) : Item I :=
  (e.1 :: p.1,extend α e.2 p.2)

/-- The final factor is one for an active prefix and α for a stopped path. -/
def items (α δ : ℚ) : ℕ → I → List (Item I)
  | 0,i => [([],⟨[],i,δ⟩)]
  | k+1,i => (marked E.M E.fuel (E.start i)).flatMap fun e ↦
      (items α δ k e.2.1).map (prepend α e)

theorem forget (α δ : ℚ) (p : ℕ → I → List (Path I))
    (z : ∀ i, p 0 i = [⟨[],i,δ⟩])
    (s : ∀ k i, p (k+1) i = (kernel E i).flatMap fun e ↦ (p k e.1).map (extend α e))
    (k : ℕ) (i : I) : (items E α δ k i).map Prod.snd = p k i := by
  induction k generalizing i with
  | zero => rw [z]; rfl
  | succ k ih =>
    rw [items,s,kernel,← erase,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    intro e _
    simp only [Function.comp_def,← ih,List.map_map]
    rfl

theorem activeList (α : ℚ) (k : ℕ) (i : I) :
    (items E α 1 k i).map Prod.snd = active α (kernel E) k i :=
  forget E α 1 _ (fun _ ↦ rfl) (fun _ _ ↦ rfl) k i

theorem stopList (α : ℚ) (k : ℕ) (i : I) :
    (items E α α k i).map Prod.snd = later α (kernel E) 1 k i := by
  apply forget
  · intro j
    simp [later,paths]
  · exact fun _ _ ↦ rfl

theorem uniqueLabels (α δ : ℚ) (k : ℕ) (i : I) :
    ((items E α δ k i).map Prod.fst).Nodup := by
  induction k generalizing i with
  | zero => simp [items]
  | succ k ih =>
    rw [items,List.map_flatMap,List.nodup_flatMap]
    constructor
    · intro e _
      have h := (ih e.2.1).map (f := List.cons e.1) (fun _ _ eq ↦ (List.cons.inj eq).2)
      rw [List.map_map] at h ⊢
      exact h
    · have d := List.pairwise_map.mp (distinct E.M (E.start i) E.fuel)
      apply d.imp
      intro x y h w a b
      simp only [List.map_map,Function.comp_def,prepend] at a b
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp a
      obtain ⟨q,_,eq⟩ := List.mem_map.mp b
      exact h (List.cons.inj eq.symm).1

def score (X : List ℕ → I → ℝ) (p : Item I) :=
  (p.2.weight : ℝ) * X p.1 p.2.last

def tally (X : List ℕ → I → ℝ) (ps : List (Item I)) := (ps.map (score X)).sum

theorem tallyPlain (X : I → ℝ) (ps : List (Item I)) :
    tally (fun _ ↦ X) ps = collect X (ps.map Prod.snd) := by
  simp only [tally,collect,List.map_map]
  rfl

theorem tallyStep (α : ℚ) (X : List ℕ → I → ℝ) (ps : I → List (Item I)) (r : Marked I) :
    tally X (r.flatMap fun e ↦ (ps e.2.1).map (prepend α e)) =
      (1-(α : ℝ)) * applyMarks (fun l j ↦ tally (fun ls ↦ X (l::ls)) (ps j)) r := by
  induction r with
  | nil => simp [tally,applyMarks]
  | cons e r ih =>
    have pre : tally X ((ps e.2.1).map (prepend α e)) =
        (1-(α : ℝ)) * (e.2.2 : ℝ) * tally (fun ls ↦ X (e.1::ls)) (ps e.2.1) := by
      induction ps e.2.1 with
      | nil => simp [tally]
      | cons p l hp =>
        simp only [tally,List.map_cons,List.sum_cons,score,prepend,Gap.extend,Rat.cast_mul,
          Rat.cast_sub,Rat.cast_one] at hp ⊢
        rw [hp,mul_add,mul_assoc]
    unfold tally at pre ih ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,pre,ih]
    simp only [applyMarks,List.map_cons,List.sum_cons]
    rw [mul_add,mul_assoc]

end GapHistory
