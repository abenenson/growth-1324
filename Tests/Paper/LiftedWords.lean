module

public import Tests.Paper.ShapeSums

@[expose] public section

/-! # The lower bound, the lifting lemma -/

open Growth1324.Forest.Trace (Bits)
open Growth1324.Lower TreeGaps RoundedParents

namespace PaperLower

/-! ## The lifted word -/

/-- For each letter `true` of a word, the number of letters `false` between it and the next letter `true` or the end.
For the word of a set M of vertices in preorder these are the numbers a_i of omitted vertices after the i-th kept
vertex and before the next one. -/
def runsAfter : Bits → List ℕ
  | [] => []
  | false :: b => runsAfter b
  | true :: b => (b.takeWhile fun x ↦ !x).length :: runsAfter b

/-- The same numbers for the letters `false` before each letter `true`. For the word of a set of vertices in postorder
these are the numbers b_i of omitted vertices before the i-th kept vertex and after the previous one. -/
def runsBefore (b : Bits) : List ℕ := (runsAfter b.reverse).reverse

/-- Replace the i-th X by 1 + a_i letters X and the i-th Y by 1 + b_i letters Y. -/
def lengthen : Bits → List ℕ → List ℕ → Bits
  | [], _, _ => []
  | true :: s, a, b => List.replicate (1 + a.headD 0) true ++ lengthen s a.tail b
  | false :: s, a, b => List.replicate (1 + b.headD 0) false ++ lengthen s a b.tail

/-- The hypotheses of the lifting lemma for the forests F and G₁, …, G_ℓ. -/
structure Lift (m : ℕ) (F : Forest) {l : ℕ} (G : Fin l → Forest) where
  /-- the selection M of F, in preorder -/
  M : Bits
  /-- the selections M_i of G_i, in postorder -/
  N : Fin l → Bits
  /-- the shape I -/
  I : Shape m
  /-- the shapes J_i -/
  J : Fin l → Shape m
  /-- the primitive word s -/
  s : Bits
  rootsX : Roots F M
  shapeX : projectX F M = I.val
  rootsY : ∀ i, EndRoots (G i) (N i)
  shapeY : ∀ i, projectY (G i) (N i) = (J i).val
  primitive : Primitive I (List.ofFn J) s

/-- The word ŝ. In s each X becomes its kept vertex followed by the omitted vertices up to the next kept one in
preorder, and each Y becomes the omitted vertices since the previous kept one in postorder followed by its kept
vertex. -/
def Lift.lifted {m l : ℕ} {F : Forest} {G : Fin l → Forest} (z : Lift m F G) : Bits :=
  lengthen z.s (runsAfter z.M) (runsBefore (List.ofFn z.N).flatten)

/-! ## Comparison with the library -/

theorem take_runs (n : ℕ) (u : List ℕ) :
    ((List.replicate n false ++ heads u).takeWhile fun x ↦ !x).length = n := by
  induction n with
  | zero => cases u <;> simp [heads]
  | succ n ih => simpa [List.replicate_succ] using ih

theorem skip_runs (n : ℕ) (b : Bits) : runsAfter (List.replicate n false ++ b) = runsAfter b := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ,runsAfter] using ih

theorem after_heads (u : List ℕ) : runsAfter (heads u) = u := by
  induction u with
  | nil => rfl
  | cons n u ih => rw [heads_cons,runsAfter,take_runs,skip_runs,ih]

theorem before_lasts (u : List ℕ) : runsBefore (lasts u) = u := by
  rw [runsBefore,lasts,List.reverse_reverse,after_heads,List.reverse_reverse]

theorem lengthen_expand (d : BlockRenewal.Runs) :
    lengthen (BlockRenewal.bits d) (BlockRenewal.side true d) (BlockRenewal.side false d) =
      BlockRenewal.expand d := by
  induction d with
  | nil => rfl
  | cons r d ih =>
    obtain ⟨b,n⟩ := r
    rw [BlockRenewal.expand_cons]
    cases b with
    | true =>
      change List.replicate (1 + n) true ++ lengthen (BlockRenewal.bits d) (BlockRenewal.side true d)
        (BlockRenewal.side false d) = _
      rw [ih,Nat.add_comm,List.replicate_succ]
      rfl
    | false =>
      change List.replicate (1 + n) false ++ lengthen (BlockRenewal.bits d) (BlockRenewal.side true d)
        (BlockRenewal.side false d) = _
      rw [ih,Nat.add_comm,List.replicate_succ]
      rfl

theorem lasts_lower {D : BlockRenewal.Library} (y : List (BlockRenewal.Reading D false)) :
    lasts (BlockRenewal.runsOf (BlockRenewal.lower y)) =
      (y.map fun r ↦ lasts (BlockRenewal.runsOf r.marks)).flatten := by
  induction y with
  | nil => rfl
  | cons r y ih =>
    have split : BlockRenewal.runsOf (BlockRenewal.lower (r :: y)) =
        BlockRenewal.runsOf r.marks ++ BlockRenewal.runsOf (BlockRenewal.lower y) := by
      simp [BlockRenewal.runsOf,BlockRenewal.lower]
    rw [split,lasts_append,ih]
    rfl

section
open scoped Classical
noncomputable section
variable {m l : ℕ} (hm : 2 ≤ m) {F : Forest} {G : Fin l → Forest}

/-- All trees that occur in F, G₁, …, G_ℓ. -/
def allTrees (F : Forest) (G : Fin l → Forest) : Finset Tree := (F ++ (List.ofFn G).flatten).toFinset

/-- A selection with a shape as its projection is a reading of the library. -/
theorem exists_reading (S : Finset Tree) (x : Bool) {H : Forest} {b : Bits} (I : Shape m)
    (keeps : keep x H b) (shape : project x H b = I.val) (mem : ∀ a ∈ H, a ∈ S) :
    ∃ r : BlockRenewal.Reading (trees hm S) x, r.block.val = H ∧ r.index = shapeEquiv hm S I ∧
      mask x (BlockRenewal.runsOf r.marks) = b := by
  obtain ⟨marks,⟨rows,code⟩,_⟩ := decode keeps
  have stats : marks.map (stat x) = I.val := by
    rw [← (marks_project x marks).2,rows,code]
    exact shape
  have len : H.length = I.val.length := by rw [← rows,← stats,List.length_map,List.length_map]
  have pos : H ≠ [] := by
    rintro rfl
    exact I.property.1 (List.length_eq_zero_iff.mp len.symm)
  have few : H.length ≤ m := by
    have h := AlignedTransfer.index_length (shapeEquiv hm S I)
    exact len.trans_le h
  exact ⟨⟨marks,⟨H,pos,few,mem⟩,shapeEquiv hm S I,rows,stats⟩,rfl,rfl,code⟩

variable (z : Lift m F G)

theorem readX : ∃ r : BlockRenewal.Reading (trees hm (allTrees F G)) true, r.block.val = F ∧
    r.index = shapeEquiv hm _ z.I ∧ mask true (BlockRenewal.runsOf r.marks) = z.M :=
  exists_reading hm _ true z.I z.rootsX z.shapeX fun a h ↦ by simp [allTrees,h]

theorem readY (i : Fin l) : ∃ r : BlockRenewal.Reading (trees hm (allTrees F G)) false,
    r.block.val = G i ∧ r.index = shapeEquiv hm _ (z.J i) ∧
      mask false (BlockRenewal.runsOf r.marks) = z.N i := by
  refine exists_reading hm _ false (z.J i) (z.rootsY i) (z.shapeY i) fun a h ↦ ?_
  rw [allTrees,List.mem_toFinset,List.mem_append,List.mem_flatten]
  exact .inr ⟨G i,(List.mem_ofFn' G (G i)).mpr ⟨i,rfl⟩,h⟩

/-- The realization of the library that belongs to the data of the lemma. -/
def realization : BlockRenewal.Realization (reading hm (allTrees F G)).test :=
  ⟨(readX hm z).choose,
    ⟨((List.ofFn z.J).map (shapeEquiv hm _),z.s),by
      rw [(readX hm z).choose_spec.2.1]
      exact (primitive_iff hm _ z.I (List.ofFn z.J) z.s).mp z.primitive⟩,
    ⟨List.ofFn fun i ↦ (readY hm z i).choose,by
      change (List.ofFn fun i ↦ (readY hm z i).choose).map BlockRenewal.Reading.index =
        (List.ofFn z.J).map (shapeEquiv hm _)
      rw [List.map_ofFn,List.map_ofFn]
      congr 1
      funext i
      exact (readY hm z i).choose_spec.2.1⟩⟩

theorem real_forest : (realization hm z).X.block.val = F := (readX hm z).choose_spec.1

theorem real_mask : heads (BlockRenewal.runsOf (realization hm z).X.marks) = z.M :=
  (readX hm z).choose_spec.2.2

theorem real_blocks : (BlockRenewal.dest (realization hm z).Y).map Subtype.val = List.ofFn G := by
  change ((List.ofFn fun i ↦ (readY hm z i).choose).map BlockRenewal.Reading.block).map
    Subtype.val = _
  rw [List.map_ofFn,List.map_ofFn]
  congr 1
  funext i
  exact (readY hm z i).choose_spec.1

theorem real_glue : BlockRenewal.glue (BlockRenewal.dest (realization hm z).Y) =
    (List.ofFn G).flatten := by
  rw [← real_blocks hm z,BlockRenewal.glue,List.flatMap_def]

theorem real_masks : lasts (BlockRenewal.runsOf (BlockRenewal.lower (realization hm z).Y)) =
    (List.ofFn z.N).flatten := by
  rw [lasts_lower]
  change ((List.ofFn fun i ↦ (readY hm z i).choose).map _).flatten = _
  rw [List.map_ofFn]
  congr 2
  funext i
  exact (readY hm z i).choose_spec.2.2

theorem real_lifted : BlockRenewal.expand (realization hm z).runs = z.lifted := by
  rw [← lengthen_expand,(realization hm z).letters,(realization hm z).left,
    (realization hm z).right,Lift.lifted,← real_mask hm z,← real_masks hm z,after_heads,before_lasts]
  rfl

theorem real_board (z z' : Lift m F G) (e : z.lifted = z'.lifted) :
    realization hm z = realization hm z' := by
  apply BlockRenewal.Realization.injective
  apply BlockRenewal.Board.ext
  · exact (real_forest hm z).trans (real_forest hm z').symm
  · exact List.map_injective_iff.mpr Subtype.val_injective
      ((real_blocks hm z).trans (real_blocks hm z').symm)
  · exact (real_lifted hm z).trans (e.trans (real_lifted hm z').symm)

theorem real_mask_at (i : Fin l) :
    mask false (BlockRenewal.runsOf ((realization hm z).Y[i.val]'(by
      change i.val < (List.ofFn fun i ↦ (readY hm z i).choose).length
      rw [List.length_ofFn]
      exact i.isLt)).marks) = z.N i := by
  have e : (realization hm z).Y[i.val]'(by
      change i.val < (List.ofFn fun i ↦ (readY hm z i).choose).length
      rw [List.length_ofFn]
      exact i.isLt) = (readY hm z i).choose := by
    change (List.ofFn fun i ↦ (readY hm z i).choose)[i.val]'_ = _
    rw [List.getElem_ofFn]
  rw [e]
  exact (readY hm z i).choose_spec.2.2

theorem size_flatten (L : List Forest) : size L.flatten = (L.map size).sum := by
  induction L with
  | nil => rfl
  | cons F L ih => rw [List.flatten_cons,size_append,ih,List.map_cons,List.sum_cons]

/-- The lifting lemma. Let M be a selection of a forest F with X-projection I, let M_i be a selection of G_i with
Y-projection J_i for i ≤ ℓ, and let s be primitive for I and J₁, …, J_ℓ. All this is the structure `Lift`, and F is
nonempty because the shape I is. The word ŝ is `z.lifted`. It is an interleaving of F and G₁⋯G_ℓ, and
(i) ŝ is allowed;
(ii) g(ŝ) = g(s), and no nonempty proper prefix of ŝ ends both after complete trees of F and after complete forests
G_i, where zero trees and zero forests count as complete;
(iii) F, G₁, …, G_ℓ and ŝ determine M, M₁, …, M_ℓ and s. -/
theorem lemma_lift (hm : 2 ≤ m) (F : Forest) (l : ℕ) (G : Fin l → Forest) :
    (∀ z : Lift m F G,
      Join F (List.ofFn G).flatten z.lifted ∧
      Legal F (List.ofFn G).flatten z.lifted ∧
      gaps F (List.ofFn G).flatten z.lifted = gaps z.I.val (word (List.ofFn z.J)) z.s ∧
      ∀ u v, z.lifted = u ++ v → u ≠ [] → v ≠ [] →
        ¬ (Boundary F (u.count true) ∧
          ∃ i ≤ l, u.count false = size ((List.ofFn G).take i).flatten)) ∧
    ∀ z z' : Lift m F G, z.lifted = z'.lifted → z.M = z'.M ∧ (∀ i, z.N i = z'.N i) ∧ z.s = z'.s := by
  constructor
  · intro z
    have forest := real_forest hm z
    have blocks := real_glue hm z
    have lift := real_lifted hm z
    have joined : Join F (List.ofFn G).flatten z.lifted := by
      have h := (realization hm z).joined
      change Join (realization hm z).X.block.val
        (BlockRenewal.glue (BlockRenewal.dest (realization hm z).Y))
        (BlockRenewal.expand (realization hm z).runs) at h
      rwa [forest,blocks,lift] at h
    refine ⟨joined,?_,?_,?_⟩
    · have h := (realization hm z).legal (excludes hm (allTrees F G) (allTrees F G))
      change Legal (realization hm z).X.block.val
        (BlockRenewal.glue (BlockRenewal.dest (realization hm z).Y))
        (BlockRenewal.expand (realization hm z).runs) at h
      rwa [forest,blocks,lift] at h
    · have cuts := (realization hm z).freeTrack.cuts_eq
      change BlockRenewal.cuts _ _ = BlockRenewal.cuts (BlockRenewal.physical
        (realization hm z).X.block.val (BlockRenewal.glue (BlockRenewal.dest (realization hm z).Y)))
        (BlockRenewal.expand (realization hm z).runs) at cuts
      have index : (realization hm z).X.index.val = z.I.val :=
        congrArg Subtype.val (readX hm z).choose_spec.2.1
      have shapes : BlockRenewal.shapes (BlockRenewal.view (realization hm z).Y) =
          word (List.ofFn z.J) := by
        have h : BlockRenewal.view (realization hm z).Y = (List.ofFn z.J).map (shapeEquiv hm _) :=
          (realization hm z).2.2.property
        rw [h,word_shapes]
      have letters : BlockRenewal.bits (realization hm z).runs = z.s := (realization hm z).letters
      rw [index,shapes,letters,trees_physical,BlockRenewal.physical_cuts,forest,blocks,lift,
        BlockRenewal.physical_cuts] at cuts
      have a := k_add_gaps (join_iff.mpr z.primitive.allowed.1)
      have b := k_add_gaps joined
      have c := (realization hm z).X.count
      rw [index,forest] at c
      have d : (BlockRenewal.shapes (BlockRenewal.view (realization hm z).Y)).length =
          (BlockRenewal.glue (BlockRenewal.dest (realization hm z).Y)).length := by
        rw [← BlockRenewal.lower_stats,← BlockRenewal.lower_trees,List.length_map,List.length_map]
      rw [shapes,blocks] at d
      have same : k z.I.val (word (List.ofFn z.J)) z.s = k F (List.ofFn G).flatten z.lifted := by
        exact cuts
      have left : z.I.val.length = F.length := by
        exact c
      have right : (word (List.ofFn z.J)).length = (List.ofFn G).flatten.length := d
      omega
    · rintro u v e nu nv ⟨x,i,hi,y⟩
      have simple := (realization hm z).atomic.2.2
      change BlockRenewal.Simple (BlockRenewal.fixed (realization hm z).X.block.val
        (BlockRenewal.dest (realization hm z).Y)) (BlockRenewal.expand (realization hm z).runs) at simple
      rw [forest,lift] at simple
      have cut : BlockRenewal.both (BlockRenewal.fixed F
          (BlockRenewal.dest (realization hm z).Y)) u := by
        refine ⟨x,(BlockRenewal.dest (realization hm z).Y).take i,List.take_prefix _ _,?_⟩
        rw [y,size_flatten,← real_blocks hm z,← List.map_take,List.map_map]
        rfl
      rcases simple u ⟨v,e.symm⟩ cut with h | h
      · exact nu h
      · rw [h] at e
        exact nv (List.append_right_eq_self.mp e.symm)
  · intro z z' e
    have same := real_board hm z z' e
    refine ⟨?_,fun i ↦ ?_,congrArg BlockRenewal.Realization.word same⟩
    · rw [← real_mask hm z,← real_mask hm z',same]
    · rw [← real_mask_at hm z i,← real_mask_at hm z' i]
      simp only [same]

end
end
end PaperLower

/-- info: 'PaperLower.lemma_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PaperLower.lemma_lift
