import Growth1324.Upper.Interleavings.ReadingOrder

open Placement Contour StanleyWilf
namespace GapOrder

theorem firstCut {t u : ℕ} {a b : Word}
    (h : block t ++ a = block u ++ b) : t = u ∧ a = b := by
  induction t generalizing u with
  | zero =>
    cases u with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ => simp [block,List.replicate_succ] at h
  | succ t ih =>
    cases u with
    | zero => simp [block,List.replicate_succ] at h
    | succ u =>
      have e : true :: (block t ++ a) = true :: (block u ++ b) := by
        simpa only [block,List.replicate_succ,List.cons_append] using h
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj e).2
      exact ⟨rfl,rfl⟩

theorem uniqueTokens : Function.Injective (fun ts : List ℕ ↦ ts.flatMap block) := by
  intro ts
  induction ts with
  | nil =>
    intro us h
    cases us with
    | nil => rfl
    | cons => simp [block] at h
  | cons t ts ih =>
    intro us h
    cases us with
    | nil => simp [block] at h
    | cons u us =>
      change block t ++ ts.flatMap block = block u ++ us.flatMap block at h
      obtain ⟨rfl,e⟩ := firstCut h
      exact congrArg (t :: ·) (ih e)

theorem countCloses (ts : List ℕ) : (ts.flatMap block).count false = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    simp [block,List.count_replicate,Nat.add_comm]

theorem countOpens (ks : List ℕ) : (ks.flatMap Forest.expand).count true = ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.count_append,ih]
    simp [Forest.expand,List.count_replicate,Nat.add_comm]

theorem byVertices (f g : Forest) (s : Word) :
    Ordered f g s ↔ s.count true = f.mirror.path.count true ∧
      s.count false = g.mirror.path.count false ∧ Ends s := by
  rw [← preorder,← decomposes,countCloses,countOpens]
  rfl

theorem unpaint (gs : Gaps) : place (paint gs) gs.flatten = gs := by
  induction gs with
  | nil => rfl
  | cons w gs ih =>
    induction w with
    | nil =>
      change [] :: place (paint gs) gs.flatten = _
      rw [ih]
    | cons t w iw =>
      have e : paint ((t::w)::gs) = false :: paint (w::gs) := by
        simp [paint,List.replicate_succ]
      rw [e,List.flatten_cons,List.cons_append,place,← List.flatten_cons,iw]
      rfl

theorem stats (gs : Gaps) :
    (paint gs).count true = gs.length ∧ (paint gs).count false = gs.flatten.length := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons w gs ih =>
    obtain ⟨a,b⟩ := ih
    have e : paint (w::gs) = (List.replicate w.length false ++ [true]) ++ paint gs := rfl
    rw [e,List.count_append,List.count_append (a := false),a,b]
    simp [List.count_replicate,Nat.add_comm]

theorem ends (gs : Gaps) : Ends (paint gs) := by
  induction gs using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton gs w _ =>
    right
    simp [paint,← List.append_assoc]

/-- No choice of token boundaries or final gap is needed in either direction. -/
def placements (f g : Forest) :
    {s : Word // Ordered f g s} ≃
    {gs : Gaps // gs.length = f.mirror.path.count true ∧
      gs.flatten.flatMap block = g.mirror.path} where
  toFun s := by
    obtain ⟨_,t,n⟩ := Placement.recover s.property.2.2 s.property.2.1
    exact ⟨place s.val (tokens g),n.trans (((byVertices f g s.val).mp s.property).1),
      by rw [t,decomposes]⟩
  invFun gs := by
    refine ⟨paint gs.val,(byVertices f g _).mpr ⟨(stats _).1.trans gs.property.1,?_,ends _⟩⟩
    exact (stats _).2.trans ((countCloses _).symm.trans
      (congrArg (List.count false) gs.property.2))
  left_inv s := Subtype.ext (Placement.recover s.property.2.2 s.property.2.1).1
  right_inv gs := by
    apply Subtype.ext
    change place (paint gs.val) (tokens g) = gs.val
    rw [show tokens g = gs.val.flatten from uniqueTokens
      ((decomposes g).trans gs.property.2.symm),unpaint]

end GapOrder
