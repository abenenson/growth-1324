import Growth1324.Upper.Survival.RootStep
import Growth1324.Upper.Keys.Masks.RowSpaces

open StanleyWilf RootCut
namespace RootBinding

def pack : Forest → Graph.Forest
  | .nil => .z
  | .node c d => .n (pack c) (pack d)

def unpack : Graph.Forest → Forest
  | .z => .nil
  | .n x y => .node (unpack x) (unpack y)

/-- Keep preorder and complement the Boolean convention for an open. -/
def bits (w : Contour.Word) : Graph.Word := w.map Bool.not

theorem left (f : Forest) : unpack (pack f) = f := by
  induction f <;> simp_all [pack,unpack]

theorem right (f : Graph.Forest) : pack (unpack f) = f := by
  induction f <;> simp_all [pack,unpack]

theorem count (f : Forest) : Graph.vertices (pack f) = vertices f := by
  induction f with
  | nil => rfl
  | node c d a b => rw [pack,Graph.vertices,a,b,countNode]

theorem path (f : Forest) : bits f.path = Graph.spell (pack f) := by
  induction f with
  | nil => rfl
  | node c d a b =>
    unfold bits at *
    simp only [Forest.path,List.map_cons,List.map_append,a,b,pack,Graph.spell]
    rfl

theorem join (p f : Forest) : pack (p.join f) = Graph.joinF (pack p) (pack f) := by
  induction p with
  | nil => rfl
  | node x y _ ih => rw [Forest.join,pack,ih,pack,Graph.joinF]

theorem cross (p : Forest) :
    unpack (Graph.crossing (pack p)) = p.join (.node .nil .nil) := by
  rw [← left (p.join (.node .nil .nil)),join]
  rfl

theorem opens (w : Contour.Word) : Graph.opens (bits w) = Contour.size w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [bits,Contour.size,Graph.opens] at * <;> exact ih

theorem needPrefix (u v : Graph.Word) : Graph.need u ≤ Graph.need (u ++ v) := by
  induction u with
  | nil => exact Nat.zero_le _
  | cons b u ih => cases b <;> simp only [List.cons_append,Graph.need] <;> omega

theorem legal {c : Forest} {u : Contour.Word} (m : RootStep.Matches c u) :
    Graph.Legal (bits u) := by
  obtain ⟨pre,en,sz⟩ := m
  refine ⟨?_,?_,by rw [opens]; exact sz⟩
  · obtain ⟨v,hv⟩ := pre.trans (initial c.path)
    have z := (Graph.sizes (pack c) []).2.2
    rw [List.append_nil,← path,← hv] at z
    unfold bits at z
    rw [List.map_append] at z
    exact Nat.eq_zero_of_le_zero ((needPrefix (bits u) (bits v)).trans z.le)
  · rcases en with rfl | endOpen
    · exact .inl rfl
    · exact .inr (by simp [Graph.LastOpen,bits,endOpen])

theorem short {f : Forest} (hne : f ≠ .nil) (h : vertices f < 10) :
    Graph.rootKey (bits (key f)) = some (Graph.shortKey (pack f)) := by
  rw [key,Ledger.short h,path]
  apply Graph.short_root _ ((count f).trans_lt h)
  intro he
  apply hne
  rw [← left f,he,unpack]

theorem long {p c d : Forest} {u : Contour.Word}
    (h : 10 ≤ vertices (p.join (.node c d)))
    (w : key (p.join (.node c d)) = p.path ++ true::u) (m : RootStep.Matches c u) :
    Graph.rootKey (bits (key (p.join (.node c d)))) =
      some (Graph.longKey (pack p) (bits u)) := by
  have sz : Contour.size (key (p.join (.node c d))) = 10 :=
    (Ledger.sizeCode _).trans (min_eq_right h)
  rw [w] at sz ⊢
  have eq : bits (p.path ++ true :: u) = Graph.spell (pack p) ++ false :: bits u := by
    rw [← path]
    simp [bits]
  rw [eq]
  apply Graph.long_root (legal m)
  rw [count,opens]
  simp only [Contour.size,List.count_append,List.count_cons_self] at sz
  unfold vertices Contour.size
  omega

end RootBinding
