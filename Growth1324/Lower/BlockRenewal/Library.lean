module

public import Growth1324.Lower.BlockRenewal.Cuts
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-! A statistic is evaluated on a true tree and a composition of its order.
It need not be injective. The same true alphabet is used on both sides. -/
namespace Growth1324.Lower.BlockRenewal
open TreeGaps Growth1324.Forest.Trace
noncomputable section

structure Selection where
  tree : Tree
  runs : List ℕ
  full : width runs = half tree

def root (a : Tree) : Selection :=
  ⟨a, [half a - 1], by have := (tree_counts a).2.2; simp [width]; omega⟩

theorem Selection.eq_root (s : Selection) (h : s.runs.length = 1) : s = root s.tree := by
  obtain ⟨a,l,e⟩ := s
  change l.length = 1 at h
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp h
  simp [width] at e
  simp [root, ← e]

structure Library where
  shape : Type
  order : shape → ℕ
  pos : ∀ a, 0 < order a
  single : shape
  one : order single = 1
  pair : shape
  two : order pair = 2
  m : ℕ
  bound : 2 ≤ m
  alphabet : Finset Tree
  support : List shape → Prop
  flats : ∀ j, 0 < j → j ≤ m → support (List.replicate j single)
  double : support [pair]
  stat : Bool → Selection → shape
  ranks : ∀ b s, order (stat b s) = s.runs.length
  roots : ∀ a, stat false (root a) = single

variable {D : Library} {b : Bool}

abbrev Block (D : Library) :=
  {F : Forest // F ≠ [] ∧ F.length ≤ D.m ∧ ∀ a ∈ F, a ∈ D.alphabet}
def vertices (D : Library) (l : List D.shape) := (l.map D.order).sum
abbrev Index (D : Library) :=
  {I : List D.shape // I ≠ [] ∧ vertices D I ≤ D.m ∧ D.support I}

def flat (j : Fin D.m) : Index D :=
  ⟨List.replicate (j.val+1) D.single, by simp, by simp [vertices, D.one],
    D.flats _ (by omega) j.isLt⟩

def doubleton (D : Library) : Index D :=
  ⟨[D.pair], by simp, by simpa [vertices, D.two] using D.bound, D.double⟩

structure Reading (D : Library) (b : Bool) where
  marks : List Selection
  block : Block D
  index : Index D
  trees : marks.map Selection.tree = block.val
  stats : marks.map (D.stat b) = index.val

def runsOf (l : List Selection) : List ℕ := l.flatMap Selection.runs

theorem runs_width (l : List Selection) :
    width (runsOf l) = size (l.map Selection.tree) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change width (a.runs ++ runsOf l) = size (a.tree :: l.map Selection.tree)
    rw [width_append, a.full, ih, size_cons]

theorem runs_length (l : List Selection) (D : Library) (b : Bool) :
    (runsOf l).length = vertices D (l.map (D.stat b)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (a.runs ++ runsOf l).length = vertices D (D.stat b a :: l.map (D.stat b))
    rw [List.length_append, ih]
    simp [vertices, D.ranks]

theorem marks_unique {l k : List Selection} (a : l.map Selection.tree = k.map Selection.tree)
    (e : runsOf l = runsOf k) : l = k := by
  induction l generalizing k with
  | nil => simpa using a.symm
  | cons s l ih =>
    cases k with
    | nil => simp at a
    | cons t k =>
      obtain ⟨x,u,hu⟩ := s
      obtain ⟨y,v,hv⟩ := t
      change x :: _ = y :: _ at a
      obtain ⟨rfl,ha⟩ := List.cons.inj a
      change u ++ runsOf l = v ++ runsOf k at e
      have h := prefix_width_eq (List.prefix_append u (runsOf l))
        (show v <+: u ++ runsOf l from ⟨_,e.symm⟩) (hu.trans hv.symm)
      subst v
      rw [ih ha (List.append_cancel_left e)]

theorem Reading.unique {x y : Reading D b} (h : x.marks = y.marks) : x = y := by
  obtain ⟨l,F,I,e,g⟩ := x
  obtain ⟨k,G,J,f,h'⟩ := y
  change l = k at h
  subst k
  obtain rfl := Subtype.ext (e.symm.trans f)
  obtain rfl := Subtype.ext (g.symm.trans h')
  rfl

theorem Reading.count (x : Reading D b) : x.index.val.length = x.block.val.length := by
  rw [← x.stats, ← x.trees, List.length_map, List.length_map]

theorem Reading.unique_runs {x y : Reading D b} (a : x.block = y.block)
    (e : runsOf x.marks = runsOf y.marks) : x = y :=
  Reading.unique (marks_unique (by rw [x.trees, y.trees, a]) e)

def flatNo (F : Block D) : Fin D.m :=
  ⟨F.val.length - 1, by
    have := List.length_pos_of_ne_nil F.property.1
    have := F.property.2.1
    omega⟩

theorem flatNo_length (F : Block D) : (flatNo F).val + 1 = F.val.length := by
  have := List.length_pos_of_ne_nil F.property.1
  unfold flatNo
  simp only
  omega

def rootsOf (F : Block D) : Reading D false where
  marks := F.val.map root
  block := F
  index := flat (flatNo F)
  trees := by simp [List.map_map, Function.comp_def, root]
  stats := by simp [List.map_map, Function.comp_def, D.roots, flat, flatNo_length]

theorem root_marks {x : Reading D false} {j : Fin D.m} (e : x.index = flat j) :
    x = rootsOf x.block := by
  apply Reading.unique
  change x.marks = x.block.val.map root
  rw [← x.trees, List.map_map]
  apply (List.map_id' x.marks).symm.trans
  apply List.map_congr_left
  intro s hs
  have mem := List.mem_map_of_mem (f := D.stat false) hs
  rw [x.stats, e] at mem
  have eq : D.stat false s = D.single := (List.mem_replicate.mp mem).2
  exact s.eq_root (by rw [← D.ranks false, eq, D.one])

theorem flat_inj : Function.Injective (flat (D := D)) := by
  intro j k e
  have := congrArg (fun i : Index D => i.val.length) e
  simpa [flat, Fin.ext_iff] using this

theorem finite_words {A : Type} {s : Set A} (hs : s.Finite) (n : ℕ) :
    {l : List A | l.length ≤ n ∧ ∀ a ∈ l, a ∈ s}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton []).subset fun l h =>
      show l = [] from List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
  | succ n ih =>
    refine ((Set.finite_singleton []).union
      (hs.biUnion fun a _ => ih.image (List.cons a))).subset ?_
    rintro (_ | ⟨a,l⟩) h
    · exact Or.inl rfl
    · obtain ⟨le,mem⟩ := h
      exact Or.inr (Set.mem_biUnion (mem a (by simp)) ⟨l, ⟨Nat.le_of_succ_le_succ le,
        fun x hx => mem x (List.mem_cons_of_mem _ hx)⟩, rfl⟩)

theorem finite_runs (n : ℕ) : {l : List ℕ | width l ≤ n}.Finite := by
  induction n with
  | zero =>
    exact (Set.finite_singleton []).subset fun l h =>
      show l = [] from Classical.byContradiction fun ne => (width_pos ne).not_ge h
  | succ n ih =>
    refine ((Set.finite_singleton []).union
      ((Finset.range (n+1)).finite_toSet.biUnion fun a _ => ih.image (List.cons a))).subset ?_
    rintro (_ | ⟨a,l⟩) h
    · exact Or.inl rfl
    · change a+1 + width l ≤ n+1 at h
      exact Or.inr (Set.mem_biUnion (show a ∈ (↑(Finset.range (n+1)) : Set ℕ) from
        Finset.mem_range.mpr (by omega)) ⟨l, show width l ≤ n by omega, rfl⟩)

theorem finite_marks (D : Library) : {s : Selection | s.tree ∈ D.alphabet}.Finite := by
  let f (s : Selection) := (s.tree, s.runs)
  have inj : Function.Injective f := by
    rintro ⟨a,l,h⟩ ⟨b,k,g⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rfl
  refine Set.Finite.of_injOn (f := f) ?_ inj.injOn
    (D.alphabet.finite_toSet.biUnion fun a _ => (finite_runs (half a)).image (Prod.mk a))
  intro s hs
  exact Set.mem_biUnion (show s.tree ∈ (↑D.alphabet : Set Tree) from hs)
    ⟨s.runs, s.full.le, rfl⟩

instance blockFinite (D : Library) : Finite (Block D) := by
  apply Set.finite_univ_iff.mp
  exact Set.Finite.of_injOn (f := fun x : Block D => x.val)
    (fun x _ => x.property.2) Subtype.val_injective.injOn
    (finite_words D.alphabet.finite_toSet D.m)

instance readingFinite (D : Library) (b : Bool) : Finite (Reading D b) := by
  apply Set.finite_univ_iff.mp
  refine Set.Finite.of_injOn (f := Reading.marks) ?_
    (fun _ _ _ _ e => Reading.unique e) (finite_words (finite_marks D) D.m)
  intro x _
  constructor
  · simpa only [← x.trees, List.length_map] using x.block.property.2.1
  · intro a ha
    apply x.block.property.2.2
    rw [← x.trees]
    exact List.mem_map_of_mem ha

end
end Growth1324.Lower.BlockRenewal
