module

public import Growth1324.Lower.Finite.Labels.Prefixes

/-! # The tree of the 60000 labels, in parts

`under d i` is the tree of the labels below `label i`, down to `d` more vertices. It is computed from the column
`kid` and is not stored. `tree` is `under 18 0`. The walk tests payment at every node.

* `tree_grows` and `tree_cover` are the premises `shape` and `cover` of `site_of_walk` and of the finite record.
  No tree is evaluated for them: they follow from `kin_all`.
* **The parts.** For `D ≤ 18` the labels with `D` vertices have the places from `level D` up to and without
  `level (D+1)`. The part at such a place `c` is `under (18-D) c`, and a walk enters it with
  `state R S C ch mode (label c)`. `under D 0` is the tree above the parts. `walk_of_places` puts the walks over
  the parts and over the tree above them together to the walk over `tree`, for every site and mode. `partOk` is
  the test of one part with its entry state written out as numbers, and `walk_of_tests` takes these tests.
* `walk_of_labels` is the converse of `Grove.walk_sound`. -/
@[expose] public section
namespace Domino.Motif
open Forest

/-! ## Traces -/

/-- Below a root the flags are all false. -/
theorem Context.scan_false (a f : Forest) :
    Context.scan false a f = (Context.scan true a f).map fun e ↦ (false,e.2) := by
  induction f generalizing a with
  | nil => rfl
  | node c f hc hf =>
    have h : (Context.scan false .nil c).map (fun e ↦ (false,e.2)) = Context.scan false .nil c := by
      rw [hc .nil,List.map_map]
      rfl
    rw [Context.scan,Context.scan,List.map_cons,List.map_append,h,hf]

/-- The trace of a forest with one more root. -/
theorem Context.trace_root (p c : Forest) : Context.trace (p.join (.node c .nil)) =
    Context.trace p++(true,p)::Context.scan false .nil c := by
  change Context.scan true .nil (p.join (.node c .nil)) = Context.scan true .nil p++_
  rw [Context.scan_join,Context.scan,Context.scan,List.append_nil]
  rfl

namespace Bind.Rule.Real
open Checker Checker.Direct Checker.Direct.Cuts

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

private theorem beq_false {k : ℕ} (h : 0 < k) : Nat.beq k 0 = false :=
  Bool.eq_false_iff.mpr fun e ↦ h.ne' (Nat.beq_eq.mp e)

/-! ## The last vertex of a label -/

/-- The place of the gap at the last vertex: the first part of the innermost last root. -/
def gapF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, a => Matched.force (pointer 1 a) fun k ↦ bif Nat.beq k 0 then pointer 0 a else gapF n k

def gapPlace (a : ℕ) : ℕ := gapF 18 a

/-- **The last entry of the trace of a label**: whether the last vertex is a root, and its gap. -/
def last (a : ℕ) : Context.Entry := (Nat.beq (pointer 1 a) 0,label (gapPlace a))

theorem nodes_step {i : ℕ} (pos : 0 < i) (hi : i < 60000) :
    nodes (label i) = nodes (label (pointer 0 i))+nodes (label (pointer 1 i))+1 := by
  rw [label_step i pos hi,nodes_join]
  simp only [nodes]
  omega

/-- **What the test on pointers means.** For a nonempty label in a tested interval, its interval index gives the label without its last
vertex. -/
theorem prefix_trace {first : ℕ → ℕ} (all : Places (Kin first) 0 60000) {a : ℕ} (pos : 0 < a) (ha : a < 60000)
    {i : ℕ} (hi : i < 60000) (l : first i ≤ a) (r : a < first (i+1)) {n : ℕ} (hn : nodes (label a) ≤ n) :
    Context.trace (label a) =
      Context.trace (label i)++[(Nat.beq (pointer 1 a) 0,label (gapF n a))] := by
  induction a using Nat.strong_induction_on generalizing i n with
  | ind a ih =>
    have ok := (all i (Nat.zero_le _) hi).2 a l r
    have size := nodes_step pos ha
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    simp only [cutOk,force_eq] at ok
    rw [gapF,force_eq,label_step a pos ha,Context.trace_root]
    rcases Nat.eq_zero_or_pos (pointer 1 a) with z|nz
    · rw [z] at ok ⊢
      have same : pointer 0 a = i := Nat.beq_eq.mp ok
      rw [same,label_zero]
      rfl
    rw [beq_false nz,Bool.cond_false] at ok ⊢
    simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at ok
    obtain ⟨⟨before,same⟩,low,high⟩ := ok
    have b := (parts_lt pos ha).2
    have c := (parts_lt before hi).2
    have t : Context.scan true .nil (label (pointer 1 a)) =
        Context.scan true .nil (label (pointer 1 i))++[_] :=
      ih _ b nz (b.trans ha) (c.trans hi) low high (n := n) (by omega)
    rw [label_step i before hi,Context.trace_root,same,Context.scan_false .nil (label (pointer 1 a)),t,
      List.map_append,← Context.scan_false,List.append_assoc,List.cons_append]
    rfl

/-- **The prefix of a label.** -/
theorem kid_trace {i a : ℕ} (hi : i < 60000) (l : kid i ≤ a) (r : a < kid (i+1)) :
    Context.trace (label a) = Context.trace (label i)++[last a] :=
  have ha := r.trans_le (kid_top hi)
  prefix_trace kin_all ((kid_pos hi.le).trans_le l) ha hi l r (label_nodes ha)

theorem kid_nodes {i a : ℕ} (hi : i < 60000) (l : kid i ≤ a) (r : a < kid (i+1)) :
    nodes (label a) = nodes (label i)+1 := by
  have h := congrArg List.length (kid_trace hi l r)
  rwa [List.length_append,Context.trace,Context.scan_length,Context.scan_length] at h

/-- **Every nonempty label has its prefix in the list.** -/
theorem kid_of {a : ℕ} (pos : 0 < a) (ha : a < 60000) : ∃ i < 60000, kid i ≤ a ∧ a < kid (i+1) :=
  between (cut := kid) (by rw [kid_first]; exact pos) (by rw [kid_last]; exact ha)

/-! ## The tree -/

/-- `m` neighbors from place `a` on, each with the tree below it. -/
noncomputable def row (below : ℕ → Grove) : ℕ → ℕ → Grove
  | 0, _ => .nil
  | m+1, a => .node true (label a) (last a) (below a) (Matched.force (a+1) fun b ↦ row below m b)

/-- **The labels below `label i`**, down to `d` more vertices. -/
noncomputable def under : ℕ → ℕ → Grove
  | 0, _ => .nil
  | d+1, i => Matched.force (kid i) fun x ↦ Matched.force (kid (i+1)-x) fun m ↦ row (under d) m x

/-- **The tree of all nonempty labels.** -/
noncomputable def tree : Grove := under 18 0

private theorem row_grows {q : Forest} {below : ℕ → Grove} {m a : ℕ}
    (step : Places (fun b ↦ Context.trace (label b) = Context.trace q++[last b]) a (a+m))
    (down : Places (fun b ↦ (below b).grows (label b) = true) a (a+m)) : (row below m a).grows q = true := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [row,force_eq,Grove.grows,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨step a le_rfl (by omega),down a le_rfl (by omega)⟩,
      ih (fun b l r ↦ step b (by omega) (by omega)) fun b l r ↦ down b (by omega) (by omega)⟩

private theorem kid_add {i : ℕ} (hi : i < 60000) : kid i+(kid (i+1)-kid i) = kid (i+1) :=
  Nat.add_sub_of_le (kin_all i (Nat.zero_le _) hi).1

/-- **Every part has the right shape.** -/
theorem under_grows (d : ℕ) {i : ℕ} (hi : i < 60000) : (under d i).grows (label i) = true := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [under,force_eq,force_eq]
    apply row_grows <;> rw [kid_add hi]
    · exact fun b l r ↦ kid_trace hi l r
    · exact fun b _ r ↦ ih (r.trans_le (kid_top hi))

private theorem row_labels {f : Forest} {below : ℕ → Grove} {m a : ℕ} : f ∈ (row below m a).labels ↔
    ∃ b, a ≤ b ∧ b < a+m ∧ (f = label b ∨ f ∈ (below b).labels) := by
  induction m generalizing a with
  | zero =>
    simp only [row,Grove.labels,List.not_mem_nil,false_iff]
    rintro ⟨b,l,r,_⟩
    omega
  | succ m ih =>
    rw [row,force_eq,Grove.labels,Bool.cond_true,List.mem_append,List.mem_append,List.mem_singleton,ih,
      ← or_assoc]
    constructor
    · rintro (h|⟨b,l,r,h⟩)
      · exact ⟨a,le_rfl,by omega,h⟩
      exact ⟨b,by omega,by omega,h⟩
    · rintro ⟨b,l,r,h⟩
      rcases l.eq_or_lt with rfl|lt
      · exact .inl h
      exact .inr ⟨b,lt,by omega,h⟩

/-- The labels of a part are its first labels and those below them. -/
theorem under_labels {d i : ℕ} (hi : i < 60000) {f : Forest} : f ∈ (under (d+1) i).labels ↔
    ∃ b, kid i ≤ b ∧ b < kid (i+1) ∧ (f = label b ∨ f ∈ (under d b).labels) := by
  rw [under,force_eq,force_eq,row_labels,kid_add hi]

/-- A part holds only labels, with more vertices than the label above it and at most `d` more. -/
theorem under_mem {d i : ℕ} (hi : i < 60000) {f : Forest} (h : f ∈ (under d i).labels) :
    ∃ a, 0 < a ∧ a < 60000 ∧ f = label a ∧ nodes (label i) < nodes f ∧ nodes f ≤ nodes (label i)+d := by
  induction d generalizing i with
  | zero => exact absurd h List.not_mem_nil
  | succ d ih =>
    obtain ⟨b,l,r,h⟩ := (under_labels hi).mp h
    have n := kid_nodes hi l r
    have hb := r.trans_le (kid_top hi)
    rcases h with rfl|h
    · exact ⟨b,(kid_pos hi.le).trans_le l,hb,rfl,by omega,by omega⟩
    obtain ⟨a,pos,ha,e,x,y⟩ := ih hb h
    exact ⟨a,pos,ha,e,by omega,by omega⟩

/-- For `D` at most the label size, some size-`D` part contains its descendants and, if larger than `D`, the label itself. -/
theorem reach {D a : ℕ} (ha : a < 60000) (h : D ≤ nodes (label a)) : ∃ c < 60000, nodes (label c) = D ∧
    ∀ d, (∀ f ∈ (under d a).labels, f ∈ (under (nodes (label a)-D+d) c).labels) ∧
      (D < nodes (label a) → label a ∈ (under (nodes (label a)-D+d) c).labels) := by
  obtain ⟨n,hn⟩ : ∃ n, nodes (label a) = D+n := ⟨nodes (label a)-D,by omega⟩
  clear h
  induction n generalizing a with
  | zero =>
    refine ⟨a,ha,hn,fun d ↦ ⟨fun f hf ↦ ?_,fun lt ↦ by omega⟩⟩
    rwa [show nodes (label a)-D+d = d by omega]
  | succ n ih =>
    have pos : 0 < a := by
      refine Nat.pos_of_ne_zero fun e ↦ ?_
      rw [e,label_zero,nodes] at hn
      omega
    obtain ⟨i,hi,l,r⟩ := kid_of pos ha
    have one := kid_nodes hi l r
    obtain ⟨c,hc,size,down⟩ := ih hi (by omega)
    refine ⟨c,hc,size,fun d ↦ ?_⟩
    have all := (down (d+1)).1
    rw [show nodes (label i)-D+(d+1) = nodes (label a)-D+d by omega] at all
    exact ⟨fun f hf ↦ all f ((under_labels hi).mpr ⟨a,l,r,.inr hf⟩),
      fun _ ↦ all _ ((under_labels hi).mpr ⟨a,l,r,.inl rfl⟩)⟩

private theorem nodes_zero {f : Forest} (h : nodes f = 0) : f = .nil := by
  cases f with
  | nil => rfl
  | node c f => rw [nodes] at h; omega

/-- The tree down to `d` vertices contains every nonempty label with at most `d` vertices. -/
theorem mem_under {d a : ℕ} (pos : 0 < a) (ha : a < 60000) (h : nodes (label a) ≤ d) :
    label a ∈ (under d 0).labels := by
  obtain ⟨c,hc,size,down⟩ := reach (D := 0) ha (Nat.zero_le _)
  have z := (label_nil hc).mp (nodes_zero size)
  subst z
  have some : 0 < nodes (label a) := by
    refine Nat.pos_of_ne_zero fun e ↦ pos.ne' ((label_nil ha).mp (nodes_zero e))
  have m := (down (d-nodes (label a))).2 some
  rwa [show nodes (label a)-0+(d-nodes (label a)) = d by omega] at m

/-! ## The two premises about the tree -/

/-- **The premise `shape`.** -/
theorem tree_grows : tree.grows .nil = true := under_grows 18 (i := 0) (by decide)

/-- **The premise `cover`.** -/
theorem tree_cover : ∀ p ∈ menu.labels, p ≠ .nil → p ∈ tree.labels :=
  forall_nonempty.mpr fun _ pos hi ↦ mem_under pos hi (label_nodes hi)

/-- The tree holds nothing else. -/
theorem tree_labels {p : Forest} : p ∈ tree.labels ↔ p ∈ menu.labels ∧ p ≠ .nil := by
  refine ⟨fun h ↦ ?_,fun h ↦ tree_cover p h.1 h.2⟩
  obtain ⟨a,pos,ha,rfl,_⟩ := under_mem (i := 0) (by decide) h
  exact ⟨label_mem ha,fun e ↦ pos.ne' ((label_nil ha).mp e)⟩

/-! ## Labels by their size -/

/-- The first place of a label with `n` vertices. -/
def level (n : ℕ) : ℕ := [0,1,2,4,9,23,65,197,626,2056,6740,17433,30667,43558,51408,56621,58717,59677,59942].getD n
  60000

private theorem level_ok : ((List.range 19).all fun n ↦ Nat.blt (level n) (level (n+1)) &&
    Nat.ble (level (n+1)) 60000 && Nat.beq ((key (level n)).log2/5) n &&
      Nat.beq ((key (level (n+1)-1)).log2/5) n) = true := by decide +kernel

private theorem level_step {n : ℕ} (hn : n ≤ 18) : level n < level (n+1) ∧ level (n+1) ≤ 60000 ∧
    nodes (label (level n)) = n ∧ nodes (label (level (n+1)-1)) = n := by
  have h := List.all_eq_true.mp level_ok n (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  exact ⟨a,b,(label_size (by omega)).trans c,(label_size (by omega)).trans d⟩

/-- **The labels with `n` vertices** have the places from `level n` up to and without `level (n+1)`. -/
theorem level_iff {n c : ℕ} (hn : n ≤ 18) (hc : c < 60000) :
    nodes (label c) = n ↔ level n ≤ c ∧ c < level (n+1) := by
  obtain ⟨a,b,x,y⟩ := level_step hn
  constructor
  · intro e
    constructor
    · by_contra l
      rcases n with _|n
      · exact l (Nat.zero_le c)
      have h := size_le (show c ≤ level (n+1)-1 by omega) (by omega)
      rw [(level_step (show n ≤ 18 by omega)).2.2.2] at h
      omega
    · by_contra l
      rcases hn.eq_or_lt with rfl|lt
      · exact l hc
      have h := size_le (not_lt.mp l) hc
      rw [(level_step (show n+1 ≤ 18 from lt)).2.2.1] at h
      omega
  · rintro ⟨l,r⟩
    have p := size_le l hc
    have q := size_le (show c ≤ level (n+1)-1 by omega) (by omega)
    omega

/-! ## The walk over a site in parts -/

section Walk
variable {R : RateTable} {S : FloorTable} {C : ChainTable} {ch : Forest → List (ℤ × ℤ)} {mode : Bool}

/-- **The converse of `Grove.walk_sound`.** For a tree growing from `q`, paying every label suffices for the walk from the state of `q`. -/
theorem walk_of_labels {g : Grove} {q : Forest} (shape : g.grows q = true)
    (pays : ∀ p ∈ g.labels, payOk R S ch mode p (state R S C ch mode p) = true) :
    g.walk R S C ch mode (state R S C ch mode q) = true := by
  induction g generalizing q with
  | nil => rfl
  | node own p e kids next ih₁ ih₂ =>
    simp only [Grove.grows,Bool.and_eq_true,decide_eq_true_eq] at shape
    obtain ⟨⟨one,down⟩,side⟩ := shape
    simp only [Grove.labels,List.mem_append] at pays
    rw [Grove.walk,growWith_eq,← state_extend one,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨?_,ih₁ down fun f h ↦ pays f (.inr (.inl h))⟩,ih₂ side fun f h ↦ pays f (.inr (.inr h))⟩
    cases own with
    | false => rfl
    | true => exact pays p (.inl (by simp))

/-- **The parts give the whole walk.** Cut the tree at the labels with `D` vertices. The tree above them is
walked from the empty state, and the part below each of them from the state of that label. -/
theorem walk_of_parts {D : ℕ} (hD : D ≤ 18) (top : (under D 0).walk R S C ch mode (none,[]) = true)
    (parts : ∀ c < 60000, nodes (label c) = D →
      (under (18-D) c).walk R S C ch mode (state R S C ch mode (label c)) = true) :
    tree.walk R S C ch mode (none,[]) = true := by
  refine walk_of_labels (q := .nil) tree_grows fun p hp ↦ ?_
  obtain ⟨a,pos,ha,rfl,_⟩ := under_mem (i := 0) (by decide) hp
  have small := label_nodes ha
  rcases le_or_gt (nodes (label a)) D with h|h
  · exact Grove.walk_sound (q := .nil) (under_grows D (i := 0) (by decide)) top _ (mem_under pos ha h)
  obtain ⟨c,hc,size,down⟩ := reach ha h.le
  have m := (down (18-nodes (label a))).2 h
  rw [show nodes (label a)-D+(18-nodes (label a)) = 18-D by omega] at m
  exact Grove.walk_sound (under_grows _ hc) (parts c hc size) _ m

/-- **The list of the parts**: the consecutive places from `level D` up to and without `level (D+1)`. Ranges of
them are put together with `Places.trans` or `Places.join`. -/
theorem walk_of_places {D : ℕ} (hD : D ≤ 18) (top : (under D 0).walk R S C ch mode (none,[]) = true)
    (parts : Places (fun c ↦ (under (18-D) c).walk R S C ch mode (state R S C ch mode (label c)) = true)
      (level D) (level (D+1))) : tree.walk R S C ch mode (none,[]) = true :=
  walk_of_parts hD top fun c hc size ↦ have h := (level_iff hD hc).mp size; parts c h.1 h.2

/-! ### Entering a part

`state` is a fold whose heights are not evaluated before they are used, and a walk uses each of them many times.
`enter` evaluates one height after the other and hands the state on as numbers. -/

section Enter
variable (R : RateTable) (S : FloorTable) (C : ChainTable) (ch : Forest → List (ℤ × ℤ)) (mode : Bool)

/-- Go through the entries of a trace, with every number written out, and then continue with `k`. -/
def enter : List Context.Entry → State → (State → Bool) → Bool
  | [], x, k => k x
  | e::l, x, k => growWith R S C ch mode x e fun y ↦ enter l y k

theorem enter_eq (l : List Context.Entry) (x : State) (k : State → Bool) :
    enter R S C ch mode l x k = k (l.foldl (grow R S C ch mode) x) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => rw [enter,growWith_eq,ih,List.foldl_cons]

/-- **The test of one part**: the state of the label above it, and then the walk over `d` more levels. -/
noncomputable def partOk (d c : ℕ) : Bool :=
  enter R S C ch mode (Context.trace (label c)) (none,[]) fun x ↦ (under d c).walk R S C ch mode x

theorem partOk_eq (d c : ℕ) : partOk R S C ch mode d c =
    (under d c).walk R S C ch mode (state R S C ch mode (label c)) :=
  enter_eq R S C ch mode (Context.trace (label c)) (none,[]) _

end Enter

/-- **The whole walk from the top walk and one test per part at depth `D ≤ 18`.** -/
theorem walk_of_tests {D : ℕ} (hD : D ≤ 18) (top : (under D 0).walk R S C ch mode (none,[]) = true)
    (parts : Places (fun c ↦ partOk R S C ch mode (18-D) c = true) (level D) (level (D+1))) :
    tree.walk R S C ch mode (none,[]) = true :=
  walk_of_places hD top fun c l r ↦ (partOk_eq R S C ch mode (18-D) c).symm.trans (parts c l r)

/-- A walk over the whole tree is the payment of every nonempty label. -/
theorem walk_iff : tree.walk R S C ch mode (none,[]) = true ↔
    Places (fun i ↦ payOk R S ch mode (label i) (state R S C ch mode (label i)) = true) 1 60000 :=
  ⟨fun h i pos hi ↦ Grove.walk_sound (q := .nil) tree_grows h _ (mem_under pos hi (label_nodes hi)),
    fun h ↦ walk_of_labels (q := .nil) tree_grows fun p hp ↦ by
      obtain ⟨a,pos,ha,rfl,_⟩ := under_mem (i := 0) (by decide) hp
      exact h a pos ha⟩

end Walk

/-- A test of neighboring places by one Boolean. -/
theorem Places.of_all {p : ℕ → Bool} {a m : ℕ} (h : (List.range' a m).all p = true) :
    Places (fun i ↦ p i = true) a (a+m) :=
  fun i l r ↦ List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨l,r⟩)

end Bind.Rule.Real
end Domino.Motif
