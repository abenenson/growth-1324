import Tests.Paper.Blocks
import Growth1324.Lower.Finite.Blocks.PiecewiseSums

/-! # Concatenated forests, Section 4.2, "Pieces"

Let F be the concatenation of F₁,…,F_k. Only trails are admitted whose jumps lie within the pieces.
The theorem `J₂_pieces` proves that the right side of equation (28) does not increase, and that each
piece then has its own factor R and its own blocks. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct Domino.Checker.Direct.Cuts
open Finset
noncomputable section

/-! ### The definitions of the page -/

/-- The concatenation of the forests F₁,…,F_k. -/
def concatenation : List Forest → Forest
  | [] => .nil
  | F :: Fs => F.join (concatenation Fs)

/-- The gap of the concatenation at which piece p+1 begins and piece p ends. -/
def pieceStart (Fs : List Forest) (p : ℕ) : ℕ := nodes (concatenation (Fs.take p))

/-- The jump [i,j] lies within the piece number p+1. If i = j is the border of two pieces, then the
jump belongs to the piece that contains the last vertex before the border. -/
def InPiece (Fs : List Forest) (p : ℕ) (K : GapInterval) : Prop :=
  p < Fs.length ∧ pieceStart Fs p ≤ K.lo ∧ pieceStart Fs p < K.hi ∧ K.hi ≤ pieceStart Fs (p+1)

/-- The interval [n+i,n+j]. -/
def shift (n : ℕ) (K : GapInterval) : GapInterval := ⟨n+K.lo,n+K.hi⟩

open Classical in
/-- The trails with l marked jumps in the concatenation whose jumps lie within the pieces. -/
def pieceTrails (Fs : List Forest) (l : ℕ) : Finset (List (GapInterval × Bool)) :=
  (markedTrails (concatenation Fs) l).filter
    (fun L ↦ ∀ K ∈ L.map Prod.fst, ∃ p, InPiece Fs p K)

/-- The inner sum of equation (28), where only the trails within the pieces are admitted. -/
def pieceMarks (Fs Fs' : List Forest) (l : ℕ) : ℝ :=
  ∑ L ∈ pieceTrails Fs l, ∑ R ∈ pieceTrails Fs' l,
    unmarkedWeight (concatenation Fs) L * unmarkedWeight (concatenation Fs') R *
      ∏ s ∈ Icc 1 l, I₂ (markedForest (concatenation Fs) L s)
        (markedForest (concatenation Fs') R (l+1-s))

/-- A block (a,b] of a forest F, written (F,a,b). -/
abbrev Block := Forest × ℕ × ℕ

/-- The consecutive blocks of F that begin at the gaps c₁ < c₂ < … and end at the last gap. -/
def blocksOf (F : Forest) (c : List ℕ) : List Block :=
  (List.range c.length).map fun s ↦ (F,cutGap F c (s+1),cutGap F c (s+2))

/-- The blocks of all pieces in the order of F, where the list c_p gives the blocks of the piece p. -/
def allBlocks (Fs : List Forest) (cs : List (List ℕ)) : List Block :=
  ((Fs.zip cs).map fun x ↦ blocksOf x.1 x.2).flatten

/-- The product of the factors R of the pieces. -/
def allR (Fs : List Forest) (cs : List (List ℕ)) : ℝ :=
  ((Fs.zip cs).map fun x ↦ Rj x.1 (cutGap x.1 x.2 1)).prod

/-- Each piece has a sequence of consecutive nonempty blocks that end at its last gap. -/
def PieceCuts (Fs : List Forest) (cs : List (List ℕ)) : Prop :=
  cs.length = Fs.length ∧ ∀ x ∈ Fs.zip cs, (x.2 ++ [nodes x.1]).IsChain (fun a b ↦ a < b)

/-- 𝓘(𝔟,𝔟') for two blocks. -/
def pairBlocks (b b' : Block) : ℝ := 𝓘 b.1 b.2.1 b.2.2 b'.1 b'.2.1 b'.2.2

/-- The s-th block in a list, where s starts at 1. -/
def nthBlock (bs : List Block) (s : ℕ) : Block := bs.getD (s-1) (.nil,0,0)

/-! ### Closed intervals of a piece -/

theorem concatenation_append (A B : List Forest) :
    concatenation (A ++ B) = (concatenation A).join (concatenation B) := by
  induction A with
  | nil => rfl
  | cons F A ih =>
    change F.join (concatenation (A ++ B)) = (F.join (concatenation A)).join (concatenation B)
    rw [ih,Forest.join_assoc]

private theorem concatenation_last (Fs : List Forest) (G : Forest) :
    concatenation (Fs ++ [G]) = (concatenation Fs).join G := by
  rw [concatenation_append]
  exact congrArg _ (Forest.join_nil G)

private theorem width_left (F G : Forest) {j : ℕ} (hj : j ≤ nodes F) :
    nodes (gapForest (F.join G) j) = nodes (gapForest F j) := by
  have hj' : j ≤ nodes (F.join G) := by
    rw [nodes_join]
    omega
  have w : width ((Context.code (F.join G)).take (nodes F)) j =
      width (Context.code (F.join G)) j := by
    cases j with
    | zero => rfl
    | succ j => simp [width,List.getElem?_take_of_lt (show j < nodes F from hj)]
  rw [Jump.take_join] at w
  rw [← width_gap _ hj',← width_gap _ hj]
  exact w.symm

private theorem width_right (F G : Forest) {j : ℕ} (hj : j ≤ nodes G) :
    nodes (gapForest G j) = min (nodes (gapForest (F.join G) (nodes F+j))) j := by
  have size := nodes_join F G
  have hj' : nodes F+j ≤ nodes (F.join G) := by omega
  have w : width (Jump.suffix (Context.code (F.join G)) (nodes F)) j =
      min (width (Context.code (F.join G)) (nodes F+j)) j := by
    refine width_part _ _ _ _ ?_
    rw [Context.code_length]
    omega
  rw [Jump.suffix_join] at w
  rw [← width_gap _ hj',← width_gap _ hj]
  exact w

private theorem closed_left (F G : Forest) {K : GapInterval} (h : K.hi ≤ nodes F) :
    Closed (F.join G) K ↔ Closed F K := by
  have w := width_left F G h
  have size := nodes_join F G
  constructor
  · rintro ⟨a,_,c⟩
    exact ⟨a,h,c.trans_eq w⟩
  · rintro ⟨a,_,c⟩
    exact ⟨a,by omega,c.trans_eq w.symm⟩

private theorem closed_right (F G : Forest) (K : GapInterval) :
    Closed (F.join G) (shift (nodes F) K) ↔ Closed G K := by
  have size := nodes_join F G
  constructor
  · rintro ⟨a,b,c⟩
    change nodes F+K.lo ≤ nodes F+K.hi at a
    change nodes F+K.hi ≤ nodes (F.join G) at b
    change nodes F+K.hi-(nodes F+K.lo) ≤ nodes (gapForest (F.join G) (nodes F+K.hi)) at c
    have w := width_right F G (j := K.hi) (by omega)
    exact ⟨by omega,by omega,by omega⟩
  · rintro ⟨a,b,c⟩
    have w := width_right F G b
    refine ⟨?_,?_,?_⟩
    · change nodes F+K.lo ≤ nodes F+K.hi
      omega
    · change nodes F+K.hi ≤ nodes (F.join G)
      omega
    · change nodes F+K.hi-(nodes F+K.lo) ≤ nodes (gapForest (F.join G) (nodes F+K.hi))
      omega

/-- **Every closed interval of a piece is closed in the concatenation.** -/
theorem closed_piece (A B : List Forest) {F : Forest} {K : GapInterval} (h : Closed F K) :
    Closed (concatenation (A ++ F :: B)) (shift (nodes (concatenation A)) K) := by
  rw [concatenation_append]
  exact (closed_right _ _ K).mpr ((closed_left F _ h.2.1).mpr h)

private theorem code_left (F G : Forest) {K : GapInterval} (h : Closed F K) (pos : 0 < K.hi) :
    Context.code (between (F.join G) K) = Context.code (between F K) := by
  have h' := (closed_left F G h.2.1).mpr h
  have t : (⟨K.hi,K.lo⟩ : Jump.Index) ∈ Jump.through (Context.code (F.join G)) (nodes F) :=
    mem_filter.mpr ⟨(closed_iff _ K).mp ⟨h',pos⟩,h.2.1⟩
  have e := Jump.label_take t
  rw [Jump.take_join] at e
  rw [interval_label _ h',interval_label _ h]
  exact e.symm

private theorem code_right (F G : Forest) {K : GapInterval} (h : Closed G K) :
    Context.code (between (F.join G) (shift (nodes F) K)) = Context.code (between G K) := by
  have size := nodes_join F G
  have b := h.2.1
  have e := Jump.nested (p := Context.code (F.join G)) (m := nodes F) h.1
    (by rw [Context.code_length]; omega)
  rw [Jump.suffix_join] at e
  rw [interval_label _ ((closed_right F G K).mpr h),interval_label _ h]
  exact e.symm

/-! ### Trails within the pieces -/

private def shiftMark (n : ℕ) (x : GapInterval × Bool) : GapInterval × Bool := (shift n x.1,x.2)

private theorem shiftMark_inj (n : ℕ) : Function.Injective (shiftMark n) := by
  rintro ⟨⟨i,j⟩,b⟩ ⟨⟨i',j'⟩,b'⟩ e
  have lo : n+i = n+i' := congrArg (fun x ↦ x.1.lo) e
  have hi : n+j = n+j' := congrArg (fun x ↦ x.1.hi) e
  have flag : b = b' := congrArg Prod.snd e
  obtain rfl := Nat.add_left_cancel lo
  obtain rfl := Nat.add_left_cancel hi
  rw [flag]

private theorem fst_shift (n : ℕ) (A C : List (GapInterval × Bool)) :
    (A ++ C.map (shiftMark n)).map Prod.fst =
      A.map Prod.fst ++ (C.map Prod.fst).map (shift n) := by
  rw [List.map_append,List.map_map,List.map_map]
  rfl

private theorem left_shift (F G : Forest) (L : List GapInterval) (k : ℕ) :
    LeftTrail (F.join G) (nodes F+k) (L.map (shift (nodes F))) ↔ LeftTrail G k L := by
  induction L generalizing k with
  | nil => exact Iff.rfl
  | cons K L ih =>
    change (Closed (F.join G) (shift (nodes F) K) ∧ nodes F+k ≤ nodes F+K.lo ∧
      nodes F+k < nodes F+K.hi ∧
        LeftTrail (F.join G) (nodes F+K.hi) (L.map (shift (nodes F)))) ↔
      (Closed G K ∧ k ≤ K.lo ∧ k < K.hi ∧ LeftTrail G K.hi L)
    rw [closed_right,ih,Nat.add_le_add_iff_left,Nat.add_lt_add_iff_left]

private theorem left_start (F G : Forest) (L : List GapInterval) {k : ℕ} (hk : k ≤ nodes F)
    (pos : ∀ K ∈ L, 0 < K.hi) :
    LeftTrail (F.join G) k (L.map (shift (nodes F))) ↔ LeftTrail G 0 L := by
  cases L with
  | nil => exact Iff.rfl
  | cons K L =>
    change (Closed (F.join G) (shift (nodes F) K) ∧ k ≤ nodes F+K.lo ∧ k < nodes F+K.hi ∧
        LeftTrail (F.join G) (nodes F+K.hi) (L.map (shift (nodes F)))) ↔
      (Closed G K ∧ 0 ≤ K.lo ∧ 0 < K.hi ∧ LeftTrail G K.hi L)
    rw [closed_right,left_shift]
    constructor
    · rintro ⟨c,_,_,r⟩
      exact ⟨c,Nat.zero_le _,pos K List.mem_cons_self,r⟩
    · rintro ⟨c,_,p,r⟩
      exact ⟨c,by omega,by omega,r⟩

private theorem left_append (F G : Forest) (A C : List GapInterval) {k : ℕ} (hk : k ≤ nodes F)
    (low : ∀ K ∈ A, K.hi ≤ nodes F) (pos : ∀ K ∈ C, 0 < K.hi) :
    LeftTrail (F.join G) k (A ++ C.map (shift (nodes F))) ↔ LeftTrail F k A ∧ LeftTrail G 0 C := by
  induction A generalizing k with
  | nil =>
    change LeftTrail (F.join G) k (C.map (shift (nodes F))) ↔ True ∧ LeftTrail G 0 C
    rw [true_and]
    exact left_start F G C hk pos
  | cons K A ih =>
    have hK := low K List.mem_cons_self
    change (Closed (F.join G) K ∧ k ≤ K.lo ∧ k < K.hi ∧
        LeftTrail (F.join G) K.hi (A ++ C.map (shift (nodes F)))) ↔
      (Closed F K ∧ k ≤ K.lo ∧ k < K.hi ∧ LeftTrail F K.hi A) ∧ LeftTrail G 0 C
    rw [closed_left F G hK,ih hK fun J hJ ↦ low J (List.mem_cons_of_mem _ hJ)]
    simp only [and_assoc]

private theorem beyond {F : Forest} {n : ℕ} (L : List GapInterval) {k : ℕ} (hk : n ≤ k)
    (h : LeftTrail F k L) : ∀ K ∈ L, n ≤ K.lo ∧ n < K.hi := by
  induction L generalizing k with
  | nil => exact fun K hK ↦ absurd hK List.not_mem_nil
  | cons J L ih =>
    obtain ⟨_,a,b,r⟩ : Closed F J ∧ k ≤ J.lo ∧ k < J.hi ∧ LeftTrail F J.hi L := h
    intro K hK
    rcases List.mem_cons.mp hK with rfl|hK
    · exact ⟨hk.trans a,hk.trans_lt b⟩
    · exact ih (hk.trans b.le) r K hK

private theorem trail_pos {F : Forest} {L : List GapInterval} (h : Trail F L) :
    ∀ K ∈ L, 0 < K.hi ∧ Closed F K := fun K hK ↦
  ⟨(beyond L le_rfl ((trail_left L).mp h) K hK).2,h.1.1 K hK⟩

private theorem unshift {n : ℕ} (L : List (GapInterval × Bool))
    (h : ∀ x ∈ L, n ≤ x.1.lo ∧ n < x.1.hi) :
    ∃ C : List (GapInterval × Bool), L = C.map (shiftMark n) ∧ ∀ x ∈ C, 0 < x.1.hi := by
  induction L with
  | nil => exact ⟨[],rfl,fun x hx ↦ absurd hx List.not_mem_nil⟩
  | cons x L ih =>
    obtain ⟨C,e,pos⟩ := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    obtain ⟨a,b⟩ := h x List.mem_cons_self
    have back : x = shiftMark n (⟨x.1.lo-n,x.1.hi-n⟩,x.2) :=
      Prod.ext (GapInterval.ext (show x.1.lo = n+(x.1.lo-n) by omega)
        (show x.1.hi = n+(x.1.hi-n) by omega)) rfl
    refine ⟨(⟨x.1.lo-n,x.1.hi-n⟩,x.2) :: C,?_,fun y hy ↦ ?_⟩
    · rw [List.map_cons,← back,← e]
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact Nat.sub_pos_of_lt b
      · exact pos y hy

private theorem split_marks {F : Forest} {n k : ℕ} (L : List (GapInterval × Bool))
    (h : LeftTrail F k (L.map Prod.fst))
    (cut : ∀ x ∈ L, x.1.hi ≤ n ∨ (n ≤ x.1.lo ∧ n < x.1.hi)) :
    ∃ A C : List (GapInterval × Bool), L = A ++ C.map (shiftMark n) ∧
      (∀ x ∈ A, x.1.hi ≤ n) ∧ ∀ x ∈ C, 0 < x.1.hi := by
  induction L generalizing k with
  | nil =>
    exact ⟨[],[],rfl,fun x hx ↦ absurd hx List.not_mem_nil,
      fun x hx ↦ absurd hx List.not_mem_nil⟩
  | cons x L ih =>
    obtain ⟨_,_,_,r⟩ : Closed F x.1 ∧ k ≤ x.1.lo ∧ k < x.1.hi ∧
      LeftTrail F x.1.hi (L.map Prod.fst) := h
    rcases cut x List.mem_cons_self with low|high
    · obtain ⟨A,C,e,a,c⟩ := ih r fun y hy ↦ cut y (List.mem_cons_of_mem _ hy)
      refine ⟨x :: A,C,congrArg (x :: ·) e,fun y hy ↦ ?_,c⟩
      · rcases List.mem_cons.mp hy with rfl|hy
        · exact low
        · exact a y hy
    · obtain ⟨C,e,c⟩ := unshift (n := n) (x :: L) fun y hy ↦ by
        rcases List.mem_cons.mp hy with rfl|hy
        · exact high
        · exact beyond _ high.2.le r y.1 (List.mem_map.mpr ⟨y,hy,rfl⟩)
      exact ⟨[],C,e,fun y hy ↦ absurd hy List.not_mem_nil,c⟩

/-! ### The pieces of a longer list -/

private theorem start_left (Fs : List Forest) (G : Forest) {p : ℕ} (hp : p ≤ Fs.length) :
    pieceStart (Fs ++ [G]) p = pieceStart Fs p := by
  rw [pieceStart,List.take_append_of_le_length hp]
  rfl

private theorem start_end (Fs : List Forest) :
    pieceStart Fs Fs.length = nodes (concatenation Fs) := by
  rw [pieceStart,List.take_length]

private theorem start_last (Fs : List Forest) (G : Forest) :
    pieceStart (Fs ++ [G]) (Fs.length+1) = nodes (concatenation Fs) + nodes G := by
  rw [pieceStart,List.take_of_length_le (by simp),concatenation_last,nodes_join]

private theorem piece_le {Fs : List Forest} {p : ℕ} {K : GapInterval} (h : InPiece Fs p K) :
    K.hi ≤ nodes (concatenation Fs) := by
  refine h.2.2.2.trans ?_
  have e := congrArg nodes (concatenation_append (Fs.take (p+1)) (Fs.drop (p+1)))
  rw [List.take_append_drop,nodes_join] at e
  rw [pieceStart,e]
  exact Nat.le_add_right _ _

private theorem inPiece_append (Fs : List Forest) (G : Forest) (K : GapInterval) :
    (∃ p, InPiece (Fs ++ [G]) p K) ↔ (∃ p, InPiece Fs p K) ∨
      (nodes (concatenation Fs) ≤ K.lo ∧ nodes (concatenation Fs) < K.hi ∧
        K.hi ≤ nodes (concatenation Fs) + nodes G) := by
  have len : (Fs ++ [G]).length = Fs.length+1 := by simp
  constructor
  · rintro ⟨p,hp,a,b,c⟩
    rw [len] at hp
    rcases (Nat.le_of_lt_succ hp).eq_or_lt with rfl|lt
    · rw [start_left Fs G le_rfl,start_end] at a b
      rw [start_last] at c
      exact .inr ⟨a,b,c⟩
    · rw [start_left Fs G lt.le] at a b
      rw [start_left Fs G lt] at c
      exact .inl ⟨p,lt,a,b,c⟩
  · rintro (⟨p,lt,a,b,c⟩|⟨a,b,c⟩)
    · refine ⟨p,by rw [len]; omega,?_,?_,?_⟩
      · rw [start_left Fs G lt.le]
        exact a
      · rw [start_left Fs G lt.le]
        exact b
      · rw [start_left Fs G lt]
        exact c
    · refine ⟨Fs.length,by rw [len]; omega,?_,?_,?_⟩
      · rw [start_left Fs G le_rfl,start_end]
        exact a
      · rw [start_left Fs G le_rfl,start_end]
        exact b
      · rw [start_last]
        exact c

/-! ### The weight of a trail within the pieces -/

private theorem marks_congr {F G : Forest} (f : GapInterval × Bool → GapInterval × Bool)
    (flag : ∀ x, (f x).2 = x.2) (L : List (GapInterval × Bool))
    (h : ∀ x ∈ L, Context.code (between F (f x).1) = Context.code (between G x.1)) :
    unmarkedWeight F (L.map f) = unmarkedWeight G L ∧
      (markedForests F (L.map f)).map Context.code = (markedForests G L).map Context.code := by
  have a : (fun x : GapInterval × Bool ↦ !x.2) ∘ f = fun x ↦ !x.2 :=
    funext fun x ↦ congrArg not (flag x)
  have b : (Prod.snd : GapInterval × Bool → Bool) ∘ f = Prod.snd := funext flag
  constructor
  · rw [unmarkedWeight,unmarkedWeight,List.filter_map,a,List.map_map]
    refine congrArg List.prod (List.map_congr_left fun x hx ↦ ?_)
    change η (between F (f x).1) = η (between G x.1)
    rw [η_eq,η_eq,h x (List.mem_of_mem_filter hx)]
  · rw [markedForests,markedForests,marked,marked,List.filter_map,b]
    simp only [List.map_map]
    exact List.map_congr_left fun x hx ↦ h x (List.mem_of_mem_filter hx)

private theorem marks_append (F : Forest) (A C : List (GapInterval × Bool)) :
    unmarkedWeight F (A ++ C) = unmarkedWeight F A * unmarkedWeight F C ∧
      (markedForests F (A ++ C)).map Context.code =
        (markedForests F A).map Context.code ++ (markedForests F C).map Context.code := by
  constructor
  · rw [unmarkedWeight,List.filter_append,List.map_append,List.prod_append]
    rfl
  · rw [markedForests,marked,List.filter_append,List.map_append,List.map_append,List.map_append]
    rfl

private theorem marks_join (F G : Forest) {A C : List (GapInterval × Bool)}
    (hA : Trail F (A.map Prod.fst)) (hC : Trail G (C.map Prod.fst)) :
    unmarkedWeight (F.join G) (A ++ C.map (shiftMark (nodes F))) =
        unmarkedWeight F A * unmarkedWeight G C ∧
      (markedForests (F.join G) (A ++ C.map (shiftMark (nodes F)))).map Context.code =
        (markedForests F A).map Context.code ++ (markedForests G C).map Context.code := by
  have l := marks_congr (F := F.join G) (G := F) id (fun _ ↦ rfl) A fun x hx ↦ by
    obtain ⟨p,c⟩ := trail_pos hA x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
    exact code_left F G c p
  have r := marks_congr (F := F.join G) (G := G) (shiftMark (nodes F)) (fun _ ↦ rfl) C
    fun x hx ↦ code_right F G (trail_pos hC x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)).2
  rw [List.map_id] at l
  have s := marks_append (F.join G) A (C.map (shiftMark (nodes F)))
  exact ⟨by rw [s.1,l.1,r.1],by rw [s.2,l.2,r.2]⟩

/-- The library sum over the pieces is the sum over the trails within the pieces. -/
private theorem visits_trails (Fs : List Forest) :
    ∃ T : Finset (List (GapInterval × Bool)),
      (∀ L, L ∈ T ↔ Trail (concatenation Fs) (L.map Prod.fst) ∧
        ∀ K ∈ L.map Prod.fst, ∃ p, InPiece Fs p K) ∧
      ∀ Φ : List Code → ℝ, Jump.visits z g₀ Fs.reverse Φ =
        ∑ L ∈ T, unmarkedWeight (concatenation Fs) L *
          Φ ((markedForests (concatenation Fs) L).map Context.code).reverse := by
  classical
  induction Fs using List.reverseRecOn with
  | nil =>
    refine ⟨{[]},fun L ↦ ?_,fun Φ ↦ ?_⟩
    · rw [mem_singleton]
      constructor
      · rintro rfl
        exact ⟨(trail_left []).mpr trivial,fun K hK ↦ absurd hK List.not_mem_nil⟩
      · rintro ⟨_,h⟩
        cases L with
        | nil => rfl
        | cons x L =>
          obtain ⟨p,hp,_⟩ := h x.1 (List.mem_map.mpr ⟨x,List.mem_cons_self,rfl⟩)
          exact absurd hp (Nat.not_lt_zero p)
    · rw [sum_singleton]
      simp [unmarkedWeight,markedForests,marked,Jump.visits]
  | append_singleton Fs G ih =>
    obtain ⟨T,mem,sum⟩ := ih
    obtain ⟨S,mem',sum'⟩ := read_trails G
    have join := concatenation_last Fs G
    let put (x : List (GapInterval × Bool) × List (GapInterval × Bool)) :
        List (GapInterval × Bool) := x.1 ++ x.2.map (shiftMark (nodes (concatenation Fs)))
    have low : ∀ A ∈ T, ∀ x ∈ A, x.1.hi ≤ nodes (concatenation Fs) := fun A hA x hx ↦ by
      obtain ⟨p,hp⟩ := ((mem A).mp hA).2 x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)
      exact piece_le hp
    have pos : ∀ C ∈ S, ∀ x ∈ C, 0 < x.1.hi := fun C hC x hx ↦
      (trail_pos ((mem' C).mp hC) x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩)).1
    have first : ∀ A ∈ T, ∀ C ∈ S,
        (put (A,C)).filter (fun x ↦ decide (x.1.hi ≤ nodes (concatenation Fs))) = A := by
      intro A hA C hC
      change (A ++ C.map _).filter _ = A
      have a : A.filter (fun x ↦ decide (x.1.hi ≤ nodes (concatenation Fs))) = A :=
        List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (low A hA x hx)
      have c : (C.map (shiftMark (nodes (concatenation Fs)))).filter
          (fun x ↦ decide (x.1.hi ≤ nodes (concatenation Fs))) = [] := by
        refine List.filter_eq_nil_iff.mpr fun x hx h ↦ ?_
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        have p := pos C hC y hy
        have h' : nodes (concatenation Fs)+y.1.hi ≤ nodes (concatenation Fs) := of_decide_eq_true h
        omega
      rw [List.filter_append,a,c,List.append_nil]
    have inj : Set.InjOn put (T ×ˢ S : Finset _) := by
      rintro ⟨A,C⟩ h ⟨B,D⟩ h' e
      obtain ⟨hA,hC⟩ := mem_product.mp (mem_coe.mp h)
      obtain ⟨hB,hD⟩ := mem_product.mp (mem_coe.mp h')
      have a : A = B := (first A hA C hC).symm.trans
        ((congrArg (List.filter _) e).trans (first B hB D hD))
      subst a
      have c : C.map (shiftMark (nodes (concatenation Fs))) =
        D.map (shiftMark (nodes (concatenation Fs))) := List.append_cancel_left e
      rw [List.map_injective_iff.mpr (shiftMark_inj _) c]
    refine ⟨(T ×ˢ S).image put,fun L ↦ ?_,fun Φ ↦ ?_⟩
    · rw [join]
      constructor
      · intro h
        obtain ⟨⟨A,C⟩,hx,rfl⟩ := mem_image.mp h
        obtain ⟨hA,hC⟩ := mem_product.mp hx
        obtain ⟨tA,inA⟩ := (mem A).mp hA
        have tC := (mem' C).mp hC
        have e : (put (A,C)).map Prod.fst = _ := fst_shift _ A C
        rw [e]
        refine ⟨(trail_left _).mpr ((left_append _ G _ _ (Nat.zero_le _)
          (fun K hK ↦ ?_) (fun K hK ↦ (trail_pos tC K hK).1)).mpr
            ⟨(trail_left _).mp tA,(trail_left _).mp tC⟩),
          fun K hK ↦ (inPiece_append Fs G K).mpr ?_⟩
        · obtain ⟨p,hp⟩ := inA K hK
          exact piece_le hp
        · rcases List.mem_append.mp hK with hK|hK
          · exact .inl (inA K hK)
          · obtain ⟨K',hK',rfl⟩ := List.mem_map.mp hK
            obtain ⟨p,c⟩ := trail_pos tC K' hK'
            exact .inr ⟨Nat.le_add_right _ _,Nat.lt_add_of_pos_right p,
              Nat.add_le_add_left c.2.1 _⟩
      · rintro ⟨t,inside⟩
        obtain ⟨A,C,rfl,a,c⟩ := split_marks (n := nodes (concatenation Fs)) L
          ((trail_left _).mp t) fun x hx ↦
            ((inPiece_append Fs G x.1).mp (inside x.1 (List.mem_map.mpr ⟨x,hx,rfl⟩))).imp
              (fun ⟨_,hp⟩ ↦ piece_le hp) (fun h ↦ ⟨h.1,h.2.1⟩)
        have a' : ∀ K ∈ A.map Prod.fst, K.hi ≤ nodes (concatenation Fs) := fun K hK ↦ by
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hK
          exact a x hx
        have c' : ∀ K ∈ C.map Prod.fst, 0 < K.hi := fun K hK ↦ by
          obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hK
          exact c x hx
        rw [fst_shift] at t inside
        obtain ⟨tA,tC⟩ := (left_append _ G _ _ (Nat.zero_le _) a' c').mp ((trail_left _).mp t)
        refine mem_image.mpr ⟨(A,C),mem_product.mpr
          ⟨(mem A).mpr ⟨(trail_left _).mpr tA,fun K hK ↦ ?_⟩,
            (mem' C).mpr ((trail_left _).mpr tC)⟩,rfl⟩
        refine ((inPiece_append Fs G K).mp (inside K (List.mem_append_left _ hK))).resolve_right ?_
        intro h
        have := a' K hK
        omega
    · have turn : (Fs ++ [G]).reverse = G :: Fs.reverse := by simp
      rw [turn,Jump.visits,sum',sum_image inj,sum_product_right]
      refine sum_congr rfl fun C hC ↦ ?_
      rw [sum,mul_sum]
      refine sum_congr rfl fun A hA ↦ ?_
      obtain ⟨w,m⟩ := marks_join (concatenation Fs) G ((mem A).mp hA).1 ((mem' C).mp hC)
      change _ = unmarkedWeight (concatenation (Fs ++ [G]))
          (A ++ C.map (shiftMark (nodes (concatenation Fs)))) *
        Φ ((markedForests (concatenation (Fs ++ [G]))
          (A ++ C.map (shiftMark (nodes (concatenation Fs))))).map Context.code).reverse
      rw [join,w,m,List.reverse_append]
      ring

/-! ### The blocks of the pieces -/

private def blockCode (b : Block) : Code := part (Context.code b.1) b.2.1 b.2.2

private theorem codes_of {F : Forest} {c : List ℕ}
    (h : (c ++ [nodes F]).IsChain (fun a b ↦ a < b)) :
    (blocksOf F c).map blockCode = (blockCodes F (nodes F) c.reverse).reverse := by
  have len : (blockCodes F (nodes F) c.reverse).length = c.length := by
    rw [blockCodes_length,List.length_reverse]
  refine List.ext_getElem (by simp [blocksOf,len]) fun k hk hk' ↦ ?_
  have lt : k < c.length := by simpa [blocksOf] using hk
  have r : (blockCodes F (nodes F) c.reverse).reverse[k] =
      (blockCodes F (nodes F) c.reverse).getD (c.length-(k+1)) [] := by
    rw [← List.getD_eq_getElem _ [] hk']
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_reverse (by omega),len,show c.length-1-k = c.length-(k+1) by omega]
  rw [r,(block_at F h (s := k+1) (Nat.le_add_left 1 k) lt).1]
  simp [blocksOf,blockCode]

private theorem blocks_valid {F : Forest} {c : List ℕ}
    (h : (c ++ [nodes F]).IsChain (fun a b ↦ a < b)) {b : Block} (hb : b ∈ blocksOf F c) :
    b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ nodes b.1 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
  obtain ⟨_,l,u⟩ := block_at F h (s := s+1) (Nat.le_add_left 1 s) (List.mem_range.mp hs)
  exact ⟨l.le,u⟩

private theorem allBlocks_append {Fs : List Forest} {cs : List (List ℕ)} (G : Forest) (c : List ℕ)
    (h : cs.length = Fs.length) :
    allBlocks (Fs ++ [G]) (cs ++ [c]) = allBlocks Fs cs ++ blocksOf G c := by
  rw [allBlocks,List.zip_append h.symm,List.map_append,List.flatten_append]
  simp [allBlocks]

private theorem allR_append {Fs : List Forest} {cs : List (List ℕ)} (G : Forest) (c : List ℕ)
    (h : cs.length = Fs.length) :
    allR (Fs ++ [G]) (cs ++ [c]) = allR Fs cs * Rj G (cutGap G c 1) := by
  rw [allR,List.zip_append h.symm,List.map_append,List.prod_append]
  simp [allR]

private theorem cuts_append {Fs : List Forest} {cs : List (List ℕ)} {G : Forest} {c : List ℕ} :
    PieceCuts (Fs ++ [G]) (cs ++ [c]) ↔
      PieceCuts Fs cs ∧ (c ++ [nodes G]).IsChain (fun a b ↦ a < b) := by
  have len : (cs ++ [c]).length = (Fs ++ [G]).length ↔ cs.length = Fs.length := by simp
  constructor
  · rintro ⟨a,b⟩
    have a' := len.mp a
    rw [List.zip_append a'.symm] at b
    exact ⟨⟨a',fun x hx ↦ b x (List.mem_append_left _ hx)⟩,
      b (G,c) (List.mem_append_right _ (by simp))⟩
  · rintro ⟨⟨a,b⟩,d⟩
    refine ⟨len.mpr a,fun x hx ↦ ?_⟩
    rw [List.zip_append a.symm] at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact b x hx
    · obtain rfl : x = (G,c) := by simpa using hx
      exact d

private theorem all_valid (Fs : List Forest) (cs : List (List ℕ)) (h : PieceCuts Fs cs) :
    ∀ b ∈ allBlocks Fs cs, b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ nodes b.1 := by
  intro b hb
  obtain ⟨bs,hbs,hb⟩ := List.mem_flatten.mp hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hbs
  exact blocks_valid (h.2 x hx) hb

/-- The library sum over the blocks of the pieces. -/
private theorem parts_blocks (Fs : List Forest) :
    ∃ T : Finset (List (List ℕ)), (∀ cs, cs ∈ T ↔ PieceCuts Fs cs) ∧
      ∀ Φ : List Code → ℝ, Jump.parts z g₀ Fs.reverse Φ =
        ∑ cs ∈ T, allR Fs cs * Φ ((allBlocks Fs cs).map blockCode).reverse := by
  classical
  induction Fs using List.reverseRecOn with
  | nil =>
    refine ⟨{[]},fun cs ↦ ?_,fun Φ ↦ ?_⟩
    · rw [mem_singleton]
      constructor
      · rintro rfl
        exact ⟨rfl,fun x hx ↦ absurd hx List.not_mem_nil⟩
      · exact fun h ↦ List.length_eq_zero_iff.mp h.1
    · rw [sum_singleton]
      simp [allR,allBlocks,Jump.parts]
  | append_singleton Fs G ih =>
    obtain ⟨T,mem,sum⟩ := ih
    obtain ⟨S,mem',sum'⟩ := partition_blocks G
    let put (x : List (List ℕ) × List ℕ) : List (List ℕ) := x.1 ++ [x.2]
    have inj : Function.Injective put := by
      rintro ⟨a,c⟩ ⟨b,d⟩ e
      obtain ⟨h,h'⟩ := List.append_inj' (show a ++ [c] = b ++ [d] from e) rfl
      rw [h,List.singleton_inj.mp h']
    refine ⟨(T ×ˢ S).image put,fun cs ↦ ?_,fun Φ ↦ ?_⟩
    · induction cs using List.reverseRecOn with
      | nil =>
        refine iff_of_false (fun h ↦ ?_) (fun h ↦ ?_)
        · obtain ⟨x,_,e⟩ := mem_image.mp h
          have e' : x.1 ++ [x.2] = [] := e
          simp at e'
        · have e := h.1
          simp at e
      | append_singleton cs c _ =>
        rw [cuts_append,← mem,← mem']
        exact (inj.mem_finset_image (a := (cs,c))).trans mem_product
    · have turn : (Fs ++ [G]).reverse = G :: Fs.reverse := by simp
      have s := sum' (fun xs ↦ Jump.parts z g₀ Fs.reverse (fun ys ↦ Φ (xs ++ ys)))
      rw [Context.code_length] at s
      rw [turn,Jump.parts,s,sum_image inj.injOn,sum_product_right]
      refine sum_congr rfl fun c hc ↦ ?_
      have h := (mem' c).mp hc
      rw [start_run G h,sum,mul_sum]
      refine sum_congr rfl fun cs hcs ↦ ?_
      have len := ((mem cs).mp hcs).1
      change _ = allR (Fs ++ [G]) (cs ++ [c]) *
        Φ ((allBlocks (Fs ++ [G]) (cs ++ [c])).map blockCode).reverse
      rw [allR_append G c len,allBlocks_append G c len,List.map_append,List.reverse_append,
        codes_of h,List.reverse_reverse]
      ring

private theorem nth_code (bs : List Block) (s : ℕ) :
    (bs.map blockCode).getD (s-1) [] = blockCode (nthBlock bs s) := by
  rw [nthBlock]
  rcases Nat.lt_or_ge (s-1) bs.length with h|h
  · rw [List.getD_eq_getElem _ _ (by rwa [List.length_map]),List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by rwa [List.length_map]),List.getD_eq_default _ _ h]
    exact (List.length_eq_zero_iff.mp (by simp [blockCode,length_part])).symm

private theorem nth_valid {bs : List Block}
    (h : ∀ b ∈ bs, b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ nodes b.1) (s : ℕ) :
    (nthBlock bs s).2.1 ≤ (nthBlock bs s).2.2 ∧ (nthBlock bs s).2.2 ≤ nodes (nthBlock bs s).1 := by
  rw [nthBlock]
  rcases Nat.lt_or_ge (s-1) bs.length with lt|le
  · rw [List.getD_eq_getElem _ _ lt]
    exact h _ (List.getElem_mem lt)
  · rw [List.getD_eq_default _ _ le]
    exact ⟨le_rfl,Nat.zero_le _⟩

/-- The library product over matched blocks. -/
private theorem along_blocks {bs bs' : List Block}
    (h : ∀ b ∈ bs, b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ nodes b.1)
    (h' : ∀ b ∈ bs', b.2.1 ≤ b.2.2 ∧ b.2.2 ≤ nodes b.1) :
    Jump.zipped (paired z g₀) (g / g₀) (bs.map blockCode).reverse (bs'.map blockCode).reverse =
      if bs'.length = bs.length then
        g / g₀ * ∏ s ∈ Icc 1 bs.length, pairBlocks (nthBlock bs s) (nthBlock bs' (bs.length+1-s))
      else 0 := by
  have a : (bs.map blockCode).length = bs.length := List.length_map _
  have b : (bs'.map blockCode).length = bs'.length := List.length_map _
  rw [Jump.zipped,List.reverse_reverse]
  split_ifs with e
  · rw [along_kernel _ _ _ _ (by rw [List.length_reverse,a,b,e]),a]
    refine congrArg (g / g₀ * ·) (prod_nbij' (fun s ↦ s+1) (fun s ↦ s-1) (fun s hs ↦ ?_)
      (fun s hs ↦ ?_) (fun s _ ↦ Nat.add_sub_cancel s 1)
      (fun s hs ↦ Nat.sub_add_cancel (mem_Icc.mp hs).1) (fun s hs ↦ ?_))
    · have := mem_range.mp hs
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · have := mem_Icc.mp hs
      exact mem_range.mpr (by omega)
    · have lt := mem_range.mp hs
      have x : (bs'.map blockCode).reverse.getD s [] =
          (bs'.map blockCode).getD (bs.length+1-(s+1)-1) [] := by
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_reverse (by omega),b,
          show bs'.length-1-s = bs.length+1-(s+1)-1 by omega]
      have y := nth_code bs (s+1)
      rw [Nat.add_sub_cancel] at y
      obtain ⟨u,v⟩ := nth_valid h (s+1)
      obtain ⟨u',v'⟩ := nth_valid h' (bs.length+1-(s+1))
      rw [x,y,nth_code]
      exact (𝓘_eq _ _ v u v' u').symm
  · refine Jump.unmatched fun k ↦ e ?_
    rw [List.length_reverse,a,b] at k
    exact k.symm

/-! ### The sum over the number of marks -/

private theorem by_length {α β : Type} (T : Finset α) (T' : Finset β) (m : α → ℕ) (m' : β → ℕ)
    (f : ℕ → α → β → ℝ) :
    HasSum (fun l ↦ ∑ a ∈ T.filter (fun a ↦ m a = l), ∑ b ∈ T'.filter (fun b ↦ m' b = l), f l a b)
      (∑ a ∈ T, ∑ b ∈ T', if m' b = m a then f (m a) a b else 0) := by
  let G (l : ℕ) : ℝ :=
    ∑ a ∈ T.filter (fun a ↦ m a = l), ∑ b ∈ T'.filter (fun b ↦ m' b = l), f l a b
  let N := T.sup m + 1
  have maps : ∀ a ∈ T, m a ∈ range N := fun a h ↦
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := m) h))
  have zero : ∀ l ∉ range N, G l = 0 := by
    intro l hl
    have e : T.filter (fun a ↦ m a = l) = ∅ :=
      filter_eq_empty_iff.mpr fun a h e ↦ hl (e ▸ maps a h)
    change ∑ a ∈ T.filter (fun a ↦ m a = l), _ = _
    rw [e,sum_empty]
  have s : HasSum G (∑ l ∈ range N, G l) := hasSum_sum_of_ne_finset_zero zero
  have value : ∑ l ∈ range N, G l =
      ∑ a ∈ T, ∑ b ∈ T', if m' b = m a then f (m a) a b else 0 := by
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun a ha ↦ ?_
    rw [(mem_filter.mp ha).2,sum_filter]
  rw [value] at s
  exact s

theorem finite_cuts (Fs : List Forest) : {cs : List (List ℕ) | PieceCuts Fs cs}.Finite := by
  obtain ⟨T,mem,_⟩ := parts_blocks Fs
  exact T.finite_toSet.subset fun cs h ↦ (mem cs).mpr h

/-- The right side of equation (29) for the pieces. Each piece has its own factor R and its own
blocks. There are l blocks on each side, and they are numbered through all pieces. -/
def pieceSum (Fs Fs' : List Forest) (l : ℕ) : ℝ :=
  ∑ cs ∈ (finite_cuts Fs).toFinset.filter (fun cs ↦ (allBlocks Fs cs).length = l),
    ∑ cs' ∈ (finite_cuts Fs').toFinset.filter (fun cs' ↦ (allBlocks Fs' cs').length = l),
      allR Fs cs * allR Fs' cs' * ∏ s ∈ Icc 1 l,
        pairBlocks (nthBlock (allBlocks Fs cs) s) (nthBlock (allBlocks Fs' cs') (l+1-s))

private theorem combine_eq (Fs : List Forest) :
    Jump.combine Fs.reverse = concatenation Fs := by
  induction Fs using List.reverseRecOn with
  | nil => rfl
  | append_singleton Fs G ih =>
    have turn : (Fs ++ [G]).reverse = G :: Fs.reverse := by simp
    rw [turn,Jump.combine,ih,concatenation_last]

/-- **Pieces**, Section 4.2. Let F and F' be concatenations. The right side of equation (28) does
not increase if only the trails are admitted whose jumps lie within the pieces, and then it is a sum
over blocks in which each piece has its own factor R and its own blocks. -/
theorem J₂_pieces (Fs Fs' : List Forest) :
    Summable (pieceMarks Fs Fs') ∧ Summable (pieceSum Fs Fs') ∧
      ∑' l, pieceMarks Fs Fs' l = ∑' l, pieceSum Fs Fs' l ∧
        g / g₀ * ∑' l, pieceSum Fs Fs' l ≤ J₂ (concatenation Fs) (concatenation Fs') := by
  classical
  obtain ⟨T,mem,sum⟩ := visits_trails Fs
  obtain ⟨T',mem',sum'⟩ := visits_trails Fs'
  obtain ⟨S,cuts,parts⟩ := parts_blocks Fs
  obtain ⟨S',cuts',parts'⟩ := parts_blocks Fs'
  have inv : z⁻¹ = g := by rw [z,one_div,inv_inv]
  have M := by_length T T' (fun L ↦ (marked L).length) (fun R ↦ (marked R).length)
    (fun l L R ↦ unmarkedWeight (concatenation Fs) L * unmarkedWeight (concatenation Fs') R *
      ∏ s ∈ Icc 1 l, I₂ (markedForest (concatenation Fs) L s)
        (markedForest (concatenation Fs') R (l+1-s)))
  have P := by_length S S' (fun cs ↦ (allBlocks Fs cs).length)
    (fun cs ↦ (allBlocks Fs' cs).length)
    (fun l cs cs' ↦ allR Fs cs * allR Fs' cs' * ∏ s ∈ Icc 1 l,
      pairBlocks (nthBlock (allBlocks Fs cs) s) (nthBlock (allBlocks Fs' cs') (l+1-s)))
  have cutT (l : ℕ) : pieceTrails Fs l = T.filter (fun L ↦ (marked L).length = l) := by
    ext L
    rw [pieceTrails,mem_filter,mem_markedTrails,mem_filter,mem]
    exact and_right_comm
  have cutT' (l : ℕ) : pieceTrails Fs' l = T'.filter (fun L ↦ (marked L).length = l) := by
    ext L
    rw [pieceTrails,mem_filter,mem_markedTrails,mem_filter,mem']
    exact and_right_comm
  have cutS : (finite_cuts Fs).toFinset = S := by
    ext cs
    rw [Set.Finite.mem_toFinset,cuts]
    rfl
  have cutS' : (finite_cuts Fs').toFinset = S' := by
    ext cs
    rw [Set.Finite.mem_toFinset,cuts']
    rfl
  have M' : HasSum (pieceMarks Fs Fs') _ :=
    Eq.mp (congrArg (HasSum · _) (funext fun l ↦ by rw [pieceMarks,cutT,cutT'])) M
  have P' : HasSum (pieceSum Fs Fs') _ :=
    Eq.mp (congrArg (HasSum · _) (funext fun l ↦ by rw [pieceSum,cutS,cutS'])) P
  have trails : Jump.visits z g₀ Fs.reverse (fun xs ↦ Jump.visits z g₀ Fs'.reverse
      (Jump.align z g₀ xs)) = g / g₀ * ∑' l, pieceMarks Fs Fs' l := by
    rw [M'.tsum_eq,sum,mul_sum]
    refine sum_congr rfl fun L _ ↦ ?_
    rw [sum',mul_sum,mul_sum]
    refine sum_congr rfl fun R _ ↦ ?_
    rw [align_marks]
    split_ifs <;> ring
  have blocks : Jump.parts z g₀ Fs.reverse (fun xs ↦ Jump.parts z g₀ Fs'.reverse
      (Jump.zipped (paired z g₀) (g / g₀) xs)) = g / g₀ * ∑' l, pieceSum Fs Fs' l := by
    rw [P'.tsum_eq,parts,mul_sum]
    refine sum_congr rfl fun cs hcs ↦ ?_
    rw [parts',mul_sum,mul_sum]
    refine sum_congr rfl fun cs' hcs' ↦ ?_
    rw [along_blocks (all_valid Fs cs ((cuts cs).mp hcs)) (all_valid Fs' cs' ((cuts' cs').mp hcs'))]
    split_ifs <;> ring
  have same : Jump.visits z g₀ Fs.reverse (fun xs ↦ Jump.visits z g₀ Fs'.reverse
      (Jump.align z g₀ xs)) = Jump.parts z g₀ Fs.reverse (fun xs ↦ Jump.parts z g₀ Fs'.reverse
        (Jump.zipped (paired z g₀) (g / g₀) xs)) := by
    have v (l : List Forest) (Φ : List Code → ℝ) := Jump.visits_parts Bind.root_ok l Φ
    have d (l : List Forest) (xs : List Code) (Φ : List Code → List Code → ℝ) :=
      Jump.dec_parts Bind.root_ok l xs Φ
    have r := Jump.reduce_marks Bind.root_ok
    simp only [den_value,rate_z,inv] at v d r
    rw [v]
    refine congrArg (Jump.parts z g₀ Fs.reverse) (funext fun xs ↦ ?_)
    simp only [v]
    rw [d Fs'.reverse xs (fun u ys ↦ Jump.decorate z g₀ ys (Jump.align z g₀ u))]
    exact congrArg (Jump.parts z g₀ Fs'.reverse) (funext fun ys ↦ r xs ys)
  have pos := Jump.positive Bind.root_ok
  rw [den_value,rate_z] at pos
  have gpos : 0 < g := by
    rw [← inv]
    exact inv_pos.mpr pos.1
  have ne : g / g₀ ≠ 0 := (div_pos gpos pos.2).ne'
  have le := Jump.visits_joint Bind.root_ok Fs.reverse Fs'.reverse
  rw [den_value,rate_z,combine_eq,combine_eq,← J₂_eq] at le
  refine ⟨M'.summable,P'.summable,?_,?_⟩
  · exact mul_left_cancel₀ ne (trails.symm.trans (same.trans blocks))
  · rw [← blocks,← same]
    exact le

/-- info: 'PaperLower.closed_piece' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_piece
/-- info: 'PaperLower.J₂_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms J₂_pieces

end
end PaperLower
