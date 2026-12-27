import Tests.Paper.SecondHalfDefinitions
import Growth1324.Lower.Finite.Jumps.ShiftedJump

/-! # Trails and marks, Section 4.2

The roots of a joining cell that move in at least one neighbour give a trail in F and a trail in F',
with marks. The main theorem says that the two trails, their marked jumps and the kinds of the marks
determine the two intervals of each of these roots, and that every such choice occurs. The gaps of a
forest with n vertices are 0,1,…,n. All lists of roots are in the order of F, unless stated otherwise. -/
namespace PaperLower
open Domino Domino.Motif Domino.Checker.Direct.Cuts
noncomputable section

/-! ### Closed intervals and trails -/

/-- An interval [i,j] of gaps, with `lo` = i and `hi` = j. -/
@[ext] structure GapInterval where
  lo : ℕ
  hi : ℕ

/-- [i,j] is closed in F if i ≤ j and j-i ≤ |E_j|, Section 4.2, "Closed intervals". -/
def Closed (F : Forest) (I : GapInterval) : Prop :=
  I.lo ≤ I.hi ∧ I.hi ≤ nodes F ∧ I.hi - I.lo ≤ nodes (gapForest F I.hi)

/-- Closed intervals [i₁,j₁],[i₂,j₂],… with j_s ≤ i_{s+1}, as for the roots of S from left to
right, Section 4.2, "Roots that do not move". -/
def InOrder (F : Forest) (l : List GapInterval) : Prop :=
  (∀ I ∈ l, Closed F I) ∧ l.IsChain (fun I J ↦ I.hi ≤ J.lo)

/-- A trail in F: closed intervals with j_s ≤ i_{s+1} and 0 < j₁ < j₂ < …, Section 4.2, "Trails and
marks". Its members are the jumps. -/
def Trail (F : Forest) (l : List GapInterval) : Prop :=
  InOrder F l ∧ (0 :: l.map GapInterval.hi).IsChain (· < ·)

/-- For each root, whether its gap is larger than that of the root before it. The first root is
compared with the gap g, which is 0 on the page. -/
def moves : ℕ → List GapInterval → List Bool
  | _, [] => []
  | g, I :: l => decide (g < I.hi) :: moves I.hi l

/-! ### The remaining roots and their word -/

/-- The remaining roots in the order of F, each with its interval in F and its interval in F'. -/
abbrev Placement := List (GapInterval × GapInterval)

/-- For each root, whether it moves in F. -/
def movesLeft (w : Placement) : List Bool := moves 0 (w.map Prod.fst)

/-- For each root, whether it moves in F'. There the roots occur in the opposite order. -/
def movesRight (w : Placement) : List Bool := (moves 0 (w.map Prod.snd).reverse).reverse

/-- The intervals are in order on both sides and each root moves in F or in F'. -/
def Remaining (F F' : Forest) (w : Placement) : Prop :=
  InOrder F (w.map Prod.fst) ∧ InOrder F' (w.map Prod.snd).reverse ∧
  ∀ m ∈ (movesLeft w).zip (movesRight w), m.1 = true ∨ m.2 = true

/-- 𝖠 for a move in F alone, 𝖡 for a move in F' alone, 𝖢 for a move in both. -/
inductive Letter
  | A
  | B
  | C

/-- The letter of a root that moves in F or in F'. -/
def letter : Bool × Bool → Letter
  | (true, true) => .C
  | (true, false) => .A
  | (false, _) => .B

/-- The word of the remaining roots in the order of F. -/
def word (w : Placement) : List Letter := ((movesLeft w).zip (movesRight w)).map letter

/-! ### Marks -/

/-- A mark lies on a letter 𝖢 or on an adjacent pair 𝖡𝖠. -/
inductive Kind
  | C
  | BA

/-- A trail in F and a trail in F', each in its own order and with a flag at each jump that says
whether it is marked, and the kinds of the marks in the order of F. -/
structure Marked where
  left : List (GapInterval × Bool)
  right : List (GapInterval × Bool)
  kinds : List Kind

/-- The marked jumps of a trail. -/
def marked (l : List (GapInterval × Bool)) : List GapInterval := (l.filter Prod.snd).map Prod.fst

/-- Two trails with l marked jumps each and l kinds. -/
def Matched (F F' : Forest) (d : Marked) : Prop :=
  Trail F (d.left.map Prod.fst) ∧ Trail F' (d.right.map Prod.fst) ∧
  (marked d.left).length = d.kinds.length ∧ (marked d.right).length = d.kinds.length

/-- Read the word. Each 𝖢 and each adjacent pair 𝖡𝖠 gives one mark. For 𝖢 these are the two jumps
of this root, for 𝖡𝖠 the jump of the second root in F and that of the first one in F'. Here the
jumps of F' are still in the order of F. -/
def readMarks : List (Letter × GapInterval × GapInterval) → Marked
  | [] => ⟨[], [], []⟩
  | (.C, I, J) :: w =>
    ⟨(I, true) :: (readMarks w).left, (J, true) :: (readMarks w).right, .C :: (readMarks w).kinds⟩
  | (.B, _, J) :: (.A, I, _) :: w =>
    ⟨(I, true) :: (readMarks w).left, (J, true) :: (readMarks w).right, .BA :: (readMarks w).kinds⟩
  | (.A, I, _) :: w => ⟨(I, false) :: (readMarks w).left, (readMarks w).right, (readMarks w).kinds⟩
  | (.B, _, J) :: w => ⟨(readMarks w).left, (J, false) :: (readMarks w).right, (readMarks w).kinds⟩

/-- The two trails of the remaining roots, their marks and the kinds of the marks. The jumps of F'
are now in the order of F'. -/
def record (w : Placement) : Marked :=
  let d := readMarks ((word w).zip w)
  ⟨d.left, d.right.reverse, d.kinds⟩

/-- For each mark in the order of F its jump in F and its jump in F'. -/
def markPairs : List (Letter × GapInterval × GapInterval) → List (GapInterval × GapInterval)
  | [] => []
  | (.C, I, J) :: w => (I, J) :: markPairs w
  | (.B, _, J) :: (.A, I, _) :: w => (I, J) :: markPairs w
  | (.A, _, _) :: w => markPairs w
  | (.B, _, _) :: w => markPairs w

/-! ### The intervals of the library -/

/-- |E_j| is the width of the gap j in the code of F. -/
theorem width_gap (F : Forest) {j : ℕ} (hj : j ≤ nodes F) :
    Checker.Direct.width (Context.code F) j = nodes (gapForest F j) := by
  have lt : j < (Context.gaps F ++ [F]).length := by
    rw [List.length_append,Context.gap_length]
    exact Nat.lt_succ_of_le hj
  have e := List.getElem?_eq_getElem lt
  rw [Context.gap_width e,gapForest,List.getD_eq_getElem?_getD,e]
  rfl

/-- The closed intervals [i,j] with j > 0 are the jumps of the library. -/
theorem closed_iff (F : Forest) (I : GapInterval) :
    (Closed F I ∧ 0 < I.hi) ↔ (⟨I.hi,I.lo⟩ : Jump.Index) ∈ Jump.jumps (Context.code F) := by
  rw [Jump.mem_iff,Context.code_length]
  change _ ↔ 0 < I.hi ∧ I.hi ≤ nodes F ∧
    I.hi - Checker.Direct.width (Context.code F) I.hi ≤ I.lo ∧ I.lo ≤ I.hi
  constructor
  · rintro ⟨⟨a,b,c⟩,d⟩
    rw [width_gap F b]
    exact ⟨d,b,by omega,a⟩
  · rintro ⟨d,b,c,a⟩
    rw [width_gap F b] at c
    exact ⟨⟨a,b,by omega⟩,d⟩

/-! ### The same conditions root by root -/

/-- The gap of the root before the first one in the order of F', or 0. -/
def topGap : List GapInterval → ℕ
  | [] => 0
  | J :: _ => J.hi

private theorem no_head {α : Type} {a : α} (h : a ∈ ([] : List α).head?) : False := by
  simp at h

private theorem no_mem {α : Type} {a : α} (h : a ∈ ([] : List α)) : False :=
  List.not_mem_nil h

private theorem top_le {l : List GapInterval} {n : ℕ} :
    (∀ K ∈ l.head?, K.hi ≤ n) ↔ topGap l ≤ n := by
  cases l with
  | nil => exact ⟨fun _ ↦ Nat.zero_le _,fun _ _ h ↦ (no_head h).elim⟩
  | cons K l =>
    refine ⟨fun h ↦ h K rfl,fun h J e ↦ ?_⟩
    obtain rfl : K = J := Option.some.inj e
    exact h

/-- A trail in F, root by root from the first jump, where all jumps begin at gap g or later. -/
def LeftTrail (F : Forest) : ℕ → List GapInterval → Prop
  | _, [] => True
  | g, I :: l => Closed F I ∧ g ≤ I.lo ∧ g < I.hi ∧ LeftTrail F I.hi l

/-- A trail in F, listed from the last jump to the first. -/
def RightTrail (F : Forest) : List GapInterval → Prop
  | [] => True
  | J :: l => Closed F J ∧ topGap l ≤ J.lo ∧ topGap l < J.hi ∧ RightTrail F l

private def Rest (F F' : Forest) : ℕ → Placement → Prop
  | _, [] => True
  | g, (I, J) :: w => Closed F I ∧ Closed F' J ∧ g ≤ I.lo ∧ topGap (w.map Prod.snd) ≤ J.lo ∧
      (g < I.hi ∨ topGap (w.map Prod.snd) < J.hi) ∧ Rest F F' I.hi w

variable {F F' : Forest}

private theorem left_iff (g : ℕ) (l : List GapInterval) :
    ((∀ I ∈ l, Closed F I) ∧ (∀ I ∈ l.head?, g ≤ I.lo) ∧
      l.IsChain (fun I J ↦ I.hi ≤ J.lo) ∧ (g :: l.map GapInterval.hi).IsChain (· < ·)) ↔
    LeftTrail F g l := by
  induction l generalizing g with
  | nil =>
    exact ⟨fun _ ↦ trivial,fun _ ↦
      ⟨fun _ h ↦ (no_mem h).elim,fun _ h ↦ (no_head h).elim,.nil,.singleton _⟩⟩
  | cons I l ih =>
    constructor
    · rintro ⟨c,h,o,s⟩
      have s' : (g :: I.hi :: l.map GapInterval.hi).IsChain (· < ·) := s
      have o' := List.isChain_cons.mp o
      have t := List.isChain_cons_cons.mp s'
      exact ⟨c I List.mem_cons_self,h I rfl,t.1,(ih I.hi).mp
        ⟨fun K hK ↦ c K (List.mem_cons_of_mem _ hK),o'.1,o'.2,t.2⟩⟩
    · rintro ⟨c,h,s,r⟩
      obtain ⟨c',h',o',s'⟩ := (ih I.hi).mpr r
      have t : (g :: I.hi :: l.map GapInterval.hi).IsChain (· < ·) :=
        List.isChain_cons_cons.mpr ⟨s,s'⟩
      refine ⟨fun K hK ↦ ?_,fun K hK ↦ ?_,List.isChain_cons.mpr ⟨h',o'⟩,t⟩
      · rcases List.mem_cons.mp hK with rfl|hK
        · exact c
        · exact c' K hK
      · obtain rfl : I = K := Option.some.inj hK
        exact h

private theorem right_iff (l : List GapInterval) :
    ((∀ J ∈ l, Closed F J) ∧ l.IsChain (fun J K ↦ K.hi ≤ J.lo) ∧
      (l.map GapInterval.hi ++ [0]).IsChain (fun a b ↦ b < a)) ↔ RightTrail F l := by
  induction l with
  | nil => exact ⟨fun _ ↦ trivial,fun _ ↦ ⟨fun _ h ↦ (no_mem h).elim,.nil,.singleton _⟩⟩
  | cons J l ih =>
    have e : (l.map GapInterval.hi ++ [0]).head? = some (topGap l) := by cases l <;> rfl
    constructor
    · rintro ⟨c,o,s⟩
      have s' : (J.hi :: (l.map GapInterval.hi ++ [0])).IsChain (fun a b ↦ b < a) := s
      have o' := List.isChain_cons.mp o
      have t := List.isChain_cons.mp s'
      exact ⟨c J List.mem_cons_self,top_le.mp o'.1,t.1 _ e,ih.mp
        ⟨fun K hK ↦ c K (List.mem_cons_of_mem _ hK),o'.2,t.2⟩⟩
    · rintro ⟨c,h,s,r⟩
      obtain ⟨c',o',s'⟩ := ih.mpr r
      have t : (J.hi :: (l.map GapInterval.hi ++ [0])).IsChain (fun a b ↦ b < a) := by
        refine List.isChain_cons.mpr ⟨fun y hy ↦ ?_,s'⟩
        rw [e] at hy
        obtain rfl : topGap l = y := Option.some.inj hy
        exact s
      refine ⟨fun K hK ↦ ?_,List.isChain_cons.mpr ⟨top_le.mpr h,o'⟩,t⟩
      rcases List.mem_cons.mp hK with rfl|hK
      · exact c
      · exact c' K hK

theorem trail_left (l : List GapInterval) : Trail F l ↔ LeftTrail F 0 l := by
  rw [← left_iff]
  constructor
  · rintro ⟨⟨c,o⟩,s⟩
    exact ⟨c,fun _ _ ↦ Nat.zero_le _,o,s⟩
  · rintro ⟨c,_,o,s⟩
    exact ⟨⟨c,o⟩,s⟩

theorem trail_right (l : List GapInterval) : Trail F l.reverse ↔ RightTrail F l := by
  have e : 0 :: l.reverse.map GapInterval.hi = (l.map GapInterval.hi ++ [0]).reverse := by simp
  rw [← right_iff]
  constructor
  · rintro ⟨⟨c,o⟩,s⟩
    rw [e] at s
    exact ⟨fun J hJ ↦ c J (List.mem_reverse.mpr hJ),List.isChain_reverse.mp o,
      List.isChain_reverse.mp s⟩
  · rintro ⟨c,o,s⟩
    refine ⟨⟨fun J hJ ↦ c J (List.mem_reverse.mp hJ),List.isChain_reverse.mpr o⟩,?_⟩
    rw [e]
    exact List.isChain_reverse.mpr s

/-! ### Moves in the opposite order -/

private def final : ℕ → List GapInterval → ℕ
  | g, [] => g
  | _, I :: l => final I.hi l

private theorem final_append (g : ℕ) (l : List GapInterval) (J : GapInterval) :
    final g (l ++ [J]) = J.hi := by
  induction l generalizing g with
  | nil => rfl
  | cons I l ih => exact ih I.hi

private theorem final_reverse (l : List GapInterval) : final 0 l.reverse = topGap l := by
  cases l with
  | nil => rfl
  | cons J l => rw [List.reverse_cons,final_append]; rfl

private theorem moves_append (g : ℕ) (l : List GapInterval) (J : GapInterval) :
    moves g (l ++ [J]) = moves g l ++ [decide (final g l < J.hi)] := by
  induction l generalizing g with
  | nil => rfl
  | cons I l ih => exact congrArg (decide (g < I.hi) :: ·) (ih I.hi)

private theorem movesRight_cons (I J : GapInterval) (w : Placement) :
    movesRight ((I,J) :: w) = decide (topGap (w.map Prod.snd) < J.hi) :: movesRight w := by
  unfold movesRight
  rw [List.map_cons,List.reverse_cons,moves_append,final_reverse,List.reverse_append]
  rfl

private theorem rest_iff (g : ℕ) (w : Placement) :
    ((∀ p ∈ w, Closed F p.1 ∧ Closed F' p.2) ∧ (∀ p ∈ w.head?, g ≤ p.1.lo) ∧
      (w.map Prod.fst).IsChain (fun I J ↦ I.hi ≤ J.lo) ∧
      (w.map Prod.snd).IsChain (fun J K ↦ K.hi ≤ J.lo) ∧
      ∀ m ∈ (moves g (w.map Prod.fst)).zip (movesRight w), m.1 = true ∨ m.2 = true) ↔
    Rest F F' g w := by
  induction w generalizing g with
  | nil =>
    exact ⟨fun _ ↦ trivial,fun _ ↦
      ⟨fun _ h ↦ (no_mem h).elim,fun _ h ↦ (no_head h).elim,.nil,.nil,
        fun _ h ↦ (no_mem h).elim⟩⟩
  | cons p w ih =>
    obtain ⟨I,J⟩ := p
    have z : (moves g (((I,J) :: w).map Prod.fst)).zip (movesRight ((I,J) :: w)) =
        (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)) ::
          (moves I.hi (w.map Prod.fst)).zip (movesRight w) := by
      rw [movesRight_cons]
      rfl
    rw [z]
    constructor
    · rintro ⟨c,h,o,o',m⟩
      have a := List.isChain_cons.mp
        (show (I :: w.map Prod.fst).IsChain (fun I J ↦ I.hi ≤ J.lo) from o)
      have b := List.isChain_cons.mp
        (show (J :: w.map Prod.snd).IsChain (fun J K ↦ K.hi ≤ J.lo) from o')
      have k := c (I,J) List.mem_cons_self
      refine ⟨k.1,k.2,h (I,J) rfl,top_le.mp b.1,?_,(ih I.hi).mp
        ⟨fun p hp ↦ c p (List.mem_cons_of_mem _ hp),fun p hp ↦ a.1 p.1 ?_,a.2,b.2,
          fun m' hm ↦ m m' (List.mem_cons_of_mem _ hm)⟩⟩
      · simpa using m _ List.mem_cons_self
      · rw [List.head?_map,show w.head? = some p from hp]
        rfl
    · rintro ⟨c,c',h,h',t,r⟩
      obtain ⟨k,l,o,o',m⟩ := (ih I.hi).mpr r
      refine ⟨fun p hp ↦ ?_,fun p hp ↦ ?_,List.isChain_cons.mpr ⟨fun y hy ↦ ?_,o⟩,
        List.isChain_cons.mpr ⟨top_le.mpr h',o'⟩,fun m' hm ↦ ?_⟩
      · rcases List.mem_cons.mp hp with rfl|hp
        · exact ⟨c,c'⟩
        · exact k p hp
      · obtain rfl : (I,J) = p := Option.some.inj hp
        exact h
      · rw [List.head?_map] at hy
        obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp hy
        exact l p hp
      · rcases List.mem_cons.mp hm with rfl|hm
        · simpa using t
        · exact m m' hm

private theorem remaining_iff (w : Placement) : Remaining F F' w ↔ Rest F F' 0 w := by
  rw [← rest_iff]
  constructor
  · rintro ⟨⟨c,o⟩,⟨c',o'⟩,m⟩
    exact ⟨fun p hp ↦ ⟨c _ (List.mem_map_of_mem hp),
      c' _ (List.mem_reverse.mpr (List.mem_map_of_mem hp))⟩,
      fun _ _ ↦ Nat.zero_le _,o,List.isChain_reverse.mp o',m⟩
  · rintro ⟨c,_,o,o',m⟩
    refine ⟨⟨fun I hI ↦ ?_,o⟩,⟨fun J hJ ↦ ?_,List.isChain_reverse.mpr o'⟩,m⟩
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hI
      exact (c p hp).1
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hJ)
      exact (c p hp).2

/-! ### Reading one root more

A letter 𝖡 in front of an unmarked jump of F makes the pair 𝖡𝖠. -/

private def put : Letter → GapInterval → GapInterval → Marked → Marked
  | .A, I, _, d => ⟨(I,false) :: d.left,d.right,d.kinds⟩
  | .C, I, J, d => ⟨(I,true) :: d.left,(J,true) :: d.right,.C :: d.kinds⟩
  | .B, _, J, ⟨(I,false) :: L,R,K⟩ => ⟨(I,true) :: L,(J,true) :: R,.BA :: K⟩
  | .B, _, J, ⟨L,R,K⟩ => ⟨L,(J,false) :: R,K⟩

/-- Whether the first jump of F is unmarked. -/
private def openLeft : Marked → Bool
  | ⟨(_,false) :: _,_,_⟩ => true
  | _ => false

private theorem put_open (I J : GapInterval) {d : Marked} (h : openLeft d = false) :
    put .B I J d = ⟨d.left,(J,false) :: d.right,d.kinds⟩ := by
  rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩
  · rfl
  · cases (h : true = false)
  · rfl

private theorem open_put (I J : GapInterval) (d : Marked) : openLeft (put .B I J d) = false := by
  rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩ <;> rfl

private theorem read_cons (v : List (Letter × GapInterval × GapInterval)) (x : Letter)
    (I J : GapInterval) : readMarks ((x,I,J) :: v) = put x I J (readMarks v) := by
  induction v generalizing x I J with
  | nil => cases x <;> rfl
  | cons p v ih =>
    obtain ⟨y,I',J'⟩ := p
    cases x with
    | A => rfl
    | C => rfl
    | B =>
      cases y with
      | A => rfl
      | C => rfl
      | B =>
        have h : openLeft (readMarks ((.B,I',J') :: v)) = false := by rw [ih]; exact open_put _ _ _
        rw [put_open I J h]
        rfl

/-- The marks of a list of roots, starting from the gap g of F. -/
private def marksFrom : ℕ → Placement → Marked
  | _, [] => ⟨[],[],[]⟩
  | g, (I,J) :: w =>
    put (letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi))) I J (marksFrom I.hi w)

private theorem read_word (g : ℕ) (w : Placement) :
    readMarks ((((moves g (w.map Prod.fst)).zip (movesRight w)).map letter).zip w) =
      marksFrom g w := by
  induction w generalizing g with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨I,J⟩ := p
    rw [movesRight_cons]
    change readMarks ((letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)),I,J) ::
      (((moves I.hi (w.map Prod.fst)).zip (movesRight w)).map letter).zip w) = _
    rw [read_cons,ih]
    rfl

private def turnRight (d : Marked) : Marked := ⟨d.left,d.right.reverse,d.kinds⟩

private theorem turn_turn (d : Marked) : turnRight (turnRight d) = d := by
  rcases d with ⟨L,R,K⟩
  exact congrArg (fun R ↦ (⟨L,R,K⟩ : Marked)) (List.reverse_reverse R)

private theorem record_eq (w : Placement) : record w = turnRight (marksFrom 0 w) :=
  congrArg turnRight (read_word 0 w)

private theorem letter_A {a b c d : ℕ} (h : a < b) (k : ¬ c < d) :
    letter (decide (a < b),decide (c < d)) = .A := by
  rw [decide_eq_true h,decide_eq_false k]; rfl

private theorem letter_B {a b c d : ℕ} (h : ¬ a < b) :
    letter (decide (a < b),decide (c < d)) = .B := by
  rw [decide_eq_false h]; rfl

private theorem letter_C {a b c d : ℕ} (h : a < b) (k : c < d) :
    letter (decide (a < b),decide (c < d)) = .C := by
  rw [decide_eq_true h,decide_eq_true k]; rfl

private theorem right_put {x : Letter} (h : x ≠ .A) (I J : GapInterval) (d : Marked) :
    (put x I J d).right.map Prod.fst = J :: d.right.map Prod.fst := by
  cases x with
  | A => exact absurd rfl h
  | B => rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩ <;> rfl
  | C => rfl

private theorem left_put {x : Letter} (h : x ≠ .B) (I J : GapInterval) (d : Marked) :
    (put x I J d).left.map Prod.fst = I :: d.left.map Prod.fst := by
  cases x with
  | A => rfl
  | B => exact absurd rfl h
  | C => rfl

/-- The first jump of the trail in F' belongs to the first remaining root. -/
private theorem top_marks (g : ℕ) (w : Placement) (h : Rest F F' g w) :
    topGap ((marksFrom g w).right.map Prod.fst) = topGap (w.map Prod.snd) := by
  induction w generalizing g with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨I,J⟩ := p
    obtain ⟨_,c,_,lo,m,r⟩ := h
    change topGap ((put (letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi))) I J
      (marksFrom I.hi w)).right.map Prod.fst) = J.hi
    by_cases b : topGap (w.map Prod.snd) < J.hi
    · have n : letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)) ≠ .A := by
        by_cases a : g < I.hi
        · rw [letter_C a b]; exact nofun
        · rw [letter_B a]; exact nofun
      rw [right_put n]
      rfl
    · rw [letter_A (m.resolve_right b) b]
      have := c.1
      exact (ih I.hi r).trans (by omega)

/-! ### The two directions -/

private def Good (F F' : Forest) (g : ℕ) (d : Marked) : Prop :=
  LeftTrail F g (d.left.map Prod.fst) ∧ RightTrail F' (d.right.map Prod.fst) ∧
  (marked d.left).length = d.kinds.length ∧ (marked d.right).length = d.kinds.length

private theorem good_marks (g : ℕ) (w : Placement) (h : Rest F F' g w) :
    Good F F' g (marksFrom g w) := by
  induction w generalizing g with
  | nil => exact ⟨trivial,trivial,rfl,rfl⟩
  | cons p w ih =>
    obtain ⟨I,J⟩ := p
    obtain ⟨c,c',lo,lo',m,r⟩ := h
    have t := top_marks I.hi w r
    have k := ih I.hi r
    change Good F F' g (put (letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi))) I J
      (marksFrom I.hi w))
    rw [← t] at lo' m ⊢
    generalize marksFrom I.hi w = d at lo' m k ⊢
    obtain ⟨l,s,u,v⟩ := k
    by_cases a : g < I.hi
    · by_cases b : topGap (d.right.map Prod.fst) < J.hi
      · rw [letter_C a b]
        exact ⟨⟨c,lo,a,l⟩,⟨c',lo',b,s⟩,congrArg (· + 1) u,congrArg (· + 1) v⟩
      · rw [letter_A a b]
        exact ⟨⟨c,lo,a,l⟩,s,u,v⟩
    · have b := m.resolve_left a
      have e : I.hi = g := by have := c.1; omega
      rw [letter_B a]
      rw [e] at l
      rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩
      · exact ⟨l,⟨c',lo',b,s⟩,u,v⟩
      · exact ⟨l,⟨c',lo',b,s⟩,congrArg (· + 1) u,congrArg (· + 1) v⟩
      · exact ⟨l,⟨c',lo',b,s⟩,u,v⟩

private def firstLetter : Marked → Option Letter
  | ⟨(_,false) :: _,_,_⟩ => some .A
  | ⟨_,(_,false) :: _,_⟩ => some .B
  | ⟨_,(_,true) :: _,.C :: _⟩ => some .C
  | ⟨_,(_,true) :: _,.BA :: _⟩ => some .B
  | _ => none

private theorem first_put (x : Letter) (I J : GapInterval) (d : Marked) :
    firstLetter (put x I J d) = some x := by
  cases x with
  | A => rfl
  | B => rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩ <;> rfl
  | C => rfl

private def undo : Letter → Marked → Marked
  | .A, d => ⟨d.left.tail,d.right,d.kinds⟩
  | .C, d => ⟨d.left.tail,d.right.tail,d.kinds.tail⟩
  | .B, ⟨(I,true) :: L,(_,true) :: R,_ :: K⟩ => ⟨(I,false) :: L,R,K⟩
  | .B, d => ⟨d.left,d.right.tail,d.kinds⟩

private theorem undo_put (x : Letter) (I J : GapInterval) (d : Marked) :
    undo x (put x I J d) = d := by
  cases x with
  | A => rfl
  | B => rcases d with ⟨_|⟨⟨K,_|_⟩,L⟩,R,S⟩ <;> rfl
  | C => rfl

/-- A root that does not move has the gap of the root before it. -/
private theorem still {g : ℕ} {I : GapInterval} (a : g ≤ I.lo) (b : I.lo ≤ I.hi)
    (c : ¬ g < I.hi) : I = ⟨g,g⟩ :=
  GapInterval.ext (show I.lo = g by omega) (show I.hi = g by omega)

private theorem marks_inj (g : ℕ) (w v : Placement) (hw : Rest F F' g w) (hv : Rest F F' g v)
    (h : marksFrom g w = marksFrom g v) : w = v := by
  induction w generalizing g v with
  | nil =>
    cases v with
    | nil => rfl
    | cons p v =>
      obtain ⟨I,J⟩ := p
      have e : (none : Option Letter) = some _ :=
        (congrArg firstLetter h).trans (first_put _ I J _)
      cases e
  | cons p w ih =>
    obtain ⟨I,J⟩ := p
    cases v with
    | nil =>
      have e : (none : Option Letter) = some _ :=
        (congrArg firstLetter h.symm).trans (first_put _ I J _)
      cases e
    | cons q v =>
      obtain ⟨I',J'⟩ := q
      obtain ⟨c,k,lo,lo',_,r⟩ := hw
      obtain ⟨c₂,k₂,lo₂,lo₂',_,r₂⟩ := hv
      have h' : put (letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi))) I J
          (marksFrom I.hi w) =
        put (letter (decide (g < I'.hi),decide (topGap (v.map Prod.snd) < J'.hi))) I' J'
          (marksFrom I'.hi v) := h
      have same : letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)) =
          letter (decide (g < I'.hi),decide (topGap (v.map Prod.snd) < J'.hi)) :=
        Option.some.inj ((first_put _ I J _).symm.trans
          ((congrArg firstLetter h').trans (first_put _ I' J' _)))
      rw [← same] at h'
      have d : marksFrom I.hi w = marksFrom I'.hi v :=
        (undo_put _ I J _).symm.trans ((congrArg (undo _) h').trans (undo_put _ I' J' _))
      have eI : I = I' := by
        by_cases a : g < I.hi
        · have n : letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)) ≠ .B := by
            by_cases b : topGap (w.map Prod.snd) < J.hi
            · rw [letter_C a b]; exact nofun
            · rw [letter_A a b]; exact nofun
          have e := congrArg (fun d : Marked ↦ d.left.map Prod.fst) h'
          exact (List.cons.inj ((left_put n I J _).symm.trans
            (e.trans (left_put n I' J' _)))).1
        · have a' : ¬ g < I'.hi := by
            intro a'
            rw [letter_B a] at same
            by_cases b : topGap (v.map Prod.snd) < J'.hi
            · rw [letter_C a' b] at same; cases same
            · rw [letter_A a' b] at same; cases same
          exact (still lo c.1 a).trans (still lo₂ c₂.1 a').symm
      subst eI
      have eW : w = v := ih I.hi v r r₂ d
      subst eW
      have eJ : J = J' := by
        by_cases n : letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < J.hi)) = .A
        · have b {K : GapInterval}
              (e : letter (decide (g < I.hi),decide (topGap (w.map Prod.snd) < K.hi)) = .A) :
              ¬ topGap (w.map Prod.snd) < K.hi := by
            intro b
            by_cases a : g < I.hi
            · rw [letter_C a b] at e; cases e
            · rw [letter_B a] at e; cases e
          exact (still lo' k.1 (b n)).trans (still lo₂' k₂.1 (b (same.symm.trans n))).symm
        · have e := congrArg (fun d : Marked ↦ d.right.map Prod.fst) h'
          exact (List.cons.inj ((right_put n I J _).symm.trans
            (e.trans (right_put n I J' _)))).1
      rw [eJ]

private theorem closed_point {g : ℕ} (h : g ≤ nodes F) : Closed F ⟨g,g⟩ :=
  ⟨le_rfl,h,(Nat.sub_self g).trans_le (Nat.zero_le _)⟩

private theorem top_gap {l : List GapInterval} (h : RightTrail F l) : topGap l ≤ nodes F := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons J l => exact h.1.2.1

private theorem build {g : ℕ} {x : Letter} {I J : GapInterval} {w : Placement} {d : Marked}
    (r : Rest F F' I.hi w) (e : marksFrom I.hi w = d) (c : Closed F I) (c' : Closed F' J)
    (lo : g ≤ I.lo) (lo' : topGap (d.right.map Prod.fst) ≤ J.lo)
    (m : g < I.hi ∨ topGap (d.right.map Prod.fst) < J.hi)
    (hx : letter (decide (g < I.hi),decide (topGap (d.right.map Prod.fst) < J.hi)) = x) :
    ∃ v, Rest F F' g v ∧ marksFrom g v = put x I J d := by
  subst e
  subst hx
  have t := top_marks I.hi w r
  rw [t] at lo' m ⊢
  exact ⟨(I,J) :: w,⟨c,c',lo,lo',m,r⟩,rfl⟩

private theorem marks_surj (n : ℕ) (g : ℕ) (L R : List (GapInterval × Bool)) (K : List Kind)
    (size : L.length + R.length < n) (hg : g ≤ nodes F) (h : Good F F' g ⟨L,R,K⟩) :
    ∃ w, Rest F F' g w ∧ marksFrom g w = ⟨L,R,K⟩ := by
  induction n generalizing g L R K with
  | zero => exact absurd size (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨l,s,u,v⟩ := h
    rcases L with _|⟨⟨I,_|_⟩,L⟩
    · rcases R with _|⟨⟨J,_|_⟩,R⟩
      · obtain rfl : K = [] := List.length_eq_zero_iff.mp u.symm
        exact ⟨[],trivial,rfl⟩
      · obtain ⟨c,lo,b,s'⟩ := s
        obtain ⟨w,r,e⟩ := ih g [] R K (by simp only [List.length_cons] at size; omega) hg
          ⟨l,s',u,v⟩
        exact build (x := .B) (I := ⟨g,g⟩) (J := J) r e (closed_point hg) c le_rfl lo (.inr b)
          (letter_B (lt_irrefl g))
      · exact absurd (v.trans u.symm) (Nat.succ_ne_zero _)
    · obtain ⟨c,lo,a,l'⟩ := l
      obtain ⟨w,r,e⟩ := ih I.hi L R K (by simp only [List.length_cons] at size; omega) c.2.1
        ⟨l',s,u,v⟩
      exact build (x := .A) (I := I) (J := ⟨topGap (R.map Prod.fst),topGap (R.map Prod.fst)⟩) r e c
        (closed_point (top_gap s)) lo le_rfl (.inl a) (letter_A a (lt_irrefl _))
    · rcases R with _|⟨⟨J,_|_⟩,R⟩
      · exact absurd (u.trans v.symm) (Nat.succ_ne_zero _)
      · obtain ⟨c,lo,b,s'⟩ := s
        obtain ⟨w,r,e⟩ := ih g ((I,true) :: L) R K
          (by simp only [List.length_cons] at size ⊢; omega) hg ⟨l,s',u,v⟩
        exact build (x := .B) (I := ⟨g,g⟩) (J := J) r e (closed_point hg) c le_rfl lo (.inr b)
          (letter_B (lt_irrefl g))
      · obtain ⟨c',lo',b,s'⟩ := s
        rcases K with _|⟨_|_,K⟩
        · exact absurd u (Nat.succ_ne_zero _)
        · obtain ⟨c,lo,a,l'⟩ := l
          obtain ⟨w,r,e⟩ := ih I.hi L R K (by simp only [List.length_cons] at size; omega) c.2.1
            ⟨l',s',Nat.succ.inj u,Nat.succ.inj v⟩
          exact build (x := .C) (I := I) (J := J) r e c c' lo lo' (.inl a) (letter_C a b)
        · obtain ⟨w,r,e⟩ := ih g ((I,false) :: L) R K
            (by simp only [List.length_cons] at size ⊢; omega) hg
            ⟨l,s',Nat.succ.inj u,Nat.succ.inj v⟩
          exact build (x := .B) (I := ⟨g,g⟩) (J := J) r e (closed_point hg) c' le_rfl lo'
            (.inr b) (letter_B (lt_irrefl g))

private theorem matched_iff (d : Marked) : Matched F F' (turnRight d) ↔ Good F F' 0 d := by
  have e : (marked d.right.reverse).length = (marked d.right).length := by
    rw [marked,List.filter_reverse,List.map_reverse,List.length_reverse]
    rfl
  change (Trail F (d.left.map Prod.fst) ∧ Trail F' (d.right.reverse.map Prod.fst) ∧
    (marked d.left).length = d.kinds.length ∧
    (marked d.right.reverse).length = d.kinds.length) ↔ _
  rw [List.map_reverse,trail_left,trail_right,e]
  exact Iff.rfl

/-! ### The statements of the page -/

/-- **The two trails, their marked jumps and the kinds of the marks determine the two intervals of
each remaining root**, and every choice of two trails with l marked jumps each and of l kinds
occurs, Section 4.2, "Trails and marks". -/
theorem trails_determine_roots (F F' : Forest) :
    Set.BijOn record {w | Remaining F F' w} {d | Matched F F' d} := by
  refine ⟨fun w hw ↦ ?_,fun w hw v hv e ↦ ?_,fun d hd ↦ ?_⟩
  · change Matched F F' (record w)
    rw [record_eq,matched_iff]
    exact good_marks 0 w ((remaining_iff w).mp hw)
  · rw [record_eq,record_eq] at e
    have e' := congrArg turnRight e
    rw [turn_turn,turn_turn] at e'
    exact marks_inj 0 w v ((remaining_iff w).mp hw) ((remaining_iff v).mp hv) e'
  · have h : Good F F' 0 (turnRight d) := by
      rw [← matched_iff,turn_turn]
      exact hd
    obtain ⟨w,r,e⟩ := marks_surj _ 0 (turnRight d).left (turnRight d).right
      (turnRight d).kinds (Nat.lt_succ_self _) (Nat.zero_le _) h
    refine ⟨w,(remaining_iff w).mpr r,?_⟩
    rw [record_eq,e]
    exact turn_turn d

private theorem pairs_read : ∀ v : List (Letter × GapInterval × GapInterval),
    marked (readMarks v).left = (markPairs v).map Prod.fst ∧
      marked (readMarks v).right = (markPairs v).map Prod.snd
  | [] => ⟨rfl,rfl⟩
  | (.C,I,J) :: v =>
    ⟨congrArg (I :: ·) (pairs_read v).1,congrArg (J :: ·) (pairs_read v).2⟩
  | (.A,_,_) :: v => pairs_read v
  | [(.B,_,_)] => ⟨rfl,rfl⟩
  | (.B,_,J) :: (.A,I,_) :: v =>
    ⟨congrArg (I :: ·) (pairs_read v).1,congrArg (J :: ·) (pairs_read v).2⟩
  | (.B,_,_) :: (.B,I,J) :: v => pairs_read ((.B,I,J) :: v)
  | (.B,_,_) :: (.C,I,J) :: v => pairs_read ((.C,I,J) :: v)

/-- **The s-th marked jump of F belongs to the (l+1-s)-th marked jump of F'.** Here l is the number
of marks, and `markPairs` lists the two jumps of each mark in the order of F. The positions in the
statement are counted from 0, so that s stands for s+1 and l-1-s for l+1-(s+1). -/
theorem marks_in_opposite_order (w : Placement) :
    let m := markPairs ((word w).zip w)
    (marked (record w).left).length = m.length ∧ (marked (record w).right).length = m.length ∧
    ∀ s < m.length, (marked (record w).left)[s]? = m[s]?.map Prod.fst ∧
      (marked (record w).right)[m.length-1-s]? = m[s]?.map Prod.snd := by
  intro m
  obtain ⟨a,b⟩ := pairs_read ((word w).zip w)
  have a' : marked (record w).left = m.map Prod.fst := a
  have b' : marked (record w).right = (m.map Prod.snd).reverse := by
    change marked (readMarks ((word w).zip w)).right.reverse = _
    rw [marked,List.filter_reverse,List.map_reverse]
    exact congrArg List.reverse b
  rw [a',b',List.length_reverse,List.length_map,List.length_map]
  refine ⟨rfl,rfl,fun s hs ↦ ⟨List.getElem?_map,?_⟩⟩
  have i : m.length - 1 - s < (m.map Prod.snd).length := by
    rw [List.length_map]
    omega
  rw [List.getElem?_reverse i,List.length_map,List.getElem?_map,
    show m.length - 1 - (m.length - 1 - s) = s by omega]

/-- info: 'PaperLower.closed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closed_iff
/-- info: 'PaperLower.trails_determine_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms trails_determine_roots
/-- info: 'PaperLower.marks_in_opposite_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms marks_in_opposite_order

end
end PaperLower
