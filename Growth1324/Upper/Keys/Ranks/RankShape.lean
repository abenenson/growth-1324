module
prelude
public import Growth1324.Upper.Keys.Ranks.Rank

@[expose] public section
namespace Graph
open Forest

/-- Only zero versus nonzero matters for the local grammar. -/
def shape (k : Key) : Key := ⟨kind k.label,k.active,k.saved⟩

/-- Recover the local operands directly. A marked class uses digit one
without looking up the lexicographic tag or decoding its word. -/
def operands (a : Nat) :=
  if a < units then fromClass 0 9 a else
    let p := splitAt groupWidth 10 (a-units)
    fromClass 1 (10-p.1) (p.2 % span 1 (10-p.1))

theorem kind_idem (l : Nat) : kind (kind l) = kind l := by
  by_cases h : l = 0 <;> simp [kind,h]

theorem shape_rebuild (l fuel t a : Nat) :
    rebuild (kind l) fuel t a = rebuild l fuel t a := by
  have restore_eq (p : Forest) : restore (kind l) p = restore l p := by
    by_cases h : l = 0 <;> simp [kind,restore,h]
  induction fuel generalizing t a with
  | zero => rfl
  | succ fuel ih =>
    cases t with
    | zero => rfl
    | succ s => simp only [rebuild,kind_idem,restore_eq,ih]

theorem shape_class (l limit a : Nat) :
    shape (fromClass l limit a) = fromClass (kind l) limit a := by
  simp only [fromClass,shape,kind_idem,shape_rebuild]

theorem shape_unrank (a : Nat) : operands a = shape (unrank a) := by
  unfold operands unrank
  split
  · rw [shape_class]; rfl
  · simp only [decodeGroup,shape_class,kind_tag]

theorem shape_local (l : Nat) (x : Forest) (st : Stack) :
    localRank (kind l) x st = localRank l x st := by
  induction st generalizing x with
  | nil =>
    by_cases h : l = 0 <;> simp [localRank,bare,kind,h]
  | cons fr st ih =>
    obtain ⟨y,r⟩ := fr
    simp only [localRank,kind_idem,ih,weight,size]

theorem shape_within (k : Key) : within (shape k) = within k := by
  simp only [within,shape,kind_idem,shape_local,weight,size]

/-- Replacing the nearest reserve zero by `r` adds `r` to the within-class index. -/
theorem low_digit (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    within ⟨l,x,(y,r)::st⟩ = within ⟨l,x,(y,0)::st⟩ + r := by
  simp only [within,frame_weight,localRank,Nat.add_zero,Nat.add_assoc]

theorem rank_digit (l : Nat) (x y : Forest) (st : Stack) (r : Nat) :
    rank ⟨l,x,(y,r)::st⟩ = rank ⟨l,x,(y,0)::st⟩ + r := by
  rw [rank,rank,low_digit,Nat.add_assoc]

structure Win where
  base : Nat
  width : Nat
  entry : Option Nat
deriving DecidableEq

def Win.off (w : Win) (r : Fin 8) := min (w.width-1) r.val

def Win.entr (w : Win) (r : Fin 8) :=
  match w.entry with
  | none => 0
  | some b => min 7 (b + r.val)

def layout (start : Nat) : Window → Win
  | .finish _ => ⟨0,0,none⟩
  | .fixed t => ⟨start + within t,1,none⟩
  | .entry t s => ⟨start + within t,1,some s⟩
  | .digit l x y st s => ⟨start + within ⟨l,x,(y,s)::st⟩,8-s,none⟩

def win (a : Nat) :=
  let k := operands a
  layout (a - within k) (window k)

theorem layout_shape (start : Nat) (k : Key) :
    layout start (window (shape k)) = layout start (window k) := by
  have eq (l : Nat) (x : Forest) (st : Stack) :
      within ⟨kind l,x,st⟩ = within ⟨l,x,st⟩ := shape_within ⟨l,x,st⟩
  rcases k with ⟨l,f,st⟩
  cases f with
  | z => rfl
  | n x y =>
    cases y with
    | n a b => cases x <;> simp only [shape,window,layout,eq]
    | z =>
      cases st with
      | nil => cases x <;> simp only [shape,window,layout,eq]
      | cons fr st => cases fr; cases x <;> simp only [shape,window,layout,eq]

theorem win_rank {k : Key} (h : Valid k) :
    win (rank k) = layout (offset k.label) (window k) := by
  simp only [win,shape_unrank,unrank_rank h,shape_within,layout_shape]
  rw [rank,Nat.add_sub_cancel]

end Graph
