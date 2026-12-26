module
prelude
public import Growth1324.Upper.Keys.Masks.RowStore

@[expose] public section
namespace Graph.Binding

def finish (u : Nat) : Int := -(u : Int)
def jump (b s : Nat) : Int := ↑(1 + 8*b + s : Nat)

def code (d : Tables) : Next → Int
  | .done l => finish l
  | .go t s => jump (Bv d (rank t)) s

def Backed (d : Tables) : Next → Prop
  | .done l => l ≤ 6918
  | .go t s => Valid t ∧ HasBlock d (rank t) ∧ s < 8

/-- Only a terminal window needs the full tag. -/
def predict (i : Nat) (w : Win) (xs : List Nat) (r : Fin 8) : Option Int :=
  if w.width = 0 then some (finish (unrank i).label)
  else xs[w.off r]?.map fun b => jump b (w.entr r)

def compareAt (row : List Int) (r : Fin 8) (expected : Option Int) :=
  match row[r.val]?, expected with
  | some z, some v => decide (-6918 ≤ z ∧ z ≤ 3138784 ∧ z = v)
  | _, _ => false

def choices (i : Nat) (w : Win) (xs : List Nat) (row : List Int) :=
  (List.finRange 8).all fun r => compareAt row r (predict i w xs r)

def keyOK (d : Tables) (i : Nat) : Bool :=
  match fetchBlock d i with
  | none => false
  | some b =>
    let w := win i
    match fetchRow d b, fetchWindow d w with
    | some row, some xs => choices i w xs row
    | _, _ => false

variable {d : Tables} {k : Key} {i b c s u : Nat} {xs : List Nat}
  {row : List Int} {r : Fin 8} {z : Int}

theorem terminal_code : finish 0 = 0 ∧ finish 1 = -1 ∧
    (∀ l m, finish l = finish m ↔ l = m) ∧
    ∀ l a v, finish l < jump a v := by
  unfold finish jump
  exact ⟨rfl,rfl,fun _ _ => by omega,fun _ _ _ => by omega⟩

theorem jump_inj (hs : s < 8) (hu : u < 8) :
    jump b s = jump c u ↔ b = c ∧ s = u := by
  unfold jump
  omega

theorem predict_spec (hk : Valid k) (h : fetchWindow d (win (rank k)) = some xs)
    (q : Fin 8) :
    predict (rank k) (win (rank k)) xs q = some (code d (stop k q.val)) ∧
    (∀ {t s}, stop k q.val = .go t s → Valid t ∧ HasBlock d (rank t) ∧ s < 8) := by
  have read (v : Key) (a : Nat) (he : stop k q.val = .go v a) :
      xs[(win (rank k)).off q]? = some (Bv d (rank v)) ∧ HasBlock d (rank v) := by
    have hp := (next_window hk he).1
    have lt : (win (rank k)).off q < (win (rank k)).width := by
      unfold Win.off
      omega
    rw [(next_rank hk he).1]
    exact (window_spec h).2.2.2 _ lt
  constructor
  · unfold predict
    cases he : stop k q.val with
    | done l =>
      have hl := ((terminal hk q).mp he).1
      rw [ite_eq_left (show (win (rank k)).width = 0 by rw [finish_window hk he]),
        unrank_rank hk,code,hl]
    | go v a =>
      have hp := (next_window hk he).1
      rw [ite_eq_right (Nat.ne_of_gt hp),(read v a he).1,code,(next_rank hk he).2]
      rfl
  · intro t s he
    have hv := next_valid hk q he
    exact ⟨hv.1,(read t s he).2,hv.2.1⟩

theorem compare_spec (h : compareAt row r (some z) = true) :
    row[r.val]? = some z ∧ -6918 ≤ z ∧ z ≤ 3138784 := by
  unfold compareAt at h
  cases e : row[r.val]? with
  | none => rw [e] at h; contradiction
  | some v =>
    rw [e] at h
    obtain ⟨l,u,eq⟩ := of_decide_eq_true h
    subst v
    exact ⟨rfl,l,u⟩

theorem choices_spec (hk : Valid k) (hw : fetchWindow d (win (rank k)) = some xs)
    (hc : choices (rank k) (win (rank k)) xs row = true) (q : Fin 8) :
    let dest := stop k q.val
    row[q.val]? = some (code d dest) ∧ Backed d dest ∧
      -6918 ≤ code d dest ∧ code d dest ≤ 3138784 := by
  have chk := List.all_eq_true.mp hc q (List.mem_finRange q)
  have pred := (predict_spec hk hw q).1
  rw [pred] at chk
  obtain ⟨read,l,u⟩ := compare_spec chk
  refine ⟨read,?_,l,u⟩
  cases he : stop k q.val with
  | done v =>
    rw [he,code,finish] at l
    change v ≤ 6918
    omega
  | go v a => exact (predict_spec hk hw q).2 he

theorem key_reads (h : keyOK d i = true) :
    HasBlock d i ∧ ∃ row xs, d.rows (Bv d i) = some row ∧ row.length = 8 ∧
      fetchWindow d (win i) = some xs ∧ choices i (win i) xs row = true := by
  unfold keyOK at h
  split at h <;> try contradiction
  next b hb =>
    obtain ⟨ok,eq⟩ := block_spec hb
    dsimp only at h
    split at h <;> try contradiction
    next row ys hr hw =>
      obtain ⟨_,e,size⟩ := row_spec hr
      rw [eq]
      exact ⟨ok,row,ys,e,size,hw,h⟩

theorem keyOK_sound (hk : Valid k) (h : keyOK d (rank k) = true) :
    HasBlock d (rank k) ∧ ∃ row, d.rows (Bv d (rank k)) = some row ∧ row.length = 8 ∧
      ∀ q : Fin 8, let dest := stop k q.val
        row[q.val]? = some (code d dest) ∧ Backed d dest ∧
          -6918 ≤ code d dest ∧ code d dest ≤ 3138784 := by
  obtain ⟨hb,ys,ws,e,size,hw,hc⟩ := key_reads h
  exact ⟨hb,ys,e,size,choices_spec hk hw hc⟩

theorem keyOK_spec (hk : Valid k) (h : keyOK d (rank k) = true) (q : Fin 8) :
    Tv d (Bv d (rank k)) q = some (code d (stop k q.val)) := by
  obtain ⟨_,ys,e,_,good⟩ := keyOK_sound hk h
  rw [Tv,e]
  exact (good q).1

end Graph.Binding
