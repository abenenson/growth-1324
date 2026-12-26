module
prelude
public import Growth1324.Upper.Keys.Masks.Choices

@[expose] public section
namespace Graph.Binding

def check (d : Tables) := allShards (keyOK d)

/-- Semantic specification with raw, present entries. No rank windows or shards. -/
def Conforms (d : Tables) : Prop :=
  ∀ k, Valid k → HasBlock d (rank k) ∧
    ∃ row, d.rows (Bv d (rank k)) = some row ∧ row.length = 8 ∧
      ∀ r : Fin 8, let dest := stop k r.val
        row[r.val]? = some (code d dest) ∧ Backed d dest ∧
          -6918 ≤ code d dest ∧ code d dest ≤ 3138784

variable {d : Tables} {k t : Key} {w : Word} {a n l b s : Nat}

theorem of_shards (h : ∀ j, j < 128 → checkRange (keyOK d) 12 (lo j) (len j) = true) :
    check d = true := by
  exact join_shards fun j hj => Bool.and_eq_true_iff.mpr ⟨decide_eq_true hj,h j hj⟩

theorem checked_rank (h : check d = true) (hk : Valid k) : keyOK d (rank k) = true := by
  exact allShards_iff.mp h _ (rank_lt hk)

theorem global_sound (h : check d = true) : Conforms d := by
  exact fun _ hk => keyOK_sound hk (checked_rank h hk)

theorem binding (h : check d = true) (hk : Valid k) (r : Fin 8) :
    Tv d (Bv d (rank k)) r = some (code d (stop k r.val)) := by
  exact keyOK_spec hk (checked_rank h hk) r

theorem from_root (h : check d = true) (hw : rootKey w = some k) :
    HasBlock d (rank k) ∧ ∀ r : Fin 8,
      Tv d (Bv d (rank k)) r = some (code d (stop k r.val)) := by
  exact ⟨(global_sound h k (root_valid hw)).1,binding h (root_valid hw)⟩

theorem consistent (h : check d = true) (hk : Valid k) (ht : Valid t)
    (same : Bv d (rank k) = Bv d (rank t)) (r : Fin 8) :
    code d (stop k r.val) = code d (stop t r.val) := by
  have e := binding h hk r
  rw [same,binding h ht r] at e
  exact (Option.some.inj e).symm

theorem finish_iff (h : check d = true) (hk : Valid k) (r : Fin 8) :
    Tv d (Bv d (rank k)) r = some (finish l) ↔ stop k r.val = .done l := by
  rw [binding h hk r,Option.some.injEq]
  cases e : stop k r.val with
  | done u => rw [code,terminal_code.2.2.1,Next.done.injEq]
  | go t v =>
    exact iff_of_false (Ne.symm (Int.ne_of_lt (terminal_code.2.2.2 _ _ _))) (by simp)

/-- The reserve bound is essential. An extra eight aliases the next block. -/
theorem jump_iff (h : check d = true) (hk : Valid k) (r : Fin 8) (hs : s < 8) :
    Tv d (Bv d (rank k)) r = some (jump b s) ↔
      ∃ t, stop k r.val = .go t s ∧ Valid t ∧ d.blocks (rank t) = some b ∧
        b < 392348 ∧ size t + 1 = size k := by
  rw [binding h hk r,Option.some.injEq]
  constructor
  · intro eq
    cases he : stop k r.val with
    | done l =>
      rw [he,code] at eq
      exact False.elim (Int.ne_of_lt (terminal_code.2.2.2 _ _ _) eq)
    | go t v =>
      obtain ⟨ht,hv,_⟩ := next_valid hk r he
      rw [he,code,jump_inj hv hs] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨_,mem,lt⟩ := (global_sound h t ht).1
      exact ⟨t,rfl,ht,mem,lt,next_size hk r he⟩
  · rintro ⟨t,e,_,hb,_⟩
    rw [e,code,Bv,hb]
    rfl

theorem all_blocks (good : Conforms d) (ha : a < 520198) : HasBlock d a := by
  obtain ⟨hk,eq⟩ := rank_unrank ha
  have ok := (good _ hk).1
  rw [eq] at ok
  exact ok

theorem span_exists (good : Conforms d) (ha : a+n ≤ 520198) :
    ∃ xs, readSpan d a n = some xs := by
  induction n generalizing a with
  | zero => exact ⟨[],rfl⟩
  | succ n ih =>
    obtain ⟨hi,e,lt⟩ := all_blocks good (a := a) (by omega)
    obtain ⟨ys,hy⟩ := ih (a := a+1) (by omega)
    refine ⟨Bv d a :: ys,?_⟩
    simp only [readSpan,fetchBlock,hi,e,lt,hy,ite_true]

theorem complete (good : Conforms d) : check d = true := by
  apply allShards_iff.mpr
  intro i hi
  obtain ⟨hk,eq⟩ := rank_unrank hi
  let k := unrank i
  change rank k = i at eq
  change Valid k at hk
  rw [← eq]
  obtain ⟨⟨hr,hb,lt⟩,row,he,size,ok⟩ := good k hk
  have src : fetchBlock d (rank k) = some (Bv d (rank k)) := by
    simp only [fetchBlock,hr,hb,lt,ite_true]
  have dest : fetchRow d (Bv d (rank k)) = some row := by
    simp only [fetchRow,lt,he,size,ite_true]
  obtain ⟨xs,hxs⟩ := span_exists good (window_range hk)
  have hw : fetchWindow d (win (rank k)) = some xs := by
    rw [fetchWindow,ite_eq_left ⟨window_width hk,window_range hk⟩,hxs]
  simp only [keyOK,src,dest,hw,choices,List.all_eq_true]
  intro r _
  obtain ⟨e,_,l,u⟩ := ok r
  unfold compareAt
  rw [(predict_spec hk hw r).1,e]
  exact decide_eq_true ⟨l,u,rfl⟩
/-- The full key check passes exactly when `Conforms d` holds for the supplied tables. -/
theorem check_iff : check d = true ↔ Conforms d := by
  exact ⟨global_sound,complete⟩

end Graph.Binding
