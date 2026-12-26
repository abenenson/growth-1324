module
prelude
public import Growth1324.Upper.Keys.Words.Graph

@[expose] public section
namespace Graph

/-- Reachability mentions only the independently specified roots and stop semantics. -/
inductive Reach (roots : List Key) : Key → Prop where
  | start {k} (hk : k ∈ roots) : Reach roots k
  | advance {k t s} (prev : Reach roots k) (r : Fin 8)
      (sem : stop k r.val = .go t s) : Reach roots t

/-- One occurrence of a transition, with the semantic and graph observations paired. -/
inductive Move (g : Bundle) (k : Key) (b : Nat) (r : Fin 8) : Prop where
  | finish (u : Nat) (sem : stop k r.val = .done u)
      (read : slotAt g b r.val = some (.terminal u))
  | link (t : Key) (s a : Nat) (sem : stop k r.val = .go t s)
      (small : s < 8) (down : a < b)
      (read : slotAt g b r.val = some (.jump (1 + 8*a + s)))
      (src : Source g t a)

def Next.label : Next → Nat
  | .done u => u
  | .go t _ => t.label

/-- Most recent visit first. Each pair records the incoming and chosen reserves. -/
abbrev History := List (Nat × Nat)
abbrev Choose := History → Nat → Fin 8
abbrev Result := Option (History × Nat)

/-- Independent semantics. There is no graph, dictionary or fuel-dependent policy here. -/
def follow (pick : Choose) : Nat → Key → Nat → History → Result
  | 0, _, _, _ => none
  | n+1, k, entry, past =>
    let r := (pick past entry).val
    let next := (entry,r)::past
    match stop k r with
    | .done u => some (next,u)
    | .go t s => follow pick n t s next

/-- Executable graph traversal. Inspect only the stored signatures, decoding
the actual address rather than consulting a key or the proof certificates. -/
def walk (g : Bundle) (pick : Choose) : Nat → Nat → Nat → History → Result
  | 0, _, _, _ => none
  | n+1, b, entry, past =>
    let r := (pick past entry).val
    let next := (entry,r)::past
    match slotAt g b r with
    | none => none
    | some (.terminal u) => some (next,u)
    | some (.jump v) => walk g pick n ((v-1)/8) ((v-1)%8) next

def Agrees (g : Bundle) (k : Key) (b : Nat) : Prop :=
  ∀ (pick : Choose) (entry : Nat) (past : History), ∃ trace : History,
    ∀ fuel : Nat, b < fuel →
      walk g pick fuel b entry past = some (trace,k.label) ∧
      follow pick fuel k entry past = some (trace,k.label)

variable {roots : List Key} {g : Bundle} {k : Key} {b : Nat}

theorem stop_label (k : Key) (r : Nat) : (stop k r).label = k.label := by
  unfold stop
  split
  · rfl
  · unfold resume
    split <;> rfl

theorem decode (a s : Nat) (hs : s < 8) :
    (1 + 8*a + s - 1) / 8 = a ∧ (1 + 8*a + s - 1) % 8 = s := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_comm (8*a) s,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hs, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  exact ⟨rfl,rfl⟩

theorem Closed.step (h : Closed roots g) (src : Source g k b) (r : Fin 8) :
    Move g k b r := by
  obtain ⟨x,hx,rfl,rfl⟩ := src
  obtain ⟨e,he,fit⟩ := (h.valid x hx).1.2.2.2 r.val r.isLt
  have read : slotAt g x.block r.val = some (mark e) := by
    simp [slotAt, h.ordered x hx, List.getElem?_map, he]
  cases e with
  | finish u => exact .finish u fit read
  | link t s a v =>
    obtain ⟨sem,hs,down,rfl⟩ := fit
    exact .link t s a sem hs down read (h.links x hx _ _ _ _ _ he)

theorem Closed.cover (h : Closed roots g) (hr : Reach roots k) :
    Source g k (g.dict (code k)) := by
  induction hr with
  | start hk => exact h.root_source hk
  | advance prev r sem ih =>
    cases h.step ih r with
    | finish u he _ => rw [he] at sem; contradiction
    | link t s a he _ _ _ src =>
      rw [he] at sem
      cases sem
      rw [h.source_block src]
      exact src

theorem Closed.terminates (h : Closed roots g) (src : Source g k b) :
    Agrees g k b := by
  induction b using Nat.strongRecOn generalizing k with
  | ind b ih =>
    intro pick entry past
    let r := pick past entry
    let next := (entry,r.val)::past
    have label := stop_label k r.val
    cases h.step src r with
    | finish u sem read =>
      rw [sem] at label
      change u = k.label at label
      refine ⟨next, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ n =>
        simp only [walk, follow, ← show r = pick past entry from rfl, read, sem, label]
        exact ⟨rfl,rfl⟩
    | link t s a sem small down read ht =>
      rw [sem] at label
      change t.label = k.label at label
      obtain ⟨tr,htr⟩ := ih a down ht pick s next
      obtain ⟨div,mod⟩ := decode a s small
      refine ⟨tr, ?_⟩
      intro fuel hf
      cases fuel with
      | zero => exact False.elim (Nat.not_lt_zero _ hf)
      | succ n =>
        have pair := htr n (Nat.lt_of_lt_of_le down (Nat.le_of_lt_succ hf))
        rw [label] at pair
        simp only [walk, follow, ← show r = pick past entry from rfl, read, sem, div, mod]
        exact pair

structure SoundGraph (roots : List Key) (g : Bundle) extends Closed roots g where
  share : ∀ x y, Live g x → Live g y → x.block = y.block →
    x.edges.map mark = y.edges.map mark
  total : ∀ b ms, signature g b = some ms →
    ms.length = 8 ∧ ∀ r : Fin 8, ∃ z, slotAt g b r.val = some z
  everySource : ∀ k b, Source g k b → (∀ r, Move g k b r) ∧ Agrees g k b
  reachable : ∀ k, Reach roots k →
    Source g k (g.dict (code k)) ∧ Agrees g k (g.dict (code k))

theorem assembly_sound (h : assemble roots g = true) : SoundGraph roots g := by
  have hc := close h
  refine ⟨hc, fun _ _ hx hy e => hc.shared hx hy e,
    fun _ _ hm => hc.complete hm,
    fun _ _ hs => ⟨hc.step hs, hc.terminates hs⟩, ?_⟩
  intro k hr
  exact ⟨hc.cover hr, hc.terminates (hc.cover hr)⟩

end Graph
