import Growth1324.Upper.Check.Rows.Tables.BoundFromRows
import Tests.Upper.Rows.PointChecks
import Tests.Support.Shared.Refuses

namespace RowTests
open RowSource Folded.Order.Arithmetic SliceGuard Sharded Graph.Binding.Mask Packed

variable {m t j : ℕ}

/-- Offset one at shift one is consistent with two different modes. -/
def mixed : Word 1 :=
  ⟨4,2,#v[(-3,.nearest),(3,.up)],fun _ => (9,.down),2,45,34,17,17⟩

def flip : Word 1 := { mixed with cells := #v[(-3,.nearest),(3,.nearest)] }

theorem same_packs :
    check (view mixed) = true ∧ check (view flip) = true ∧
    mixed.input = flip.input ∧ mixed.offsets = flip.offsets ∧
    point (select (view mixed) 1) .up 3 = true ∧ point (select (view flip) 1) .up 3 = false ∧
    point (select (view mixed) 0) .nearest (-3) = true ∧
    point (select (view mixed) 2) .down 9 = false := by decide

theorem distinct_modes : view mixed ≠ view flip := by
  intro eq
  exact (by decide : Mode.up ≠ Mode.nearest) (congrArg (fun s : Source => s.modes 1) eq)

theorem ties :
    result (select (view mixed) 0) 1 = -1 ∧ result (select (view mixed) 1) 1 = 2 ∧
    rd 1 .nearest (-1) = 0 ∧ rd 1 .nearest (-3) = -1 ∧ rd 1 .up (-4) = -2 := by decide

def carry : Word 1 := { mixed with cells := #v[(13,.nearest),(2,.up)] }

theorem same_integer :
    carry.input = mixed.input ∧ carry.input = pack 4 2 (view carry).fields ∧
    check (view carry) = false := by decide

def overflow : Word 1 := { mixed with cells := #v[(-3,.nearest),(11,.up)], input := 173 }

theorem unseen_overflow :
    point (select (view overflow) 0) .nearest (-3) = true ∧
    fitsAll 4 2 (fun i => (view overflow).fields i + 4) = true ∧
    check (view overflow) = false ∧
    check (view (t := 1) { mixed with cells := #v[(-3,.nearest),(-5,.up)], input := -83 }) = false := by
  decide

theorem high_bits :
    check (view (t := 1) { mixed with input := 301 }) = false ∧
    check (view (t := 1) { mixed with offsets := 273 }) = false ∧
    check (view (t := 1) { mixed with mask := 273 }) = false ∧
    check (view (t := 1) { mixed with biasWord := 290 }) = false ∧
    check (view (t := 1) { mixed with stride := 1 }) = false ∧
    check (view (t := 1) { mixed with bias := 3 }) = false := by decide

def tail : Word 1 := { mixed with suffix := fun _ => (-9,.nearest) }

theorem suffix_matters :
    check (view tail) = true ∧ view tail ≠ view mixed := by
  refine ⟨by decide,fun eq => ?_⟩
  exact (by decide : (-9 : ℤ) ≠ 9) (congrArg (fun s : Source => s.fields 2) eq)

theorem zero_shift (w : Word 0) (l : ℕ) (x : ℤ)
    (h : check (view w) = true) (p : point (select (view w) l) .nearest x = true) :
    result (select (view w) l) 0 = x := by
  have r : readOK (select (view w) l) 0 x = true :=
    (nearest_iff ..).mpr ⟨(check_iff _).mp h,p⟩
  exact (read_ok r).trans (Packed.zero_shift ..)

theorem signed_net (a : Row m t) (p u : ℤ) (f : ℤ → Bool)
    (ok : rowCheck a = true) (pass : ceilPair t (budget a) p u f = true) :
    net (amount t (budget a)) (budget a).returned =
      rd t .up p - 1 - rd 30 .up (scaledToken u) := by
  have good := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2
  have h : Two t (budget a) := ⟨(check_iff _).mp good.1,(check_iff _).mp good.2⟩
  have okPair := (ceilPair_iff t (budget a) p u f).mpr ⟨h,pass⟩
  obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp okPair).1
  rw [net,amount,upward v,upward r]

theorem selected_twice (a : Row m t) (p q : Picks) (u v : ℤ)
    (sameLane : p.nearest = q.nearest)
    (left : point (closeAt a p) .nearest u = true)
    (right : point (closeAt a q) .nearest v = true) : u = v := by
  unfold point at left right
  have first : (view a.nearest).fields p.nearest = u := (of_decide_eq_true left).2.2
  rw [sameLane] at first
  exact first.symm.trans (of_decide_eq_true right).2.2

theorem wrong_sum (a : Row m t) (p : Picks) (l : Fin m) (w s : ℕ) (bad : p.sum ≠ l.val) :
    BoundaryParts.position m s w l.val (edgeAt a p).sumWord a.square ≠ true := by
  intro ok
  unfold BoundaryParts.position at ok
  exact bad (of_decide_eq_true ok).1

theorem wrong_mirror (a : Row m t) (p : Picks) (l : Fin m) (w s : ℕ)
    (bad : (view a.sum).fields (2*m-1-l.val) ≠ a.square.fields l.val) :
    BoundaryParts.position m s w l.val (edgeAt a p).sumWord a.square ≠ true := by
  intro ok
  unfold BoundaryParts.position at ok
  exact bad (of_decide_eq_true ok).2.2.2.2

theorem wrong_offset (a : Row m t) (s : ℕ) (p : BoundaryParts.Pattern)
    (bad : (a.square.offsets : ℤ) ≠ p.offsets) :
    BoundaryParts.whole s m p a.square ≠ true :=
  fun h => bad ((BoundaryParts.whole_iff ..).mp h).2.2

theorem wrong_high (a : Row m t) (s : ℕ) (p : BoundaryParts.Pattern)
    (bad : a.square.input ≠ pack s (2*m) (mirror m a.square.fields) + p.high * a.square.high) :
    BoundaryParts.whole s m p a.square ≠ true :=
  fun h => bad ((BoundaryParts.whole_iff ..).mp h).2.1

theorem no_swapping (a : Row m t) (p : Picks) (other : Word 60)
    (bad : view other ≠ view a.nearest) :
    quartet (select (view other) p.nearest) (edgeAt a p) ≠ sources a :=
  fun h => bad (congrArg Quartet.nearest h)

theorem typed_shift (a : Row m t) : ∃ w : Word 30, w = a.token := by
  refine ⟨?_,?_⟩
  refuses exact a.nearest
  refuses exact a.value
  refuses exact a.sum
  exact a.token
  rfl

theorem empty_slots (a : Row 0 t) : rowCheck a = true ↔ Two t (budget a) := by
  change (true && (check (view a.value) && check (view a.returned))) = true ↔ _
  rw [Bool.true_and,Bool.and_eq_true,check_iff,check_iff]
  rfl

theorem live_sum (a : Row m t) (hm : 0 < m) (bad : check (view a.sum) ≠ true) :
    rowCheck a ≠ true := by
  intro h
  rw [rowCheck,ite_eq_left hm] at h
  exact bad (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp h).1).2).2

variable {b b' : Bundle} {c c' : Hoist.Cache (input b)} {e : Hoist.Cache (input b')}
  {u : Bool} {a : Job} {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}

theorem no_ticket (done : extent b u a ≤ start j) : ¬ Ticket b c u a j :=
  fun h => done.not_gt ((ticket_iff b c u).mp h).1

theorem truncated (lo : start j < extent b u a) (hi : extent b u a < start (j+1)) :
    Ticket b c u a j ↔ ∀ i : Fin (extent b u a), start j ≤ i.val → pred b c u a i = true := by
  rw [ticket_iff]
  unfold start at *
  exact ⟨fun h i _ => h.2 i (by omega),fun h => ⟨lo,fun i _ => h i (by omega)⟩⟩

theorem exact_end (eq : extent b u a = start (j+1)) :
    width (extent b u a) j = 4096 ∧ ¬ Ticket b c u a (j+1) := by
  refine ⟨?_,no_ticket eq.le⟩
  unfold width start at *
  omega

theorem vacuous (empty : extent b u a = 0) :
    Full b c u a ∧ ∀ i, ¬ Ticket b c u a i := by
  refine ⟨fun i => ?_,fun _ => no_ticket (by omega)⟩
  have := BoundaryParts.live.mp i.isLt
  omega

theorem missing (i : Fin (extent b u a)) (bad : pred b c u a i ≠ true) :
    ¬ Full b c u a :=
  fun h => bad (runs_iff.mp ((full_iff b c u a).mp h) i)

theorem bad_last (i : Fin (b.n*8)) (last : i.val + 1 = b.n*8)
    (bad : rowCheck ((b.decks u).table.get i) ≠ true) :
    ¬ Ticket b c u .sources (BoundaryParts.count (b.n*8)-1) := by
  intro h
  have badIndex : i.val / 4096 = BoundaryParts.count (b.n*8)-1 := by
    unfold BoundaryParts.count
    omega
  exact bad (((ticket_iff b c u).mp h).2 i badIndex)

theorem typed_ticket (ok : Ticket b c u .sources j)
    (_other : Ticket b' e u .sources j) (_cache : Ticket b c' u .sources j)
    (_tier : Ticket b c (!u) .sources j) (_next : Ticket b c u .sources (j+1))
    (_points : Ticket b c u (.points .rows) j) : Ticket b c u .sources j := by
  refuses exact _other
  refuses exact _cache
  refuses exact _tier
  refuses exact _next
  refuses exact _points
  exact ok

theorem typed_points (ok : Ticket b c u (.points .slots) j)
    (_other : Ticket b' e u (.points .slots) j) (_cache : Ticket b c' u (.points .slots) j)
    (_tier : Ticket b c (!u) (.points .slots) j) (_next : Ticket b c u (.points .slots) (j+1))
    (_row : Ticket b c u (.points .rows) j) :
    Local (input b) c u .slots j := by
  apply (RowSource.local_iff b c u .slots j).mp
  refuses exact _other
  refuses exact _cache
  refuses exact _tier
  refuses exact _next
  refuses exact _row
  exact ok

theorem typed_sources (ok : Full b c u .sources) (_other : Full b' e u .sources)
    (_points : Full b c u (.points .rows)) (_opposite : Full b c (!u) .sources) :
    Valid ((input b).data.tiers u) := by
  refuses exact both b u
  refuses exact ok
  apply (source_iff b c u).mp
  refuses exact _other
  refuses exact _points
  refuses exact _opposite
  exact ok

theorem consumer (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts (input b) c) (once : BoundaryParts.headers (input b) c = true)
    (src : ∀ t, Full b c t .sources)
    (pts : ∀ t a, Full b c t (.points a))
    (walks : ∀ t, TierWalk.Chain (input b) t d.size cap 0 (TierWalk.startStack (input b) t))
    (pay : PayCheck.check b.e b.q b.d (GlobalCheck.payBook (input b).data) = true)
    (seed : Graph.Binding.Mask.seeds b.d b.p = true)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (rows : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    StanleyWilf.Bound 12 ∧ (∃ L : ℝ, Filter.Tendsto StanleyWilf.root Filter.atTop (nhds L) ∧
      (∀ m : ℕ, 0 < m → StanleyWilf.root m ≤ L) ∧ L ≤ 11999/1000) := by
  apply RowSource.endpoint b c r pos h _ pay seed keys masks rows copies tags
  have all (t : Bool) : ∀ a, Full b c t a
    | .sources => src t
    | .points a => pts t a
  refuses exact ⟨once,fun _ => all false,walks⟩
  refuses exact ⟨once,all,fun _ => walks true⟩
  refuses exact ⟨once,src,walks⟩
  refuses exact ⟨once,pts,walks⟩
  exact ⟨once,all,walks⟩

theorem no_slots (hm : (b.decks u).m = 0) :
    Full b c u (.points .slots) ∧ ∀ i, ¬ Ticket b c u (.points .slots) i := by
  apply vacuous
  change b.n*8*(b.decks u).m = 0
  rw [hm,Nat.mul_zero]

theorem no_rows (hn : b.n = 0) :
    Full b c u a ∧ ∀ i, ¬ Ticket b c u a i := by
  apply vacuous
  cases a with
  | sources => change b.n*8 = 0; rw [hn,Nat.zero_mul]
  | points f =>
    cases f with
    | slots =>
      change b.n*8*(b.decks u).m = 0
      rw [show b.n*8 = 0 by omega,Nat.zero_mul]
    | rows => change b.n*8 = 0; rw [hn,Nat.zero_mul]

theorem zero_word :
    let w : Word 1 := ⟨4,0,#v[],fun _ => (-3,.nearest),2,0,0,0,0⟩
    check (view w) = true ∧ point (select (view w) 0) .nearest (-3) = false := by
  decide

theorem typed_length (w : Word 1) (_long : Vector (ℤ × Mode) (w.count+1)) :
    ∃ v : Vector (ℤ × Mode) w.count, v = w.cells := by
  refine ⟨?_,?_⟩
  refuses exact _long
  exact w.cells
  rfl

end RowTests
