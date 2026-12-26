import Growth1324.Upper.Check.Walks.AbsoluteBound
import Growth1324.Upper.Check.Walks.SitePayments

namespace PayBranch
open Sharded GlobalCheck PayTab Assembly BoundaryParts RowSource

variable (x : Input) (T : TreeCache x) (D : Tier x.data.n) (M : Mat)

def dots (l : Fin D.m) (i : Fin x.data.n) (r : Fin 8) : ℤ × ℤ :=
  ∑ j : Fin D.k,
    let f := signed x T i (D.pick j)
    let z := rounded D M (finProdFinEquiv (l,finProdFinEquiv (r,j)))
    (f*z.1,f*z.2)

def upper (i : Fin x.data.n) (r : Fin 8) : ℤ := ∑ j, signed x T i j * D.c r j

theorem dots_eq : dots x T D M = Hoist.dots D (cache x T).values (matrix D M) := by
  funext l i r
  simp only [dots,Hoist.dots,signed_eq,matrix,get_vec]

theorem upper_eq : upper x T D = Hoist.upper D (cache x T).values := by
  funext i r
  simp only [upper,Hoist.upper,signed_eq]

def treeSite (i : Fin x.data.n) :=
  atSite x (treeBook x T) (Scan.B x.data.e (ExactGap.bias x.data.q)) i

theorem at_eq (i : Fin x.data.n) :
    treeSite x T i = atSite x (Hoist.cachedBook x (cache x T))
      (Scan.B x.data.e (ExactGap.bias x.data.q)) i := by
  unfold treeSite
  rw [book_eq]

def once := headers x (cache x T)

variable (b : Bundle) (A : TreeCache (input b)) (t : Bool)

def slots :=
  let d := b.decks t
  let u := tier d
  via u (rankSlot u).symm (slot d (dots (input b) A u (A.mats t)) (2^d.w))

def rows :=
  let d := b.decks t
  let u := tier d
  PayAbsolute.onRow d (upper (input b) A u) (PayAbsolute.patternAbs u)

def check : (a : Job) → Fin (extent b t a) → Bool
  | .sources => testSource (b.decks t)
  | .points .slots => slots b A t
  | .points .rows => rows b A t

theorem check_eq (a : Job) : check b A t a = pred b (cache (input b) A) t a := by
  cases a with
  | sources => rfl
  | points f =>
    cases f with
    | slots =>
      let d := b.decks t
      let u := tier d
      exact congrArg (fun f : Fin d.m → Fin b.n → Fin 8 → ℤ × ℤ =>
        via u (rankSlot u).symm (slot d f (2^d.w))) (dots_eq (input b) A u (A.mats t))
    | rows =>
      let d := b.decks t
      let u := tier d
      exact (PayAbsolute.onRow_eq d (upper (input b) A u)).trans
        (congrArg (fun f : Fin b.n → Fin 8 → ℤ => onBudget d f (pattern u))
          (upper_eq (input b) A u))

def run (a : Job) := window (check b A t a)

theorem run_eq (a : Job) (j : ℕ) :
    run b A t a j = RowSource.run b (cache (input b) A) t a j := by
  rw [run,check_eq,RowSource.run_eq]

def Full (a : Job) : Prop :=
  ∀ j : Fin (BoundaryParts.count (extent b t a)), run b A t a j.val = true

theorem full_iff (a : Job) : Full b A t a ↔ RowSource.Full b (cache (input b) A) t a := by
  unfold Full
  simp only [run_eq]
  exact ⟨fun h j => ⟨h j⟩,fun h j => (h j).checked⟩

structure Tiers (b : Bundle) (A : TreeCache (input b)) (d : ContourParts.Directory)
    (cap : ℕ) : Prop where
  header : once (input b) A = true
  windows : ∀ t a, Full b A t a
  chains : ∀ t, TierWalk.Chain (input b) t d.size cap 0 (TierWalk.startStack (input b) t)

variable {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
/-- The header, full job windows and both walk chains are equivalent to the row-source receipts for this cache. -/
theorem tiers_iff : Tiers b A d cap ↔ RowSource.Receipts b (cache (input b) A) d cap :=
  ⟨fun h => ⟨h.header,fun t a => (full_iff _ _ _ _).mp
    (h.windows t a),h.chains⟩,
   fun h => ⟨h.once,fun t a => (full_iff _ _ _ _).mpr
    (h.windows t a),h.walks⟩⟩

open StanleyWilf Filter Topology
/-- For positive window capacity, the listed contour, cache, tier, payment and completion checks imply `Bound 12` and a limit at most `11999/1000`. -/
theorem endpoint (C : PayShare.Columns)
    (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Ready (input b) A) (tiers : Tiers b A d cap)
    (pay : PaySite.Paid (input b) A C) (seed : Sharded.Complete (input b) PayShard.starts 6)
    (keys : Sharded.Complete (input b) key 128) (masks : Sharded.Complete (input b) mask 96)
    (blocks : Sharded.Complete (input b) block 96) (copies : Sharded.Complete (input b) dest 96)
    (tags : Sharded.Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) :=
  PayShare.endpoint C b (cache (input b) A) (table (input b) A) r pos
    (receipts (input b) A h) ((tiers_iff b A).mp tiers)
    ((PaySite.paid_iff (input b) A C).mp pay) seed keys masks blocks copies tags

end PayBranch
