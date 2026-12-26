import Growth1324.Upper.Keys.Scan.Octets

/-! Common tables for the rank arithmetic used by the key check (`Graph.Binding.check`).

`operands` and `within` recompute Catalan numbers, layer sizes and prefix sums.
Here each comes from one table. The table functions equal the originals at every
argument, so replacing them changes no Boolean.

This file fixes the interface `Memo` and the index functions of the five tables.
The numerals and their field widths are `Grid` in `Growth1324.Upper.Keys.Scan.RankTables`. Eighteen
bits are too few, because field 216 of `wideF` does not fit in them. -/
namespace Graph.Binding.KeyPack
open Forest Word22
open Packed (digits)

structure Memo where
  cat : Nat → Nat
  conv : Nat → Nat → Nat
  wide : Nat → Nat → Nat → Nat
  lay : Nat → Nat → Nat
  grp : Nat → Nat

structure Memo.OK (M : Memo) : Prop where
  cat : M.cat = catalan
  conv : ∀ s i, M.conv s i = total (convolution catalan s) i
  wide : ∀ j s i, M.wide j s i = total (widths (layer j) s) i
  lay : ∀ j m, M.lay j m = total (layer j) m
  grp : ∀ m, M.grp m = total groupWidth m

/-- Search the prefix sums from the last candidate down, stopping at the first start at most `a`. -/
def splitBy (tot : Nat → Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0,0)
  | m+1, a => if a < tot m then splitBy tot m a else (m,a - tot m)

theorem splitBy_eq {tot w : Nat → Nat} (h : ∀ m, tot m = total w m) (m a : Nat) :
    splitBy tot m a = splitAt w m a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [splitBy,splitAt,h,ih]

variable (M : Memo)

def rankM : Forest → Nat
  | .z => 0
  | .n x y => M.conv (vertices x + vertices y) (vertices x) +
      (rankM x * M.cat (vertices y) + rankM y)

def growM : Nat → Nat → Nat → Forest
  | 0, _, _ | _+1, 0, _ => .z
  | fuel+1, s+1, a =>
    let p := splitBy (M.conv s) (s+1) a
    let j := s - p.1
    .n (growM fuel p.1 (p.2 / M.cat j)) (growM fuel j (p.2 % M.cat j))

def localM (l : Nat) : Forest → Stack → Nat
  | x, [] => rankM M (bare l x)
  | x, (y,r)::st =>
    let s := vertices x + weight ⟨l,y,st⟩
    M.cat (s+1-kind l) + (M.wide (kind l) s (vertices x - 1) +
      ((localM l y st * M.cat (vertices x) + rankM M x) * 8 + r))

def rebuildM (l : Nat) : Nat → Nat → Nat → Forest × Stack
  | 0, _, _ | _+1, 0, _ => (.z,[])
  | fuel+1, s+1, a =>
    let c := M.cat (s+1-kind l)
    if a < c then (restore l (growM M (s+1-kind l) (s+1-kind l) a),[]) else
      let p := splitBy (M.wide (kind l) s) s (a-c)
      let d := M.cat (p.1+1)
      let q := rebuildM l fuel (s-(p.1+1)) (p.2/8/d)
      (growM M (p.1+1) (p.1+1) (p.2/8%d),(q.1,p.2%8)::q.2)

def withinM (k : Key) : Nat :=
  M.lay (kind k.label) (weight k) + localM M k.label k.active k.saved

def classM (l limit a : Nat) : Key :=
  let p := splitBy (M.lay (kind l)) (limit+1) a
  let q := rebuildM M l p.1 p.1 p.2
  ⟨l,q.1,q.2⟩

def operandsM (a : Nat) : Key :=
  if a < M.lay 0 10 then classM M 0 9 a else
    let p := splitBy M.grp 10 (a - M.lay 0 10)
    classM M 1 (10-p.1) (p.2 % M.lay 1 (10-p.1+1))

variable {M}

theorem rankM_eq (h : M.OK) (f : Forest) : rankM M f = rankF f := by
  induction f with
  | z => rfl
  | n x y hx hy => rw [rankM,rankF,h.conv,h.cat,hx,hy]

theorem growM_eq (h : M.OK) (fuel s a : Nat) : growM M fuel s a = grow fuel s a := by
  induction fuel generalizing s a with
  | zero => rfl
  | succ fuel ih =>
    cases s with
    | zero => rfl
    | succ s => simp only [growM,grow,splitBy_eq (h.conv s),h.cat,ih]

theorem localM_eq (h : M.OK) (l : Nat) (x : Forest) (st : Stack) :
    localM M l x st = localRank l x st := by
  induction st generalizing x with
  | nil => exact rankM_eq h _
  | cons fr st ih =>
    obtain ⟨y,r⟩ := fr
    simp only [localM,localRank,h.cat,h.wide,rankM_eq h,ih]

theorem rebuildM_eq (h : M.OK) (l fuel t a : Nat) :
    rebuildM M l fuel t a = rebuild l fuel t a := by
  induction fuel generalizing t a with
  | zero => rfl
  | succ fuel ih =>
    cases t with
    | zero => rfl
    | succ s =>
      simp only [rebuildM,rebuild,unrankF,h.cat,splitBy_eq (h.wide (kind l) s),
        growM_eq h,ih]
/-- For a correct memo, the table calculation gives the original within-class index on every key. -/
theorem withinM_eq (h : M.OK) : withinM M = within := by
  funext k
  rw [withinM,within,h.lay,localM_eq h]
/-- For a correct memo, the table decoder agrees with `operands` on every input. -/
theorem operandsM_eq (h : M.OK) : operandsM M = operands := by
  have cls (l limit a : Nat) : classM M l limit a = fromClass l limit a := by
    simp only [classM,fromClass,splitBy_eq (h.lay (kind l)),rebuildM_eq h]
  have u : units = total (layer 0) 10 := rfl
  have w (d : Nat) : span 1 d = total (layer 1) (d+1) := rfl
  funext a
  simp only [operandsM,operands,cls,splitBy_eq h.grp,h.lay,u,w]

/-- The executable scan of one octet, with proved acceptance. -/
theorem octetM_iff {S : Store} {a : Nat} (h : M.OK) (ha : a < 520198) :
    octet (operandsM M) (withinM M) S a = true ↔
      Head a ∧ ∀ r, r < 8 → WordAt S (a+r) := by
  rw [operandsM_eq h,withinM_eq h]
  exact octet_iff ha

/-- The executable test of one bare rank. -/
theorem singleM_iff {S : Store} {i : Nat} (h : M.OK) (hi : i < 520198) :
    single (operandsM M) (withinM M) S i = true ↔ WordAt S i := by
  rw [operandsM_eq h,withinM_eq h]
  exact single_iff hi

/-! ### Packed block reads outside the key check

`tables S` decodes the address on every block read. The payment check (`PayCheck.check`) and the
seeds make such reads, so they get the same rank tables. -/

/-- The packed tables, with the address decoded through `M`. -/
def tablesM (M : Memo) (S : Store) : Tables :=
  ⟨fun i => some (tagAt S (operandsM M i).saved i),fun b => rowList (S.row b)⟩

theorem tablesM_eq (h : M.OK) (S : Store) : tablesM M S = tables S := by
  unfold tablesM tables blk
  rw [operandsM_eq h]

/-! ### Index functions of the five tables -/

def convF (j : Nat) : Nat := total (convolution catalan (j/11)) (j%11)
def wideF (j : Nat) : Nat := total (widths (layer (j%2)) (j/2/11)) (j/2%11)
def layF (j : Nat) : Nat := total (layer (j%2)) (j/2)

/-- 1, 1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796 in sixteen-bit fields. -/
def catWord : Nat := 0x419C12FE059601AD0084002A000E0005000200010001

theorem catWord_ok : catWord = digits 16 11 catalan := by
  decide +kernel

end Graph.Binding.KeyPack
