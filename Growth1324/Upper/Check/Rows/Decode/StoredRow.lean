import Growth1324.Upper.Check.Rows.Decode.LocalRows

/-! One row as data: what a bank of literals holds for it, and the three tests on that data.
Core Lean only. The coefficient words are not repeated per row. They come from the tier.

`payload` returns nothing for a row that is not `served`, so a missing foreign header has no
payload to compare with. -/
namespace Decode
open P9Leaf (force each nth fld Slot)
open RowLeaf (Tier Rows Size wordAt widthAt readOne readAt ranges norm forceZ code unit rowOf
  slotOf before)

/-- The words of one row. `word` and `width` are those of its eight reads. At a unit read the
word is not used. -/
structure Payload where
  x : Nat
  g : Int
  b : Nat
  out : List Nat
  word : List Nat
  width : List Nat
deriving DecidableEq

noncomputable section

/-- A unit read ignores w. Every other read rejects word 0. -/
def readRaw (T : Tier) (x b s f n w : Nat) : Bool :=
  cond (Nat.beq f 6918) (readAt T x b s n unit)
    (force w fun w => and (Nat.blt 0 w) (readAt T x b s n (fun j => fld T.z.wo w j)))

/-- The first half on data. `w` is the graph word. -/
def beforeRaw (T : Tier) (p : Payload) (w : Nat) : Bool :=
  force p.x fun x => forceZ p.g fun g => force p.b fun b => force w fun w =>
    and (and (ranges T x g b) (norm T x g b))
      (each (fun s => force (code w s) fun f =>
        readRaw T x b s f (nth p.width s) (nth p.word s)) 8)

/-- The row of the second half. -/
def rowRaw (T : Tier) (p : Payload) (use : Nat) : P9Leaf.Row :=
  ⟨p.x,p.g,p.b,use,T.t,T.cap,(List.range 8).map fun s =>
    ⟨(List.range T.z.k).map (T.A s),T.c s,(List.range T.z.l).map (T.R s),nth p.out s⟩⟩

def payloadOf (F : Files) (b : Nat) : Payload :=
  ⟨xWord F b,gaugeZ F b,bWord F b,
    (List.range 8).map fun s => (rowsOf F).out (8*b+s),
    (List.range 8).map fun s => wordAt (rowsOf F) (tierE (edge F b)) (code (rowWord F b) s),
    (List.range 8).map fun s => widthAt (rowsOf F) (tierE (edge F b)) (code (rowWord F b) s)⟩

/-- **The decoder of one row.** -/
def payload (F : Files) (b : Nat) : Option Payload :=
  cond (served F b) (some (payloadOf F b)) none

end

theorem payload_iff {F : Files} {b : Nat} {p : Payload} :
    payload F b = some p ↔ served F b = true ∧ p = payloadOf F b := by
  unfold payload
  cases served F b with
  | true => exact ⟨fun h => ⟨rfl,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.symm⟩
  | false => exact ⟨fun h => (nomatch h),fun h => absurd h.1 Bool.false_ne_true⟩

theorem nth_range (f : Nat → Nat) : ∀ s, s < 8 → nth ((List.range 8).map f) s = f s
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | _+8, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left _ _))

theorem read_raw (T : Tier) (R : Rows) (c : Bool) (x b s f : Nat) :
    readOne T R c x b s f = readRaw T x b s f (widthAt R c f) (wordAt R c f) := by
  unfold readOne readRaw
  rfl

/-- The first half on data is the first half on the files. -/
theorem before_raw (F : Files) (T : Tier) (b : Nat) :
    beforeRaw T (payloadOf F b) (rowWord F b) = before T (rowsOf F) b (rowWord F b) := by
  have hx : (rowsOf F).x b = (payloadOf F b).x := by dsimp only [payloadOf,rowsOf]
  have hg : (rowsOf F).g b = (payloadOf F b).g := by dsimp only [payloadOf,rowsOf]
  have hb : (rowsOf F).b b = (payloadOf F b).b := by dsimp only [payloadOf,rowsOf]
  have hu : (rowsOf F).up b = tierE (edge F b) := by dsimp only [rowsOf]
  have hw : ∀ s, s < 8 → nth (payloadOf F b).word s = wordAt (rowsOf F) (tierE (edge F b))
      (code (rowWord F b) s) := fun s hs => by
    dsimp only [payloadOf]
    exact nth_range _ s hs
  have hn : ∀ s, s < 8 → nth (payloadOf F b).width s = widthAt (rowsOf F) (tierE (edge F b))
      (code (rowWord F b) s) := fun s hs => by
    dsimp only [payloadOf]
    exact nth_range _ s hs
  unfold beforeRaw before
  rw [hx,hg,hb,hu]
  simp only [force_eq]
  refine congrArg (fun f => forceZ (payloadOf F b).g f) (funext fun g => ?_)
  refine congrArg (and _) (each_congr fun s hs => ?_)
  rw [read_raw,hw s hs,hn s hs]

/-- So is the row of the second half. -/
theorem row_raw (F : Files) (T : Tier) (b : Nat) :
    rowRaw T (payloadOf F b) (useE (edge F b)) = rowOf T (rowsOf F) b := by
  have e : ((List.range 8).map fun s => (⟨(List.range T.z.k).map (T.A s),T.c s,
      (List.range T.z.l).map (T.R s),nth (payloadOf F b).out s⟩ : Slot)) =
      (List.range 8).map (slotOf T (rowsOf F) b) :=
    List.map_congr_left fun s hs => by
      dsimp only [payloadOf]
      rw [nth_range _ s (List.mem_range.mp hs)]
      rfl
  unfold rowRaw rowOf
  rw [e]
  rfl

end Decode
