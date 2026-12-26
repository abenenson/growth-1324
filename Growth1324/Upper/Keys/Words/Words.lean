module
prelude
public import Init

@[expose] public section

namespace Graph

inductive Forest where
  | z
  | n (children siblings : Forest)
deriving DecidableEq

open Forest

abbrev Stack := List (Forest × Nat)

structure Key where
  label : Nat
  active : Forest
  saved : Stack
deriving DecidableEq

inductive Next where
  | done (label : Nat)
  | go (key : Key) (reserve : Nat)
deriving DecidableEq

def save (y : Forest) (st : Stack) (r : Nat) : Stack :=
  match y, st with
  | .z, [] => []
  | .z, (f,s) :: rest => (f, min 7 (s+r)) :: rest
  | .n x t, st => (.n x t, r) :: st

def resume (u : Nat) (x : Forest) (st : Stack) : Next :=
  match x, st with
  | .z, [] => .done u
  | .z, (f,s) :: rest => .go ⟨u,f,rest⟩ s
  | .n a b, st => .go ⟨u,.n a b,st⟩ 0

def stop (k : Key) (r : Nat) : Next :=
  match k.active with
  | .z => .done k.label
  | .n x y => resume k.label x (save y k.saved r)

inductive Edge where
  | finish (label : Nat)
  | link (key : Key) (reserve block address : Nat)

def Fits (k : Key) (b r : Nat) : Edge → Prop
  | .finish u => stop k r = .done u
  | .link t s a v => stop k r = .go t s ∧ s < 8 ∧ a < b ∧ v = 1 + 8*a + s

def test (k : Key) (b r : Nat) : Edge → Bool
  | .finish u => decide (stop k r = .done u)
  | .link t s a v => decide (stop k r = .go t s ∧ s < 8 ∧ a < b ∧ v = 1 + 8*a + s)

structure Row where
  key : Key
  block : Nat
  edges : List Edge

def Good (x : Row) : Prop :=
  x.key.active ≠ .z ∧ x.block < 392348 ∧ x.edges.length = 8 ∧
    ∀ r, r < 8 → ∃ e, x.edges[r]? = some e ∧ Fits x.key x.block r e

def check (x : Row) : Bool :=
  decide (x.key.active ≠ .z ∧ x.block < 392348 ∧ x.edges.length = 8) &&
    x.edges.zipIdx.all (fun p => test x.key x.block p.2 p.1)

theorem test_sound (k : Key) (b r : Nat) (e : Edge)
    (h : test k b r e = true) : Fits k b r e := by
  cases e <;> simp only [test, decide_eq_true_eq] at h <;> exact h

theorem sound (x : Row) (h : check x = true) : Good x := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ha,hb,hn⟩ := of_decide_eq_true h₁
  refine ⟨ha,hb,hn,?_⟩
  intro r hr
  have lt : r < x.edges.length := hn.symm ▸ hr
  have get := List.getElem?_eq_getElem lt
  refine ⟨x.edges[r],get,test_sound _ _ _ _ ?_⟩
  have mem : (x.edges[r],r) ∈ x.edges.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr get
  exact List.all_eq_true.mp h₂ _ mem

def batch (xs : List Row) (n : Nat) : Bool :=
  decide (xs.length = n) && xs.all check

theorem extract (xs : List Row) (n : Nat) (h : batch xs n = true) :
    xs.length = n ∧ ∀ x ∈ xs, Good x := by
  obtain ⟨hl,ha⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hl,fun x hx => sound x (List.all_eq_true.mp ha x hx)⟩

theorem saturated (u : Nat) (f : Forest) (st : Stack) (r s : Nat)
    (h : 7 ≤ s+r) :
    stop ⟨u,n z z,(f,s)::st⟩ r = .go ⟨u,f,st⟩ 7 := by
  change Next.go ⟨u,f,st⟩ (min 7 (s+r)) = _
  rw [Nat.min_eq_left h]

def path : Forest → Nat → Nat
  | .z, a => a * 11 + 2
  | .n x y, a => path y (path x (a * 11 + 1))

def trail : Stack → Nat → Nat
  | [], a => a
  | (f,r)::t, a => trail t (path f (a * 11 + (r+3)))

def code (k : Key) : Nat := trail k.saved (path k.active (k.label+2000000))

abbrev Index := Nat → Nat
def fork (c : Nat) (l r : Index) (i : Nat) : Nat :=
  cond (Nat.ble i c) (l i) (r i)
def slot (c b i : Nat) : Nat :=
  cond (Nat.beq i c) b 392348

def target (d : Index) : Edge → Bool
  | .finish _ => true
  | .link t _ a _ => decide (d (code t) = a)

def attached (d : Index) (x : Row) : Bool :=
  decide (d (code x.key) = x.block) && x.edges.all (target d)

def checked (d : Index) (xs : List Row) (n : Nat) : Bool :=
  batch xs n && xs.all (attached d)

def BoundTo (d : Index) (x : Row) : Prop :=
  d (code x.key) = x.block ∧
    ∀ t s a v, Edge.link t s a v ∈ x.edges → d (code t) = a

theorem bound_sound (d : Index) (x : Row) (h : attached d x = true) :
    BoundTo d x := by
  obtain ⟨hk,he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hk, ?_⟩
  intro t s a v hm
  have hlink := List.all_eq_true.mp he _ hm
  simp only [target, decide_eq_true_eq] at hlink
  exact hlink

theorem project (d : Index) (xs : List Row) (n : Nat)
    (h : checked d xs n = true) :
    xs.length = n ∧ ∀ x ∈ xs, Good x ∧ BoundTo d x := by
  obtain ⟨hp,hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn,hg⟩ := extract xs n hp
  exact ⟨hn, fun x hx => ⟨hg x hx, bound_sound d x (List.all_eq_true.mp hb x hx)⟩⟩

theorem unique_block {d : Index} {k : Key} {a b : Nat}
    (ha : d (code k) = a) (hb : d (code k) = b) : a = b := by
  exact ha.symm.trans hb

theorem agree {d : Index} {x y : Row} {s a v : Nat}
    (hx : BoundTo d x) (hy : BoundTo d y)
    (h : Edge.link y.key s a v ∈ x.edges) : a = y.block := by
  exact unique_block (hx.2 _ _ _ _ h) hy.1

def emptyStack : Stack := []
def frame (f : Forest) (r : Nat) (st : Stack) : Stack := (f,r)::st
def noEdges : List Edge := []
def ending (u : Nat) (es : List Edge) : List Edge := .finish u :: es
def nextEdge (k : Key) (s a v : Nat) (es : List Edge) : List Edge :=
  .link k s a v :: es
def noRows : List Row := []
def another (k : Key) (b : Nat) (es : List Edge) (xs : List Row) : List Row :=
  ⟨k,b,es⟩ :: xs
end Graph
