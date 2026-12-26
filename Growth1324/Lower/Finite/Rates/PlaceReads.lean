module

public import Growth1324.Lower.Finite.Labels.Menu
public import Growth1324.Lower.Finite.Sites.Replay.RowBook
public import Growth1324.Lower.Analytic.Slope.Test.RatioGuard

/-! Read the common columns by place. The first fields of every record are its one-based
place, its radix-32 key and five unscaled entries from the certificate header. The other
fields are ten interleaved rates, five upper bounds and five caps, all in trillionths.
The place is checked before using either the row or its promotion. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored
open PackedSite

def read (blocks : ℕ → ℕ) (i : ℕ) : ℕ :=
  Matched.force (i/16) fun q ↦ Matched.field (blocks q) 1600 (i%16)

def tag (x : ℕ) := Matched.field x 32 0
def nameKey (x : ℕ) := Matched.field (x >>> 32) 128 0
def header7 (x d : ℕ) := Matched.field (x >>> 160) 32 d

/-- Only the three packed columns needed by the rate projection. -/
def row (x : ℕ) : Row :=
  ⟨0,0,0,0,0,0,Matched.field (x >>> 320) 640 0,Matched.field (x >>> 960) 320 0,
   x >>> 1280,fun _ ↦ 0,fun _ _ ↦ 0,0,fun _ ↦ ⟨fun _ ↦ 0,fun _ ↦ 0,fun _ _ ↦ 0⟩⟩

def capFrom (h d : ℕ) : ℕ :=
  let c := h * 100000
  if d = 0 then c else max c base

def modeTest (v u c : ℕ) : Bool := Nat.ble base v && Nat.ble v u && Nat.ble v c

def depthTest (x y d : ℕ) : Bool :=
  let r := row x
  let t := row y
  Matched.force (upperAt r d) fun u ↦ Matched.force (capAt r d) fun c ↦
    (Nat.beq c (capFrom (header7 x d) d) && Nat.blt u (2^44) && Nat.blt c (2^44)) &&
    (modeTest (rateAt r false d) u c && modeTest (rateAt r true d) u c) &&
    (Nat.ble u (upperAt t d) && Nat.ble c (capAt t d))

def parent (i : ℕ) := if i = 0 then 0 else pointer 2 i

def test (i p x y : ℕ) : Bool :=
  (Nat.beq (tag x) (i+1) && Nat.beq (tag y) (p+1) && Nat.beq (nameKey x) (key i)) &&
  (Nat.ble p i && Nat.blt (row x).rates (2^640) && Nat.blt (row x).high (2^320) && Nat.blt (row x).caps (2^320)) &&
  (depthTest x y 0 && depthTest x y 1 && depthTest x y 2 && depthTest x y 3 && depthTest x y 4)

def check (data : ℕ → ℕ) (i : ℕ) : Bool :=
  Matched.force (parent i) fun p ↦
    Matched.force (data i) fun x ↦ Matched.force (data p) fun y ↦ test i p x y

def scan (data : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => check data i && Matched.force (i+1) fun j ↦ scan data n j

def Pass (data : ℕ → ℕ) (i : ℕ) := check data i = true

theorem scan_sound {data : ℕ → ℕ} {n a : ℕ} (ok : scan data n a = true) :
    Places (Pass data) a (a+n) := by
  induction n generalizing a with
  | zero => intro i l r; omega
  | succ n ih =>
    rw [scan, Bool.and_eq_true, Shard.force_eq] at ok
    intro i l r
    rcases l.eq_or_lt with rfl|lt
    · exact ok.1
    exact ih ok.2 i lt (by omega)

theorem pass_eq {data : ℕ → ℕ} {i : ℕ} :
    Pass data i ↔ test i (parent i) (data i) (data (parent i)) = true := by
  simp only [Pass, check, Shard.force_eq]

theorem identity_of_pass {data : ℕ → ℕ} {i : ℕ} (h : Pass data i) :
    (tag (data i) = i+1 ∧ tag (data (parent i)) = parent i+1) ∧ nameKey (data i) = key i := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (pass_eq.mp h)).1).1
  simpa only [Bool.and_eq_true, Nat.beq_eq] using v

theorem parent_le {data : ℕ → ℕ} {i : ℕ} (h : Pass data i) : parent i ≤ i := by
  have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (pass_eq.mp h)).1).2
  simp only [Bool.and_eq_true, Nat.ble_eq] at v
  exact v.1.1.1

theorem pass_extend {data more : ℕ → ℕ} {i : ℕ} (h : Pass data i)
    (same : ∀ j ≤ i, more j = data j) : Pass more i := by
  rw [pass_eq, same i le_rfl, same _ (parent_le h)]
  exact pass_eq.mp h

end Domino.Motif.Bind.Rule.Real.Stored
