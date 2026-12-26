import Growth1324.Upper.Check.SiteWalk.Boundary.BoundaryAccess

/-! A word includes the shift and both total functions. Only the position
of a read is absent. No decidable equality on functions is needed. -/
namespace SliceGuard
open Folded.Order.Arithmetic Packed

structure Source where
  shift : ℕ
  stride : ℕ
  count : ℕ
  fields : Packed.Vec
  modes : ℕ → Mode
  bias : ℤ
  input : ℤ
  biasWord : ℤ
  offsets : ℕ
  mask : ℕ

def source (s : Slice) (t : ℕ) : Source :=
  ⟨t,s.stride,s.count,s.fields,s.modes,s.bias,s.input,s.biasWord,s.offsets,s.mask⟩

def select (w : Source) (l : ℕ) : Slice :=
  ⟨w.stride,w.count,l,w.fields,w.modes,w.bias,w.input,w.biasWord,w.offsets,w.mask⟩

theorem identity (w : Source) (l : ℕ) : source (select w l) w.shift = w := rfl

theorem rebuild (s : Slice) (t : ℕ) : select (source s t) s.lane = s := rfl

def spec (w : Source) : Prop :=
  w.shift < w.stride ∧ w.input = pack w.stride w.count w.fields ∧
  w.biasWord = pack w.stride w.count (fun _ => w.bias) ∧
  (w.offsets : ℤ) = pack w.stride w.count (fun j => delta w.shift (w.modes j)) ∧
  w.mask = low w.stride w.count w.shift ∧
  fitsAll w.stride w.count (fun j => w.fields j + base w.shift * w.bias) = true ∧
  fitsAll w.stride w.count (adjusted w.shift w.bias w.modes w.fields) = true

def point (s : Slice) (m : Mode) (z : ℤ) : Bool :=
  decide (s.lane < s.count ∧ s.modes s.lane = m ∧ s.fields s.lane = z)

theorem nearest_iff (s : Slice) (t : ℕ) (z : ℤ) :
    readOK s t z = true ↔ spec (source s t) ∧ point s .nearest z = true := by
  simp only [readOK,spec,source,point,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,e⟩,b,c,d⟩, fun ⟨⟨a,e⟩,b,c,d⟩ => ⟨a,b,c,d,e⟩⟩

theorem upward_iff (s : Slice) (t : ℕ) (z : ℤ) :
    upOK s t z = true ↔ spec (source s t) ∧ point s .up z = true := by
  simp only [upOK,spec,source,point,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨⟨a,e⟩,b,c,d⟩, fun ⟨⟨a,e⟩,b,c,d⟩ => ⟨a,b,c,d,e⟩⟩

/-- Absolute indices avoid successively shifted callbacks. -/
structure Acc where
  input : ℤ
  biasWord : ℤ
  offsets : ℤ
  mask : ℕ
  ok : Bool

def scan (w : Source) (radix : ℕ) (lifted : ℤ) (bits : ℕ) : ℕ → ℕ → Acc
  | 0, _ => ⟨0,0,0,0,true⟩
  | q+1, j =>
    let r := scan w radix lifted bits q (j+1)
    let x := w.fields j
    let d := delta w.shift (w.modes j)
    let a := x + lifted
    let b := x + d + lifted
    ⟨x + radix * r.input, w.bias + radix * r.biasWord, d + radix * r.offsets,
      bits + radix * r.mask, decide (0 ≤ a ∧ a < (radix : ℤ) ∧ 0 ≤ b ∧ b < (radix : ℤ)) && r.ok⟩

def fold (w : Source) :=
  scan w (2^w.stride) (base w.shift * w.bias) (2^w.shift-1)

def check (w : Source) : Bool :=
  let r := fold w w.count 0
  decide (w.shift < w.stride ∧ w.input = r.input ∧ w.biasWord = r.biasWord ∧
    (w.offsets : ℤ) = r.offsets ∧ w.mask = r.mask ∧ r.ok = true)

def fits (w : Source) (j : ℕ) : Prop :=
  let a := w.fields j + base w.shift * w.bias
  let b := adjusted w.shift w.bias w.modes w.fields j
  0 ≤ a ∧ a < base w.stride ∧ 0 ≤ b ∧ b < base w.stride

theorem fold_spec (w : Source) (q j : ℕ) :
    let r := fold w q j
    r.input = pack w.stride q (fun i => w.fields (j+i)) ∧
    r.biasWord = pack w.stride q (fun _ => w.bias) ∧
    r.offsets = pack w.stride q (fun i => delta w.shift (w.modes (j+i))) ∧
    r.mask = low w.stride q w.shift ∧
    (r.ok = true ↔ ∀ i, i < q → fits w (j+i)) := by
  unfold fold low
  induction q generalizing j with
  | zero => simp [scan,pack,digits]
  | succ q ih =>
    obtain ⟨a,b,c,d,e⟩ := ih (j+1)
    simp only [scan,pack,digits,a,b,c,d,Bool.and_eq_true,decide_eq_true_eq,e,Nat.add_zero,
      Nat.add_assoc, Nat.add_comm 1, true_and, base]
    change (fits w j ∧ (∀ i, i < q → fits w (j+(i+1)))) ↔ _
    constructor
    · rintro ⟨h,hs⟩ (_|i) hi
      · exact h
      exact hs i (Nat.lt_of_succ_lt_succ hi)
    exact fun h => ⟨h 0 (Nat.zero_lt_succ _), fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩

theorem fits_iff (w : Source) :
    (∀ i, i < w.count → fits w i) ↔
      fitsAll w.stride w.count (fun j => w.fields j + base w.shift * w.bias) = true ∧
      fitsAll w.stride w.count (adjusted w.shift w.bias w.modes w.fields) = true := by
  simp only [fitsAll,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨fun j => ⟨(h _ j.isLt).1,(h _ j.isLt).2.1⟩,fun j => (h _ j.isLt).2.2⟩
  rintro ⟨a,b⟩ i hi
  exact ⟨(a ⟨i,hi⟩).1,(a ⟨i,hi⟩).2,b ⟨i,hi⟩⟩

theorem check_iff (w : Source) : check w = true ↔ spec w := by
  obtain ⟨a,b,c,d,e⟩ := fold_spec w w.count 0
  simp only [Nat.zero_add] at a c e
  simp only [check,decide_eq_true_eq,a,b,c,d,e,fits_iff,spec]

end SliceGuard
