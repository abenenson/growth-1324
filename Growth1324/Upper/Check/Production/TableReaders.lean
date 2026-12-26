import Growth1324.Upper.Check.Receipts.SourceData
import Growth1324.Upper.Check.Walks.TableTree
import Growth1324.Upper.Check.SiteWalk.WordWindows

/-! Readers for packed literal tables.

A bank holds `total` fields of `stride` bits, `per` to a part, least significant first.
`Bank.nat` and `Bank.int` return zero beyond `total`. A zero raw field decoded with the bias would give `-bias`. -/

set_option autoImplicit false

namespace TableCodec
open PayTab (Tab)

structure Bank where
  stride : ℕ
  per : ℕ
  total : ℕ
  bias : ℤ
  depth : ℕ
  parts : Tab ℕ

variable (b φ : Bank)

def Bank.part (i : ℕ) : ℕ := b.parts.get 0 b.depth (i / b.per)

def Bank.nat (i : ℕ) : ℕ :=
  if i < b.total then (b.part i >>> (b.stride * (i % b.per))) % 2^b.stride else 0

def Bank.int (i : ℕ) : ℤ :=
  if i < b.total then Packed.valueAt b.stride (i % b.per) b.bias (b.part i) else 0

/-! ## Sites -/

def natRow (c i : ℕ) : List ℕ := (List.range c).map fun j => b.nat (c*i+j)

def phi (i j : ℕ) : ℤ := (φ.nat (26*i+j) : ℤ) - 2^42

/-- Seven columns at 0 and 20 to 25. -/
def embed (start : ℕ) : FreeRound.Vec := fun j =>
  if j.val = 0 then b.int start else if 20 ≤ j.val then b.int (start + (j.val-19)) else 0

/-- `r` projections, then the diagonal, on the fields from `w` to 19. -/
def copyH (H σ : Bank) (w r i : ℕ) : FreeRound.Vec := fun j =>
  if w ≤ j.val ∧ j.val < 20 then
    if i < r then H.int ((20-w)*i + (j.val-w))
    else if i-r = j.val-w then σ.int (i-r) else 0
  else 0

def copyU (Z : Bank) (w i a : ℕ) : ℤ :=
  (Packed.total (20-w) (fun j => Z.int ((20-w)*a+j) * phi φ i (w+j)) + 2^39) / 2^40

def copyZ (H σ Z : Bank) (w r i a : ℕ) : ℚ :=
  if a < r then (copyU φ Z w i a : ℚ) / 2^40
  else ((2^40 * phi φ i (w+(a-r)) -
      Packed.total r fun d => H.int ((20-w)*d+(a-r)) * copyU φ Z w i d : ℤ) : ℚ) /
    ((2^40 * σ.int (a-r) : ℤ) : ℚ)

/-! ## Reserve basis -/

/-- One table for both tiers. `X` reads the feature bank, since `F` is an axis or zero. -/
def basis (W Y : Bank) (n l : ℕ) : BasisZ.Tables n l :=
  ⟨0,40,2^42,2^100,
    fun s j c => if j.val/6 = s.val ∧ c.val = 20 + j.val%6 then 1 else 0,
    fun s j => embed W (7*(8*j.val+s.val)),
    fun s j i => if j.val/6 = s.val then phi φ i.val (20 + j.val%6) else 0,
    fun s j i => Y.int (n*(l*s.val+j.val)+i.val)⟩

/-! ## Rows -/

def wordOf (t count : ℕ) (f : Packed.Vec) (m : Packed.Mode) : RowSource.Word t :=
  ⟨192,count,Vector.ofFn (fun i => (f i.val,m)),fun _ => (0,.nearest),2^(191-t),
    Packed.pack 192 count f,Packed.pack 192 count (fun _ => 2^(191-t)),
    (Packed.pack 192 count (fun _ => Packed.delta t m)).toNat,Packed.low 192 count t⟩

def dotAt (M : Bank) (k i r l : ℕ) : ℤ :=
  Packed.total k fun j => phi φ i j * M.int (8*k*l + (k*r+j))

def upAt (c : Bank) (i r : ℕ) : ℤ :=
  phi φ i 0 * c.int (7*r) + Packed.total 6 fun j => phi φ i (20+j) * c.int (7*r+1+j)

/-- One stored record is `m` token digits, the upward digit, then `m` outputs. -/
def field (F : Bank) (m i r f : ℕ) : ℤ := F.int ((2*m+1)*(8*i+r)+f)

def rowOf (close direct c F : Bank) (k m : ℕ) (z : ℕ) : RowSource.Row m 30 :=
  let i := z / 8
  let r := z % 8
  let x := fun j => field F m i r (m+1+j)
  let s := wordOf 0 (2*m+1)
    (fun j => if j < m then x j else if j < 2*m then x (2*m-1-j) else 0) .nearest
  ⟨wordOf 60 m (dotAt φ close k i r) .nearest,wordOf 60 m (dotAt φ direct k i r) .nearest,
    wordOf 30 m (fun j => (2^30-424128020) * field F m i r j) .nearest,s,
    Vector.ofFn (fun j => ⟨j.val,j.val,j.val,j.val⟩),
    wordOf 30 1 (fun _ => upAt φ c i r) .up,
    wordOf 30 1 (fun _ => (2^30-424128020) * field F m i r m) .up,0,0,
    ⟨List.range m ++ (List.range m).reverse,x,0,s.input,
      (Packed.pack 192 (4*m-1) (fun _ => 2^191)).toNat⟩⟩

/-! ## Walks -/

/-- In each group, `2*m` lanes use nearest and the final lane rounds up. `checkpoint` fills the middle `m` lanes with biased zeros. -/
def modes (m j : ℕ) : Packed.Mode := if j % (2*m+1) = 2*m then .up else .nearest

def checkpoint (F : Bank) (m i : ℕ) : ℕ :=
  (Packed.pack 192 (8*(2*m+1)) fun j =>
    let l := j % (2*m+1)
    let r := j / (2*m+1)
    (if l < m then field F m i r l else if l = 2*m then field F m i r m else 0) + 2^161).toNat

/-- A state is a run of opens from the boundary reached by its last close. -/
def st (r k : ℕ) : Contour.State :=
  if h : r < 16796 then Contour.advance^[k] (Contour.enter (SiteIndex.unrank ⟨r,h⟩))
  else Contour.enter Contour.start

def plan (m offsets mask blank root : ℕ) (closes : Bank) : Folded.Order.Plan :=
  ⟨162,2*m+1,2^161,modes m,offsets,mask,blank,root,
    fun s _ => closes.nat (SiteIndex.rank (Contour.finish s)).val⟩

end TableCodec
