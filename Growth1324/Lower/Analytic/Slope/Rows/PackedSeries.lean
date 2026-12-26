module

public import Growth1324.Lower.Data.Slope.Scales

/-! # Packed truncated series

One natural number holds all coefficients of a truncated series, one per limb of
384 bits. A series product uses a fixed number of packed natural-number multiplications
instead of one interval product for each pair of coefficients.

A packed series has centers `x` (modulo `N`, in two's complement), radii `r`, bounds `g` for the absolute centers,
and a flag `b`. Sealing ORs the incoming flag with the bits at positions 186 through 383 of each retained limb of `r` or `g`. The unit is `2^-112`. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Pack
noncomputable section

/-- Constants for a length `n`. Every field is determined by `n`. -/
structure Par where
  N : ℕ
  ones : ℕ
  two : ℕ
  half : ℕ
  back : ℕ
  mask : ℕ
  high : ℕ
  top : ℕ
  ext : ℕ
  neg : ℕ

def onesOf (n : ℕ) : ℕ := (2^(384*n)-1)/(2^384-1)

def par (n : ℕ) : Par where
  N := 2^(384*n)
  ones := onesOf n
  two := 2*onesOf n
  half := 2^383*onesOf n
  back := 2^(384*n)-2^271*onesOf n
  mask := (2^272-1)*onesOf n
  high := (2^384-2^186)*onesOf n
  top := 2^(384*(n-1))*2^383+(2^(384*n)-2^383*onesOf n)
  ext := 2^(384*n)-2^384
  neg := 2^384-1

structure Pk where
  x : ℕ
  r : ℕ
  g : ℕ
  b : ℕ

/-- Evaluation of a natural number before the rest. The value does not change. -/
def nf {β : Type} (x : ℕ) (k : ℕ → β) : β := Nat.rec (k 0) (fun n _ ↦ k (Nat.succ n)) x

theorem nf_eq {β : Type} (x : ℕ) (k : ℕ → β) : nf x k = k x := by cases x <;> rfl

def Pk.nil : Pk := ⟨0,0,0,0⟩
def Pk.seal (p : Par) (x r g b : ℕ) : Pk := ⟨x,r,g,Nat.lor b (Nat.land (Nat.lor g r) p.high)⟩

def Pk.add (p : Par) (a c : Pk) : Pk :=
  .seal p (Nat.mod (Nat.add a.x c.x) p.N) (Nat.add a.r c.r) (Nat.add a.g c.g) (Nat.lor a.b c.b)
def Pk.sub (p : Par) (a c : Pk) : Pk :=
  .seal p (Nat.mod (Nat.add a.x (Nat.sub p.N c.x)) p.N) (Nat.add a.r c.r) (Nat.add a.g c.g) (Nat.lor a.b c.b)

/-- Every limb is divided by `2^112` and rounded down. The part above the length is dropped. -/
def down (p : Par) (y : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.mod y p.N) 112) p.mask

def Pk.mul (p : Par) (a c : Pk) : Pk :=
  .seal p (Nat.mod (Nat.add (down p (Nat.add (Nat.mul a.x c.x) p.half)) p.back) p.N)
    (Nat.add (down p (Nat.add (Nat.mul a.g c.r) (Nat.mul a.r (Nat.add c.g c.r)))) p.two)
    (Nat.add (down p (Nat.mul a.g c.g)) p.two) (Nat.lor a.b c.b)

/-- The constant coefficient, as a packed series of length one. -/
def Pk.head (a : Pk) : Pk :=
  ⟨Nat.mod a.x (2^384),Nat.mod a.r (2^384),Nat.mod a.g (2^384),a.b⟩
/-- A constant of length one as a series of another length. -/
def Pk.lift (p : Par) (a : Pk) : Pk :=
  ⟨Nat.add a.x (Nat.mul (Nat.shiftRight a.x 383) p.ext),a.r,a.g,a.b⟩
/-- All coefficients move down by one place. -/
def Pk.shift (p : Par) (a : Pk) : Pk :=
  ⟨Nat.mod (Nat.add (Nat.shiftRight (Nat.mod (Nat.add a.x p.half) p.N) 384) p.top) p.N,
    Nat.shiftRight a.r 384,Nat.shiftRight a.g 384,a.b⟩

/-- `g` becomes the exact absolute values of the centers. Limbs with a negative sign are complemented. -/
def Pk.tight (p : Par) (a : Pk) : Pk :=
  let y := Nat.mod (Nat.add a.x p.half) p.N
  let s := Nat.sub p.ones (Nat.land (Nat.shiftRight y 383) p.ones)
  .seal p a.x a.r (Nat.add (Nat.sub (Nat.xor y (Nat.mul s p.neg)) p.half) s) a.b

def Pk.strict (a : Pk) : Pk :=
  nf a.x fun x ↦ nf a.r fun r ↦ nf a.g fun g ↦ nf a.b fun b ↦ ⟨x,r,g,b⟩

theorem Pk.strict_eq (a : Pk) : a.strict = a := by simp only [Pk.strict,nf_eq]

/-! ## Vectors -/

abbrev V6 := Vec Pk

def zeroV : V6 := ⟨.nil,.nil,.nil,.nil,.nil,.nil⟩

def strictV (v : V6) : V6 :=
  match v.empty.strict, v.single.strict, v.val.strict, v.l.strict, v.tree.strict, v.ll.strict with
  | ⟨a,b,c,d⟩, ⟨e,f,g,h⟩, ⟨i,j,k,l⟩, ⟨m,n,o,p⟩, ⟨q,r,s,t⟩, ⟨u,v,w,x⟩ =>
    ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩,⟨i,j,k,l⟩,⟨m,n,o,p⟩,⟨q,r,s,t⟩,⟨u,v,w,x⟩⟩

theorem strictV_eq (v : V6) : strictV v = v := by simp only [strictV,Pk.strict_eq]

def tightV (p : Par) (v : V6) : V6 :=
  ⟨v.empty.tight p,v.single.tight p,v.val.tight p,v.l.tight p,v.tree.tight p,v.ll.tight p⟩
def plusV (p : Par) (f g : V6) : V6 :=
  ⟨f.empty.add p g.empty,f.single.add p g.single,f.val.add p g.val,f.l.add p g.l,f.tree.add p g.tree,
    f.ll.add p g.ll⟩
def scaleV (p : Par) (c : Pk) (f : V6) : V6 :=
  ⟨c.mul p f.empty,c.mul p f.single,c.mul p f.val,c.mul p f.l,c.mul p f.tree,c.mul p f.ll⟩
def catV (p : Par) (f g : V6) : V6 :=
  ⟨f.empty.mul p g.empty,(f.empty.mul p g.single).add p (f.single.mul p g.empty),f.val.mul p g.val,
    (f.l.mul p g.empty).add p (f.val.mul p g.l),(f.tree.mul p g.empty).add p (f.val.mul p g.tree),
    ((f.ll.mul p g.empty).add p (f.l.mul p g.single)).add p (f.val.mul p g.ll)⟩

end
end Domino.Motif.Eight.Arith.Pack
