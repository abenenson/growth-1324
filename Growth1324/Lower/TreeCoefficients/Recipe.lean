module

public import Growth1324.Lower.TreeCoefficients.Accounts

@[expose] public section

namespace Growth1324.Lower.TreeCoefficients
open BlockRenewal MaskedJoins TreeGaps
open scoped Classical
noncomputable section

inductive Task (B : Library)
  | start (i : Index B)
  | rest (A H S : Forest) (p : Bool)
  | base (A H S : Forest) (p : Bool)
  | opening (A H S : Forest) (p : Bool)
  | close (A H S : Forest)
  | restart (A H : Forest)
  | peel (A H S : Forest)
  | moves (A H S D : Forest)

variable {B : Library} (L : ReadingMap B)

def Task.series (h : ℝ) : Task B → Series B
  | .start i => L.initialSeries h i
  | .rest A H S p => L.remnant h A H S p
  | .base A H S p => L.base h A H S p
  | .opening A H S p => L.opening h A H S p
  | .close A H S => L.close h A H S
  | .restart A H => L.close h A H []
  | .peel A H S => L.peel h A H S
  | .moves A H S D => L.moves h A H S D

abbrev Shift (A H : Forest) := {d : Segment A H // d ≠ Segment.skip A H}
def repeatLabel (A : Forest) (l : Listing (Index B)) (x : Index B → Label B) :=
  let w := Label.sum l fun i => .mul (.input i) (x i)
  if A = [] then w else Label.mul (.geom true) w

/-- A finite derivation for one label. Moves are indexed by actual segments
including their masks. Each summation order must enumerate its domain once. -/
inductive Recipe (h : ℚ) : Task B → Label B → Prop
  | start {i : Index B} {x y}
      (a : Recipe h (.opening [] (L.forest i.val) [] false) x)
      (b : Recipe h (.close [] (L.forest i.val) []) y) :
      Recipe h (.start i) (.scale (h^i.val.length) (.add x y))
  | rest {A H S p x y}
      (a : Recipe h (.base A H S p) x) (b : Recipe h (.close A H S) y) :
      Recipe h (.rest A H S p) (.add x (.scale (allow A S) y))
  | terminal {H p} : Recipe h (.base [] H [] p) (.lit (if H = [] then 1 else 0))
  | proceed {A H S p x} (ne : ¬ (A = [] ∧ S = []))
      (a : Recipe h (.opening A H S p) x) : Recipe h (.base A H S p) x
  | empty {S p} : Recipe h (.opening [] [] S p) (.lit 0)
  | enter {a H S p x} (u : Recipe h (.rest (children a) H S false) x) :
      Recipe h (.opening [] (a::H) S p) (.scale h⁻¹ x)
  | blocked {a A H S} : Recipe h (.opening (a::A) H S false) (.lit 0)
  | promoteRoot {a A H S x} (u : Recipe h (.rest (promote (a::A)) H S false) x) :
      Recipe h (.opening (a::A) H S true) x
  | close {A H S x y} (a : Recipe h (.peel A H S) x) (b : Recipe h (.restart A H) y) :
      Recipe h (.close A H S) (.add x (.scale (back h A S) y))
  | restart {A H} (l : Listing (Index B)) (x : Index B → Label B)
      (u : ∀ i, Recipe h (.peel A H (L.forest i.val)) (x i)) :
      Recipe h (.restart A H) (repeatLabel A l x)
  | nil {A H} : Recipe h (.peel A H []) (.lit 0)
  | cons {a A H S x y z} (b : Recipe h (.base A H S true) x)
      (u : Recipe h (.peel A H S) y) (w : Recipe h (.moves A H S (children a)) z) :
      Recipe h (.peel A H (a::S)) (.scale (off h A)
        (.add (.guard ([] = children a) (.add x (.scale (allow A S) y))) z))
  | moves {A H S D} (l : Listing (Shift A H)) (x : Shift A H → Label B)
      (u : ∀ d, Recipe h (.rest d.val.active d.val.tail S true) (x d)) :
      Recipe h (.moves A H S D) (.sum l (fun d => .guard (d.val.child = D) (x d)))

end
end Growth1324.Lower.TreeCoefficients
