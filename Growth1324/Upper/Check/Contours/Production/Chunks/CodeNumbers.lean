import Growth1324.Upper.Keys.Scan.Fields
import Growth1324.Upper.Check.Payments.Labels.LabelIndex

/-! Read the number of a graph code from its spelling, without rebuilding the Catalan numbers.
One pass from the right keeps one numeral `65536*size + rank` for each pending forest. -/
namespace RealWalk
open Graph Word22

def catT : ℕ := 0x419c12fe059601ad0084002a000e0005000200010001
def totT : ℕ := 0x1b060808027200c50041001700090004000200010000
def preT : ℕ := 0x2e9e290825ae231a20ce1e821bee189412fe000000000d680bbb0ab309e1091d084b0743059600000000000003e90365031102cb0285023101ad0000000000000000012900ff00e300ca00ae008400000000000000000000005a004c00420038002a000000000000000000000000001c00170013000e00000000000000000000000000000009000700050000000000000000000000000000000000030002000000000000000000000000000000000000000100000000000000000000000000000000000000000000

def catAt (n : ℕ) : ℕ := (catT >>> (16*n)) % 65536
def totAt (n : ℕ) : ℕ := (totT >>> (16*n)) % 65536
def preAt (n i : ℕ) : ℕ := (preT >>> (16*(10*n+i))) % 65536

theorem cat_table : ∀ n : Fin 11, catAt n.val = catalan n.val ∧ catalan n.val < 65536 := by
  decide +kernel
theorem tot_table : ∀ n : Fin 11, totAt n.val = total catalan n.val := by decide +kernel
theorem pre_table : ∀ n i : Fin 10, i.val ≤ n.val →
    preAt n.val i.val = total (convolution catalan n.val) i.val := by decide +kernel

/-- For fewer than ten vertices in total, place a new root over the first forest and follow it by the second forest. -/
def join (x y : ℕ) : ℕ :=
  strict (x/65536) fun a => strict (y/65536) fun b =>
    65536*(a+b+1) + (preAt (a+b) a + ((x%65536) * catAt b + y%65536))

def put : Bool → List ℕ → List ℕ
  | true, k => 0 :: k
  | false, x :: y :: k => strict (join x y) fun z => z :: k
  | false, k => k

def mark (f : Forest) : ℕ := 65536*vertices f + rankF f

theorem mark_parts {f : Forest} (h : vertices f < 11) :
    mark f / 65536 = vertices f ∧ mark f % 65536 = rankF f := by
  have lt := (forest_encode f).1
  have small := (cat_table ⟨vertices f,h⟩).2
  dsimp only at small
  unfold mark
  omega

theorem join_mark {x y : Forest} (h : vertices x + vertices y < 10) :
    join (mark x) (mark y) = mark (Forest.n x y) := by
  obtain ⟨a,b⟩ := mark_parts (f := x) (by omega)
  obtain ⟨c,d⟩ := mark_parts (f := y) (by omega)
  have p := pre_table ⟨vertices x + vertices y,h⟩ ⟨vertices x,by omega⟩ (Nat.le_add_right _ _)
  have q := (cat_table ⟨vertices y,by omega⟩).1
  dsimp only at p q
  simp only [join,strict_eq]
  rw [a,b,c,d,p,q,mark,vertices,rankF]

theorem put_spell (f : Forest) (h : vertices f < 11) (k : List ℕ) :
    (spell f).foldr put (0 :: k) = mark f :: k := by
  induction f generalizing k with
  | z => rfl
  | n x y hx hy =>
    rw [vertices] at h
    rw [spell,List.foldr_cons,List.foldr_append,List.foldr_cons,hy (by omega),put,
      hx (by omega),put,strict_eq,join_mark (by omega)]

/-- Price number for a padded graph code. A nonsingleton final stack gives 23714. A singleton alone does not certify a valid spelling. -/
def number (w : Word) : ℕ :=
  match w.foldr put [0] with
  | [a] => strict a fun a => totAt (a/65536) + a%65536
  | _ => 23714

def pad (u : Word) : Word := u ++ List.replicate (2 * opens u - u.length) true

theorem pad_visible {f : Forest} (h : vertices f < 11) : pad (visible f) = spell f := by
  obtain ⟨ho,_⟩ := forest_stats f
  have len := (sizes f []).2.1
  rw [List.append_nil,List.length_nil,Nat.add_zero] at len
  obtain ⟨v,hv,hop⟩ : ∃ v, spell f = visible f ++ v ∧ opens (visible f) = vertices f := by
    by_cases lt : vertices f < 10
    · rw [visible,through_short (by omega : opens (spell f) < 10)]
      exact ⟨[],(List.append_nil _).symm,ho⟩
    obtain ⟨o,_,_,v,hv⟩ := through_spec (d := 10) (w := spell f) (by decide) (by omega)
    exact ⟨v,hv,o.trans (by omega)⟩
  rw [hv,opens_append] at ho
  rw [hv,List.length_append] at len
  have tail := closes_only (show opens v = 0 by omega)
  rw [pad,show 2 * opens (visible f) - (visible f).length = v.length by omega,tail,← hv]

/-- The number read from a graph code is its place in the price table. -/
theorem code_number {u : Word} (hu : u ∈ codes) :
    ∃ c : Fin 23714, PayShard.code c = u ∧ number (pad u) = c.val := by
  obtain ⟨c,rfl⟩ := (PayShard.exactCodes u).mp hu
  refine ⟨c,rfl,?_⟩
  have hi : c.val < total catalan 11 := by rw [PayShard.count]; exact c.isLt
  obtain ⟨s,a,e,hs,ha,eq⟩ := block_decode hi
  obtain ⟨hv,hr⟩ := forest_inverse ha
  have hc : PayShard.code c = visible (unrankF s a) := by simp only [PayShard.code,e]
  have small : vertices (unrankF s a) < 11 := by rw [hv]; exact hs
  obtain ⟨p,q⟩ := mark_parts small
  have t := tot_table ⟨s,hs⟩
  dsimp only at t
  rw [hc,pad_visible small,number,put_spell _ small]
  simp only [strict_eq]
  rw [p,q,hv,hr,t,eq]

end RealWalk
