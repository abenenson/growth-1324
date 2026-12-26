import Growth1324.Upper.Check.Payments.Labels.LabelIndex
import Growth1324.Upper.Check.Payments.Labels.LexicographicDigit

open Graph Graph.Binding Graph.Binding.Mask
namespace PayShard

/-- The marked root uses the completed label's Catalan digit.
For fixed `p`, the `within` term uses only that the label is nonzero. -/
def markedIndex (p : Forest) (u : Word) :=
  units + (total groupWidth (opens u) +
    (rankF (labelForest u) * span 1 (10-opens u) + within ⟨1,crossing p,[]⟩))

theorem markedEq (p : Forest) {u : Word} (hu : Legal u) :
    markedIndex p u = rank (longKey p u) := by
  rw [rank_tag hu (show (longKey p u).label = tag u from rfl)]
  have ne := Nat.ne_of_gt (tag_pos u)
  simp only [markedIndex,longKey,within,bottom_weight,kind_tag,localRank,bare,ite_eq_right ne,
    ite_eq_right (by decide : (1 : Nat) ≠ 0),show kind 1 = 1 from rfl]

def direct (d : Tables) (w : Word) : Option Int :=
  if w = [] then some (finish 0) else
    let a := parse w
    let i := if opens w < 10 then within (shortKey a.front)
      else markedIndex a.front (a.rest.getD [])
    (fetchBlock d i).map fun b => jump b 0
/-- On valid codes the direct address lookup agrees with `readRoot`, including a missing result. -/
theorem directEq (d : Tables) {w : Word} (hw : w ∈ codes) :
    direct d w = readRoot d w := by
  by_cases emp : w = []
  · subst w
    rfl
  rw [direct,ite_eq_right emp,readRoot]
  rcases codes_mem.mp hw with hs | hl
  · obtain ⟨f,rfl,lt,hp⟩ := short_form hs
    have ne : f ≠ .z := by rintro rfl; exact emp rfl
    simp only [short_root ne lt,hp,ite_eq_left hs.2.2,
      rank_unit (k := shortKey f) rfl]
  obtain ⟨p,u,rfl,hu,he,hp⟩ := long_form hl
  have high := Nat.not_lt.mpr (Nat.le_of_eq hl.2.2.symm)
  simp only [long_root hu he,hp,ite_eq_right high,Option.getD_some,markedEq p hu]

def seedAt (d : Tables) (p : Plan) (w : Word) :=
  match direct d w with
  | none => false
  | some a => Mask.need p false a

theorem seedEq (d : Tables) (p : Plan) {w : Word} (hw : w ∈ codes) :
    seedAt d p w = rootOK d p w := by
  rw [seedAt,directEq d hw,rootOK]
  cases readRoot d w <;> rfl

end PayShard
