module
prelude
public import Growth1324.Upper.Keys.Ranks.Stacks

@[expose] public section
namespace Graph

def units := span 0 9
def groupWidth (d : Nat) := catalan d * span 1 (10-d)
def marked := total groupWidth 10
def cardinal := units + marked

theorem unit_count : units = 97269 := by
  decide +kernel

theorem marked_count : marked = 422929 := by
  decide +kernel

theorem key_count : cardinal = 520198 := by
  rw [cardinal,unit_count,marked_count]

/-- The tag gives the lexicographic lookup, not the Catalan digit. -/
def lookupLabel (l : Nat) := (([] :: letters)[l-1]?).getD []

def offset (l : Nat) :=
  if l = 0 then 0 else
    let u := lookupLabel l
    let d := opens u
    units + (total groupWidth d + rankF (labelForest u) * span 1 (10-d))

def rank (k : Key) := offset k.label + within k

def decodeGroup (a : Nat) :=
  let p := splitAt groupWidth 10 a
  let width := span 1 (10-p.1)
  let u := cutLabel (unrankF p.1 (p.2/width))
  fromClass (tag u) (10-p.1) (p.2%width)

def unrank (a : Nat) :=
  if a < units then fromClass 0 9 a else decodeGroup (a-units)

theorem kind_tag (u : Word) : kind (tag u) = 1 := by
  exact ite_eq_right (Nat.ne_of_gt (tag_pos u))

theorem rank_unit {k : Key} (e : k.label = 0) : rank k = within k := by
  rw [rank,e,offset,ite_eq_left rfl,Nat.zero_add]

theorem rank_tag {k : Key} {u : Word} (hu : Legal u) (e : k.label = tag u) :
    rank k = units + (total groupWidth (opens u) +
      (rankF (labelForest u) * span 1 (10-opens u) + within k)) := by
  simp only [rank,e,offset,ite_eq_right (Nat.ne_of_gt (tag_pos u)),lookupLabel,tag_lookup hu,
    Option.getD_some,Nat.add_assoc]

theorem label_encode {u : Word} (hu : Legal u) :
    rankF (labelForest u) < catalan (opens u) ∧
      cutLabel (unrankF (opens u) (rankF (labelForest u))) = u := by
  rw [← (label_digit hu).1,forest_recover,cut_recover hu]
  exact ⟨(forest_encode _).1,rfl⟩

theorem label_decode {d c : Nat} (hd : d < 10) (hc : c < catalan d) :
    let u := cutLabel (unrankF d c)
    Legal u ∧ opens u = d ∧ rankF (labelForest u) = c := by
  obtain ⟨hv,hr⟩ := forest_inverse hc
  obtain ⟨hu,ho,hf⟩ := cut_label (Nat.lt_of_le_of_lt (Nat.le_of_eq hv) hd)
  exact ⟨hu,ho.trans hv,(congrArg rankF hf).trans hr⟩

end Graph
