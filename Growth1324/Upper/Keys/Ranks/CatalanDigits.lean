module
prelude
public import Growth1324.Upper.Keys.Ranks.CatalanBlocks

@[expose] public section
namespace Graph
open Forest

def convolution (c : Nat → Nat) (s i : Nat) := c i * c (s-i)

def catStep : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | s+1, c => total (convolution c s) (s+1)

def catalan := value catStep

theorem catalan_succ (s : Nat) :
    catalan (s+1) = total (convolution catalan s) (s+1) := by
  change total (convolution (tab catStep (s+1)) s) (s+1) = _
  apply total_congr
  intro i hi
  unfold convolution
  rw [tab_get _ hi,tab_get _ (by omega)]
  rfl

def rankF : Forest → Nat
  | z => 0
  | n x y =>
    total (convolution catalan (vertices x + vertices y)) (vertices x) +
      (rankF x * catalan (vertices y) + rankF y)

def grow : Nat → Nat → Nat → Forest
  | 0, _, _ | _+1, 0, _ => z
  | fuel+1, s+1, a =>
    let p := splitAt (convolution catalan s) (s+1) a
    let j := s - p.1
    n (grow fuel p.1 (p.2 / catalan j)) (grow fuel j (p.2 % catalan j))

def unrankF (s a : Nat) := grow s s a

theorem forest_encode (f : Forest) :
    rankF f < catalan (vertices f) ∧
      ∀ fuel, vertices f ≤ fuel → grow fuel (vertices f) (rankF f) = f := by
  induction f with
  | z =>
    refine ⟨Nat.zero_lt_one,?_⟩
    intro fuel _
    cases fuel <;> rfl
  | n x y ihx ihy =>
    obtain ⟨lt,div,rem⟩ := pair_encode ihx.1 ihy.1
    have h : rankF x * catalan (vertices y) + rankF y <
        convolution catalan (vertices x + vertices y) (vertices x) := by
      rw [convolution,Nat.add_sub_cancel_left]
      exact lt
    obtain ⟨lb,eq⟩ := block_encode (m := vertices x + vertices y + 1) (by omega) h
    rw [vertices,catalan_succ,rankF]
    refine ⟨lb,?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [grow,eq,Nat.add_sub_cancel_left,div,rem,ihx.2 fuel (by omega),ihy.2 fuel (by omega)]

theorem forest_decode {s a fuel : Nat} (hf : s ≤ fuel) (ha : a < catalan s) :
    vertices (grow fuel s a) = s ∧ rankF (grow fuel s a) = a := by
  induction fuel generalizing s a with
  | zero =>
    have es : s = 0 := by omega
    subst s
    change a < 1 at ha
    exact ⟨rfl,show 0 = a by omega⟩
  | succ fuel ih =>
    cases s with
    | zero =>
      change a < 1 at ha
      exact ⟨rfl,show 0 = a by omega⟩
    | succ s =>
      rw [catalan_succ] at ha
      obtain ⟨i,j,e,hi,hj,ea⟩ := block_decode ha
      unfold convolution at hj
      obtain ⟨hx,hy,ep⟩ := pair_decode hj
      obtain ⟨vx,rx⟩ := ih (by omega) hx
      obtain ⟨vy,ry⟩ := ih (by omega) hy
      have es : i + (s-i) = s := by omega
      simp only [grow,e,vertices,rankF,vx,vy,rx,ry,es,ep,ea,and_self]

theorem forest_inverse {s a : Nat} (h : a < catalan s) :
    vertices (unrankF s a) = s ∧ rankF (unrankF s a) = a := by
  exact forest_decode (Nat.le_refl _) h

theorem forest_recover (f : Forest) : unrankF (vertices f) (rankF f) = f := by
  exact (forest_encode f).2 _ (Nat.le_refl _)

def cutLabel (f : Forest) := through (vertices f) (spell f)

theorem closes_only {w : Word} (h : opens w = 0) : List.replicate w.length true = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => rw [opens] at h; omega
    | true => rw [List.length_cons,List.replicate_succ,ih h]

/-- For every forest with fewer than ten vertices, `cutLabel` gives a legal word that reconstructs it. -/
theorem cut_label {f : Forest} (h : vertices f < 10) :
    Legal (cutLabel f) ∧ opens (cutLabel f) = vertices f ∧ labelForest (cutLabel f) = f := by
  obtain ⟨ho,hn⟩ := forest_stats f
  obtain ⟨hs,hp⟩ := short_spell h
  have eq : ∃ v, spell f = cutLabel f ++ v ∧ Legal (cutLabel f) ∧
      opens (cutLabel f) = vertices f := by
    by_cases e : vertices f = 0
    · rw [cutLabel,e,through_zero]
      exact ⟨spell f,rfl,⟨rfl,.inl rfl,by decide⟩,rfl⟩
    obtain ⟨a,b,c,v,d⟩ := through_spec (show 0 < vertices f by omega) (Nat.le_of_eq ho.symm)
    unfold cutLabel
    exact ⟨v,d,⟨by omega,.inr c,by omega⟩,a⟩
  obtain ⟨v,hv,hu,he⟩ := eq
  have hl := hs.2.1
  rw [hv,opens_append] at ho
  rw [hv,List.length_append,opens_append] at hl
  have ev : opens v = 0 := by omega
  have len : 2 * opens (cutLabel f) - (cutLabel f).length = v.length := by omega
  refine ⟨hu,he,?_⟩
  rw [labelForest,len,closes_only ev,← hv,hp]

theorem cut_recover {u : Word} (hu : Legal u) : cutLabel (labelForest u) = u := by
  rw [cutLabel,(label_digit hu).1,(label_digit hu).2]

end Graph
