module
prelude
public import Growth1324.Upper.Keys.Ranks.CatalanDigits

@[expose] public section
namespace Graph
open Forest

def kind (l : Nat) := if l = 0 then 0 else 1

def strip : Forest → Forest
  | z => z
  | n _ z => z
  | n x (n a b) => n x (strip (n a b))

theorem strip_cross (p : Forest) : strip (crossing p) = p := by
  induction p with
  | z => rfl
  | n x y _ ih =>
    change strip (n x (crossing y)) = n x y
    cases e : crossing y with
    | z => have := cross_size y; rw [e,vertices] at this; omega
    | n a b => rw [strip,← e,ih]

def bare (l : Nat) (f : Forest) := if l = 0 then f else strip f
def restore (l : Nat) (p : Forest) := if l = 0 then p else crossing p

theorem bare_spec {l : Nat} {f : Forest} (h : Proper l f []) :
    vertices (bare l f) = vertices f - kind l ∧ restore l (bare l f) = f := by
  by_cases e : l = 0
  · simp [bare,kind,restore,e]
  obtain ⟨p,rfl⟩ := h.2.resolve_left e
  simp [bare,kind,restore,e,strip_cross,cross_size]

theorem restore_spec {s l : Nat} {p : Forest} (h : vertices p = s+1 - kind l) :
    Proper l (restore l p) [] ∧ vertices (restore l p) = s+1 ∧ bare l (restore l p) = p := by
  by_cases e : l = 0
  · simp only [kind,e,ite_true,Nat.sub_zero] at h
    have hn : p ≠ z := by rintro rfl; rw [vertices] at h; omega
    exact ⟨⟨by simpa [restore,e] using hn,.inl e⟩,by simpa [restore,e] using h,
      by simp [bare,restore,e]⟩
  · simp only [kind,ite_eq_right e,Nat.add_sub_cancel] at h
    have hn : crossing p ≠ z := by cases p <;> simp [crossing,joinF]
    rw [restore,ite_eq_right e]
    exact ⟨⟨hn,.inr ⟨p,rfl⟩⟩,by rw [cross_size,h],by simp [bare,e,strip_cross]⟩

/-- For weight s+1, index i means an active forest of i+1 vertices.
Costs include one unit for the saved frame. -/
def widths (c : Nat → Nat) (s i : Nat) :=
  (c (s-(i+1)) * catalan (i+1)) * 8

def layerStep (j : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | s+1, c => catalan (s+1-j) + total (widths c s) s

def layer (j : Nat) := value (layerStep j)

theorem layer_succ (j s : Nat) :
    layer j (s+1) = catalan (s+1-j) + total (widths (layer j) s) s := by
  change catalan (s+1-j) + total (widths (tab (layerStep j) (s+1)) s) s = _
  apply congrArg (Nat.add _)
  apply total_congr
  intro i _
  unfold widths
  rw [tab_get _ (by omega)]
  rfl

def localRank (l : Nat) : Forest → Stack → Nat
  | x, [] => rankF (bare l x)
  | x, (y,r)::st =>
    let s := vertices x + weight ⟨l,y,st⟩
    catalan (s+1-kind l) +
      (total (widths (layer (kind l)) s) (vertices x - 1) +
        ((localRank l y st * catalan (vertices x) + rankF x) * 8 + r))

def rebuild (l : Nat) : Nat → Nat → Nat → Forest × Stack
  | 0, _, _ | _+1, 0, _ => (z,[])
  | fuel+1, s+1, a =>
    let c := catalan (s+1-kind l)
    if a < c then (restore l (unrankF (s+1-kind l) a),[]) else
      let p := splitAt (widths (layer (kind l)) s) s (a-c)
      let d := catalan (p.1+1)
      let q := rebuild l fuel (s-(p.1+1)) (p.2/8/d)
      (unrankF (p.1+1) (p.2/8%d),(q.1,p.2%8)::q.2)

theorem bottom_weight (l : Nat) (x : Forest) : weight ⟨l,x,[]⟩ = vertices x := by
  rfl

theorem proper_pos {l : Nat} {x : Forest} {st : Stack} (h : Proper l x st) :
    0 < weight ⟨l,x,st⟩ := by
  have := vertices_pos (proper_active h)
  simp only [weight,size]
  omega

theorem local_bottom {l : Nat} {x : Forest} (h : Proper l x []) :
    localRank l x [] < layer (kind l) (vertices x) ∧
    ∀ fuel, vertices x ≤ fuel → rebuild l fuel (vertices x) (localRank l x []) = (x,[]) := by
  obtain ⟨hv,hr⟩ := bare_spec h
  have pos := vertices_pos h.1
  have lt := (forest_encode (bare l x)).1
  rw [hv] at lt
  have eq := forest_recover (bare l x)
  rw [hv] at eq
  rw [localRank]
  cases e : vertices x with
  | zero => omega
  | succ s =>
    rw [e] at lt eq
    rw [layer_succ]
    refine ⟨by omega,?_⟩
    intro fuel hf
    cases fuel with
    | zero => omega
    | succ fuel => simp only [rebuild,ite_eq_left lt,eq,hr]

end Graph
