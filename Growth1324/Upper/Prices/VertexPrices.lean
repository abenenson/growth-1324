import Growth1324.Upper.Prices.RootIndex

open StanleyWilf RootCut
open Contour (Word)
noncomputable section
namespace RootBinding

theorem undo (w : Word) : bits (bits w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change (!(!b)) :: bits (bits w) = b::w
    simp [ih]

theorem member (f : Forest) : bits (key f) ∈ Graph.codes := by
  by_cases h : vertices f < 10
  · rw [key,Ledger.short h,path]
    exact Graph.codes_mem.mpr (.inl (Graph.short_spell ((count f).trans_lt h)).1)
  have big := Nat.le_of_not_lt h
  obtain ⟨p,c,d,u,rfl,w,m⟩ := RootCut.long f big
  exact Graph.Binding.Mask.root_member (long big w m)

def front (w : Word) := unpack (Graph.parse (bits w)).front

theorem smallFront {f : Forest} (h : vertices f < 10) : front (key f) = f := by
  rw [front,key,Ledger.short h,path,(Graph.short_spell ((count f).trans_lt h)).2]
  exact left f

theorem largeFront {p c d : Forest} {u : Word} (h : 10 ≤ vertices (p.join (.node c d)))
    (w : key (p.join (.node c d)) = p.path ++ true::u) (m : RootStep.Matches c u) :
    front (key (p.join (.node c d))) = p := by
  have sz : Contour.size (key (p.join (.node c d))) = 10 :=
    (Ledger.sizeCode _).trans (min_eq_right h)
  rw [w] at sz
  have len : Graph.vertices (pack p) + 1 + Graph.opens (bits u) = 10 := by
    rw [count,opens]
    simp only [Contour.size,List.count_append,List.count_cons_self] at sz
    unfold vertices Contour.size
    omega
  have eq : bits (p.path ++ true :: u) = Graph.spell (pack p) ++ false :: bits u := by
    rw [← path]
    simp [bits]
  rw [front,w,eq,(Graph.long_spell (legal m) len).2]
  exact left p

variable (H : Word → ℝ)

def rate (w : Word) := H w / RootStep.roots H (front w)

variable (hp : ∀ f, 0 < H (key f))
include hp

theorem rootPos (f : Forest) : 0 < RootStep.roots H f := by
  induction f with
  | nil => exact zero_lt_one
  | node c d _ ih => exact mul_pos (hp c) ih

theorem ratePos (f : Forest) : 0 ≤ rate H (key f) := by
  exact (div_pos (hp f) (rootPos H hp _)).le

theorem priceShort : RootStep.ShortPrice (rate H) H := by
  intro f h
  rw [rate,smallFront h,div_mul_cancel₀ _ (rootPos H hp f).ne']

theorem priceLong : RootStep.LongPrice (rate H) H := by
  intro p c d u h w m
  rw [rate,largeFront h w m,div_mul_cancel₀ _ (rootPos H hp p).ne']

end RootBinding
