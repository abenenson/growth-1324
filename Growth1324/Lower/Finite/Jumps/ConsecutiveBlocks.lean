module

public import Growth1324.Lower.Finite.Jumps.MarkedWordSum

/-! # Group marked increments into consecutive blocks

Collect each mark with all the ordinary jumps following it, up
to the next mark or the terminal gap. The initial ordinary run
is the contribution of the empty word.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Jump
open Finset
noncomputable section

variable {g : ℕ} {r : ℝ} (z d : ℝ) (p : Code)

def atStart (F : Test) (i : ℕ) :=
  read z d (p.take i) (fun w ↦ act z d (suffix p i) (fun a ↦ F (a :: w)))

def blockSum (F : Test) := ∑ i ∈ range p.length, atStart z d p F i

def atMark (F : Test) (i : ℕ) :=
  read z d (p.take i) (fun w ↦ raw (suffix p i) (fun a ↦ F (a :: w)))

theorem mark_sum (F : Test) :
    (∑ t ∈ jumps p, read z d (before p t) (fun w ↦ F (label p t :: w))) =
      ∑ i ∈ range p.length, atMark z d p F i := by
  rw [group p (fun a q ↦ read z d q (fun w ↦ F (a :: w)))]
  simp only [atMark,raw,read_sum]

theorem shift_nonempty (i : ℕ) :
    (behind (suffix p i) 1).image (offset i) = behind p (i+1) := by
  ext t
  rw [mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨h,e⟩ := mem_filter.mp hx
    have k := mem_filter.mp (mem_offset.mpr h)
    exact mem_filter.mpr ⟨k.1,by rw [offset_from (bounds h).1]; omega⟩
  intro ht
  obtain ⟨h,e⟩ := mem_filter.mp ht
  have hu : t ∈ behind p i := mem_filter.mpr ⟨h,by omega⟩
  rw [← map_behind] at hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  rw [offset_from (bounds hx).1] at e
  exact ⟨x,mem_filter.mpr ⟨hx,by omega⟩,rfl⟩

theorem at_step (hr : SmallRoot g r) (F : Test) (i : ℕ) :
    atStart (rate g) (den g r) p F i = atMark (rate g) (den g r) p F i +
      ∑ t ∈ behind p (i+1), single (rate g) (den g r) p t *
        atStart (rate g) (den g r) (before p t) F i := by
  rw [atStart]
  conv_lhs =>
    arg 4
    ext w
    rw [extend hr]
  rw [read_add,read_sum,← shift_nonempty p i,sum_image (offset_inj i).injOn]
  refine congrArg (_ + ·) (sum_congr rfl fun x hx ↦ ?_)
  have h := (mem_filter.mp hx).1
  rw [read_mul,atStart,single,single,offset_label h,offset_before h]
  have e : (before p (offset i x)).take i = p.take i := by
    rw [before,List.take_take,offset_from (bounds h).1,min_eq_left (by omega)]
  rw [e]

theorem block_step (hr : SmallRoot g r) (F : Test) :
    blockSum (rate g) (den g r) p F =
      (∑ i ∈ range p.length, atMark (rate g) (den g r) p F i) +
      ∑ t ∈ jumps p, single (rate g) (den g r) p t *
        blockSum (rate g) (den g r) (before p t) F := by
  rw [blockSum]
  simp only [at_step p hr,sum_add_distrib,behind,sum_filter]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun t ht ↦ ?_
  rw [← sum_filter,blockSum,mul_sum]
  have length : (range p.length).filter (fun i ↦ i+1 ≤ fromGap t) =
      range (before p t).length := by
    ext k
    rw [mem_filter,mem_range,mem_range,before,List.length_take]
    omega
  rw [length]

theorem blocks (hr : SmallRoot g r) (hp : Normal p) (F : Test) :
    read (rate g) (den g r) p F =
      run (rate g) (den g r) p * F [] + blockSum (rate g) (den g r) p F := by
  induction p using WellFounded.induction (measure (fun a : Code ↦ a.length)).wf with
  | h p ih =>
    rw [arrive,mark_sum,last_run hr hp,block_step p hr]
    have eq (t : Index) (ht : t ∈ jumps p) :
        read (rate g) (den g r) (before p t) F =
          run (rate g) (den g r) (before p t) * F [] +
          blockSum (rate g) (den g r) (before p t) F :=
      ih _ (shorter ht).2 (hp.take _)
    rw [sum_congr rfl fun t ht ↦ congrArg (single (rate g) (den g r) p t * ·) (eq t ht)]
    simp only [mul_add,sum_add_distrib,add_mul,one_mul,sum_mul,mul_assoc]
    ring

end
end Domino.Checker.Direct.Cuts.Jump
