module

public import Growth1324.Lower.Finite.Copies.Gaps.DeletionPath

/-! # Original and current gap numbers

A record lists the deleted gaps by their numbers in the served code. A path of
deletions uses the number in the code at hand, which drops by one for every
smaller gap already gone. `current` converts the first numbering into the
second. `origin` maps surviving gaps back. For distinct deletions the kept gaps are the unlisted ones,
so the kept gaps can be compared with a stored mask.
-/
@[expose] public section
namespace Domino.Checker.Direct.Cuts.Copy
open Finset

variable {p : Code} {e : ℕ → ℕ} {gone os ks : List ℕ} {k n : ℕ}

/-- The present number of gap `k` once the gaps `gone` are deleted. -/
def now (gone : List ℕ) (k : ℕ) : ℕ := k - (gone.filter fun j ↦ decide (j < k)).length

/-- A list of original gaps, in the order of deletion, as present numbers. -/
def current : List ℕ → List ℕ → List ℕ
  | _, [] => []
  | gone, k::os => now gone k :: current (k::gone) os

/-- The original number of gap `j` of the code left by a path. -/
def origin : List ℕ → ℕ → ℕ
  | [], j => j
  | k::ks, j => skip k (origin ks j)

/-- The original numbers of all gaps left by a path. -/
def names (p : Code) (ks : List ℕ) : List ℕ :=
  (List.range ((erases p ks).length+1)).map (origin ks)

theorem origin_strict : ∀ ks : List ℕ, StrictMono (origin ks)
  | [] => strictMono_id
  | k::ks => (skip_strict k).comp (origin_strict ks)

/-- The values of `e` are the numbers outside `gone`. -/
def Misses (e : ℕ → ℕ) (gone : List ℕ) : Prop := ∀ j, (∃ i, e i = j) ↔ j ∉ gone

theorem misses_nil : Misses id [] := fun j ↦ ⟨fun _ ↦ List.not_mem_nil,fun _ ↦ ⟨j,rfl⟩⟩

theorem skip_ne (k j : ℕ) : skip k j ≠ k := by
  unfold skip
  split <;> omega

theorem skip_hit {j : ℕ} (h : j ≠ k) : ∃ i, skip k i = j := by
  rcases Nat.lt_or_gt_of_ne h with lt|gt
  · exact ⟨j,ite_eq_left lt⟩
  · refine ⟨j-1,?_⟩
    unfold skip
    split <;> omega

/-- The present number leads back to the original one. -/
theorem now_spec (strict : StrictMono e) (miss : Misses e gone) (nodup : gone.Nodup)
    (hk : k ∉ gone) : e (now gone k) = k := by
  obtain ⟨i,hi⟩ := (miss k).mpr hk
  have cover : range k = (range i).image e ∪
      (gone.filter fun j ↦ decide (j < k)).toFinset := by
    ext j
    simp only [mem_union,mem_image,mem_range,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    constructor
    · intro hj
      by_cases g : j ∈ gone
      · exact .inr ⟨g,hj⟩
      obtain ⟨a,ha⟩ := (miss j).mpr g
      refine .inl ⟨a,strict.lt_iff_lt.mp ?_,ha⟩
      rw [ha,hi]
      exact hj
    · rintro (⟨a,ha,rfl⟩|⟨_,h⟩)
      · rw [← hi]
        exact strict ha
      · exact h
  have apart : Disjoint ((range i).image e) (gone.filter fun j ↦ decide (j < k)).toFinset := by
    refine disjoint_left.mpr fun j hj hg ↦ ?_
    obtain ⟨a,_,ha⟩ := mem_image.mp hj
    exact (miss j).mp ⟨a,ha⟩ (List.mem_of_mem_filter (List.mem_toFinset.mp hg))
  have count := congrArg card cover
  rw [card_union_of_disjoint apart,card_image_of_injective _ strict.injective,card_range,card_range,
    List.toFinset_card_of_nodup (nodup.filter _)] at count
  have e' : now gone k = i := by
    unfold now
    omega
  rw [e',hi]

theorem Misses.step (strict : StrictMono e) (miss : Misses e gone) (nodup : gone.Nodup)
    (hk : k ∉ gone) : Misses (e ∘ skip (now gone k)) (k::gone) := by
  have at_k := now_spec strict miss nodup hk
  intro j
  rw [List.mem_cons,not_or]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨fun h ↦ skip_ne _ _ (strict.injective (h.trans at_k.symm)),(miss _).mp ⟨_,rfl⟩⟩
  · rintro ⟨ne,hj⟩
    obtain ⟨i,rfl⟩ := (miss j).mpr hj
    obtain ⟨a,ha⟩ := skip_hit (k := now gone k) (j := i) fun h ↦ ne (h ▸ at_k)
    exact ⟨a,congrArg e ha⟩

theorem misses_current : ∀ (os gone : List ℕ) (e : ℕ → ℕ), StrictMono e → Misses e gone →
    gone.Nodup → os.Nodup → (∀ k ∈ os, k ∉ gone) →
      ∀ j, (∃ i, e (origin (current gone os) i) = j) ↔ j ∉ gone ∧ j ∉ os
  | [], gone, e, _, miss, _, _, _ => fun j ↦ by simpa [current,origin] using miss j
  | k::os, gone, e, strict, miss, nodup, once, new => fun j ↦ by
    have hk := new k List.mem_cons_self
    obtain ⟨k_os,once⟩ := List.nodup_cons.mp once
    have t := misses_current os (k::gone) (e ∘ skip (now gone k)) (strict.comp (skip_strict _))
      (miss.step strict nodup hk) (List.nodup_cons.mpr ⟨hk,nodup⟩) once (fun a ha ↦ by
        rw [List.mem_cons,not_or]
        exact ⟨fun h ↦ k_os (h ▸ ha),new a (List.mem_cons_of_mem _ ha)⟩) j
    refine t.trans ?_
    simp only [List.mem_cons,not_or]
    tauto

/-- **What a converted path keeps.** Some gap left by the path has the original
number `j` exactly when `j` is not on the list, assuming no repeats. -/
theorem kept_iff (once : os.Nodup) (j : ℕ) :
    (∃ i, origin (current [] os) i = j) ↔ j ∉ os :=
  (misses_current os [] id strictMono_id misses_nil List.nodup_nil once
    (fun _ _ ↦ List.not_mem_nil) j).trans (and_iff_right List.not_mem_nil)

theorem inner_current : ∀ (os gone : List ℕ) (e : ℕ → ℕ) (q : Code), StrictMono e →
    Misses e gone → gone.Nodup → os.Nodup → (∀ k ∈ os, k ∉ gone) → 0 ∉ gone →
      n ∉ gone → e q.length = n → (∀ k ∈ os, 0 < k ∧ k < n) → inner q (current gone os) = true
  | [], _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k::os, gone, e, q, strict, miss, nodup, once, new, zero, top, size, inside => by
    have hk := new k List.mem_cons_self
    obtain ⟨k0,kn⟩ := inside k List.mem_cons_self
    obtain ⟨k_os,once⟩ := List.nodup_cons.mp once
    have at_k := now_spec strict miss nodup hk
    have at_zero : e 0 = 0 := by
      obtain ⟨i,hi⟩ := (miss 0).mpr zero
      exact Nat.eq_zero_of_le_zero ((strict.monotone (Nat.zero_le i)).trans_eq hi)
    have pos : 0 < now gone k := strict.lt_iff_lt.mp (by rw [at_zero,at_k]; exact k0)
    have low : now gone k < q.length := strict.lt_iff_lt.mp (by rw [at_k,size]; exact kn)
    rw [current,inner,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨⟨pos,low⟩,inner_current os (k::gone) (e ∘ skip (now gone k)) _
      (strict.comp (skip_strict _)) (miss.step strict nodup hk)
      (List.nodup_cons.mpr ⟨hk,nodup⟩) once (fun a ha ↦ ?_) ?_ ?_ ?_
      fun a ha ↦ inside a (List.mem_cons_of_mem _ ha)⟩
    · rw [List.mem_cons,not_or]
      exact ⟨fun h ↦ k_os (h ▸ ha),new a (List.mem_cons_of_mem _ ha)⟩
    · rw [List.mem_cons,not_or]
      exact ⟨k0.ne,zero⟩
    · rw [List.mem_cons,not_or]
      exact ⟨kn.ne',top⟩
    · have s : skip (now gone k) (q.length-1) = q.length := by
        unfold skip
        split <;> omega
      change e (skip _ (erase _ q).length) = n
      rw [length_erase,s,size]

/-- Distinct interior gaps convert to a path that deletes interior gaps only. -/
theorem inner_of_order (once : os.Nodup) (inside : ∀ k ∈ os, 0 < k ∧ k < p.length) :
    inner p (current [] os) = true :=
  inner_current os [] id p strictMono_id misses_nil List.nodup_nil once
    (fun _ _ ↦ List.not_mem_nil) List.not_mem_nil List.not_mem_nil rfl inside

/-- The kept gaps carry the source into the served code. No barrier tightens. -/
theorem erases_embeds : ∀ (ks : List ℕ) {p : Code}, inner p ks = true →
    Embeds (origin ks) (erases p ks) p ∧ origin ks (erases p ks).length = p.length
  | [], _, _ => ⟨⟨strictMono_id,le_rfl,fun _ _ ↦ le_rfl⟩,rfl⟩
  | k::ks, p, ok => by
    rw [inner,Bool.and_eq_true,decide_eq_true_eq] at ok
    have d := erase_deletes ok.1.1 ok.1.2
    obtain ⟨h,size⟩ := erases_embeds ks ok.2
    have ends : skip k (origin ks (erases (erase k p) ks).length) = p.length := by
      rw [size]
      exact d.ends.2
    refine ⟨⟨origin_strict (k::ks),ends.le,fun j hj ↦ ?_⟩,ends⟩
    exact (d.embeds.barrier _ (h.within hj)).trans ((skip_strict k).monotone (h.barrier j hj))

/-- The mask of a converted path is the complement of the deleted gaps. -/
theorem mem_names (once : os.Nodup) (inside : ∀ k ∈ os, 0 < k ∧ k < p.length) {j : ℕ} :
    j ∈ names p (current [] os) ↔ j ≤ p.length ∧ j ∉ os := by
  have size := (erases_embeds _ (inner_of_order once inside)).2
  have strict := origin_strict (current [] os)
  rw [names,List.mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨?_,(kept_iff once _).mp ⟨i,rfl⟩⟩
    rw [← size]
    exact strict.monotone (Nat.le_of_lt_succ (List.mem_range.mp hi))
  · rintro ⟨le,hj⟩
    obtain ⟨i,rfl⟩ := (kept_iff once j).mpr hj
    refine ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le (strict.le_iff_le.mp ?_)),rfl⟩
    rw [size]
    exact le

end Domino.Checker.Direct.Cuts.Copy
