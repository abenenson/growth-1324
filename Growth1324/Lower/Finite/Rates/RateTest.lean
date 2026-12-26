module

public import Growth1324.Lower.Finite.Rates.PlaceReads

/-! Reduction from the positional tests to the packed rate law. Only rate fields are
used in this projection. In particular there is no claim about a payment or floor. -/
@[expose] public section
namespace Domino.Motif.Bind.Rule.Real.Stored
open PackedSite

def pos (f : Forest) := (placeBy names widths f).getD 60000

theorem pos_label {i : ℕ} (hi : i < 60000) : pos (label i) = i := by
  rw [pos, label_found hi]
  rfl

theorem pos_nil : pos .nil = 0 := pos_label (i := 0) (by decide)

theorem pos_parent {i : ℕ} (hi : i < 60000) : pos (promote (label i)) = parent i := by
  rcases i.eq_zero_or_pos with rfl|h
  · exact pos_nil
  rw [label_promotes h hi, pos_label (drop_lt h hi), parent, ite_eq_right h.ne']

/-- The packed source projects only labels, their lookup and header entries.
The one dummy mark is never used by the rate law. -/
def source (data : ℕ → ℕ) : Source :=
  ⟨60000,1,label,pos,fun i ↦ header7 (data i),fun _ ↦ [],fun _ ↦ 0,fun _ ↦ 0,fun _ ↦ 0,0,[]⟩

def book (data : ℕ → ℕ) : Book :=
  ⟨source data,⟨60000,1,80,base,0,0,fun _ ↦ 0,fun i ↦ row (data i)⟩⟩

theorem covers (data : ℕ → ℕ) : Covers (source data) menu := by
  refine ⟨menu_card, fun _ hi ↦ label_mem hi, ?_⟩
  intro f hf
  obtain ⟨i,hi,rfl⟩ := mem_menu.mp hf
  change pos (label i) < 60000 ∧ label (pos (label i)) = label i
  rw [pos_label hi]
  exact ⟨hi,rfl⟩

theorem up_mono {x y : ℕ} (h : x ≤ y) : up x ≤ up y :=
  Int.ofNat_le.mpr (Nat.mul_le_mul_right 10000 h)

private theorem mode_sound {v u c : ℕ} (h : modeTest v u c = true) :
    baseN ≤ up v ∧ up v ≤ up u ∧ up v ≤ up c := by
  simp only [modeTest, Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨up_base.ge.trans (up_mono h.1.1), up_mono h.1.2, up_mono h.2⟩

theorem depth_sound {x y d : ℕ} (h : depthTest x y d = true) :
    (capAt (row x) d = capFrom (header7 x d) d ∧
      upperAt (row x) d < 2^44 ∧ capAt (row x) d < 2^44) ∧
    (∀ b, baseN ≤ up (rateAt (row x) b d) ∧
      up (rateAt (row x) b d) ≤ up (upperAt (row x) d) ∧
      up (rateAt (row x) b d) ≤ up (capAt (row x) d)) ∧
    (up (upperAt (row x) d) ≤ up (upperAt (row y) d) ∧
      up (capAt (row x) d) ≤ up (capAt (row y) d)) := by
  simp only [depthTest, Shard.force_eq, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.ble_eq] at h
  refine ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩,?_,up_mono h.2.1,up_mono h.2.2⟩
  intro b
  cases b
  · exact mode_sound h.1.2.1
  · exact mode_sound h.1.2.2

theorem depth_of_pass {data : ℕ → ℕ} {i : ℕ} (h : Pass data i) {d : ℕ} (hd : d < 5) :
    depthTest (data i) (data (parent i)) d = true := by
  have v := (Bool.and_eq_true_iff.mp (pass_eq.mp h)).2
  simp only [Bool.and_eq_true] at v
  obtain rfl|rfl|rfl|rfl|rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
  · exact v.1.1.1.1
  · exact v.1.1.1.2
  · exact v.1.1.2
  · exact v.1.2
  · exact v.2

theorem row_ok {data : ℕ → ℕ} {i : ℕ} (hi : i < 60000) (h : Pass data i) :
    ratesOK (book data) (label i) = true := by
  have bounds := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (pass_eq.mp h)).1).2
  simp only [Bool.and_eq_true, Nat.blt_eq] at bounds
  have r : rowOf (book data) (label i) = row (data i) :=
    congrArg (fun j ↦ row (data j)) (pos_label hi)
  have t : rowOf (book data) (promote (label i)) = row (data (parent i)) :=
    congrArg (fun j ↦ row (data j)) (pos_parent hi)
  have e : (book data).src.index (label i) = i := pos_label hi
  simp only [ratesOK, r, t, e, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨by change narrow 0 = true; decide +kernel,by change 0 < 2^47; decide,
    bounds.1.1.2,bounds.1.2,bounds.2⟩,?_⟩
  apply List.all_eq_true.mpr
  intro d hd
  obtain ⟨hdr,bm,pr⟩ := depth_sound (depth_of_pass h (List.mem_range.mp hd))
  simp only [Bool.and_eq_true,both,decide_eq_true_eq]
  exact ⟨⟨hdr,bm false,bm true⟩,pr⟩

theorem root_ok {data : ℕ → ℕ} (hn : every 5 (fun j ↦
    both (fun b ↦ decide (up (rateAt (row (data 0)) b j) = baseN)) &&
    every 5 fun i ↦ decide (0 < i → i ≤ j → up (capAt (row (data 0)) j) ≤
      up (capAt (row (data 0)) i))) = true) : nilOK (book data) = true := by
  have r : rowOf (book data) .nil = row (data 0) :=
    congrArg (fun j ↦ row (data j)) pos_nil
  unfold nilOK
  rw [r]
  exact hn

theorem law {data : ℕ → ℕ} (ok : Places (Pass data) 0 60000) (hn : nilOK (book data) = true) :
    RateLaw menu (ratesOf (book data)) :=
  rates_sound (covers data) hn (fun i hi ↦ row_ok hi (ok i (Nat.zero_le _) hi))

end Domino.Motif.Bind.Rule.Real.Stored
