import Growth1324.Upper.Check.Contours.Rows.NaturalComparisons

/-! The lookup tables are ordinary inputs. Check both directions during traversal. -/
namespace ContourParts
open Contour Folded.Order

structure Directory where
  size : ℕ
  rank : State → ℕ
  read : ℕ → State

def hit (d : Directory) (s : State) : Bool :=
  decide (d.rank s < d.size ∧ d.read (d.rank s) = s)

def entry (d : Directory) (i : ℕ) (s : State) : Bool :=
  decide (d.rank s = i ∧ d.read i = s ∧
    hit d (advance s) = true ∧ hit d (enter (finish s)) = true)

def Indexed (d : Directory) (i : ℕ) (l : List State) : Prop :=
  ∀ j : Fin l.length, entry d (i + j.val) (l.get j) = true

theorem indexed_cons (d : Directory) (i : ℕ) (s : State) (l : List State) :
    Indexed d i (s :: l) ↔ entry d i s = true ∧ Indexed d (i+1) l := by
  constructor
  · intro h
    refine ⟨h 0,fun j => ?_⟩
    rw [Nat.add_assoc,Nat.add_comm 1]
    exact h j.succ
  rintro ⟨a,b⟩ j
  refine Fin.cases a (fun k => ?_) j
  have e := b k
  rw [Nat.add_assoc,Nat.add_comm 1] at e
  exact e

theorem inventory_of_index {d : Directory} {l : List State}
    (startOK : hit d (enter start) = true) (size : l.length = d.size)
    (rows : Indexed d 0 l) : inventory l = true := by
  have fields (j : Fin l.length) : d.rank (l.get j) = j.val ∧ d.read j.val = l.get j ∧
      hit d (advance (l.get j)) = true ∧ hit d (enter (finish (l.get j))) = true := by
    have h := rows j
    rw [Nat.zero_add,entry,decide_eq_true_eq] at h
    exact h
  have sound (s : State) (h : hit d s = true) : s ∈ l := by
    rw [hit,decide_eq_true_eq,← size] at h
    let j : Fin l.length := ⟨d.rank s,h.1⟩
    exact List.mem_iff_get.mpr ⟨j,(fields j).2.1.symm.trans h.2⟩
  rw [inventory,decide_eq_true_eq,List.nodup_iff_injective_get,List.forall_mem_iff_get]
  refine ⟨fun i j e => Fin.ext ?_,sound _ startOK,fun j =>
    ⟨sound _ (fields j).2.2.1,sound _ (fields j).2.2.2⟩⟩
  exact (fields i).1.symm.trans ((congrArg d.rank e).trans (fields j).1)

/-- Choice is used only to prove existence, never by the checker. -/
theorem index_of_check {B : Book} {T : Tree} (h : check B T = true) :
    ∃ d, hit d (enter start) = true ∧ (order T).length = d.size ∧ Indexed d 0 (order T) := by
  let l := order T
  have all (s : State) : ∃ i : Fin l.length, l.get i = s := List.mem_iff_get.mp (cover h s)
  choose pos eq using all
  let d : Directory := ⟨l.length,fun s => (pos s).val,
    fun i => if hi : i < l.length then l.get ⟨i,hi⟩ else enter start⟩
  have reads (j : Fin l.length) : d.read j.val = l.get j := dite_eq_left j.isLt
  have ok (s : State) : hit d s = true := by
    rw [hit,decide_eq_true_eq]
    exact ⟨(pos s).isLt,(reads (pos s)).trans (eq s)⟩
  refine ⟨d,ok _,rfl,fun j => ?_⟩
  rw [Nat.zero_add,entry,decide_eq_true_eq]
  have same : pos (l.get j) = j := List.nodup_iff_injective_get.mp (unique h) (eq _)
  exact ⟨congrArg Fin.val same,reads j,ok _,ok _⟩

end ContourParts
