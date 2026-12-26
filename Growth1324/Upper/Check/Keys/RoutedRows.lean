import Growth1324.Upper.Check.Rows.Batches.DenseRows
import Growth1324.Upper.Keys.Scan.Octets

/-! The row test (`Assembly.allBlocks`) takes its routing codes from a row that the graph row check
(`Mask.blocksOK`) has passed. That check implies every clause of `routeOK` for those codes. -/
namespace Assembly
open Graph.Binding Graph.Binding.Mask

variable {d : Tables} {p : Graph.Binding.Mask.Plan} {strict : Bool} {c : ℕ}

/-- The only code vector that an accepted row can carry. -/
def codeOf (d : Tables) (c : ℕ) (j : Fin 8) : ℤ := (Tv d c j).getD 0

theorem route_iff (ok : blockOK d p strict c = true) {t : Bool} {z : Fin 8 → ℤ} :
    routeOK d p c t z = true ↔ t = p.coarse c ∧ z = codeOf d c := by
  rw [routeOK,decide_eq_true_eq]
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨ht,funext fun j => by simp [codeOf,(h j).1]⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨rfl,fun j => ?_⟩
    obtain ⟨_,_,_,_,_,_,_,all⟩ := block_specification ok
    obtain ⟨z,hz,_⟩ := all j
    have e : codeOf d c j = z := by simp [codeOf,hz]
    rw [e]
    exact ⟨hz,(slot_checked ok hz).1⟩

/-- Without the graph row check a missing row is still rejected by the old test. -/
theorem route_missing (none' : d.rows c = none) (t : Bool) (z : Fin 8 → ℤ) :
    routeOK d p c t z ≠ true := by
  intro h
  rw [routeOK,decide_eq_true_eq] at h
  have e := (h.2 0).1
  simp [Tv,none'] at e

/-- The graph row check bounds every entry of its row, so packing loses no row that passes it.
Together with `encode_blk` the packed tables agree with `d` at every address
that an accepted packet may read. -/
theorem encode_checked (ok : blockOK d p strict c = true) :
    (KeyPack.tables (KeyPack.encode d)).rows c = d.rows c := by
  obtain ⟨_,_,_,_,row,hr,len,all⟩ := block_specification ok
  refine KeyPack.encode_rows hr len fun q => ?_
  obtain ⟨z,hz,_⟩ := all q
  have read : row[q.val]? = some z := by
    rw [Tv,hr] at hz
    exact hz
  refine ⟨z,read,?_⟩
  rcases Graph.Binding.Mask.decode (slot_checked ok hz).1 with ⟨u,rfl,h⟩ | ⟨a,v,rfl,h⟩
  · have le : u ≤ 6918 := h.1
    unfold Graph.Binding.finish
    omega
  · have la : a < 392348 := h.1.1
    have lv : v < 8 := h.1.2.1
    unfold Graph.Binding.jump
    omega

/-- A packed row below `2^176` supplies its codes directly. -/
theorem codeOf_packed {S : KeyPack.Store} (h : S.row c < 2^176) (j : Fin 8) :
    codeOf (KeyPack.tables S) c j = ((Word22.field (S.row c) j.val : ℕ) : ℤ) - 6918 := by
  change (((KeyPack.rowList (S.row c)).bind fun row => row[j.val]?).getD 0) = _
  rw [KeyPack.rowList,ite_eq_left h,Option.bind_some,List.getElem?_ofFn,dite_eq_left j.isLt]
  rfl

end Assembly

namespace BatchZ
open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ

variable {z : Sharded.Input} (a : PlanZ z) (v : ReadZ.PlanR a) (t : Bool)

/-- The batch member test without its eight table comparisons and mask tests. -/
def beforeFree (i : Addr) (x : BlockZ.Input (z.data.tiers t)) :=
  let L := a.constants t
  inputOK _ L x && normTest _ x L.u L.b L.H &&
    ReadZ.allReads _ (v.layout t) (v.words t) (v.mode t) x
      (GlobalCheck.payBook z.data) z.data.p z.data.u i z.policy

theorem before_free {i : Addr} {x : BlockZ.Input (z.data.tiers t)}
    (ok : blockOK z.data.d z.data.p z.data.strict i.val = true)
    (hc : x.coarse = z.data.p.coarse i.val) (hz : x.code = codeOf z.data.d i.val) :
    before a v t i x = beforeFree a v t i x := by
  have r : routeOK z.data.d z.data.p i.val x.coarse x.code = true := (route_iff ok).mpr ⟨hc,hz⟩
  simp only [before,beforeFree,r,Bool.and_true]

/-- Conversely, no accepted member is lost by fixing the two fields. -/
theorem before_canonical {i : Addr} {x : BlockZ.Input (z.data.tiers t)}
    (ok : blockOK z.data.d z.data.p z.data.strict i.val = true)
    (h : before a v t i x = true) :
    x.coarse = z.data.p.coarse i.val ∧ x.code = codeOf z.data.d i.val := by
  simp only [before,Bool.and_eq_true] at h
  exact (route_iff ok).mp h.1.1.2

end BatchZ
