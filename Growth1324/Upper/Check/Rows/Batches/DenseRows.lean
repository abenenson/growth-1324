import Growth1324.Upper.Check.Rows.Batches.Stores

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace BatchZ

variable {z : Sharded.Input} (a : PlanZ z) (v : ReadZ.PlanR a) (t : Bool)

/-- Matching tiers use the original integer input at exactly this address. -/
def load (i : Addr) : BlockZ.Input (z.data.tiers t) :=
  if e : z.data.p.coarse i = t then e ▸ a.values i
  else ⟨fun _ => 0,0,fun _ => 0,false,fun _ => 0⟩

theorem loadEq (i : Addr) : load a (z.data.p.coarse i) i = a.values i := by
  simp [load]

def before (i : Addr) (x : BlockZ.Input (z.data.tiers t)) :=
  let L := a.constants t
  inputOK _ L x && routeOK z.data.d z.data.p i x.coarse x.code &&
    normTest _ x L.u L.b L.H &&
    ReadZ.allReads _ (v.layout t) (v.words t) (v.mode t) x
      (GlobalCheck.payBook z.data) z.data.p z.data.u i z.policy

def after (i : Addr) :=
  storeZ _ (a.data t) (a.constants t) (load a t i) (GlobalCheck.payBook z.data)
    z.data.p i (z.policy t)

theorem rowEq (i : Addr) (same : z.data.p.coarse i = t) (active : z.data.p.use i ≠ 0) :
    ReadZ.item a v i = true ↔ before a v t i (load a t i) = true ∧ after a t i = true := by
  subst t
  simp only [ReadZ.item,ite_eq_right active,ReadZ.check,before,after,loadEq,Bool.and_eq_true]

def addresses (xs : List Addr) : Vector Addr xs.length := ⟨xs.toArray,by simp⟩

theorem addressesEq (xs : List Addr) : lookup (addresses xs) = xs.get := by
  funext j
  simp [lookup,addresses]

def batch (xs : List Addr) :=
  let ids := addresses xs
  let addr := lookup ids
  let rows := Vector.ofFn fun j => load a t (addr j)
  let x := lookup rows
  PayCheck.every (fun j => before a v t (addr j) (x j)) &&
    stores _ (a.data t) (v.layout t) (a.constants t) (z.policy t) x
      (GlobalCheck.payBook z.data) z.data.p addr

theorem batchSpec (ok : ReadZ.shared a v t = true) (xs : List Addr)
    (h : ∀ i ∈ xs, z.data.p.coarse i = t ∧ z.data.p.use i ≠ 0) :
    batch a v t xs = true ↔ ∀ i ∈ xs, ReadZ.item a v i = true := by
  obtain ⟨ready,read⟩ := Bool.and_eq_true_iff.mp ok
  have inv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp read).1).2
  have e (j : Fin xs.length) := rowEq a v t (xs.get j)
    (h _ (List.get_mem xs j)).1 (h _ (List.get_mem xs j)).2
  have bounds (pre : ∀ j, before a v t (xs.get j) (load a t (xs.get j)) = true) (j : Fin xs.length) :
      inputOK _ (a.constants t) (load a t (xs.get j)) = true := by
    have u := pre j
    simp only [before,Bool.and_eq_true] at u
    exact u.1.1.1
  simp only [batch,addressesEq,lookupEq,Bool.and_eq_true,PayCheck.all_sites]
  constructor
  · rintro ⟨pre,storage⟩ i mem
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp mem
    have st := (storesSpec _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
      (fun j => load a t (xs.get j)) (GlobalCheck.payBook z.data) z.data.p xs.get inv ready (bounds pre)).mp storage
    exact (e j).mpr ⟨pre j,st j⟩
  intro all
  have both (j : Fin xs.length) := (e j).mp (all _ (List.get_mem xs j))
  have pre := fun j => (both j).1
  refine ⟨pre,?_⟩
  apply (storesSpec _ (a.data t) (v.layout t) (a.constants t) (z.policy t)
      (fun j => load a t (xs.get j)) (GlobalCheck.payBook z.data) z.data.p xs.get inv ready (bounds pre)).mpr
  exact fun j => (both j).2

end BatchZ
