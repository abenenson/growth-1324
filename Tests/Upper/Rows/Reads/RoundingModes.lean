import Growth1324.Upper.Check.Rows.Reads.ReadReceipt

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ
namespace ReadZ

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (x : Input D) (b : PayCheck.Book n) (p : Plan) (u : CopiesInt)
    (c : ℕ) (P : Bool → Policy) (T : Tables)

theorem scalarGuards : guards D V false x b p u c = true := by
  apply PayCheck.all_sites.mpr
  intro s
  cases get b p u c (x.code s) <;> rfl

theorem scalarClient (hf : FitsF D d S) (ha : aligned D d S = true)
    (hi : inverse D S = true) :
    check D d S L V false x b p u c P T = true ↔ BlockZ.check D d L x b p u c P T = true := by
  have hr : ready D d S L V false = true := by simp [ready,ha,hi]
  rw [replace D d S L V false x b p u c P T hf hr,scalarGuards,eq_self,true_and]

theorem packedClient (hf : FitsF D d S) (ha : aligned D d S = true)
    (hi : inverse D S = true) (hc : constants D S L V = true) :
    check D d S L V true x b p u c P T = true ↔
      guards D V true x b p u c = true ∧ check D d S L V false x b p u c P T = true := by
  have hr : ready D d S L V true = true := by simp [ready,ha,hi,hc]
  rw [replace D d S L V true x b p u c P T hf hr,scalarClient D d S L V x b p u c P T hf ha hi]

variable {z : Sharded.Input} (a : PlanZ z)
    (layouts : (t : Bool) → Layout (z.data.tiers t))
    (words : (t : Bool) → Words (z.data.tiers t))

def hybrid : PlanR a := ⟨layouts,words,fun t => useWords (z.data.tiers t)⟩

theorem typed (bind : Binds a (hybrid a layouts words))
    (ok : ∀ t, shared a (hybrid a layouts words) t = true)
    (all : ∀ j, j < 96 → Sharded.window (item a (hybrid a layouts words)) j = true) :
    Sharded.Complete z Sharded.block 96 :=
  complete a (hybrid a layouts words) bind ok all

end ReadZ
