import Tests.Upper.Rows.Reads.Reads
import Tests.Support.Shared.Refuses

open Assembly Graph.Binding Graph.Binding.Mask Coefficient BlockZ Packed
namespace ReadZ

variable {n : ℕ} (D : Tier n) (d : Data D) (S : Layout D) (L : TablesZ D)
    (V : Words D) (x : Input D) (s : Fin 8)

/-- Both modes accept a negative field under the layout, input, fit and padding checks and exact scaled equality at every field. -/
theorem signedRead (hi : inverse D S = true) (hc : constants D S L V = true)
    (hx : inputOK D L x = true) (w : FreeRound.Vec) (hw : fits D V w = true)
    (width : ℕ) (hp : padded width w = true) (i : Field) (neg : w i < 0)
    (eq : ∀ j, num D S x s j = w j * base S.h) :
    num D S x s i < 0 ∧ ∀ m, compareRow D S V m x s width (some w) = true := by
  have a : scalar D S x s w = true := PayCheck.all_sites.mpr fun j => decide_eq_true (eq j)
  have b := (packedSpec D S L V x s hi hc hx w hw).mpr a
  constructor
  · rw [eq i]
    exact mul_neg_of_neg_of_pos neg (base_pos _)
  intro m
  cases m <;> simp [compareRow,guard,hp,hw,a,b]

theorem noExtras (hl : D.l = 0) (hi : inverse D S = true) (hc : constants D S L V = true)
    (hx : inputOK D L x = true) (w : FreeRound.Vec) (hw : fits D V w = true) :
    useWords D = false ∧
    (packed D S V x s w = true ↔ ∀ i, takeX D S x s i = w i * base S.h) := by
  constructor
  · simp [useWords,hl]
  rw [packedSpec D S L V x s hi hc hx w hw]
  simp only [scalar,PayCheck.all_sites,decide_eq_true_eq,empty D S x s hl]

theorem noWrap (hi : inverse D S = true) (hc : constants D S L V = true)
    (hx : inputOK D L x = true) (w : FreeRound.Vec) (hw : fits D V w = true)
    (i : Field) (wrap : |num D S x s i - w i * base S.h| ≥ base (V.t+1)) : False := by
  have hr := (Bool.and_eq_true_iff.mp (PayCheck.all_sites.mp hc s)).2
  unfold fits at hw
  rw [decide_eq_true_eq] at hw
  have e := envelope (w := w) hr (limits D L x s hx) hw i
  rw [residual,ReadZ.linear D S x s hi] at e
  exact e.not_ge wrap

def widthMismatch (_wrong : Fin 25 → ℤ) (w : FreeRound.Vec) :
    Option FreeRound.Vec := by
  refuses exact some _wrong
  exact some w

def tierMismatch (E : Tier n) (_foreign : Words E) (good : Words D) : Words D := by
  refuses exact _foreign
  exact good

def missingSlot (_short : Fin 7 → Column D → ℤ) (good : Fin 8 → Column D → ℤ) :
    Fin 8 → Column D → ℤ := by
  refuses exact _short
  exact good

variable {z : Sharded.Input} (a : PlanZ z) (v : PlanR a)

theorem inactive (i : Fin 392348) (h : z.data.p.use i = 0) : item a v i = true := by
  simp [item,h]

theorem lastFailure (i : Fin 392348) (hi : i.val = 392347) (bad : item a v i ≠ true) :
    Sharded.window (item a v) 95 ≠ true := by
  intro e
  exact bad (((Sharded.window_iff _).mp e).2 i (by omega))

theorem staleBinding (t : Bool) (bad : ¬ FitsF _ (a.data t) (v.layout t)) :
    ¬ Binds a v := fun h => bad (h.2 t)

def stalePlan (other : PlanZ z) (_foreign : PlanR other) (good : PlanR a) :
    PlanR a := by
  refuses exact _foreign
  exact good

theorem stalePacket (y : Sharded.Input) (_foreign : Sharded.Complete y Sharded.block 96)
    (good : Sharded.Complete z Sharded.block 96) :
    Sharded.Complete z Sharded.block 96 := by
  refuses exact _foreign
  exact good

end ReadZ
