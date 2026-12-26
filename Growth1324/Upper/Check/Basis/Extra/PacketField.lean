import Growth1324.Upper.Check.Basis.Extra.TableReads
import Growth1324.Upper.Check.Production.RealTables

/-! From the site test to the field `extra` of the packet checks, for both tiers.

`basis_one` says how far the tiers share: the basis of either tier is one table over 48 columns, for
all tables, by definition. So one inequality at a site serves both. The major columns are dot
products by definition, so `Source.product` is no premise. What is left is the walk of each site:
the packet has to read the walks that were tested. -/

namespace ExtraSites
open ExtraShare Sharded
open PacketJoin (Tables Checks real basis input cache mapsFile)
open _root_.Tables (phi)

/-! ### One basis -/

/-- The basis table of the packet over 48 columns. No tier occurs in it. -/
noncomputable def oneBasis (X : Tables) : BasisZ.Tables 16796 48 :=
  ⟨0,40,2^42,2^100,Decode.extraF,Decode.extraZ X.files,
    fun s j i => if j.val/6 = s.val then TableCodec.phi X.φ i.val (20+j.val%6) else 0,
    fun s j i => FreeRound.dot (Decode.extraZ X.files s j) fun q => TableCodec.phi X.φ i.val q.val⟩

/-- **Both tiers read one basis,** for all tables. -/
theorem basis_one (X : Tables) (t : Bool) : basis X t = oneBasis X := rfl

/-- Over the real tables the basis does not depend on the tables that are still arguments. -/
theorem basis_real (Y Z : Tables) : oneBasis (real Y) = oneBasis (real Z) := rfl

/-! ### The premises of the shared test -/

theorem extra_sparse (F : Decode.Files) (r : Fin 8) (j : Fin 48) : Sparse (Decode.extraZ F r j) := by
  intro c lo hi
  have z : Nat.beq c.val 0 = false := Bool.eq_false_iff.mpr fun h => lo (Nat.eq_of_beq_eq_true h)
  have l : Nat.blt c.val 20 = true := Nat.blt_eq.mpr hi
  have e (a : ℕ) : Decode.embed F a c.val = 0 := by
    unfold Decode.embed
    rw [z,l]
    rfl
  change Decode.two 64 (Decode.embed F _ c.val) = 0
  rw [e]
  decide

theorem numer_le (Y : Tables) (r : Fin 8) (j : Fin 48) (i : Fin 16796) :
    (oneBasis (real Y)).X r j i ≤ ((cond (Nat.beq (column basisWord j.val).owner r.val)
      ((feature i).lift.get (column basisWord j.val).axis) 0 : ℕ) : ℤ) := by
  change (if j.val/6 = r.val then TableCodec.phi phi i.val (20+j.val%6) else 0) ≤
    ((cond (Nat.beq (j.val/6) r.val) ((feature i).lift.get (Nat.succ (j.val%6))) 0 : ℕ) : ℤ)
  cases h : Nat.beq (j.val/6) r.val
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
    exact le_rfl
  rw [ite_eq_left (Nat.eq_of_beq_eq_true h),Bool.cond_true]
  have m : j.val%6 < 6 := Nat.mod_lt _ (by decide)
  generalize j.val%6 = k at m
  obtain ⟨_,f0,f1,f2,f3,f4,f5⟩ := feature_holds i
  have z : TableCodec.phi phi i.val (20+k) = (((feature i).get (Nat.succ k) : ℕ) : ℤ) - 2^42 := by
    have c : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (sub_eq_of_eq_add f0).symm
    · exact (sub_eq_of_eq_add f1).symm
    · exact (sub_eq_of_eq_add f2).symm
    · exact (sub_eq_of_eq_add f3).symm
    · exact (sub_eq_of_eq_add f4).symm
    · exact (sub_eq_of_eq_add f5).symm
  rw [z]
  exact lift_get _ _

/-- **All five premises of the shared test hold for the packet.** `product` is by definition. -/
theorem source (Y : Tables) : Source (oneBasis (real Y)) features feature (column basisWord) where
  product := fun _ _ _ => rfl
  sparse := extra_sparse (real Y).files
  basis := by
    intro r j
    rw [column_row]
    have hr := r.isLt
    have hj := j.isLt
    exact row_holds (real Y).files rfl (k := Nat.add (Nat.mul 8 j.val) r.val) (by
      change 8*j.val+r.val < 384
      omega)
  feature := feature_holds
  numer := numer_le Y

/-! ### The field -/

/-- The shared test of all 384 inequalities at site `i`, with its stored walk. -/
def Good (i : Fin 16796) : Prop :=
  site feature (column basisWord) 48 i (GapReal.path i) = true

/-- One accepted site gives the inequality of the packet at both tiers. -/
theorem site_both (Y : Tables) {q : ExactGap.Weights} {i : Fin 16796}
    (hw : PayWalk.walkOK SiteIndex.numbering q i (GapReal.path i) = true) (ok : Good i) (t : Bool) :
    ExtraZ.siteOK SiteIndex.numbering q (basis (real Y) t) 40 i = true := by
  rw [basis_one]
  exact site_sound (source Y) hw ok

/-- The packet reads the walks that were tested, at each of the 16796 sites. -/
def SameWalks (X : Tables) : Prop :=
  ∀ i : Fin 16796, PayTab.walkAt (input X) (cache X) i = GapReal.path i

/-- The walk check of the packet, read at one site. -/
theorem walk_at {X : Tables} (same : SameWalks X)
    (walks : ∀ j : Fin 5, window (PayTab.walkOK (input X) (cache X)) j.val = true) (i : Fin 16796) :
    PayWalk.walkOK SiteIndex.numbering (PacketJoin.q X) i (GapReal.path i) = true := by
  have w := (PayTab.five_iff (input X) (PayTab.walkOK (input X) (cache X))).mp walks i
  rw [← same i]
  exact w

/-- One window from its sites. -/
theorem extra_window (Y : Tables)
    (hw : ∀ i, PayWalk.walkOK SiteIndex.numbering (PacketJoin.q (real Y)) i (GapReal.path i) = true)
    (t : Bool) {j : ℕ} (hj : j < 5) (ok : ∀ i : Fin 16796, i.val/4096 = j → Good i) :
    window (ExtraZ.siteOK SiteIndex.numbering (PacketJoin.q (real Y)) (basis (real Y) t) 40) j =
      true := by
  refine (window_iff (n := 16796) _).mpr ⟨?_,fun i hi => site_both Y (hw i) (ok i hi) t⟩
  unfold Graph.Binding.Mask.start
  omega

end ExtraSites
