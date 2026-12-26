import Growth1324.Upper.Check.Production.RealTables
import Growth1324.Upper.Check.SiteWalk.Residual.FieldForm

/-! The residual site test of the real packet. A site passes `(bank (real Y)).siteOK` once a short
integer test accepts its 26 features, whatever the tables of `Y` hold. The features come from one
part of the bank, or, at the two sites that lie across two parts, from single reads. -/

namespace PacketFields
open Packed Word22 Assembly Coefficient Sharded
open TableCodec (Bank)
open PacketJoin (mapsFile real bank copyLayout)
open _root_.Tables (phi)

/-! ### The copy tables, as runs of entries of the coefficient file -/

noncomputable def copies : Copies :=
  ⟨sliceBank mapsFile 42136 100 1 7,sliceBank mapsFile 42236 10 1 4,
    sliceBank mapsFile 42256 100 1 7,sliceBank mapsFile 32112 7 1 3,109951163⟩

theorem copies_sized : Sized copies := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

theorem copies_diag : diagOK copies = true := by decide +kernel

/-- `Decode.vec64 (Decode.embed files 32112)` for the real file. -/
noncomputable def copyVector : FreeRound.Vec := fun j => Decode.two 64
  (cond (Nat.beq j.val 0) (mapsFile.get 8 32112)
    (cond (Nat.blt j.val 20) 0 (mapsFile.get 8 (32112+(j.val-19)))))

theorem copies_agree : Agrees copies (entry mapsFile) copyVector := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun j => ?_⟩
  · exact slice_int rfl (by decide) (by decide) (by decide) (by decide) hi
  · exact slice_int rfl (by decide) (by decide) (by decide) (by decide) hi
  · exact slice_int rfl (by decide) (by decide) (by decide) (by decide) hi
  · exact slice_int rfl (by decide) (by decide) (by decide) (by decide) hi
  · unfold copyVector entry
    by_cases h0 : j.val = 0
    · rw [ite_eq_left h0,(Nat.beq_eq.mpr h0 : Nat.beq j.val 0 = true)]
      rfl
    rw [ite_eq_right h0,(Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h) :
      Nat.beq j.val 0 = false)]
    by_cases h1 : j.val < 20
    · rw [ite_eq_left h1,(Nat.blt_eq.mpr h1 : Nat.blt j.val 20 = true)]
      exact (by decide : Decode.two 64 0 = 0)
    · rw [ite_eq_right h1,(Bool.eq_false_iff.mpr fun h => h1 (Nat.blt_eq.mp h) :
        Nat.blt j.val 20 = false)]
      rfl

/-! ### Reads of the features -/

/-- Some packed word holds the features of site `i` and passes the test. -/
def Good (i : ℕ) : Prop :=
  ∃ B s, (∀ q, q < 26 → feat B s q = TableCodec.phi phi i q) ∧ siteTest copies B s = true

/-- A run of sites inside part `p` of the feature bank. -/
theorem good_block {p a n : ℕ} (ok : each (siteTest copies (block phi p a n)) n = true)
    (lo : 190650*p ≤ 26*a) (hi : 26*(a+n) ≤ 190650*(p+1)) (size : 26*(a+n) ≤ 436696) (i : ℕ)
    (ha : a ≤ i) (hn : i < a+n) : Good i := by
  refine ⟨_,i-a,fun q hq => ?_,each_iff.mp ok (i-a) (by omega)⟩
  have h := feat_eq (φ := phi) (p := p) (a := a) (n := n) (s := i-a) rfl (by omega) hq lo hi size
  rwa [Nat.add_sub_cancel' ha] at h

/-- The 26 features of one site, each read from its own part of the bank. -/
def single (φ : Bank) (i : ℕ) : ℕ := digits 44 26 fun j => φ.nat (26*i+j)

theorem single_feat {φ : Bank} (st : φ.stride = 44) (i : ℕ) {j : ℕ} (hj : j < 26) :
    feat (single φ i) 0 j = TableCodec.phi φ i j := by
  have small (k : ℕ) : φ.nat k < 2^44 := by
    rw [Bank.nat,st]
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  rw [feat,field_cut _ 44 26 0 j hj,Nat.mul_zero,Nat.zero_add,Nat.shiftRight_eq_div_pow,single,
    digits_read (fun _ _ => small _) hj,TableCodec.phi]

/-- **A site that lies across two parts of the bank.** -/
theorem good_single {i : ℕ} (ok : siteTest copies (single phi i) 0 = true) : Good i :=
  ⟨_,0,fun _ hq => single_feat rfl i hq,ok⟩

/-! ### The production test -/

/-- **An accepted site passes the test of the packet,** for all other tables `Y`. -/
theorem site_true (Y : PacketJoin.Tables) {i : Fin 16796} (h : Good i.val) :
    (bank (real Y)).siteOK i = true := by
  obtain ⟨B,s,hf,ok⟩ := h
  exact map_site copies_agree (copyLayout (real Y))
    (fun b s => Decode.copyG (real Y).files b s) (fun _ => 0) copies_sized copies_diag hf ok
/-- If every site in window `j < 5` below 16796 is good, the packet accepts that window for any `Y`. -/
theorem site_window (Y : PacketJoin.Tables) {j : ℕ} (hj : j < 5)
    (h : ∀ i, 4096*j ≤ i → i < 4096*(j+1) → i < 16796 → Good i) :
    window (bank (real Y)).siteOK j = true := by
  refine (window_iff _).mpr ⟨?_,fun i hi => site_true Y (h i.val ?_ ?_ i.isLt)⟩
  · unfold Graph.Binding.Mask.start
    omega
  · omega
  · omega

end PacketFields
