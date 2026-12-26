import Growth1324.Upper.Check.Packet.WindowBound
import Tests.Support.Shared.Refuses

open Sharded Graph.Binding Graph.Binding.Mask Coefficient
namespace ShardControls

variable (x : Input)

/-- Each receipt can be made directly from its executable range. -/
theorem typed (shared : guards x = true)
    (hk : ∀ j, j < 128 → key x j = true)
    (hm : ∀ j, j < 96 → mask x j = true)
    (hb : ∀ j, j < 96 → block x j = true)
    (hd : ∀ j, j < 96 → dest x j = true)
    (hl : ∀ j, j < 2 → label x j = true) :
    StanleyWilf.Bound 12 := by
  exact (fromReceipts x shared (fun j h => ⟨hk j h⟩) (fun j h => ⟨hm j h⟩)
    (fun j h => ⟨hb j h⟩) (fun j h => ⟨hd j h⟩) (fun j h => ⟨hl j h⟩)).1

theorem prices (ok : Sharded.accept x = true) {w : Graph.Word} (hw : w ∈ Graph.codes) :
    ((GlobalCheck.book x.data).H w : ℤ) = (GlobalCheck.payBook x.data).h w := by
  exact (GlobalCheck.exactPrice x.data (Sharded.implies x ok) hw).1

theorem sites (ok : Sharded.accept x = true) (a : Contour.Site)
    {u v : Folded.Order.Literal} (h : (Contour.enter a,u,v) ∈ Folded.Order.passed x.data.tree) :
    u.here = some (x.data.features a) := by
  exact (GlobalClient.feature x.data (Sharded.implies x ok) a h).1

theorem finalFive (ok : Sharded.accept x = true) :
    Receipt x key 127 ∧ Receipt x mask 95 ∧ Receipt x block 95 ∧
    Receipt x dest 95 ∧ Receipt x label 1 := by
  obtain ⟨⟨_,hk,hm⟩,hb,hd,hl⟩ := (accept_iff x).mp ok
  exact ⟨hk 127 (by decide),hm 95 (by decide),hb 95 (by decide),
    hd 95 (by decide),hl 1 (by decide)⟩

theorem noLastRow (bad : block x 95 ≠ true) : Sharded.accept x ≠ true := by
  exact fun ok => bad (finalFive x ok).2.2.1.success

theorem noLastDest (bad : dest x 95 ≠ true) : Sharded.accept x ≠ true := by
  exact fun ok => bad (finalFive x ok).2.2.2.1.success

theorem noLastLabel (bad : label x 1 ≠ true) : Sharded.accept x ≠ true := by
  exact fun ok => bad (finalFive x ok).2.2.2.2.success

def exceptLast {n : ℕ} (i : Fin n) := decide (i.val+1 < n)

theorem shortBlocks :
    (∀ a, a < 95 → window (@exceptLast 392348) a = true) ∧
    window (@exceptLast 392348) 95 ≠ true := by
  constructor
  · intro a ha
    apply (window_iff _).mpr
    refine ⟨by unfold Graph.Binding.Mask.start; omega,?_⟩
    intro i hi
    apply decide_eq_true
    omega
  intro h
  have hit := ((window_iff _).mp h).2 ⟨392347,by decide⟩ (by decide)
  exact Bool.false_ne_true hit

theorem shortLabels :
    window (@exceptLast 6919) 0 = true ∧ window (@exceptLast 6919) 1 ≠ true := by
  constructor
  · apply (window_iff _).mpr
    refine ⟨by decide,?_⟩
    intro i hi
    apply decide_eq_true
    omega
  intro h
  have hit := ((window_iff _).mp h).2 ⟨6918,by decide⟩ (by decide)
  exact Bool.false_ne_true hit

theorem pastEnd :
    block x 96 = false ∧ dest x 96 = false ∧ label x 2 = false ∧
    key x 128 = false ∧ mask x 96 = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem noPadding (f : Fin 392348 → Bool) (g : Fin 6919 → Bool) :
    leaf f 392348 = false ∧ leaf g 6919 = false := by
  exact ⟨rfl,rfl⟩

theorem zeroTag : tag x 0 = true := by
  rfl

theorem lostLastTag (bit : x.data.p.labc 6918 = true) (miss : x.data.u.label 6918 = none) :
    label x 1 ≠ true := by
  intro h
  have hit := ((window_iff (tag x)).mp h).2 ⟨6918,by decide⟩ (by decide)
  dsimp only [tag] at hit
  rw [ite_eq_left ⟨by decide,by decide,bit⟩,miss] at hit
  exact Bool.false_ne_true hit

theorem corruptLastTag (bit : x.data.p.labc 6918 = true)
    (w : FreeRound.Vec) (copy : x.data.u.label 6918 = some w)
    (j : Field) (lo : (x.policy true).width ≤ j.val) (hi : j.val < 20) (bad : w j ≠ 0) :
    label x 1 ≠ true := by
  intro h
  have hit := ((window_iff (tag x)).mp h).2 ⟨6918,by decide⟩ (by decide)
  dsimp only [tag] at hit
  simp only [ite_eq_left (show 0 < (6918 : ℕ) ∧ 6918 ≤ (6918 : ℕ) ∧ x.data.p.labc 6918 = true from ⟨by decide,by decide,bit⟩),copy] at hit
  have pad : padded (x.policy true).width w = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).2
  unfold padded at pad
  have zeros := of_decide_eq_true pad
  exact bad (zeros j lo hi)

theorem lostLastDest (used : Used x.data.p 392347 7) (fine : x.data.p.coarse 392347 = false)
    (size : x.data.p.usc 392347 < 256) (bit : (x.data.p.usc 392347).testBit 7 = true)
    (miss : x.data.u.dest 392347 7 = none) : dest x 95 ≠ true := by
  intro h
  have hit := ((window_iff (destination x)).mp h).2 ⟨392347,by decide⟩ (by decide)
  have test := PayCheck.all_sites.mp hit ⟨7,by decide⟩
  dsimp only at test
  rw [ite_eq_left ⟨used,fine,size,bit⟩,miss] at test
  exact Bool.false_ne_true test

theorem zeroLastMask (zero : x.data.p.use 392347 = 0) :
    row x ⟨392347,by decide⟩ = true ∧ mask x 95 ≠ true := by
  constructor
  · apply decide_eq_true
    exact fun active => (active zero).elim
  intro h
  have hit : blockOK x.data.d x.data.p x.data.strict 392347 = true :=
    checkRange_sound (Bool.and_eq_true_iff.mp h).2 392347 (by decide) (by decide)
  exact (block_specification hit).2.1.ne' zero

theorem wrongTier (c : Fin 392348) (bad : (x.data.rows c).coarse ≠ x.data.p.coarse c) :
    Sharded.accept x ≠ true := by
  intro h
  have ok := (GlobalClient.everyBlock x.data (Sharded.implies x h) c).2
  simp only [Assembly.blockGuard,Assembly.routeOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact bad ok.1.1.1.1

theorem missingCoarseBit (c : Fin 392348) (r : Fin 8) (a : ℕ) (s : Fin 8)
    (edge : Tv x.data.d c r = some (jump a s)) (coarse : x.data.p.coarse c = true)
    (fine : x.data.p.coarse a = false) (lost : (x.data.p.usc a).testBit s = false) :
    Sharded.accept x ≠ true := by
  intro h
  have graph := (compressed_iff x).mp h |>.2.1
  have req := (mask_closed (split_checks graph).2.2 c.isLt s.isLt edge).1
  exact Bool.false_ne_true (lost.symm.trans (req.2 coarse fine).2)

/-- Both families are available. Only the family indexed by x fits the join. -/
theorem crossPacket (y : Input) (shared : guards x = true)
    (hk : Complete x key 128) (hm : Complete x mask 96) (hb : Complete x block 96)
    (hd : Complete x dest 96) (hl : Complete x label 2) (_foreign : Complete y dest 96) :
    GlobalCheck.accept x.data = true := by
  refuses exact globalOfReceipts x shared hk hm hb _foreign hl
  exact globalOfReceipts x shared hk hm hb hd hl

theorem crossShard (_a : Receipt x block 94)
    (c : Receipt x block 95) : Receipt x block 95 := by
  refuses exact _a
  exact c

end ShardControls
