import Growth1324.Upper.Check.Guards.BlockTest

open Assembly Graph.Binding Graph.Binding.Mask
namespace AssemblyTests

variable {n : ℕ} (b : PayCheck.Book n) (p : Plan) (u : CopiesInt)
  (d : Tables) (c : ℕ) (D : Tier n) (v : Block D)

theorem missingTarget (t s : ℕ) (used : Used p t s) (fine : p.coarse t = false)
    (size : p.usc t < 256) (bit : (p.usc t).testBit s = true) (miss : u.dest t s = none) :
    copyOK b p u ≠ true := by
  intro h
  unfold copyOK at h
  have row : targetOK b p u t s = true :=
    (of_decide_eq_true h).1 ⟨t,used.1⟩ ⟨s,used.2.1⟩
  rw [targetOK,ite_eq_left ⟨used,fine,size,bit⟩,miss] at row
  exact Bool.false_ne_true row

theorem missingLabel (l : ℕ) (lo : 0 < l) (hi : l ≤ 6918) (bit : p.labc l = true)
    (miss : u.label l = none) : copyOK b p u ≠ true := by
  intro h
  unfold copyOK at h
  have row : tagOK b p u l = true := (of_decide_eq_true h).2 ⟨l,Nat.lt_succ_of_le hi⟩
  rw [tagOK,ite_eq_left ⟨lo,hi,bit⟩,miss] at row
  exact Bool.false_ne_true row

theorem tooSmall (x y : FreeRound.Vec) (i : Fin n)
    (bad : FreeRound.dot y (b.φ i) < FreeRound.dot x (b.φ i)) :
    covers b x (some y) ≠ true := by
  intro h
  exact bad.not_ge (of_decide_eq_true (PayCheck.all_sites.mp h i))

theorem signFlip (j : Fin 8) (nonzero : v.code j ≠ 0)
    (wrong : Tv d c j = some (-(v.code j))) :
    blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have found := (h.1.1.1.2 j).1
  have eq := Option.some.inj (found.symm.trans wrong)
  omega

theorem slotSwap (j k : Fin 8) (ne : v.code j ≠ v.code k)
    (wrong : Tv d c j = some (v.code k)) : blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have found := (h.1.1.1.2 j).1
  exact ne (Option.some.inj (found.symm.trans wrong))

theorem missingZero (j : Fin 8) (miss : Tv d c j = none) :
    RootBinding.slot d c j = 0 ∧ blockGuard b D v d p u c ≠ true := by
  refine ⟨by rw [RootBinding.slot,miss]; rfl,?_⟩
  intro h
  simp only [blockGuard,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have found := (h.1.1.1.2 j).1
  rw [miss] at found
  contradiction

theorem wrongTier (bad : v.coarse ≠ p.coarse c) : blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,routeOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad h.1.1.1.1

theorem wrongRead (j : Fin 8) (i : Fin n)
    (bad : RootBinding.read p (decodedData b u) c (v.code j) i ≠ inputQ b D v (j,i)) :
    blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,readOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad (h.1.2 j i)

theorem wrongCap (s : ℕ) (used : Used p c s) (i : Fin n)
    (bad : PayCheck.outputQ b c s i < resultQ b D v (Floor.cap s,i)) :
    blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,storageOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad.not_ge (h.2 ⟨s,used.2.1⟩ used i)

theorem negativeWeight (j : Fin D.l) (bad : v.a j < 0) :
    blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,coeffOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad.not_ge (h.1.1.2.2 j)

theorem negativeGauge (bad : v.g < 0) : blockGuard b D v d p u c ≠ true := by
  intro h
  simp only [blockGuard,coeffOK,normOK,Bool.and_eq_true,decide_eq_true_eq] at h
  exact bad.not_ge h.1.1.2.1.1

def masks (use usc : ℕ) (flag : Bool) : Plan :=
  ⟨fun _ => use, fun t => decide (t = 1), fun _ => usc, fun _ => flag⟩

def testRows (x : ℤ) : Tables := ⟨fun _ => none, fun _ => some (List.replicate 8 x)⟩

theorem coarseDemand :
    routeOK (testRows (jump 0 7)) (masks 128 128 true) 1 true (fun _ => jump 0 7) = true ∧
    routeOK (testRows (jump 0 7)) (masks 128 0 true) 1 true (fun _ => jump 0 7) = false ∧
    routeOK (testRows (jump 0 7)) (masks 0 128 true) 1 true (fun _ => jump 0 7) = false := by
  decide

theorem labelDemand :
    routeOK (testRows (-1)) (masks 1 0 true) 1 true (fun _ => -1) = true ∧
    routeOK (testRows (-1)) (masks 1 0 false) 1 true (fun _ => -1) = false ∧
    routeOK (testRows (-1)) (masks 1 0 true) 1 false (fun _ => -1) = false := by
  decide

theorem saturatedCap :
    storageOK (masks 64 0 true) 0 (fun z : Signed.Reserve 1 => if z.1 = 7 then 1 else 0)
      (fun _ _ => 0) = true ∧
    storageOK (masks 128 0 true) 0 (fun z : Signed.Reserve 1 => if z.1 = 7 then 1 else 0)
      (fun _ _ => 0) = false := by
  decide

end AssemblyTests
