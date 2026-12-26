module

public import Growth1324.Lower.Finite.Sites.Walks.AllFloors
public import Growth1324.Lower.Finite.Sites.Walks.AllWalks
public import Growth1324.Lower.Data.Bills.FirstPage

/-! # All tests of eighty real sites, for one family of records

`Lane D` says that record `i` holds the columns of site `i`: the two numbers of its chain, `z`, both slacks and the kept
rows. Nothing else of a record is asked for, so sources, discounts and bills may be filled in from their own stores.
Then for every site

* `start_all`: the start of the chain holds;
* `floors_all`: every nonempty label passes the floor test, which gives `safe`, `rows` and `falls`;
* `walks_all`: the trunk and each branch pass the walk in both modes, with the charges `ownAt`. -/
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
namespace Domino.Motif.Bind.Rule.Lanes.Data
open Checker Checker.Direct Checker.Direct.Cuts
open Domino.Motif.Bind.Rule.Real

/-- The store of all labels. -/
noncomputable abbrev full : Store := store (read sites)

theorem full_ok : full.Full 60000 14743 := store_full site_ok

/-! ## The start of the chains -/

/-- The numbers of site `i` that the start reads, and the shared number `a` of the bill store. -/
noncomputable def startAt (i : ℕ) : Bool := Matched.force (lane 192 a i) fun a ↦
  Nat.beq (BillTest.Real.chainWord >>> (64*i) % 2^64) a && (Nat.ble (lane 192 (z 4) i) 10000000000000000 &&
  (Nat.ble (Nat.add (Nat.mul (lane 192 (z 4) i) 2837250723296537) 139624286581100000000000000000000)
    (Nat.mul a 10000000000000000) && ((List.range 4).all fun d ↦ Nat.ble (lane 192 (z d) i) (lane 192 (z (d+1)) i) &&
      Nat.ble (lane 192 (z (d+1)) i) (lane 192 (full.word (d+1)) i))))

theorem starts_ok : rangeOk startAt 80 0 = true := by decide +kernel

/-- **Record `i` holds the columns of site `i`.** -/
structure Lane {n : ℕ} (D : ℕ → SiteRecord index 14743 n) : Prop where
  a : ∀ i < 80, (D i).chain.a = BillTest.Real.chainAt i
  b : ∀ i < 80, (D i).chain.b = 11125177934813463
  z : ∀ i < 80, ∀ d, (D i).chain.z d = (lane 192 (z d) i : ℕ)
  exact : ∀ i < 80, (D i).exact = full.slackBook 60000 false i
  masked : ∀ i < 80, (D i).masked = full.slackBook 60000 true i
  kept : ∀ i < 80, (D i).kept = full.keptBook 14743 i

variable {n : ℕ} {D : ℕ → SiteRecord index 14743 n}

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : Matched.force n f = f n := Shard.force_eq n f

theorem start_facts {i : ℕ} (hi : i < 80) : BillTest.Real.chainAt i = (lane 192 a i : ℕ) ∧
    lane 192 (z 4) i ≤ 10000000000000000 ∧
    lane 192 (z 4) i*2837250723296537+139624286581100000000000000000000 ≤ lane 192 a i*10000000000000000 ∧
    ∀ d < 4, lane 192 (z d) i ≤ lane 192 (z (d+1)) i ∧ lane 192 (z (d+1)) i ≤ lane 192 (full.word (d+1)) i := by
  have h := rangeOk_at starts_ok (Nat.zero_le i) (by omega : i < 0+80)
  rw [startAt,force_eq,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.ble_eq,
    List.all_eq_true] at h
  refine ⟨congrArg Int.ofNat h.1,h.2.1,h.2.2.1,fun d hd ↦ ?_⟩
  have g := h.2.2.2 d (List.mem_range.mpr hd)
  rwa [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at g

/-- **The words are what the records hold.** -/
theorem reads_all (L : Lane D) : full.columns.Reads index D :=
  Store.reads full_ok rfl (fun i hi ↦ by rw [L.a i hi,(start_facts hi).1]; rfl) (fun i hi ↦ by rw [L.b i hi]; rfl)
    (fun d _ i hi ↦ by rw [L.z i hi]; rfl) L.exact L.masked L.kept

/-- **The premise `start` at every site.** -/
theorem start_all (L : Lane D) : ∀ i < 80, StartLaw (D i).chain (D i).kept.value := by
  intro i hi
  obtain ⟨a,z4,pay,steps⟩ := start_facts hi
  have low (d : ℕ) (hd : d < 5) : (D i).kept.value d = (lane 192 (full.word d) i : ℕ) :=
    congrArg Int.ofNat ((reads_all L).word d (by omega)|>.2 i hi)
  rw [← L.a i hi] at a
  have b := L.b i hi
  have base : (baseN : ℤ) = 13962428658110000 := rfl
  have one : (unit16 : ℤ) = 10000000000000000 := by norm_num [unit16]
  refine ⟨⟨by rw [b]; norm_num,by rw [b,base]; norm_num,?_,?_⟩,fun d _ ↦ ?_,fun d hd ↦ ?_,fun d hd one_le ↦ ?_⟩
  · rw [L.z i hi,one]
    exact_mod_cast z4
  · rw [L.z i hi,a,b,base,one]
    have p : ((lane 192 (z 4) i : ℕ) : ℤ)*2837250723296537+139624286581100000000000000000000 ≤
        ((lane 192 Data.a i : ℕ) : ℤ)*10000000000000000 := by exact_mod_cast pay
    linarith
  · rw [L.z i hi]
    exact Int.natCast_nonneg _
  · rw [L.z i hi,L.z i hi]
    exact Int.ofNat_le.mpr (steps d (Finset.mem_range.mp hd)).1
  · obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp one_le)
    have he := Finset.mem_range.mp hd
    rw [L.z i hi,low _ he]
    exact Int.ofNat_le.mpr (steps e (by omega)).2

/-- **The floor test of every nonempty label at every site.** -/
theorem floors_all (L : Lane D) : ∀ i < 80, ∀ p, 0 < p → p < 60000 → (D i).floorOk ratePos p = true :=
  Store.floors_all (reads_all L) floors_ok

/-- **The walks of every site in both modes**, the trunk and the branch below each cut, with the charges `ownAt`. -/
theorem walks_all (L : Lane D) (mode : Bool) : ∀ i < 80,
    (trunk cutAt 18 0).walkN ((D i).natTable ratePos upperPos keep (fun p ↦ lane 192 (full.columns.own p) i) (capPos 0) 18)
      mode (fun c ↦ Lanes.site i (entry (read sites) mode c)) (none,[]) = true ∧
    ∀ c ∈ (trunk cutAt 18 0).cuts, (branch c).walkN ((D i).natTable ratePos upperPos keep
      (fun p ↦ lane 192 (full.columns.own p) i) (capPos 0) 18) mode (fun c ↦ Lanes.site i (entry (read sites) mode c))
        (Lanes.site i (entry (read sites) mode c)) = true :=
  Store.walks_all full_ok (reads_all L) rfl (fun _ hp ↦ (keep_fits hp).2) floors_ok (trunk_ok mode) (branches_ok mode)

end Domino.Motif.Bind.Rule.Lanes.Data
