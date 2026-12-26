import Growth1324.Upper.Check.Contours.Tiers.ContourTiers
import Tests.Support.Shared.Refuses

/-! Symbolic rejection and binding tests. -/
namespace FusedTests
open Contour Folded.Order Folded.Order.Arithmetic Assembly Fused ContourParts

variable {n : ℕ} (e : Site ≃ Fin n) (word : Fin n → ℕ) (P : Plan) (T : Tree)
  (f : Update) (more : State → Bool) (B : Book)

theorem init_index (i j : Fin n) : Scan.init e i = Scan.init e j ↔ i = j := by
  refine ⟨fun h => e.symm.injective (Subtype.ext (congrArg (fun s : State => s.val) h)),?_⟩
  exact fun h => congrArg (Scan.init e) h

theorem at_boundary (i : Fin n) (v : ℕ) :
    atSite e word (Scan.init e i) v = true ↔ v = word i := by
  rw [atSite_iff]
  exact ⟨fun h => h i rfl,fun h j eq => h.trans (congrArg word ((init_index e i j).mp eq))⟩

theorem non_boundary (s : State) (v : ℕ) (hs : ¬ Contour.Boundary s.val) :
    atSite e word s v = true := by
  simp [atSite,hs]

theorem root_mismatch (i : Fin n) (root : T.root = Scan.init e i)
    (bad : P.root ≠ word i) : walkCheck e word P T f more ≠ true := by
  intro ok
  exact bad (((visited e word P T f more).mp ok _ List.mem_cons_self).1 i root)

theorem last_mismatch (i : Fin n) (v : ℕ) (before : List (State × ℕ))
    (last : trace T (fun _ => P.root) f = before ++ [(Scan.init e i,v)])
    (bad : v ≠ word i) : walkCheck e word P T f more ≠ true := by
  intro ok
  have mem : (Scan.init e i,v) ∈ trace T (fun _ => P.root) f := by rw [last]; simp
  exact bad (((visited e word P T f more).mp ok _ mem).1 i rfl)

theorem stale (i : Fin n) (v : ℕ) (mem : (Scan.init e i,v) ∈ trace T (fun _ => P.root) f)
    (bad : v ≠ word i) : walkCheck e word P T f more ≠ true := by
  intro ok
  exact bad (((visited e word P T f more).mp ok _ mem).1 i rfl)

theorem swapped (i j : Fin n) (mem : (Scan.init e i,word j) ∈ trace T (fun _ => P.root) f)
    (bad : word i ≠ word j) : walkCheck e word P T f more ≠ true := by
  exact stale e word P T f more i _ mem bad.symm

theorem conflicting_duplicate (i : Fin n) (u v : ℕ)
    (one : (Scan.init e i,u) ∈ trace T (fun _ => P.root) f)
    (two : (Scan.init e i,v) ∈ trace T (fun _ => P.root) f)
    (bad : u ≠ v) : walkCheck e word P T f more ≠ true := by
  intro ok
  have test := (visited e word P T f more).mp ok
  exact bad (((test _ one).1 i rfl).trans ((test _ two).1 i rfl).symm)

theorem no_second_word (h : check B T = true) (ok : walkCheck e word P T f more = true)
    (other : Fin n → ℕ) (ok' : walkCheck e other P T f more = true) : word = other := by
  funext i
  exact (checkpoint_eq P e h f i _ (checkpoint_of_walk e word P f more h ok i)).symm.trans
    (checkpoint_eq P e h f i _ (checkpoint_of_walk e other P f more h ok' i))

/-- Equal duplicates can pass the local comparisons. The contour must reject them. -/
theorem equal_duplicate (i : Fin n) (x : Literal) (eq : word i = P.root) :
    let s := Scan.init e i
    let tree : Tree := ⟨s,x,.cons s x .nil .nil⟩
    walkCheck e word P tree (fun _ _ u => u) (fun _ => true) = true ∧ check B tree ≠ true := by
  dsimp only
  have a := (at_boundary e word i P.root).mpr eq.symm
  constructor
  · simp [walkCheck,walkAll,a]
  intro h
  have nd := unique h
  simp [order,keys] at nd

theorem missing (i : Fin n) (absent : Scan.init e i ∉ order T) (D : Tier n) :
    ¬ (check B T = true ∧ packed e B T D = true) := by
  exact fun ok => absent (cover ok.1 _)

theorem bad_more (s : State) (h : check B T = true) (bad : more s ≠ true) :
    walkCheck e word P T f more ≠ true := by
  exact fun ok => bad (((walkCheck_iff e word P f more h).mp ok).2 s (cover h s))

theorem no_fields (a w : ℕ) : maskedWord a 0 w = true ↔ w = 0 := by
  simp [maskedWord,limit,highMask]

theorem high_extension (a k w : ℕ) :
    maskedWord a k (w + limit a k) ≠ true := by
  rw [maskedWord,ne_eq,decide_eq_true_eq]
  exact fun h => (Nat.not_lt_of_ge (Nat.le_add_left _ _)) h.1

theorem padding (k w j : ℕ) (hj : j < k)
    (carry : Packed.base P.a ≤ digit P w j + P.bias) : maskedWord P.a k w ≠ true := by
  exact fun h => reject_carry P hj carry ((masked_iff P k w).mp h)

theorem first_forbidden_bit (k : ℕ) : maskedWord P.a (k+1) (2^P.a) ≠ true := by
  apply padding P _ _ 0 (Nat.succ_pos _)
  have small : (2:ℕ)^P.a < 2^(30+P.a) := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [digit,Packed.valueAt,Nat.mul_zero,Nat.shiftRight_zero,Nat.mod_eq_of_lt small,
    sub_add_cancel,Packed.base,le_refl]

theorem largest_field (a : ℕ) : maskedWord a 1 (2^a-1) = true := by
  have small : (2:ℕ)^a < 2^(30+a) := Nat.pow_lt_pow_right (by decide) (by omega)
  have h : 2^a-1 < Fused.limit a 1 := by
    rw [Fused.limit,Nat.mul_one]
    exact lt_of_le_of_lt (Nat.sub_le _ _) small
  rw [maskedWord,decide_eq_true_eq,high_iff h]
  exact ⟨h,by simp [Packed.low,Packed.digits]⟩

variable (D : Tier n)

theorem width_equality (i : Signed.Reserve n) (bad : 2*D.m = D.pack.w) :
    packed e B T D ≠ true := by
  intro h
  rw [packed,decide_eq_true_eq] at h
  have p := h.2.2.2.2.1 i
  rw [placement,decide_eq_true_eq] at p
  exact p.1.ne bad

theorem cross_lane (i : Signed.Reserve n) (j k : Fin D.m) (ne : j ≠ k)
    (swapped : (D.S (D.idx j) i).sumWord.lane = k.val) : packed e B T D ≠ true := by
  intro h
  rw [packed,decide_eq_true_eq] at h
  have p := h.2.2.2.2.1 i
  rw [placement,decide_eq_true_eq] at p
  exact ne (Fin.ext (((p.2 j).1).symm.trans swapped))

theorem wrong_close (s : State) (k : Lane D.r D.k) (h : check B T = true)
    (bad : atLane e D k s (expected B s) (D.pack.close s (expected B s)) ≠ true) :
    packed e B T D ≠ true := by
  intro ok
  have op := (originalChecks e D h ok).2.1 k
  exact bad (((check8_iff e B T D k).mp op).2.2 s (cover h s))

theorem bad_up (s : State) (h : check B T = true)
    (bad : atUp e D s (expected B s) (D.pack.close s (expected B s)) ≠ true) :
    packed e B T D ≠ true := by
  intro ok
  have op := (originalChecks e D h ok).2.2
  exact bad (((gate8_iff e B T D).mp op).2.2 s (cover h s))

theorem check_client (k : Lane D.r D.k) (h : check B T = true) (ok : packed e B T D = true) :
    check8 D.pack e D.pick B T D.A (weightedTable D.H D.Z D.dual D.z back8)
      (30+D.z) k (D.idx.symm k).val (D.R k) (D.S k) D.word (fun i => D.X i k) = true := by
  refuses exact (originalChecks e D h ok).2.2
  exact (originalChecks e D h ok).2.1 k

theorem gate_client (h : check B T = true) (ok : packed e B T D = true)
    (other : Tier n) (_foreign : packed e B T other = true) :
    gate8 D.idx D.pack e B T D.t D.w D.c D.X D.word D.rows = true := by
  refuses exact (originalChecks e other h _foreign).2.2
  exact (originalChecks e D h ok).2.2

theorem wrong_word (i : Fin n) (h : check B T = true) (ok : packed e B T D = true)
    (foreign : Fin n → ℕ) (_other : walkCheck e foreign D.pack T (next8 D.pack) more = true) :
    checkpoint D.pack e T (next8 D.pack) i (D.word i) = true := by
  refuses exact checkpoint_of_walk e foreign D.pack (next8 D.pack) more h _other i
  rw [packed,decide_eq_true_eq] at ok
  exact checkpoint_of_walk _ _ _ _ _ h ok.2.2.2.2.2.2 i

variable (x y : Sharded.Input) {d : Directory} {cap : ℕ} {ns : List ℕ}

theorem missing_packet (i : Fin x.data.n) (absent : Scan.init x.data.e i ∉ order x.data.tree) :
    ¬ (PacketReceipts x d cap ns ∧ tiers x = true) := by
  exact fun ok => absent (cover (validated x ok.1) _)

theorem duplicate_packet (i : Fin x.data.n) (l t : List State)
    (pos : order x.data.tree = l ++ Scan.init x.data.e i :: t) (again : Scan.init x.data.e i ∈ t) :
    ¬ (PacketReceipts x d cap ns ∧ tiers x = true) := by
  intro ok
  have nd := unique (validated x ok.1)
  rw [pos] at nd
  exact (List.nodup_cons.mp nd.of_append_right).1 again

theorem packet_client (r : PacketReceipts x d cap ns) (ok : tiers x = true)
    (_r' : PacketReceipts y d cap ns) : tiersLeft x = true := by
  refuses exact (tiersLeft_iff x _r').mp ok
  exact (tiersLeft_iff x r).mp ok

end FusedTests
