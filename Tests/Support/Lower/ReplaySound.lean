module

public import Tests.Support.Lower.ReplayPlans

/-! # From a complete packed replay to each site law -/
@[expose] public section
namespace Domino.Motif.Bind.PackedSite
open Forest Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump Finset

def rowOK (B : Book) (i : ℕ) : Bool :=
  let p := B.src.label i
  route B i && ratesOK B p && floorsOK B p &&
    if p = .nil then true else both fun mode ↦ chainOK B p mode && planOK B mode p

/-- The expected count includes the empty row. Each lane is checked even if the
proposal uses different stored/propagated branches at all eighty positions. -/
def verifyAll (n : ℕ) (B : Book) : Bool :=
  (n == B.src.count) && header B && nilOK B && startOK B && every n (rowOK B)

variable {B : Book} {n : ℕ} {m : Menu}

def rowsFrom (B : Book) (lo len : ℕ) : Bool :=
  every len (fun j ↦ rowOK B (lo+j))

/-- A tree of independent checks can be combined without reducing the whole
certificate in one kernel call. The second interval must start at the first end. -/
theorem rows_join {lo u v : ℕ} (left : rowsFrom B lo u = true)
    (right : rowsFrom B (lo+u) v = true) : rowsFrom B lo (u+v) = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have hj' := List.mem_range.mp hj
  change rowOK B (lo+j) = true
  by_cases h : j < u
  · exact atRow left h
  rw [show lo+j = lo+u+(j-u) by omega]
  exact atRow right (show j-u < v by omega)

theorem verify_from_rows (count : n = B.src.count) (head : header B = true)
    (empty : nilOK B = true) (start : startOK B = true) (all : rowsFrom B 0 n = true) :
    verifyAll n B = true := by
  have rows : every n (rowOK B) = true := by
    simpa only [rowsFrom,zero_add] using all
  simp only [verifyAll,Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨⟨⟨count,head⟩,empty⟩,start⟩,rows⟩

/-- This is a consequence of the checker. No instance is supplied by a producer. -/
structure Checked (n : ℕ) (B : Book) : Prop where
  count : n = B.src.count
  head : header B = true
  empty : nilOK B = true
  start : startOK B = true
  row : ∀ i < B.src.count, rowOK B i = true

theorem checked (ok : verifyAll n B = true) : Checked n B := by
  simp only [verifyAll,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨e,h⟩,nil⟩,s⟩,rows⟩ := ok
  subst n
  exact ⟨rfl,h,nil,s,fun _ hi ↦ atRow rows hi⟩

theorem row_split {i : ℕ} (ok : rowOK B i = true) :
    route B i = true ∧ ratesOK B (B.src.label i) = true ∧
    floorsOK B (B.src.label i) = true ∧
    (B.src.label i ≠ .nil → ∀ b, chainOK B (B.src.label i) b = true ∧
      planOK B b (B.src.label i) = true) := by
  simp only [rowOK,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨r,s⟩,f⟩,t⟩ := ok
  refine ⟨r,s,f,fun ne b ↦ ?_⟩
  rw [ite_eq_right ne] at t
  exact Bool.and_eq_true_iff.mp (atMode t b)

theorem ptr_sound {W : Source} {i k : ℕ} {f : Forest} (h : priorPtr W i k f = true) :
    k < i ∧ k < W.count ∧ k = W.index f ∧ W.label k = f := by
  simp only [priorPtr,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem route_of_replay (ok : verifyAll n B = true) {i : ℕ} (hi : i < n) :
    let p := B.src.label i
    let r := B.tape.row i
    B.src.index p = i ∧ r.size = nodes p ∧ r.size ≤ 30 ∧
    r.key = keyOf p ∧ r.gaps < 2^(pointerBits B.src.count*r.size) ∧
    (i = 0 → p = .nil ∧ r.parent = 0) ∧
    (i ≠ 0 → r.parent < i ∧ r.parent < B.src.count ∧
      r.parent = B.src.index (promote p) ∧ B.src.label r.parent = promote p) ∧
    ∀ j < r.size, let k := ptr B.src.count r.gaps j
                  k < i ∧ k < B.src.count ∧ k = B.src.index (kid p j) ∧
                    B.src.label k = kid p j := by
  have c := checked ok
  rw [c.count] at hi
  have r := (row_split (c.row i hi)).1
  simp only [route,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨idx,size⟩,lim⟩,_⟩,key⟩,width⟩,parent⟩,gaps⟩ := r
  refine ⟨idx,size,lim,key,width,?_,?_,fun _ hj ↦ ptr_sound (atRow gaps hj)⟩
  · intro z
    rw [ite_eq_left z] at parent
    simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] using parent
  · intro ne
    rw [ite_eq_right ne] at parent
    exact ptr_sound (Bool.and_eq_true_iff.mp parent).2

theorem header_of_replay (ok : verifyAll n B = true) :
    B.tape.count = n ∧ n = B.src.count ∧ B.tape.marks = B.src.marks ∧
    B.tape.sites = 80 ∧ B.tape.base = base ∧ 0 < n ∧ n ≤ 2^pointerBits n ∧
    B.src.index .nil = 0 := by
  have c := checked ok
  have h := c.head
  simp only [header,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rows,marks⟩,sites⟩,rate⟩,pos⟩,fits⟩,z⟩ := h
  rw [c.count]
  exact ⟨rows,rfl,marks,sites,rate,pos,fits,z⟩

theorem order_of_replay (ok : verifyAll n B = true) {i : ℕ} (hi : i+1 < n) :
    let s := B.tape.row i
    let t := B.tape.row (i+1)
    s.size < t.size ∨ s.size = t.size ∧ s.key < t.key := by
  have c := checked ok
  rw [c.count] at hi
  have r := (row_split (c.row _ hi)).1
  simp only [route,Bool.and_eq_true,ite_eq_right (Nat.succ_ne_zero i),Nat.add_sub_cancel,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at r
  exact r.1.2.1.2

theorem sourceCap_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true)
    {p : Forest} (hp : p ∈ m.labels) {d : ℕ} (hd : d < 5) :
    (ratesOf B).cap p d = up (sourceCap B.src (B.src.index p) d) := by
  obtain ⟨hi,e⟩ := cov.back p hp
  have r := (row_split ((checked ok).row _ hi)).2.1
  rw [e] at r
  have col := atRow (Bool.and_eq_true_iff.mp r).2 hd
  have c := of_decide_eq_true (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp col).1).1
  exact congrArg up c.1

theorem rates_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true) :
    RateLaw m (ratesOf B) :=
  rates_sound cov (checked ok).empty (fun i hi ↦ (row_split ((checked ok).row i hi)).2.1)

theorem floors_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true) (a : Fin 80) :
    FloorLaw m (floorsOf B a) :=
  floors_sound cov (fun i hi ↦ (row_split ((checked ok).row i hi)).2.2.1) a

theorem modes_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true)
    {p : Forest} (hp : p ∈ m.labels) (ne : p ≠ .nil) (b : Bool) :
    chainOK B p b = true ∧ planOK B b p = true := by
  obtain ⟨hi,e⟩ := cov.back p hp
  have r := (row_split ((checked ok).row _ hi)).2.2.2
  rw [e] at r
  exact r ne b

/-- The cached word used for an unmasked occurrence is determined by the unmasked
terminal numerator and its own depth-zero rate. -/
theorem exactH_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true)
    {p : Forest} (hp : p ∈ m.labels) (ne : p ≠ .nil) (a : Fin 80) :
    let r := rowOf B p
    let y := value a ((r.trace false).V (nodes p) (nodes p))
    let s := value a r.exactH
    let rate := up (rateAt r false 0)
    r.exactH = seenWord r false 0 ∧
    (unit16+s)*rate ≤ y*unit16 ∧ y*unit16 < (unit16+s+up 1)*rate := by
  obtain ⟨hi,e⟩ := cov.back p hp
  have f := (row_split ((checked ok).row _ hi)).2.2.1
  rw [e] at f
  have eq : (rowOf B p).exactH = (rowOf B p).slack false 0 :=
    eq_of_beq (Bool.and_eq_true_iff.mp f).1
  refine ⟨eq,?_⟩
  rw [eq]
  exact terminal_sound (Bool.and_eq_true_iff.mp (modes_of_replay cov ok hp ne false).2).2 a

/-- Zero floors for the common law. Site floors are recovered from the same replay. -/
def packetOf (cov : Covers B.src m) (ok : verifyAll n B = true) : LawPacket m where
  rates := ratesOf B
  floors := ⟨fun _ _ _ ↦ 0,fun _ _ ↦ 0⟩
  rate_ok := rates_of_replay cov ok
  floor_ok := by simp [FloorLaw]

structure Aux (κ : Type) where
  power : ℕ
  point : κ → ℤ
  expo : κ → ℤ
  discount : κ → ℤ
  bills : BillTable

def tableOf (B : Book) (a : Fin 80) (D : Aux (Fin B.src.marks)) :
    SiteTable (Fin B.src.marks) where
  floors := floorsOf B a
  chain := chainAt B a
  power := D.power
  point := D.point
  expo := D.expo
  discount := D.discount
  bills := D.bills
  plan := planTable B a

variable {P : Prices (Fin B.src.marks)} {A : Assignment m P}
  {x y : Fin B.src.marks → ℝ}

/-- Explicit identification of the source marks and selected codes with the
independent signed price and assignment interfaces. -/
structure SameSource (B : Book) {m : Menu} {Q : LawPacket m}
    {P : Prices (Fin B.src.marks)} {A : Assignment m P} {x y : Fin B.src.marks → ℝ}
    (Z : Shared Q A x y Join.grid root8) : Prop where
  code : P.code = B.src.code
  seed : A.seed = B.src.seed
  picks : Z.picks = B.src.picks
  budget : Z.budget = B.src.budget
  xN : Z.xN = B.src.x
  yN : Z.yN = B.src.y

/-- The caller supplies payment and bill laws for this source. In
particular the discount in the bill is the one justified by the payment.
The replay needs source coverage, and the two plan proofs also use the fee hypothesis. -/
theorem site_of_replay (cov : Covers B.src m) (ok : verifyAll n B = true)
    (Z : Shared (packetOf cov ok) A x y Join.grid root8) (ids : SameSource B Z)
    (a : Fin 80) (D : Aux (Fin B.src.marks))
    (pay : ∀ i, PayLaw D.power (shift (B.src.x i) (B.src.y i) a)
      (D.point i) (D.expo i) (D.discount i))
    (bill : BillLaw B.src.picks B.src.seed B.src.budget D.discount Z.runs (chainAt B a) D.bills)
    (fees : Fees B a m Z.codes B.src.picks Z.runs D.bills) :
    SiteLaw Z a (tableOf B a D) := by
  refine ⟨floors_of_replay cov ok a,chain_sound (checked ok).start
    (fun _ hp ne b ↦ (modes_of_replay cov ok hp ne b).1) a,?_,?_,?_⟩
  · intro i
    rw [ids.xN,ids.yN]
    exact pay i
  · rw [ids.picks,ids.seed,ids.budget]
    exact bill
  · intro b p hp ne
    rw [ids.picks]
    exact plan_sound fees hp (modes_of_replay cov ok hp ne b).2

/-- Every lane, with a single common packet. The resulting family has exactly
the type of the laws field of the finite client. -/
theorem all_eighty (cov : Covers B.src m) (ok : verifyAll n B = true)
    (Z : Shared (packetOf cov ok) A x y Join.grid root8) (ids : SameSource B Z)
    (D : Fin 80 → Aux (Fin B.src.marks))
    (pay : ∀ a i, PayLaw (D a).power (shift (B.src.x i) (B.src.y i) a)
      ((D a).point i) ((D a).expo i) ((D a).discount i))
    (bill : ∀ a, BillLaw B.src.picks B.src.seed B.src.budget (D a).discount Z.runs
      (chainAt B a) (D a).bills)
    (fees : ∀ a, Fees B a m Z.codes B.src.picks Z.runs (D a).bills) :
    ∀ a, SiteLaw Z a (tableOf B a (D a)) :=
  fun a ↦ site_of_replay cov ok Z ids a (D a) (pay a) (bill a) (fees a)

end Domino.Motif.Bind.PackedSite
