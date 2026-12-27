import Tests.Paper.GapMaximum
import Tests.Paper.ReaderEstimate

/-! # The condition (U3) as printed

Section 3.1, (6), (7), (8) and (9). The condition `U3` of the other files is stated with the forests and codes of the
library. Here are the four lines of the page, and `U3_iff` proves that they are equivalent to `U3`.

A word is a list of brackets, and `true` is an opening one. A reward is a function of a record r and a site i. -/

namespace PaperUpper
open RootCut Tests.Paper.ReaderEstimate
noncomputable section

/-! ### Expectations -/

/-- ΓU(r,i) is the sum over all texts that the reader can write into one gap. A text is a list of tokens, and the number
t in the list stands for the token with t opening brackets. The first factor is the probability of the text and of the
stop after it. The second one is U at the last record and site, or 0 if the run fails. -/
theorem Γ_hasSum (U : Reward) (r : Fin 8) (i : Fin pkt.n) :
    HasSum (fun w : List ℕ ↦ (Scan.probability pkt.e b α (ScanHistory.events w) i : ℝ) *
      (ScanHistory.finalFloor w r).elim 0 fun r' ↦ U (r',ScanHistory.finalSite pkt.e w i)) (Γ U (r,i)) := by
  rw [Γ_eq]
  exact ScanHistory.reserveSum pkt.e b α_pos α_lt_one.le U r i

/-- (E_F U)(r,i), the expected value of U after the forest F has been read from (r,i). The sum is over the histories for
F, which are the texts for all gaps of F. A failed run counts as 0. -/
def E (F : StanleyWilf.Forest) (U : Reward) (j : Signed.Reserve pkt.n) : ℝ :=
  ∑' es : Partition.Run F, (Scan.probability pkt.e b α es.val j.2 : ℝ) *
    (Payment.move es.val [j.1]).elim 0 fun z ↦ U (z.headD 0,Payment.site pkt.e es.val j.2)

/-- The sum for E_F U converges, and its value is the one of the library. -/
theorem E_hasSum (F : StanleyWilf.Forest) (U : Reward) (j : Signed.Reserve pkt.n) :
    HasSum (fun es : Partition.Run F ↦ (Scan.probability pkt.e b α es.val j.2 : ℝ) *
      (Payment.move es.val [j.1]).elim 0 fun z ↦ U (z.headD 0,Payment.site pkt.e es.val j.2))
      (ReturnLaw.eval pkt.e b α F U j) :=
  Nested.all pkt.e b α_pos α_lt_one.le F (ReturnLaw.lift U) [j.1] j.2

theorem E_eq (F : StanleyWilf.Forest) (U : Reward) (j : Signed.Reserve pkt.n) :
    E F U j = ReturnLaw.eval pkt.e b α F U j := (E_hasSum F U j).tsum_eq

/-- S_F = E_F 1, the probability of survival. -/
def S (F : StanleyWilf.Forest) (r : Fin 8) (i : Fin pkt.n) : ℝ := E F (fun _ ↦ 1) (r,i)

theorem S_eq (F : StanleyWilf.Forest) (r : Fin 8) (i : Fin pkt.n) :
    S F r i = ReturnLaw.survive pkt.e b α F r i := E_eq F _ (r,i)

/-- A function of the site alone, as a function of a record and a site. -/
def ofSite (Y : Fin pkt.n → ℝ) : Reward := fun j ↦ Y j.2

/-- (Γ₇Y)(i) = (ΓY)(7,i). -/
def Γ₇ (Y : Fin pkt.n → ℝ) (i : Fin pkt.n) : ℝ := Γ (ofSite Y) (7,i)

/-! ### Codes and short words -/

/-- w is the code of C: the word of C if |C| ≤ 9, and otherwise the part of it that ends with the tenth opening
bracket. -/
def CodeOf (w : Contour.Word) (C : StanleyWilf.Forest) : Prop :=
  (vertices C ≤ 9 ∧ w = C.path) ∨
    (10 ≤ vertices C ∧ ∃ u v, C.path = u ++ true::v ∧ Contour.size u = 9 ∧ w = u ++ [true])

/-- w is the code of some forest. -/
def IsCode (w : Contour.Word) : Prop := ∃ C, CodeOf w C

/-- e is short: it is empty, or it is a beginning of the word of some forest, ends with an opening bracket and has at
most nine opening brackets. -/
def IsShort (e : Contour.Word) : Prop :=
  e = [] ∨ ∃ C : StanleyWilf.Forest, e <+: C.path ∧ e.getLast? = some true ∧ Contour.size e ≤ 9

/-- H(w). The library stores the brackets of a code with the other sign. -/
def price (w : Contour.Word) : ℝ := H (RootBinding.bits w)

private theorem code_stop {u : Contour.Word} (h : 10 ≤ Contour.size u) (v : Contour.Word) :
    Ledger.code (u ++ v) = Ledger.code u := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton v a ih =>
    have big : 10 ≤ Contour.size (u ++ v) := h.trans (by simp [Contour.size])
    rw [← List.append_assoc,Ledger.frozen big,ih]

/-- The code of the page is the one of the library. -/
theorem codeOf_iff (w : Contour.Word) (C : StanleyWilf.Forest) : CodeOf w C ↔ w = key C := by
  constructor
  · rintro (⟨le,rfl⟩|⟨_,u,v,e,nine,rfl⟩)
    · exact (Ledger.short (Nat.lt_succ_of_le le)).symm
    · have ten : Contour.size (u ++ [true]) = 10 := by
        simp only [Contour.size,List.count_append,List.count_singleton_self] at nine ⊢
        omega
      have small : Contour.size u < 10 := by omega
      rw [key,e,show u ++ true::v = (u ++ [true]) ++ v by simp,code_stop ten.ge,Ledger.snoc,
        Ledger.short small,Ledger.extend,ite_eq_left small]
  · rintro rfl
    rcases Nat.lt_or_ge (vertices C) 10 with small|big
    · exact .inl ⟨Nat.le_of_lt_succ small,Ledger.short small⟩
    · obtain ⟨u,v,nine,e,c⟩ := Ledger.firstTen C.path big
      exact .inr ⟨big,u,v,e,nine,c⟩

private theorem isCode_key (C : StanleyWilf.Forest) : IsCode (key C) := ⟨C,(codeOf_iff _ C).mpr rfl⟩

private theorem short_size {e : Contour.Word} (h : IsShort e) : Placement.Ends e ∧ Contour.size e < 10 := by
  rcases h with rfl|⟨_,_,last,size⟩
  · exact ⟨.inl rfl,by simp [Contour.size]⟩
  · exact ⟨.inr last,Nat.lt_succ_of_le size⟩

/-- A short word is a beginning of the code of some forest. -/
private theorem short_prefix {e : Contour.Word} (h : IsShort e) : ∃ C, e <+: key C := by
  obtain ⟨last,size⟩ := short_size h
  rcases h with rfl|⟨C,pre,_⟩
  · exact ⟨.nil,List.nil_prefix⟩
  refine ⟨C,?_⟩
  rcases Nat.lt_or_ge (Contour.size C.path) 10 with small|big
  · rw [key,Ledger.short small]
    exact pre
  obtain ⟨v,r⟩ := RootCut.initial C.path
  rw [← r] at pre
  refine RootCut.inside pre last ?_
  change Contour.size e ≤ Contour.size (Ledger.code C.path)
  rw [Ledger.sizeCode]
  omega

private theorem matches_short {C : StanleyWilf.Forest} {e : Contour.Word} (h : RootStep.Matches C e) :
    IsShort e := by
  obtain ⟨pre,last,size⟩ := h
  rcases last with rfl|last
  · exact .inl rfl
  · exact .inr ⟨C,pre.trans (RootCut.initial C.path),last,Nat.le_of_lt_succ size⟩

/-! ### The four lines -/

/-- (6), (eq:short): S_C(0,i) ≤ D_w(i) if w is the code of C and |C| ≤ 9. -/
def LineShort : Prop :=
  ∀ (C : StanleyWilf.Forest) (w : Contour.Word), CodeOf w C → vertices C ≤ 9 → ∀ i, S C 0 i ≤ D w i

/-- (7), (eq:long): (E_p Γ X_e)(0,i) ≤ D_w(i) if w = ⟨p⟩[e is a code with ten opening brackets. The function X_e is
given for the short words e only. -/
def LineLong : Prop :=
  ∀ (p : StanleyWilf.Forest) (e w : Contour.Word), w = p.path ++ true::e → IsShort e → IsCode w →
    Contour.size w = 10 → ∀ i, E p (Γ (ofSite (X e))) (0,i) ≤ D w i

/-- (8), (eq:label): D_w(i) ≤ H(w) X_e(i) if the code w begins with the short word e. -/
def LineLabel : Prop :=
  ∀ w e : Contour.Word, IsCode w → IsShort e → e <+: w → ∀ i, D w i ≤ price w * X e i

/-- (9), (eq:free): (Γ₇D_w)(i) ≤ H(w) for every code w. -/
def LineFree : Prop := ∀ w : Contour.Word, IsCode w → ∀ i, Γ₇ (D w) i ≤ price w

theorem eq_short_iff : RootStep.ShortBlock pkt.e b D α ↔ LineShort := by
  constructor
  · intro h C w c le i
    rw [S_eq,(codeOf_iff w C).mp c]
    exact h C (Nat.lt_succ_of_le le) i
  · intro h C lt i
    rw [← S_eq]
    exact h C (key C) ((codeOf_iff _ C).mpr rfl) (Nat.le_of_lt_succ lt) i

private theorem long_sum (p : StanleyWilf.Forest) (e : Contour.Word) (i : Fin pkt.n) :
    E p (Γ (ofSite (X e))) (0,i) =
      ReturnLaw.eval pkt.e b α (p.join (.node .nil .nil)) (fun j ↦ X e j.2) (0,i) := by
  have g : Γ (ofSite (X e)) = Signed.Gap.RealGap.value α (Scan.B pkt.e b) (fun j ↦ X e j.2) :=
    funext (Γ_eq (ofSite (X e)))
  rw [E_eq,g]
  exact (ReturnLaw.bare pkt.e b α_pos α_lt_one.le p (X e) (0,i)).symm

theorem eq_long_iff : RootStep.LongBlock pkt.e b D X α ↔ LineLong := by
  constructor
  · rintro h p e w rfl short ⟨C,c⟩ ten i
    have c' := (codeOf_iff _ C).mp c
    have big : 10 ≤ vertices C := by
      have s := Ledger.sizeCode C.path
      change Contour.size (key C) = min (vertices C) 10 at s
      rw [← c',ten] at s
      omega
    obtain ⟨last,size⟩ := short_size short
    obtain ⟨C₀,pre₀⟩ := short_prefix short
    obtain ⟨p',c₁,d,u,rfl,w',pre,_⟩ := RootCut.long C big
    obtain ⟨rfl,rfl⟩ := RootCut.unique pre₀ pre (c'.trans w')
    rw [long_sum,c']
    exact h p c₁ d e big w' ⟨pre,last,size⟩ i
  · intro h p c d u big w m i
    have ten : Contour.size (key (p.join (.node c d))) = 10 :=
      (Ledger.sizeCode _).trans (min_eq_right big)
    rw [← long_sum]
    exact h p u _ w (matches_short m) (isCode_key _) ten i

theorem eq_label_iff : RootStep.PrefixPay (RootBinding.height H) D X ↔ LineLabel := by
  constructor
  · rintro h w e ⟨C,c⟩ short pre i
    obtain ⟨last,size⟩ := short_size short
    have c' := (codeOf_iff w C).mp c
    subst c'
    exact h C e ⟨pre,last,size⟩ i
  · intro h C e m i
    exact h (key C) e (isCode_key C) (matches_short m) m.1 i

private theorem free_eq (Y : Fin pkt.n → ℝ) (i : Fin pkt.n) :
    Γ₇ Y i = Signed.Gap.RealGap.value α (Scan.G pkt.e b) Y i := by
  rw [Γ₇,Γ_eq]
  exact ReturnLaw.free pkt.e b α_pos α_lt_one.le (ofSite Y) i

theorem eq_free_iff : RootStep.FreePay (RootBinding.height H) pkt.e b D α ↔ LineFree := by
  constructor
  · rintro h w ⟨C,c⟩ i
    have c' := (codeOf_iff w C).mp c
    subst c'
    rw [free_eq]
    exact h C i
  · intro h C i
    rw [← free_eq]
    exact h (key C) (isCode_key C) i

/-- The condition (U3) is equivalent to the four printed lines (6), (7), (8) and (9). -/
theorem U3_iff : U3 ↔ LineShort ∧ LineLong ∧ LineLabel ∧ LineFree := by
  rw [U3,eq_short_iff,eq_long_iff,eq_label_iff,eq_free_iff]

/-- info: 'PaperUpper.Γ_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Γ_hasSum
/-- info: 'PaperUpper.E_hasSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms E_hasSum
/-- info: 'PaperUpper.U3_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms U3_iff

end
end PaperUpper
