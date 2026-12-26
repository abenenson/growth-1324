import Growth1324.Upper.Check.Payments.Ranges.RecordWord

/-! Slots and rows of a span of sites in one test, and every point window of a tier from its
spans. Sites are read out of a group of parts, so no module needs the whole store. -/
namespace PriceSlots
open Packed Word22 CloseRule PriceRange
open TableCodec (Bank phi)
open PayTab (Tab)

/-! ## Features -/

/-- The feature bank as one word. -/
noncomputable def joined : ℕ :=
  Tables.phiPart0 + 2^(44*190650) * (Tables.phiPart1 + 2^(44*190650) * Tables.phiPart2)

theorem parts_low : Tables.phiPart0 < 2^(44*190650) ∧ Tables.phiPart1 < 2^(44*190650) := by
  decide +kernel

theorem low_read {A n L H : ℕ} (hL : L < 2^(A*n)) {x : ℕ} (hx : x < n) :
    ((L + 2^(A*n)*H) >>> (A*x)) % 2^A = (L >>> (A*x)) % 2^A := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < A
  · have lt : A*x+b < A*n := by nlinarith
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm L,
      Nat.testBit_two_pow_mul_add H hL,ite_eq_left lt]
  · simp only [Nat.testBit_mod_two_pow,hb,decide_false,Bool.false_and]

theorem high_read {A n L H : ℕ} (hL : L < 2^(A*n)) (x : ℕ) :
    ((L + 2^(A*n)*H) >>> (A*(n+x))) % 2^A = (H >>> (A*x)) % 2^A := by
  rw [Nat.mul_add,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow _ (A*n),
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hL,Nat.zero_add]

theorem joined_read {i j : ℕ} (hi : i < 16796) (hj : j < 26) :
    phi Tables.phi i j = (((joined >>> (44*(26*i+j))) % 2^44 : ℕ) : ℤ) - 2^42 := by
  obtain ⟨p0,p1⟩ := parts_low
  have lt : 26*i+j < 436696 := by omega
  generalize hx : 26*i+j = x at lt
  have unfold_ : phi Tables.phi i j =
      (((Tables.phi.part x >>> (44*(x%190650))) % 2^44 : ℕ) : ℤ) - 2^42 := by
    rw [phi,hx,Bank.nat]
    exact congrArg (fun z : ℕ => (z : ℤ) - 2^42) (ite_eq_left lt)
  rw [unfold_,joined]
  refine congrArg (fun z : ℕ => (z : ℤ) - 2^42) ?_
  have get (q : ℕ) (hq : x/190650 = q) : Tables.phi.part x = Tables.phi.parts.get 0 2 q := by
    rw [← hq]
    rfl
  rcases Nat.lt_or_ge x 190650 with a | a
  · rw [low_read p0 a,get 0 (by omega),Nat.mod_eq_of_lt a]
    rfl
  · obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [high_read p0]
    rcases Nat.lt_or_ge y 190650 with b | b
    · rw [low_read p1 b,get 1 (by omega),show (190650+y)%190650 = y by omega]
      rfl
    · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le b
      rw [high_read p1,get 2 (by omega),show (190650+(190650+z))%190650 = z by omega]
      rfl

/-! ## The test -/

/-- The checked constants of a tier. -/
structure Tools (d c : Bank) (k m h ones : ℕ) (a b : Half) (g : Turns) : Prop where
  one : ones*(2^128-1) = 2^(128*(8*(2*m+1)))-1
  even : a.Is d k m 0
  odd : b.Is d k m 1
  turns : g.Is m h
  stride : d.stride = 128
  bias : d.bias = 2^127
  upStride : c.stride = 64
  upBias : c.bias = 2^63
  few : k ≤ 26
  pos : 0 < m

/-- All slots and all rows of one site. -/
def siteAll (a b : Half) (g : Turns) (c : Bank) (ones k m h s : ℕ) (parts : ℕ → ℕ)
    (S lo j : ℕ) : Bool :=
  strict (record parts (8*(2*m+1)) s (lo+j)) fun Z => strict (cut S (44*26) j) fun f =>
    site a b ones k m Z (fun q => (f >>> (44*q)) % 2^44) &&
      rowsAt g c ones m h Z fun q => (f >>> (44*q)) % 2^44

/-- `n` sites from number `32*B` on. They sit at `lo` in their group of parts. -/
noncomputable def span (a b : Half) (g : Turns) (c : Bank) (ones k m h s : ℕ) (parts : ℕ → ℕ)
    (B lo n : ℕ) : Bool :=
  strict (cut joined (44*(26*32)) B) fun S => each (siteAll a b g c ones k m h s parts S lo) n

/-- The parts of a store from number `P` on, `n` of them. -/
structure Group (F : Bank) (m s P n : ℕ) (parts : ℕ → ℕ) : Prop where
  stride : F.stride = 128
  bias : F.bias = 2^127
  per : F.per = 8*(2*m+1)*s
  total : F.total = 8*(2*m+1)*16796
  here : ∀ p, p < n → F.parts.get 0 F.depth (P+p) = parts p

/-- What a tier asks of site `i`. -/
def SiteRule (φ d c F : Bank) (k m i : ℕ) : Prop :=
  ∀ r, r < 8 → (∀ l, l < m → Rule φ d F k m (8*i+r) l) ∧ RowRule φ c F m (8*i+r)

theorem Reads.less {φ F : Bank} {k m i Z : ℕ} {x : ℕ → ℕ} (r : Reads φ F 26 m i Z x)
    (hk : k ≤ 26) : Reads φ F k m i Z x :=
  ⟨r.room,r.fields,fun q hq => r.narrow q (by omega),fun q hq => r.features q (by omega)⟩

/-- **A span test gives the rules of all its sites.** -/
theorem span_rule {d c F : Bank} {k m h ones s P n B lo count : ℕ} {a b : Half} {g : Turns}
    {parts : ℕ → ℕ} (t : Tools d c k m h ones a b g) (f : Group F m s P n parts) (hs : 0 < s)
    (at_ : 32*B = s*P+lo) (size : count ≤ 32) (fit : lo+count ≤ s*n)
    (inside : 32*B+count ≤ 16796)
    (ok : span a b g c ones k m h s parts B lo count = true) {j : ℕ} (hj : j < count) :
    SiteRule Tables.phi d c F k m (32*B+j) := by
  rw [span,strict_eq,each_iff] at ok
  have q := ok j hj
  rw [siteAll,strict_eq,strict_eq,Bool.and_eq_true] at q
  have global : 32*B+j = s*P+(lo+j) := by omega
  have div : (32*B+j)/s = P+(lo+j)/s := by
    rw [global,Nat.mul_add_div hs]
  have mod : (32*B+j)%s = (lo+j)%s := by
    rw [global,Nat.mul_add_mod]
  have same : record parts (8*(2*m+1)) s (lo+j) =
      record (fun p => parts (p-P)) (8*(2*m+1)) s (32*B+j) := by
    rw [record,record,div,mod,Nat.add_sub_cancel_left]
  have reads : Reads Tables.phi F 26 m (32*B+j) (record parts (8*(2*m+1)) s (lo+j))
      fun q => (cut (cut joined (44*(26*32)) B) (44*26) j >>> (44*q)) % 2^44 := by
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),fun e he => ?_,fun _ _ => Nat.mod_lt _
      (Nat.two_pow_pos _),fun e he => ?_⟩
    · rw [same]
      refine record_read f.stride f.bias f.per ?_ he ?_
      · rw [div,Nat.add_sub_cancel_left]
        exact f.here _ (Nat.div_lt_of_lt_mul (by omega))
      · rw [f.total]
        have := Nat.mul_le_mul_left (8*(2*m+1)) (show 32*B+j+1 ≤ 16796 by omega)
        rw [Nat.mul_succ] at this
        omega
    · rw [joined_read (by omega) he,cut_field _ _ _ _ _ he,
        cut_field _ _ _ _ _ (show 26*j+e < 26*32 by omega),
        show 26*32*B+(26*j+e) = 26*(32*B+j)+e by ring]
  have one := ones_of (by decide) t.one
  have sm : small ones (record parts (8*(2*m+1)) s (lo+j)) = true := by
    have z := q.1
    rw [site,Bool.and_eq_true] at z
    exact z.1
  exact fun r hr => ⟨fun l hl => site_rule one t.even t.odd t.stride t.bias t.few
    (reads.less t.few) q.1 hr hl,
    row_rule t.turns t.pos one t.upStride t.upBias reads sm q.2 hr⟩

/-- The rules of a group of sites, from its spans. -/
theorem group_rule {d c F : Bank} {k m h ones s P n B size : ℕ} {a b : Half} {g : Turns}
    {parts : ℕ → ℕ} (t : Tools d c k m h ones a b g) (f : Group F m s P n parts) (hs : 0 < s)
    (at_ : 32*B = s*P) (fit : size ≤ s*n) (inside : 32*B+size ≤ 16796)
    (ok : ∀ q, 32*q < size →
      span a b g c ones k m h s parts (B+q) (32*q) (min 32 (size-32*q)) = true)
    {i : ℕ} (hi : i < size) : SiteRule Tables.phi d c F k m (32*B+i) := by
  have e : 32*B+i = 32*(B+i/32)+i%32 := by omega
  rw [e]
  exact span_rule t f hs (by omega) (Nat.min_le_left _ _) (by omega) (by omega)
    (ok (i/32) (by omega)) (by omega)

/-! ## The tree of all parts -/

theorem get_left {l r : Tab ℕ} {h i : ℕ} (lt : i < 2^h) :
    (Tab.node l r).get 0 (h+1) i = l.get 0 h i := ite_eq_left lt

theorem get_right {l r : Tab ℕ} {h i : ℕ} (le : 2^h ≤ i) :
    (Tab.node l r).get 0 (h+1) i = r.get 0 h (i-2^h) := ite_eq_right (Nat.not_lt.mpr le)

/-- The subtree at place `G`, `h` levels down. -/
def descend : Tab ℕ → ℕ → ℕ → Tab ℕ
  | t, 0, _ => t
  | .node l r, h+1, G => if G < 2^h then descend l h G else descend r h (G-2^h)
  | .leaf _, _+1, _ => .leaf 0

theorem get_zero (e p : ℕ) : (Tab.leaf 0).get 0 e p = 0 := by
  cases e
  · exact ite_self 0
  · rfl

theorem get_descend (t : Tab ℕ) (h e : ℕ) {G p : ℕ} (hG : G < 2^h) (hp : p < 2^e) :
    t.get 0 (e+h) (2^e*G+p) = (descend t h G).get 0 e p := by
  induction h generalizing t G with
  | zero =>
    obtain rfl : G = 0 := by omega
    rw [Nat.mul_zero,Nat.zero_add]
    cases t <;> rfl
  | succ h ih =>
    cases t with
    | leaf a => exact (get_zero e p).symm
    | node l r =>
      have two : 2^(e+h) = 2^e*2^h := pow_add 2 e h
      rw [descend]
      by_cases lt : G < 2^h
      · rw [ite_eq_left lt,← ih l lt]
        refine get_left (h := e+h) ?_
        have := Nat.mul_le_mul_left (2^e) (show G+1 ≤ 2^h from lt)
        rw [Nat.mul_succ] at this
        omega
      · have le : 2^h ≤ G := Nat.not_lt.mp lt
        have low := Nat.mul_le_mul_left (2^e) le
        rw [ite_eq_right lt,← ih r (by rw [pow_succ] at hG; omega)]
        refine (get_right (h := e+h) (by omega)).trans (congrArg (r.get 0 (e+h)) ?_)
        rw [Nat.mul_sub,two]
        omega

/-! ## All windows of a tier -/

theorem start_lt {j n : ℕ} (h : j < BoundaryParts.count n) : Graph.Binding.Mask.start j < n :=
  BoundaryParts.live.mp h

/-- **Both families of point windows of a tier,** from the rules of its sites. -/
theorem points_full {p : Gauge.Packet} {t : Bool} {M d c F : Bank}
    (f : Form p t Tables.phi M d c F) (v : PayTab.TreeCache (Gauge.input p)) (o : Outputs F)
    (cells : Cells p v t Tables.phi M d F) (rows : RowCells p v t Tables.phi c F)
    (hm : 0 < (p.sheets t).m) (small : 2*(p.sheets t).m < 2^10)
    (all : ∀ i, i < 16796 → SiteRule Tables.phi d c F (p.sheets t).k (p.sheets t).m i)
    (family : _) : PayBranch.Full (Gauge.bundle p) v t (.points family) := by
  intro j
  cases family with
  | slots =>
    exact windows_of_sites f v o cells (fun i hi r l hr hl => (all i hi r hr).1 l hl) j.val
      (start_lt j.isLt)
  | rows =>
    refine rows_window f v o rows hm small j.val (start_lt j.isLt) fun z hz _ => ?_
    have s := (all (z/8) (by omega) (z%8) (Nat.mod_lt _ (by decide))).2
    rwa [Nat.div_add_mod] at s

end PriceSlots
