module

public import Growth1324.Lower.Analytic.Slope.Packed.Strict.StrictCells

/-! # Strict sums, products and quotients of coefficient lists

A coefficient of a product is one pass over two lists: the reversed start of the left
factor and the right factor. A quotient keeps its own coefficients reversed, each of them evaluated before the next step
reads it. The length `n` is free. A missing coefficient is zero, as in the interval series. -/
@[expose] public section
namespace Domino.Motif.Eight.Arith.Strict
open Det Finset
open Pack (nf nf_eq)
noncomputable section
set_option maxRecDepth 4096

/-! ## 1. The passes -/

section Steps
variable {R : Type}

/-- The sum of the products of the entries at equal places. -/
def dot (xs : List Cl) : List Cl → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → R) → R :=
  List.rec (motive := fun _ ↦ List Cl → ℕ → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → ℕ → R) → R) (fun _ a b c d k ↦ k a b c d)
    (fun x _ ih ys a b c d k ↦ List.rec (motive := fun _ ↦ R) (k a b c d)
      (fun y t _ ↦ term x y a b c d fun a b c d ↦ ih t a b c d k) ys) xs

def convStep (ih : List Cl → List Cl → (List Cl → R) → R) (x : Cl) (rv ys : List Cl) (k : List Cl → R) : R :=
  dot (x :: rv) ys 0 0 0 0 fun a b c d ↦ mk4 a b c d fun r ↦ ih (x :: rv) ys fun l ↦ k (r :: l)

/-- `n` coefficients of a product. `rv` is the part of the left factor that is already read. -/
def conv (n : ℕ) : List Cl → List Cl → List Cl → (List Cl → R) → R :=
  Nat.rec (motive := fun _ ↦ List Cl → List Cl → List Cl → (List Cl → R) → R) (fun _ _ _ k ↦ k [])
    (fun _ ih as rv ys k ↦ List.rec (motive := fun _ ↦ R) (convStep (ih []) .zero rv ys k)
      (fun x t _ ↦ convStep (ih t) x rv ys k) as) n

def scaleL (x : Cl) (ys : List Cl) : (List Cl → R) → R :=
  List.rec (motive := fun _ ↦ (List Cl → R) → R) (fun k ↦ k [])
    (fun y _ ih k ↦ term x y 0 0 0 0 fun a b c d ↦ mk4 a b c d fun r ↦ ih fun l ↦ k (r :: l)) ys

def mulL (n : ℕ) (as ys : List Cl) (k : List Cl → R) : R :=
  List.rec (motive := fun _ ↦ R) (k []) (fun x t _ ↦ List.rec (motive := fun _ ↦ R) (scaleL x ys k)
    (fun _ _ _ ↦ conv n as [] ys k) t) as

def quoStep (ih : List Cl → List Cl → Cl → (List Cl → R) → R) (x : Cl) (rv bt : List Cl) (y : Cl) (k : List Cl → R) : R :=
  dot rv bt 0 0 0 0 fun a b c d ↦ acc x c d a b fun a b c d ↦ mk4 a b c d fun r ↦ quot r y fun q ↦
    ih (q :: rv) bt y fun l ↦ k (q :: l)

/-- `n` coefficients of a quotient. `rv` holds the known ones, the newest first. The divisor is `y :: bt`. -/
def quoS (n : ℕ) : List Cl → List Cl → List Cl → Cl → (List Cl → R) → R :=
  Nat.rec (motive := fun _ ↦ List Cl → List Cl → List Cl → Cl → (List Cl → R) → R) (fun _ _ _ _ k ↦ k [])
    (fun _ ih as rv bt y k ↦ List.rec (motive := fun _ ↦ R) (quoStep (ih []) .zero rv bt y k)
      (fun x t _ ↦ quoStep (ih t) x rv bt y k) as) n

def divL (n : ℕ) (as ys : List Cl) (k : List Cl → R) : R :=
  List.rec (motive := fun _ ↦ R) (k []) (fun y bt _ ↦ quoS n as [] bt y k) ys

def addC (x y : Cl) (k : Cl → R) : R :=
  acc x 0 0 0 0 fun a b c d ↦ acc y a b c d fun a b c d ↦ mk4 a b c d k

def addL (xs : List Cl) : List Cl → (List Cl → R) → R :=
  List.rec (motive := fun _ ↦ List Cl → (List Cl → R) → R) (fun ys k ↦ k ys)
    (fun x t ih ys k ↦ List.rec (motive := fun _ ↦ R) (k (x :: t))
      (fun y u _ ↦ addC x y fun r ↦ ih u fun l ↦ k (r :: l)) ys) xs

/-- `flip` is forced. -/
def negC (x : Cl) (k : Cl → R) : R :=
  Cl.rec (motive := fun _ ↦ R) (k .zero) (fun m M ↦ k (.neg m M)) (fun m M ↦ k (.pos m M)) (fun l h ↦ k (.mix h l)) x

def negL (xs : List Cl) : (List Cl → R) → R :=
  List.rec (motive := fun _ ↦ (List Cl → R) → R) (fun k ↦ k []) (fun x _ ih k ↦ negC x fun r ↦ ih fun l ↦ k (r :: l)) xs

def subL (xs ys : List Cl) (k : List Cl → R) : R := negL ys fun zs ↦ addL xs zs k
end Steps

/-! ## 2. Arithmetic of interval cells -/

theorem num_ext {x y : Num} (l : x.cell.lo = y.cell.lo) (h : x.cell.hi = y.cell.hi) (o : x.cell.ok = y.cell.ok) : x = y := by
  obtain ⟨⟨a,b,c⟩⟩ := x
  obtain ⟨⟨a',b',c'⟩⟩ := y
  dsimp only at l h o
  rw [l,h,o]

theorem add_eq (x y : Num) : x+y = ⟨⟨x.cell.lo+y.cell.lo,x.cell.hi+y.cell.hi,x.cell.ok && y.cell.ok⟩⟩ := rfl
theorem sub_eq (x y : Num) : x-y = ⟨⟨x.cell.lo+ -y.cell.hi,x.cell.hi+ -y.cell.lo,x.cell.ok && y.cell.ok⟩⟩ := rfl
theorem zero_eq : (0 : Num) = ⟨⟨0,0,true⟩⟩ := rfl

theorem num_add_assoc (x y z : Num) : x+y+z = x+(y+z) := by
  refine num_ext ?_ ?_ ?_ <;> simp only [add_eq,add_assoc,Bool.and_assoc]
theorem num_zero_add (x : Num) : 0+x = x := by
  refine num_ext ?_ ?_ ?_ <;> simp only [add_eq,zero_eq,zero_add,Bool.true_and]
theorem num_add_zero (x : Num) : x+0 = x := by
  refine num_ext ?_ ?_ ?_ <;> simp only [add_eq,zero_eq,add_zero,Bool.and_true]
theorem num_sub_add (x y z : Num) : x-(y+z) = x-y-z := by
  refine num_ext ?_ ?_ ?_
  · simp only [add_eq,sub_eq]
    ring
  · simp only [add_eq,sub_eq]
    ring
  simp only [add_eq,sub_eq,Bool.and_assoc]

theorem upTo_congr {k : ℕ} {f g : ℕ → Num} (h : ∀ i < k, f i = g i) : upTo k f = upTo k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upTo,upTo,ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi),h k (Nat.lt_succ_self k)]

/-- The first term taken out. -/
theorem upTo_head (k : ℕ) (f : ℕ → Num) : upTo (k+1) f = f 0+upTo k fun i ↦ f (i+1) := by
  induction k with
  | zero =>
    change 0+f 0 = f 0+0
    rw [num_zero_add,num_add_zero]
  | succ k ih =>
    rw [upTo,ih,num_add_assoc]
    rfl

theorem upTo_cells (k : ℕ) {f : ℕ → Num} (h : ∀ i < k, (f i).cell.ok = true) :
    upTo k f = cell (∑ i ∈ range k, (f i).cell.lo) (∑ i ∈ range k, (f i).cell.hi) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [upTo,ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi),sum_range_succ,sum_range_succ]
    refine num_ext rfl rfl ?_
    change (true && (f k).cell.ok) = true
    rw [h k (Nat.lt_succ_self k)]
    rfl

/-- Reversing the first `k` terms preserves their sum when all their cells have the `ok` flag. -/
theorem upTo_reflect (k : ℕ) {f : ℕ → Num} (h : ∀ i < k, (f i).cell.ok = true) :
    upTo k (fun i ↦ f (k-1-i)) = upTo k f := by
  rw [upTo_cells k h,upTo_cells k fun i hi ↦ h _ (by omega)]
  congr 1
  · exact sum_range_reflect (fun i ↦ (f i).cell.lo) k
  exact sum_range_reflect (fun i ↦ (f i).cell.hi) k

/-! ## 3. Lists -/

abbrev at' (l : List Cl) (i : ℕ) : Cl := l.getD i .zero
def Good (l : List Cl) : Prop := ∀ c ∈ l, c.Wf

theorem good_nil : Good [] := fun _ h ↦ (List.not_mem_nil h).elim
theorem good_cons {x : Cl} {l : List Cl} (h : x.Wf) (g : Good l) : Good (x :: l) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact h
  exact g c hc
theorem good_head {x : Cl} {l : List Cl} (g : Good (x :: l)) : x.Wf := g x List.mem_cons_self
theorem good_tail {x : Cl} {l : List Cl} (g : Good (x :: l)) : Good l := fun c h ↦ g c (List.mem_cons_of_mem x h)
theorem good_at {l : List Cl} (g : Good l) (i : ℕ) : (at' l i).Wf := by
  rw [at',List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact trivial
  | some c => exact g c (List.mem_of_getElem? h)

theorem zero_num : Cl.zero.num = 0 := rfl

theorem tlo_zero_left (y : Cl) : tlo .zero y = 0 := by simp [tlo_eq,Cl.lo,Cl.hi]
theorem thi_zero_left (y : Cl) : thi .zero y = 0 := by simp [thi_eq,Cl.lo,Cl.hi]
theorem tlo_zero_right (x : Cl) : tlo x .zero = 0 := by simp [tlo_eq,Cl.lo,Cl.hi]
theorem thi_zero_right (x : Cl) : thi x .zero = 0 := by simp [thi_eq,Cl.lo,Cl.hi]

/-- A pass is a sum over the places of the left list. -/
theorem dot_spec : ∀ {xs ys : List Cl}, Good xs → Good ys → ∀ {a b c d : ℕ}, a ≤ b → c ≤ d →
    Adds (fun {_} ↦ dot xs ys a b c d) a b c d (∑ j ∈ range xs.length, tlo (at' xs j) (at' ys j))
      (∑ j ∈ range xs.length, thi (at' xs j) (at' ys j))
  | [],ys,_,_,a,b,c,d,ab,cd => ⟨a,b,c,d,fun _ _ ↦ rfl,ab,cd,(add_zero _).symm,(add_zero _).symm⟩
  | x :: xs,[],_,_,a,b,c,d,ab,cd => by
    refine ⟨a,b,c,d,fun _ _ ↦ rfl,ab,cd,?_,?_⟩
    · rw [show ∑ j ∈ range (x :: xs).length, tlo (at' (x :: xs) j) (at' [] j) = 0 from
        sum_eq_zero fun j _ ↦ tlo_zero_right _,add_zero]
    rw [show ∑ j ∈ range (x :: xs).length, thi (at' (x :: xs) j) (at' [] j) = 0 from
      sum_eq_zero fun j _ ↦ thi_zero_right _,add_zero]
  | x :: xs,y :: ys,gx,gy,a,b,c,d,ab,cd => by
    obtain ⟨a₁,b₁,c₁,d₁,e₁,ab₁,cd₁,l₁,h₁⟩ := term_spec (good_head gx) (good_head gy) ab cd
    obtain ⟨a₂,b₂,c₂,d₂,e₂,ab₂,cd₂,l₂,h₂⟩ := dot_spec (good_tail gx) (good_tail gy) ab₁ cd₁
    refine ⟨a₂,b₂,c₂,d₂,fun R k ↦ ?_,ab₂,cd₂,?_,?_⟩
    · exact (e₁ R fun a b c d ↦ dot xs ys a b c d k).trans (e₂ R k)
    · rw [l₂,l₁,List.length_cons,sum_range_succ']
      simp only [at',List.getD_cons_succ,List.getD_cons_zero]
      ring
    rw [h₂,h₁,List.length_cons,sum_range_succ']
    simp only [at',List.getD_cons_succ,List.getD_cons_zero]
    ring

/-- `f` passes every continuation `k` the same well-formed cell `r` with `r.num = x`. -/
def Gives (f : ∀ {R : Type}, (Cl → R) → R) (x : Num) : Prop :=
  ∃ r : Cl, (∀ (R : Type) (k : Cl → R), f k = k r) ∧ r.Wf ∧ x = r.num

theorem mk4_gives {a b c d : ℕ} (ab : a ≤ b) (cd : c ≤ d) {l h : ℤ} (el : (a:ℤ)-d = l) (eh : (b:ℤ)-c = h) :
    Gives (fun {_} ↦ mk4 a b c d) (cell l h) := by
  obtain ⟨r,e,w,p,q⟩ := mk4_spec ab cd
  exact ⟨r,e,w,by rw [Cl.num,p,q,el,eh]⟩

theorem addC_gives {x y : Cl} (hx : x.Wf) (hy : y.Wf) : Gives (fun {_} ↦ addC x y) (x.num+y.num) := by
  obtain ⟨a₁,b₁,c₁,d₁,e₁,ab₁,cd₁,l₁,h₁⟩ := acc_spec hx (le_refl 0) (le_refl 0)
  obtain ⟨a₂,b₂,c₂,d₂,e₂,ab₂,cd₂,l₂,h₂⟩ := acc_spec hy ab₁ cd₁
  obtain ⟨r,e,w,n⟩ := mk4_gives ab₂ cd₂ (l := x.lo+y.lo) (h := x.hi+y.hi) (by rw [l₂,l₁]; simp) (by rw [h₂,h₁]; simp)
  exact ⟨r,fun R k ↦ ((e₁ R _).trans (e₂ R _)).trans (e R k),w,n⟩

theorem negC_spec (x : Cl) (R : Type) (k : Cl → R) : negC x k = k (flip x) := by cases x <;> rfl
theorem negL_spec : ∀ (xs : List Cl) (R : Type) (k : List Cl → R), negL xs k = k (xs.map flip)
  | [],_,_ => rfl
  | x :: xs,R,k => (negC_spec x R fun r ↦ negL xs fun l ↦ k (r :: l)).trans (negL_spec xs R fun l ↦ k (flip x :: l))

theorem sub_flip (x y : Cl) : x.num-y.num = x.num+(flip y).num := by
  rw [flip_num]
  rfl

/-- A list is passed on that has the coefficients `f`, for every place that `p` admits. -/
def Makes (g : ∀ {R : Type}, (List Cl → R) → R) (p : ℕ → Prop) (f : ℕ → Num) : Prop :=
  ∃ l : List Cl, (∀ (R : Type) (k : List Cl → R), g k = k l) ∧ Good l ∧ ∀ i, p i → f i = (at' l i).num

theorem addL_makes : ∀ {xs ys : List Cl}, Good xs → Good ys →
    Makes (fun {_} ↦ addL xs ys) (fun _ ↦ True) fun i ↦ (at' xs i).num+(at' ys i).num
  | [],ys,_,gy => ⟨ys,fun _ _ ↦ rfl,gy,fun i _ ↦ num_zero_add _⟩
  | x :: xs,[],gx,_ => ⟨x :: xs,fun _ _ ↦ rfl,gx,fun i _ ↦ num_add_zero _⟩
  | x :: xs,y :: ys,gx,gy => by
    obtain ⟨r,e,w,n⟩ := addC_gives (good_head gx) (good_head gy)
    obtain ⟨l,e',g,n'⟩ := addL_makes (good_tail gx) (good_tail gy)
    refine ⟨r :: l,fun R k ↦ (e R _).trans (e' R _),good_cons w g,fun i _ ↦ ?_⟩
    cases i with
    | zero => exact n
    | succ i => exact n' i trivial

theorem at_flip (ys : List Cl) (i : ℕ) : at' (ys.map flip) i = flip (at' ys i) := by
  rw [at',at',List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases ys[i]? <;> rfl

theorem subL_makes {xs ys : List Cl} (gx : Good xs) (gy : Good ys) :
    Makes (fun {_} ↦ subL xs ys) (fun _ ↦ True) fun i ↦ (at' xs i).num-(at' ys i).num := by
  have g : Good (ys.map flip) := by
    intro c hc
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
    exact flip_wf (gy y hy)
  obtain ⟨l,e,g',n⟩ := addL_makes gx g
  refine ⟨l,fun R k ↦ (negL_spec ys R _).trans (e R k),g',fun i t ↦ ?_⟩
  beta_reduce
  rw [sub_flip,← at_flip]
  exact n i t

/-! ## 4. Products -/

theorem prod_ok (x y : Cl) : (x.num*y.num).cell.ok = true := rfl

/-- One coefficient: the left factor is read backwards. -/
theorem dot_coef {A B : ℕ → Cl} {rv ys : List Cl} (gr : Good rv) (gy : Good ys) {k : ℕ} (len : rv.length = k+1)
    (hr : ∀ j < k+1, at' rv j = A (k-j)) (hy : ∀ j, at' ys j = B j) :
    Gives (fun {R} κ ↦ dot rv ys 0 0 0 0 fun a b c d ↦ mk4 (R := R) a b c d κ)
      (upTo (k+1) fun i ↦ (A i).num*(B (k-i)).num) := by
  obtain ⟨a,b,c,d,e,ab,cd,l,h⟩ := dot_spec gr gy (le_refl 0) (le_refl 0)
  obtain ⟨r,e',w,n⟩ := mk4_gives ab cd rfl rfl
  refine ⟨r,fun R κ ↦ (e R _).trans (e' R κ),w,?_⟩
  rw [← n,l,h,len,← upTo_reflect (k+1) (fun i _ ↦ prod_ok _ _),upTo_cells (k+1) fun i _ ↦ prod_ok _ _]
  have t : ∀ j ∈ range (k+1), at' rv j = A (k+1-1-j) ∧ at' ys j = B (k-(k+1-1-j)) := by
    intro j hj
    have lt := mem_range.mp hj
    exact ⟨hr j lt,by rw [hy,show k-(k+1-1-j) = j by omega]⟩
  congr 1
  · simp only [Nat.cast_zero,sub_zero,zero_add]
    exact sum_congr rfl fun j hj ↦ by rw [(t j hj).1,(t j hj).2]; rfl
  simp only [Nat.cast_zero,sub_zero,zero_add]
  exact sum_congr rfl fun j hj ↦ by rw [(t j hj).1,(t j hj).2]; rfl

theorem conv_makes {A B : ℕ → Cl} (hA : ∀ i, (A i).Wf) {ys : List Cl} (gy : Good ys) (hy : ∀ j, at' ys j = B j) :
    ∀ (n k : ℕ) {as rv : List Cl}, Good rv → rv.length = k → (∀ j < k, at' rv j = A (k-1-j)) →
      (∀ i, at' as i = A (k+i)) → Makes (fun {_} ↦ conv n as rv ys) (· < n)
        fun i ↦ upTo (k+i+1) fun t ↦ (A t).num*(B (k+i-t)).num
  | 0,_,_,_,_,_,_,_ => ⟨[],fun _ _ ↦ rfl,good_nil,fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  | n+1,k,as,rv,gr,len,hr,ha => by
    have g : Good (A k :: rv) := good_cons (hA k) gr
    have hr' : ∀ j < k+1, at' (A k :: rv) j = A (k-j) := by
      intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        rw [show k-(j+1) = k-1-j by omega]
        exact hr j (by omega)
    obtain ⟨r,e,w,m⟩ := dot_coef g gy (by rw [List.length_cons,len]) hr' hy
    have step (t : List Cl) (ht : ∀ i, at' t i = A (k+1+i))
        (eq : ∀ (R : Type) (κ : List Cl → R), conv (n+1) as rv ys κ = convStep (conv n t) (A k) rv ys κ) :
        Makes (fun {_} ↦ conv (n+1) as rv ys) (· < n+1)
          fun i ↦ upTo (k+i+1) fun t ↦ (A t).num*(B (k+i-t)).num := by
      obtain ⟨l,e',g',m'⟩ := conv_makes hA gy hy n (k+1) g (by rw [List.length_cons,len]) (fun j hj ↦ hr' j hj) ht
      refine ⟨r :: l,fun R κ ↦ (eq R κ).trans ((e R _).trans (e' R _)),good_cons w g',fun i hi ↦ ?_⟩
      cases i with
      | zero => exact m
      | succ i =>
        have := m' i (by omega)
        beta_reduce at this
        rw [show k+1+i = k+(i+1) by omega] at this
        exact this
    cases as with
    | nil =>
      have z : A k = .zero := (ha 0).symm
      refine step [] (fun i ↦ ?_) fun R κ ↦ by rw [z]; rfl
      rw [show k+1+i = k+(i+1) by omega]
      exact ha (i+1)
    | cons x t =>
      have z : A k = x := (ha 0).symm
      refine step t (fun i ↦ ?_) fun R κ ↦ by rw [z]; rfl
      rw [show k+1+i = k+(i+1) by omega]
      exact ha (i+1)

theorem scaleL_makes {x : Cl} (hx : x.Wf) : ∀ {ys : List Cl}, Good ys →
    Makes (fun {_} ↦ scaleL x ys) (fun _ ↦ True) fun i ↦ x.num*(at' ys i).num
  | [],_ => ⟨[],fun _ _ ↦ rfl,good_nil,fun i _ ↦ by
      change cell (tlo x .zero) (thi x .zero) = cell 0 0
      rw [tlo_zero_right,thi_zero_right]⟩
  | y :: ys,gy => by
    obtain ⟨a,b,c,d,e,ab,cd,l,h⟩ := term_spec hx (good_head gy) (le_refl 0) (le_refl 0)
    obtain ⟨r,e',w,n⟩ := mk4_gives ab cd (l := tlo x y) (h := thi x y) (by rw [l]; simp) (by rw [h]; simp)
    obtain ⟨t,e'',g,n'⟩ := scaleL_makes hx (good_tail gy)
    refine ⟨r :: t,fun R k ↦ ?_,good_cons w g,fun i _ ↦ ?_⟩
    · exact ((e R fun a b c d ↦ mk4 a b c d fun r ↦ scaleL x ys fun l ↦ k (r :: l)).trans
        (e' R fun r ↦ scaleL x ys fun l ↦ k (r :: l))).trans (e'' R fun l ↦ k (r :: l))
    cases i with
    | zero => exact n
    | succ i => exact n' i trivial

/-- THE PRODUCT. Each coefficient is the interval sum. -/
theorem mulL_makes (n : ℕ) {as ys : List Cl} (ga : Good as) (gy : Good ys) :
    Makes (fun {_} ↦ mulL n as ys) (· < n) fun i ↦ upTo (i+1) fun t ↦ (at' as t).num*(at' ys (i-t)).num := by
  have zl (y : Cl) : Cl.zero.num*y.num = 0 := by
    change cell (tlo .zero y) (thi .zero y) = cell 0 0
    rw [tlo_zero_left,thi_zero_left]
  have zs (k : ℕ) {f : ℕ → Num} (h : ∀ i < k, f i = 0) : upTo k f = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [upTo,ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi),h k (Nat.lt_succ_self k),num_add_zero]
  cases as with
  | nil => exact ⟨[],fun _ _ ↦ rfl,good_nil,fun i _ ↦ zs _ fun t _ ↦ zl _⟩
  | cons x t =>
    cases t with
    | nil =>
      obtain ⟨l,e,g,m⟩ := scaleL_makes (good_head ga) gy
      refine ⟨l,e,g,fun i _ ↦ ?_⟩
      beta_reduce
      rw [upTo_head,show (upTo i fun t ↦ (at' [x] (t+1)).num*(at' ys (i-(t+1))).num) = 0 from zs i fun t _ ↦ zl _,
        num_add_zero]
      exact m i trivial
    | cons y t =>
      obtain ⟨l,e,g,m⟩ := conv_makes (A := at' (x :: y :: t)) (B := at' ys) (good_at ga) gy (fun _ ↦ rfl) n 0
        (as := x :: y :: t) (rv := []) good_nil rfl (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
          fun i ↦ by rw [Nat.zero_add]
      refine ⟨l,e,g,fun i hi ↦ ?_⟩
      have := m i hi
      beta_reduce at this
      rw [Nat.zero_add] at this
      exact this

/-! ## 5. Quotients -/

theorem quoS_makes {A B : ℕ → Cl} (hA : ∀ i, (A i).Wf) {y : Cl} (wy : y.Wf) (sy : y.Safe) {bt : List Cl} (gb : Good bt)
    (hb : ∀ j, at' bt j = B (j+1)) (hy : y = B 0) {N : ℕ} {Q : ℕ → Num}
    (hQ : ∀ k < N, Q k = ((A k).num-upTo k fun i ↦ Q i*(B (k-i)).num)/(B 0).num) :
    ∀ (n k : ℕ) {as rv : List Cl}, k+n ≤ N → Good rv → rv.length = k → (∀ j < k, Q (k-1-j) = (at' rv j).num) →
      (∀ i, at' as i = A (k+i)) → Makes (fun {_} ↦ quoS n as rv bt y) (· < n) fun i ↦ Q (k+i)
  | 0,_,_,_,_,_,_,_,_ => ⟨[],fun _ _ ↦ rfl,good_nil,fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  | n+1,k,as,rv,le,gr,len,hr,ha => by
    obtain ⟨a,b,c,d,e,ab,cd,l,h⟩ := dot_spec gr gb (le_refl 0) (le_refl 0)
    obtain ⟨a₁,b₁,c₁,d₁,e₁,ab₁,cd₁,l₁,h₁⟩ := acc_spec (hA k) cd ab
    have s : upTo k (fun i ↦ Q i*(B (k-i)).num) = cell ((a:ℤ)-d) ((b:ℤ)-c) := by
      have o : ∀ i < k, (Q i*(B (k-i)).num).cell.ok = true := by
        intro i hi
        have := hr (k-1-i) (by omega)
        rw [show k-1-(k-1-i) = i by omega] at this
        rw [this]
        rfl
      rw [← upTo_reflect k o,upTo_cells k fun i hi ↦ o _ (by omega),l,h,len]
      have t : ∀ j ∈ range k, Q (k-1-j)*(B (k-(k-1-j))).num = (at' rv j).num*(at' bt j).num := by
        intro j hj
        have lt := mem_range.mp hj
        rw [hr j lt,hb,show k-(k-1-j) = j+1 by omega]
      congr 1
      · simp only [Nat.cast_zero,sub_zero,zero_add]
        exact sum_congr rfl fun j hj ↦ by rw [t j hj]; rfl
      simp only [Nat.cast_zero,sub_zero,zero_add]
      exact sum_congr rfl fun j hj ↦ by rw [t j hj]; rfl
    obtain ⟨r,e₂,w₂,n₂⟩ := mk4_gives ab₁ cd₁ (l := (A k).lo+ -((b:ℤ)-c)) (h := (A k).hi+ -((a:ℤ)-d))
      (by rw [l₁]; ring) (by rw [h₁]; ring)
    obtain ⟨q,e₃,w₃,n₃⟩ := quot_spec w₂ wy sy
    have v : Q k = q.num := by
      rw [hQ k (by omega),s,← hy,← n₃,← n₂]
      rfl
    have hr' : ∀ j < k+1, Q (k+1-1-j) = (at' (q :: rv) j).num := by
      intro j hj
      cases j with
      | zero => exact v
      | succ j =>
        rw [show k+1-1-(j+1) = k-1-j by omega]
        exact hr j (by omega)
    have step (t : List Cl) (ht : ∀ i, at' t i = A (k+1+i))
        (eq : ∀ (R : Type) (κ : List Cl → R), quoS (n+1) as rv bt y κ = quoStep (quoS n t) (A k) rv bt y κ) :
        Makes (fun {_} ↦ quoS (n+1) as rv bt y) (· < n+1) fun i ↦ Q (k+i) := by
      obtain ⟨m,e',g',m'⟩ := quoS_makes hA wy sy gb hb hy hQ n (k+1) (by omega) (good_cons w₃ gr)
        (by rw [List.length_cons,len]) hr' ht
      refine ⟨q :: m,fun R κ ↦ (eq R κ).trans (((e R _).trans ((e₁ R _).trans ((e₂ R _).trans (e₃ R _)))).trans (e' R _)),
        good_cons w₃ g',fun i hi ↦ ?_⟩
      cases i with
      | zero => exact v
      | succ i =>
        have := m' i (by omega)
        beta_reduce at this
        rw [show k+1+i = k+(i+1) by omega] at this
        exact this
    cases as with
    | nil =>
      have z : A k = .zero := (ha 0).symm
      refine step [] (fun i ↦ ?_) fun R κ ↦ by rw [z]; rfl
      rw [show k+1+i = k+(i+1) by omega]
      exact ha (i+1)
    | cons x t =>
      have z : A k = x := (ha 0).symm
      refine step t (fun i ↦ ?_) fun R κ ↦ by rw [z]; rfl
      rw [show k+1+i = k+(i+1) by omega]
      exact ha (i+1)

/-- For good lists and a safe constant term of the divisor, the quotient agrees below `n` with any sequence satisfying the recurrence there. -/
theorem divL_makes (n : ℕ) {as ys : List Cl} (ga : Good as) (gy : Good ys) (s : (at' ys 0).Safe) {Q : ℕ → Num}
    (hQ : ∀ k < n, Q k = ((at' as k).num-upTo k fun i ↦ Q i*(at' ys (k-i)).num)/(at' ys 0).num) :
    Makes (fun {_} ↦ divL n as ys) (· < n) Q := by
  cases ys with
  | nil => exact s.elim
  | cons y bt =>
    obtain ⟨l,e,g,m⟩ := quoS_makes (A := at' as) (B := at' (y :: bt)) (good_at ga) (good_head gy) s (good_tail gy)
      (fun _ ↦ rfl) rfl hQ n 0 (as := as) (rv := []) (by omega) good_nil rfl (fun j hj ↦ (Nat.not_lt_zero j hj).elim)
        fun i ↦ by rw [Nat.zero_add]
    refine ⟨l,e,g,fun i hi ↦ ?_⟩
    have := m i hi
    beta_reduce at this
    rw [Nat.zero_add] at this
    exact this

end
end Domino.Motif.Eight.Arith.Strict
