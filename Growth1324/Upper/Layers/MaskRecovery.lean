import Growth1324.Upper.Layers.Alternation
import Growth1324.Upper.Layers.Ancestry

open Filter Topology StanleyWilf SourceOrder Contour RootCut
noncomputable section
namespace Walk

variable {A : Type}

/-- Recover the point at one specified mask letter in both enumerations. -/
theorem pick {w : Word} {u j m : List A} (h : Weave w u j m)
    (p : Word) (b : Bool) (q : Word) (e : w = p ++ b :: q) :
    ∃ x, m[p.length]? = some x ∧ (if b then u else j)[p.count b]? = some x := by
  induction h generalizing p b q with
  | nil => simp at e
  | first x _ ih =>
    cases p with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact ⟨x,rfl,rfl⟩
    | cons a p =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨y,hy,yy⟩ := ih p b q eq
      refine ⟨y,by simpa using hy,?_⟩
      cases b <;> simpa using yy
  | second x _ ih =>
    cases p with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj e
      exact ⟨x,rfl,rfl⟩
    | cons a p =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      obtain ⟨y,hy,yy⟩ := ih p b q eq
      refine ⟨y,by simpa using hy,?_⟩
      cases b <;> simpa using yy

theorem compare_at {R : A → A → Prop} {m : List A} (o : m.Pairwise R)
    {i j : ℕ} {a b : A} (x : m[i]? = some a) (y : m[j]? = some b)
    (lt : i < j) : R a b := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp x
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp y
  exact List.pairwise_iff_getElem.mp o i j hi hj lt

variable {n : ℕ} (p : Av n)

/-- In the reflected view the same obstruction has positions d,t,c,a. -/
theorem forbidden (b : Bool) (a t c d : Fin n)
    (at' : axis p b a < axis p b t) (tc : axis p b t < axis p b c)
    (cd : axis p b c < axis p b d)
    (dt : axis p (!b) d < axis p (!b) t) (mid : axis p (!b) t < axis p (!b) c)
    (ca : axis p (!b) c < axis p (!b) a) : False := by
  cases b with
  | false =>
    exact p.property d t c a dt mid ca (Fin.rev_lt_rev.mp cd)
      (Fin.rev_lt_rev.mp tc) (Fin.rev_lt_rev.mp at')
  | true =>
    exact p.property a t c d at' tc cd (Fin.rev_lt_rev.mp ca)
      (Fin.rev_lt_rev.mp mid) (Fin.rev_lt_rev.mp dt)

theorem pair_law : PairLaw p := by
  intro b f g u v z j m w tf tg ov oz om sep weave four
  obtain ⟨s,l,k,r,q,eq,down,up⟩ := four
  let h := s ++ false :: l
  let i := h ++ true :: k
  let o := i ++ false :: r
  obtain ⟨a,ma,ja⟩ := pick weave s false _ eq
  obtain ⟨t,mt,ut⟩ := pick weave h true (k ++ false :: (r ++ true :: q)) (by simp [h,eq])
  obtain ⟨c,mc,jc⟩ := pick weave i false (r ++ true :: q) (by simp [i,h,eq])
  obtain ⟨d,md,ud⟩ := pick weave o true q (by simp [o,i,h,eq])
  have ik : i.count false = h.count false + k.count false := by simp [i]
  have ok : o.count true = h.count true + 1 + k.count true + r.count true := by
    simp [o,i]
    omega
  rw [ik] at jc
  rw [ok] at ud
  apply forbidden p b a t c d
  · exact compare_at om ma mt (by simp [h])
  · exact compare_at om mt mc (by simp [i])
  · exact compare_at om mc md (by simp [o])
  · exact pre_pair tf ov up ut ud
  · exact sep t (List.mem_of_getElem? ut) c (List.mem_of_getElem? jc)
  exact post_pair tg oz down ja jc

theorem represents_piece (h : Indecomposable ⟨n,p⟩) : ∃ l, Represents ⟨n,p⟩ l := by
  exact start_layout p h (pair_law p)
/-- Every indecomposable avoider admits a layer representation starting at the leaf. -/
theorem coverage : Coverage := by
  rintro ⟨⟨n,q⟩,h⟩
  exact represents_piece q h

def encoding : LayerEncoding := fromLayouts coverage

theorem legal_encoding (a : Piece) : Represents a.val (encoding.code a) := by
  exact Classical.choose_spec (coverage a)

theorem weight_bound (D : Input) (N : ℕ) :
    (∑ i ∈ Finset.range (N+1), (I i : ℝ) * x D.α D.y ^ i) ≤ x D.α D.y / D.α := by
  exact I_le encoding D N
/-- For input with ratio below one and x > 0, the roots converge to a limit at most 1/x that bounds every positive-index root. -/
theorem conditional_growth (D : Input) (hr : ratio D < 1) (hx : 0 < x D.α D.y) :
    ∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ n : ℕ, 0 < n → root n ≤ L) ∧
      L ≤ (x D.α D.y)⁻¹ := by
  exact growth encoding D hr hx

end Walk
