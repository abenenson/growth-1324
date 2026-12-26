import Growth1324.Upper.Layers.IndecomposableSums

open StanleyWilf RootCut
open scoped Classical
noncomputable section
namespace Walk

def Linked : Forest → List Edge → Prop
  | _, [] => True
  | f, a :: r => a.first = f ∧ 0 < cost a ∧ Linked a.second r

theorem of_linked {l : List Edge} {f : Forest} {N m : ℕ} (h : Linked f l)
    (hn : weight cost l ≤ N) (hm : weight cost l ≤ m) : l ∈ chains N m f := by
  induction l generalizing f m with
  | nil => cases m <;> simp [chains,branch]
  | cons a l ih =>
    obtain ⟨eq,ha,t⟩ := h
    change cost a + weight cost l ≤ N at hn
    change cost a + weight cost l ≤ m at hm
    cases m with
    | zero => omega
    | succ m =>
      rw [chains,branch_mem,edge_mem]
      exact ⟨⟨eq,ha,show cost a ≤ N by omega⟩,ih t (by omega) (by omega)⟩

theorem widen {N M : ℕ} (h : N ≤ M) (m : ℕ) (f : Forest) :
    chains N m f ⊆ chains M m f := by
  induction m generalizing f with
  | zero => simp [chains]
  | succ m ih =>
    intro l hl
    cases l with
    | nil => simp [chains,branch]
    | cons a l =>
      rw [chains,branch_mem,edge_mem] at hl ⊢
      exact ⟨⟨hl.1.1,hl.1.2.1,hl.1.2.2.trans h⟩,ih _ hl.2⟩

theorem cutoff_mono {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (f : Forest) :
    Monotone (fun N => total z N m f) := by
  intro N M h
  dsimp only
  rw [← chain_sum,← chain_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (widen h m f) fun _ _ _ => pow_nonneg hz _

/-- The permutation problem. The codes consist of actual legal
sources, starting at the single leaf. Injectivity is required across pieces. -/
structure LayerEncoding where
  code : Piece → List Edge
  legal : ∀ p, Linked leaf (code p)
  size : ∀ p, lengthOf (code p) = p.val.1
  inj : Function.Injective code

variable (E : LayerEncoding)

theorem in_chains {p : Piece} {N : ℕ} (h : p.val.1 ≤ N) :
    E.code p ∈ chains N N leaf := by
  rw [← E.size,lengthOf] at h
  exact of_linked (E.legal p) (by omega) (by omega)

abbrev AtSize (n : ℕ) := {p : Av n // Indecomposable ⟨n,p⟩}

def I (n : ℕ) := Nat.card (AtSize n)

def pieceOf (p : Σ n, AtSize n) : Piece := ⟨⟨p.1,p.2.val⟩,p.2.property⟩

theorem pieceOf_inj : Function.Injective pieceOf := by
  rintro ⟨m,p⟩ ⟨n,q⟩ h
  have e : m = n := congrArg (fun a : Piece => a.val.1) h
  subst n
  have v : p.val = q.val := eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
  rw [show p = q from Subtype.ext v]

theorem compare_sum {A B : Type} {s : Finset A} {t : Finset B}
    (g : A → B) (inj : Function.Injective g) (sub : ∀ a ∈ s, g a ∈ t)
    (w : B → ℝ) (pos : ∀ b, 0 ≤ w b) :
    (∑ a ∈ s, w (g a)) ≤ ∑ b ∈ t, w b := by
  have h : s.image g ⊆ t := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact sub a ha
  rw [← Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun b _ _ => pos b

include E in
theorem I_le (D : Input) (N : ℕ) :
    (∑ m ∈ Finset.range (N+1), (I m : ℝ) * x D.α D.y ^ m) ≤ x D.α D.y / D.α := by
  let _ : ∀ n, Fintype (AtSize n) := fun _ => Fintype.ofFinite _
  let S := (Finset.range (N+1)).sigma (fun i => (Finset.univ : Finset (AtSize i)))
  have sub : ∀ p ∈ S, E.code (pieceOf p) ∈ chains N N leaf := by
    intro p h
    exact in_chains E (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_sigma.mp h).1))
  have u := compare_sum (fun p => E.code (pieceOf p)) (E.inj.comp pieceOf_inj) sub
    (fun l => x D.α D.y ^ lengthOf l) (fun _ => pow_nonneg (x_nonneg D) _)
  refine le_trans (le_of_eq ?_) (u.trans (chain_bound D N N))
  unfold S
  rw [Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [E.size]
  change (I i : ℝ) * _ = ∑ _p : AtSize i, x D.α D.y ^ i
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,I,Nat.card_eq_fintype_card]

def words (N : ℕ) : ℕ → Finset (List (List Edge))
  | 0 => {[]}
  | m+1 => branch (chains N N leaf) (fun _ => words N m)

def encode {n : ℕ} (p : Av n) := (factor ⟨n,p⟩).map E.code

theorem encode_inj (n : ℕ) : Function.Injective (encode E (n := n)) := by
  intro p q h
  have e : (⟨n,p⟩ : Block) = ⟨n,q⟩ := factor_inj (E.inj.list_map h)
  exact eq_of_heq (Sigma.mk.inj e).2

theorem word_size (l : List Piece) :
    weight lengthOf (l.map E.code) = (assemble l).1 := by
  rw [← assembled_size]
  simp only [weight,List.map_map,Function.comp_def,E.size]

theorem encoded_size {n : ℕ} (p : Av n) : weight lengthOf (encode E p) = n := by
  rw [encode,word_size,show assemble (factor ⟨n,p⟩) = ⟨n,p⟩ from Classical.choose_spec (factors _)]

theorem word_mem (l : List Piece) {N m : ℕ} (hn : (assemble l).1 ≤ N)
    (hm : (assemble l).1 ≤ m) : l.map E.code ∈ words N m := by
  induction l generalizing m with
  | nil => cases m <;> simp [words,branch]
  | cons a l ih =>
    change a.val.1 + (assemble l).1 ≤ N at hn
    change a.val.1 + (assemble l).1 ≤ m at hm
    have pos := a.property.1
    cases m with
    | zero => omega
    | succ m =>
      rw [List.map_cons,words,branch_mem]
      exact ⟨in_chains E (by omega),ih (by omega) (by omega)⟩

theorem encoded_mem {n : ℕ} (p : Av n) : encode E p ∈ words n n := by
  have h : (assemble (factor ⟨n,p⟩)).1 = n :=
    congrArg Sigma.fst (Classical.choose_spec (factors ⟨n,p⟩))
  exact word_mem E _ h.le h.le

end Walk
