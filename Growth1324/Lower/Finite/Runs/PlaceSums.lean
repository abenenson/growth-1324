module

public import Growth1324.Lower.Finite.Runs.PlaceTest
public import Growth1324.Lower.Finite.Runs.RowTest

/-! # The kept sums at the places, by arithmetic

`placesQ` builds the code of each place. `walkQ` gets the search key from the stored key of the place by a few operations
on numbers and proves the same statement `Stored`.

Both keys of a code have base 32. The stored key has a leading one, and the search key has one added to each digit. So for
`n` digits they differ by `32^n` and by the number `11…1` with `n` digits. -/
@[expose] public section
set_option autoImplicit false
namespace Domino.Motif.Bind.KeepStore
open Checker Checker.Direct Checker.Direct.Cuts Checker.Direct.Cuts.Jump
open Rule

/-! ## From one key to the other -/

/-- The search key of a code from its stored key. -/
noncomputable def keyOf (x : ℕ) : ℕ :=
  Matched.force (Nat.pow 32 (Nat.div (Nat.log2 x) 5)) fun u ↦
    Nat.add (Nat.sub x u) (Nat.div (Nat.sub u 1) 31)

variable {p q : Code}

private theorem rawKey_snoc (p : Code) (d : ℕ) : rawKey (p++[d]) = 32*rawKey p+d := by simp [rawKey]

private theorem keys_apart (p : Code) : 31*mark p+31*32^p.length+1 = 31*rawKey p+32^p.length := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p d ih =>
    rw [mark_snoc,rawKey_snoc,List.length_append,List.length_singleton,pow_succ]
    omega

private theorem rawKey_size (h : ∀ d ∈ p, d < 32) : 32^p.length ≤ rawKey p ∧ rawKey p < 2*32^p.length := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨le_rfl,by decide⟩
  | append_singleton p d ih =>
    have a := ih fun x hx ↦ h x (by simp [hx])
    have b := h d (by simp)
    rw [rawKey_snoc,List.length_append,List.length_singleton,pow_succ]
    omega

theorem keyOf_rawKey (h : ∀ d ∈ p, d < 32) : keyOf (rawKey p) = mark p := by
  obtain ⟨low,up⟩ := rawKey_size h
  have pos : 0 < 32^p.length := pow_pos (by decide) _
  have e : (32:ℕ)^p.length = 2^(5*p.length) := by rw [pow_mul]; norm_num
  have size : (rawKey p).log2 = 5*p.length := by
    rw [Nat.log2_eq_iff (by omega),pow_succ,← e]
    omega
  have key := keys_apart p
  rw [keyOf,force_eq]
  change rawKey p-32^((rawKey p).log2/5)+(32^((rawKey p).log2/5)-1)/31 = mark p
  rw [size,Nat.mul_div_cancel_left _ (by decide)]
  omega

/-- With digits below 32 a search key belongs to one code. -/
theorem mark_inj (hp : ∀ d ∈ p, d < 32) (hq : ∀ d ∈ q, d < 32) (h : mark p = mark q) : p = q := by
  induction p using List.reverseRecOn generalizing q with
  | nil =>
    rcases q.eq_nil_or_concat with rfl|⟨q,b,rfl⟩
    · rfl
    rw [List.concat_eq_append,mark_snoc,show mark [] = 0 from rfl] at h
    omega
  | append_singleton p a ih =>
    rcases q.eq_nil_or_concat with rfl|⟨q,b,rfl⟩
    · rw [mark_snoc,show mark [] = 0 from rfl] at h
      omega
    rw [List.concat_eq_append] at h hq ⊢
    rw [mark_snoc,mark_snoc] at h
    have ha := hp a (by simp)
    have hb := hq b (by simp)
    obtain rfl : a = b := by omega
    rw [ih (q := q) (fun d hd ↦ hp d (List.mem_append_left _ hd)) (fun d hd ↦ hq d (List.mem_append_left _ hd)) (by omega)]

/-! ## The walk -/

/-- The key of a record is the key of its code. -/
def named (x _ : ℕ) : Bool := Nat.beq (mark (codeAt x)) x

/-- The rows of the kept sums have tested this. -/
theorem rack_named {t c : Bank} {h : Params} (pass : c.all (keepQ t c h) = true) : c.all named = true :=
  Bank.all_mono (fun x a e ↦ by
    rw [keepQ] at e
    cases z : Nat.beq x 0 with
    | true =>
      obtain rfl := Nat.eq_of_beq_eq_true z
      rfl
    | false =>
      rw [z,Bool.cond_false] at e
      simp only [Bool.and_eq_true] at e
      exact e.1.1) pass

/-- The places `i, …, i+n-1`. -/
noncomputable def walkQ (t : Bank) (name : ℕ → ℕ) (f : ℕ → ℕ → Bool) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ true) fun _ ih i ↦
    (Matched.force (name i) fun x ↦ Matched.force (keyOf x) fun k ↦ ask (t.seek k) (f i)) && Matched.force (Nat.succ i) ih

variable {t : Bank} {f : ℕ → ℕ → Bool}

private theorem walk_at (ok : t.all named = true) {i : ℕ} (hi : i < 60000)
    (go : ask (t.seek (keyOf (Real.nameAt i))) (f i) = true) :
    ∃ p c, codeKey p = some (Real.nameAt i) ∧ t.rack.read p = some c ∧ f i c = true := by
  have same : Real.nameAt i = Real.key i := (Real.rate_present hi).2
  have k : codeKey (widths (Real.label i)) = some (Real.nameAt i) := by
    rw [same]
    exact labelAt_key Real.names_up hi
  obtain ⟨small,raw⟩ := codeKey_some k
  rw [← raw,keyOf_rawKey small] at go
  obtain ⟨c,hc,pass⟩ := ask_eq go
  have g : named (mark (widths (Real.label i))) c = true := Bank.seek_all ok hc
  have key : mark (codeAt (mark (widths (Real.label i)))) = mark (widths (Real.label i)) := Nat.eq_of_beq_eq_true g
  have code := codeAt_small (mark (widths (Real.label i)))
  have e := mark_inj (fun d hd ↦ (code.2 d hd).trans (by decide)) small key
  exact ⟨_,c,k,Bank.rack_read (e ▸ code) hc,pass⟩

/-- With named records and `a+n ≤ 60000`, a successful walk for `Real.nameAt` gives the `Stored` conclusion of `placesQ`. -/
theorem Stored.walk (ok : t.all named = true) {n a : ℕ} (top : a+n ≤ 60000)
    (h : walkQ t Real.nameAt f n a = true) : Stored Real.nameAt t.rack.read f a n := by
  induction n generalizing a with
  | zero => intro i lo hi; omega
  | succ n ih =>
    change ((Matched.force (Real.nameAt a) fun x ↦ Matched.force (keyOf x) fun k ↦ ask (t.seek k) (f a)) &&
      Matched.force (Nat.succ a) (walkQ t Real.nameAt f n)) = true at h
    rw [Bool.and_eq_true,force_eq,force_eq,force_eq] at h
    intro i lo hi
    rcases lo.eq_or_lt with rfl|lt
    · exact walk_at ok (by omega) h.1
    · exact ih (by omega) h.2 i lt (by omega)

end Domino.Motif.Bind.KeepStore
