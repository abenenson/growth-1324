import Growth1324.Upper.Keys.Scan.Octets

/-! A lower bound on the table words that an equivalent of the key check (`Graph.Binding.check`)
must read. It counts distinct addresses. It says nothing about time, memory or repeated reads. -/
namespace Graph.Binding.KeyPack
open Forest Word22

/-- An equivalent checker on the old tables depends on every one of the block
addresses, as soon as one table is accepted. -/
theorem block_floor (f : Tables → Bool) (same : ∀ d, f d = check d) (Q : Nat → Prop)
    (only : ∀ d e : Tables, (∀ i, Q i → d.blocks i = e.blocks i) → d.rows = e.rows →
      f d = f e) {d : Tables} (ok : check d = true) {i : Nat} (hi : i < 520198) : Q i := by
  by_contra hq
  let e : Tables := ⟨fun j => if j = i then none else d.blocks j,d.rows⟩
  have eq : f d = f e := only d e
    (fun j hj => (ite_eq_right (fun h : j = i => hq (h ▸ hj))).symm) rfl
  have bad : check e = true := by
    rw [← same,← eq,same]
    exact ok
  have h := (all_blocks (global_sound bad) hi).2.1
  change (if i = i then none else d.blocks i) = some _ at h
  rw [ite_eq_left rfl] at h
  contradiction

/-- The same argument for rows. Every row used by some key must be read. -/
theorem row_floor (f : Tables → Bool) (same : ∀ d, f d = check d) (Q : Nat → Prop)
    (only : ∀ d e : Tables, d.blocks = e.blocks → (∀ b, Q b → d.rows b = e.rows b) →
      f d = f e) {d : Tables} (ok : check d = true) {k : Key} (hk : Valid k) :
    Q (Bv d (rank k)) := by
  by_contra hq
  let e : Tables := ⟨d.blocks,fun b => if b = Bv d (rank k) then none else d.rows b⟩
  have eq : f d = f e := only d e rfl
    (fun b hb => (ite_eq_right (fun h : b = Bv d (rank k) => hq (h ▸ hb))).symm)
  have bad : check e = true := by
    rw [← same,← eq,same]
    exact ok
  obtain ⟨_,row,h,_⟩ := global_sound bad k hk
  change (if Bv d (rank k) = Bv d (rank k) then none else d.rows _) = some row at h
  rw [ite_eq_left rfl] at h
  contradiction

/-- Given an accepted store, the determining sets include each empty-stack key in `Q₁` and each
octet head in `Q₈`. This gives lower bounds on the sets. -/
theorem word_floor (f : Store → Bool) (same : ∀ S, f S = check (tables S))
    (Q₁ Q₈ : Nat → Prop)
    (only : ∀ S T : Store, (∀ i, Q₁ i → S.one i = T.one i) →
      (∀ a, Q₈ a → S.oct a = T.oct a) → S.row = T.row → f S = f T)
    {S : Store} (ok : check (tables S) = true) :
    (∀ i, i < 520198 → (unrank i).saved = [] → Q₁ i) ∧
      ∀ a, a < 520198 → Head a → Q₈ a := by
  have small {T : Store} (e : f S = f T) {i : Nat} (hi : i < 520198) : blk T i < 392348 := by
    have good : check (tables T) = true := by
      rw [← same,← e,same]
      exact ok
    exact (check_words.mp good i hi).1
  constructor
  · intro i hi nil
    by_contra hq
    let T : Store := ⟨fun j => if j = i then 392348 else S.one j,S.oct,S.row⟩
    have lt := small (T := T) (only S T
      (fun j hj => (ite_eq_right (fun h : j = i => hq (h ▸ hj))).symm)
      (fun _ _ => rfl) rfl) hi
    have e : blk T i = 392348 := by
      rw [blk,shape_unrank]
      change tagAt T (unrank i).saved i = _
      rw [nil]
      exact ite_eq_left rfl
    omega
  · rintro a ha ⟨l,x,y,st,head⟩
    by_contra hq
    let T : Store := ⟨S.one,fun j => if j = a then 2^176-1 else S.oct j,S.row⟩
    have lt := small (T := T) (only S T (fun _ _ => rfl)
      (fun j hj => (ite_eq_right (fun h : j = a => hq (h ▸ hj))).symm) rfl) ha
    have e : blk T a = field (2^176-1) 0 := by
      rw [blk,shape_unrank]
      change tagAt T (unrank a).saved a = _
      rw [head]
      change field (if a - 0 = a then 2^176-1 else S.oct (a-0)) 0 = _
      rw [ite_eq_left (Nat.sub_zero a)]
    have v : field (2^176-1) 0 = 4194303 := by decide +kernel
    omega

end Graph.Binding.KeyPack
