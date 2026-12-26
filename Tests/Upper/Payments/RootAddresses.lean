import Growth1324.Upper.Check.Payments.Labels.LabelJoin
import Tests.Support.Shared.Refuses

open GlobalCheck Sharded PayShard FreeRound Graph.Binding
namespace PayAdversary

variable (x : Input) (i : Fin 23714)

theorem headerData (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (ok : headers x (i.val / 4096) = true) :
    0 < x.data.h (PayShard.code i) ∧ 0 < a ∧
    x.data.tags (PayShard.code i) = expected (PayShard.code i) ∧
    gaugeOK x.data.free (vector (payBook x.data) a) (x.data.freeGauge (PayShard.code i)) = true := by
  have h : scalar x.data.d (payBook x.data) (PayShard.code i) = true :=
    ((window_iff _).mp ok).2 i rfl
  simp only [scalar,ite_eq_right ne,read,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem signedPrice (bad : x.data.h (PayShard.code i) ≤ 0) :
    headers x (i.val / 4096) ≠ true := by
  intro ok
  have h : scalar x.data.d (payBook x.data) (PayShard.code i) = true :=
    ((window_iff _).mp ok).2 i rfl
  exact bad.not_gt (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1)

theorem signedGauge (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (bad : x.data.freeGauge (PayShard.code i) < 0) :
    headers x (i.val / 4096) ≠ true := by
  intro h
  exact bad.not_ge (gauge_bound (headerData x i ne read h).2.2.2).1

theorem badPrefix (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    {u : Graph.Word} (hu : Graph.Legal u) (hp : u <+: PayShard.code i)
    (lost : Graph.tag u ∉ x.data.tags (PayShard.code i)) :
    headers x (i.val / 4096) ≠ true := by
  intro h
  apply lost
  rw [(headerData x i ne read h).2.2.1,expectedEq]
  exact List.mem_map.mpr ⟨u,PayCheck.mem_prefixes.mpr ⟨hu,hp⟩,rfl⟩

theorem tagTail (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (l : ℕ) (bad : x.data.tags (PayShard.code i) = expected (PayShard.code i) ++ [l]) :
    headers x (i.val / 4096) ≠ true := by
  intro h
  have eq := congrArg List.length (bad.symm.trans (headerData x i ne read h).2.2.1)
  simp at eq

/-- Equal root addresses do not make the two word-indexed tag obligations interchangeable. -/
theorem aliasTags (k : Fin 23714) (ne : PayShard.code k ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (same : direct x.data.d (PayShard.code k) = direct x.data.d (PayShard.code i))
    (wrong : x.data.tags (PayShard.code k) = expected (PayShard.code i))
    (diff : expected (PayShard.code i) ≠ expected (PayShard.code k)) :
    i ≠ k ∧ headers x (k.val / 4096) ≠ true := by
  refine ⟨fun eq => diff (congrArg (fun j => expected (PayShard.code j)) eq),?_⟩
  intro h
  exact diff (wrong.symm.trans (headerData x k ne (same.trans read) h).2.2.1)

theorem freeOrLabel (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (s : Fin x.data.n)
    (bad : let b := payBook x.data
           let w := PayShard.code i
           let v := vector b a
           let z := transform b.free v (b.g w)
           PayCheck.gapOK x.data.e x.data.q b v z w s ≠ true ∨
             ∃ l ∈ expected w, PayCheck.labelOK (dot v (b.φ s)) (b.h w)
               (dot (b.label l) (b.φ s)) ≠ true) :
    sites i x (s.val / 4096) ≠ true := by
  intro ok
  unfold sites tile at ok
  rw [ite_eq_right ne,read] at ok
  have hit := ((window_iff _).mp (Bool.and_eq_true_iff.mp ok).2).2 s rfl
  obtain ⟨tags,gap⟩ := Bool.and_eq_true_iff.mp hit
  rcases bad with no | ⟨l,mem,no⟩
  · exact no gap
  exact no (List.all_eq_true.mp tags l mem)

theorem foreignPayment (y : Input) (localPay : PaymentPass x) (_foreign : PaymentPass y)
    (c : ContourPass x) (r : Complete x starts 6) (t : tierGuards x = true) :
    guards x = true := by
  refuses exact (guardsIff x).mpr ⟨⟨⟨_foreign,c⟩,r⟩,t⟩
  exact (guardsIff x).mpr ⟨⟨⟨localPay,c⟩,r⟩,t⟩

theorem foreignSeed (y : Input) (j : ℕ) (_foreign : Receipt y starts j)
    (own : Receipt x starts j) : Receipt x starts j := by
  refuses exact _foreign
  exact own

theorem foreignSite (y : Input) (j : ℕ) (_foreign : Receipt y (sites i) j)
    (own : Receipt x (sites i) j) : Receipt x (sites i) j := by
  refuses exact _foreign
  exact own

theorem aliasedSite (k : Fin 23714) (j : ℕ)
    (_same : direct x.data.d (PayShard.code k) = direct x.data.d (PayShard.code i))
    (_other : Receipt x (sites k) j) (own : Receipt x (sites i) j) :
    Receipt x (sites i) j := by
  refuses exact _other
  exact own

theorem repeatedWindow (j : ℕ) (_previous : Receipt x (sites i) j)
    (last : Receipt x (sites i) (j+1)) : Receipt x (sites i) (j+1) := by
  refuses exact _previous
  exact last

end PayAdversary
