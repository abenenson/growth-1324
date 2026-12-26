import Growth1324.Upper.Prices.Letters.OldestBracket

open Contour StanleyWilf RootCut RootStep RootBinding
noncomputable section
namespace Charge

def Prices (H : Word → ℝ) := ∀ w, bits w ∈ Graph.codes → 0 < H w

variable {H : Word → ℝ} {s : Stack}

theorem goodKey (hp : Prices H) (f : Forest) : 0 < H (key f) := by
  exact hp _ (member f)

theorem keyChild {v : Word → ℝ} {l} (t : View v s l) (b : Small s) :
    ∃ f, child s = key f ∧ vertices f < 10 := by
  obtain ⟨f,h⟩ := realized t
  have sm := shortChild b
  rw [h] at sm
  exact ⟨f,by rw [key,Ledger.short sm,h],sm⟩

theorem heightPos (hp : Prices H) (r : Reach s) : 0 < H (child s) := by
  obtain ⟨f,e,_⟩ := keyChild (retained (rate H) r) (bounded r)
  rw [e]
  exact goodKey hp f

theorem rateStrict (hp : Prices H) (w : Word) (hw : bits w ∈ Graph.codes) :
    0 < rate H w := by
  exact div_pos (hp w hw) (rootPos H (goodKey hp) _)

theorem pricePos (hp : Prices H) (f : Forest) : 0 < price (rate H) f := by
  induction f with
  | nil => exact zero_lt_one
  | node c _ i j => exact mul_pos (mul_pos (rateStrict hp _ (member c)) i) j

theorem paidPos (hp : Prices H) (r : Reach s) : 0 < paid (rate H) s := by
  suffices ∀ {a k}, View (rate H) a k → 0 < k from this (retained _ r)
  intro a k t
  induction t with
  | nil => exact zero_lt_one
  | older f _ ih => exact mul_pos (pricePos hp f) ih

theorem normalized (hp : Prices H) (one : H [] = 1) :
    rate H [] = 1 ∧ price (rate H) .nil = 1 ∧
    price (rate H) (.node .nil .nil) = 1 := by
  have e := priceShort H (goodKey hp) .nil (by decide)
  change rate H [] * 1 = H [] at e
  rw [mul_one,one] at e
  exact ⟨e,rfl,by change rate H [] * 1 * 1 = 1; rw [e,one_mul,one_mul]⟩

theorem fresh {v : Word → ℝ} (r : Reach s) (e : expire s = none) :
    toll v s true = 1 ∧ (O s).length = s.length + 1 ∧ paid v (O s) = paid v s := by
  rcases opening r (fun _ => 0) with ⟨_,h,_⟩ | ⟨_,_,_,_,h,_⟩
  · rw [h]
    exact ⟨by simp [toll,due,e],by simp [push,grow],exactPaid (pushed (retained v r))⟩
  rw [e] at h
  contradiction

theorem crossingFront {a : Stack} {w : Word} (r : Reach (a ++ [w]))
    (hw : size w = 9) {p : Forest} (ew : w = p.path ++ suffix a) :
    bits (w ++ [true]) ∈ Graph.codes ∧ front (w ++ [true]) = p ∧ vertices p < 10 := by
  have o : O (a ++ [w]) = push a := by
    rcases opening r (fun _ => 0) with ⟨z,_⟩ | ⟨b,u,q,_,_,t,_⟩
    · simp [expire,hw] at z
    rw [← (List.append_singleton_inj.mp q).1] at t
    exact t
  have rr : Reach (push a) := o ▸ Reach.up r
  obtain ⟨z,u,eq⟩ : ∃ z u, push a = z ++ [u] := by
    cases e : push a using List.reverseRecOn with
    | nil => simp [push] at e
    | append_singleton z u => exact ⟨z,u,rfl⟩
  have su := pushSuffix a
  rw [eq] at rr su
  simp only [suffix,List.getLast?_concat,Option.elim_some] at su
  have word : w ++ [true] = p.path ++ true :: u := by
    rw [ew,List.append_assoc,su]
    rfl
  have sz := bounded rr u (by simp)
  obtain ⟨c,k,_⟩ := keyChild (retained (fun _ => 1) rr) (bounded rr)
  rw [finalChild] at k
  have last : Placement.Ends u := by
    cases u with
    | nil => exact .inl rfl
    | cons b u =>
      have v := congrArg List.getLast? su
      simp only [List.getLast?_cons_cons,List.getLast?_concat] at v
      exact .inr v
  have m : Matches c u := ⟨⟨_,k⟩,last,sz⟩
  have countTen : Graph.vertices (pack p) + 1 + Graph.opens (bits u) = 10 := by
    have t := sizeO w
    rw [hw,word] at t
    rw [count,opens]
    simp only [size,List.count_append,List.count_cons_self] at t
    unfold vertices size
    omega
  have g := Graph.long_spell (legal m) countTen
  have code : bits (w ++ [true]) = Graph.spell (pack p) ++ false :: bits u := by
    rw [word,← path]
    simp [bits]
  rw [front,code,g.2]
  rw [count] at countTen
  exact ⟨Graph.codes_mem.mpr (.inr g.1),left p,by omega⟩

theorem lapse (hp : Prices H) (r : Reach s) {u : Word} (e : expire s = some u) :
    (O s).length = s.length ∧ 0 < toll (rate H) s true ∧
    toll (rate H) s true * paid (rate H) s = H u * paid (rate H) (O s) := by
  rcases opening r (fun _ => 0) with ⟨z,_⟩ | ⟨a,w,rfl,hw,ep,o,_⟩
  · rw [e] at z
    contradiction
  obtain ⟨p,k,t,z,q⟩ := splitLast (retained (rate H) r)
  obtain ⟨code,f,sm⟩ := crossingFront r hw z
  have y := Option.some.inj (e.symm.trans ep)
  have val : toll (rate H) (a ++ [w]) true = rate H (w ++ [true]) := by
    simp [toll,due,ep]
  rw [o,val]
  refine ⟨by simp [push,grow],rateStrict hp _ code,?_⟩
  rw [y,q,exactPaid (pushed t),RootStep.telescope _ _ (priceShort H (goodKey hp)) p sm,
    ← mul_assoc,rate,f,div_mul_cancel₀ _ (rootPos H (goodKey hp) p).ne']

theorem discharge (hp : Prices H) (one : H [] = 1) (r : Reach s) (ne : s ≠ []) :
    s.length = (C s).length + 1 ∧ 0 < toll (rate H) s false ∧
    toll (rate H) s false * H (child (C s)) * paid (rate H) s =
      H (child s) * paid (rate H) (C s) := by
  have dep : s.length = (C s).length + 1 := by
    cases s with
    | nil => contradiction
    | cons => simp [C,pop,grow]
  refine ⟨dep,?_⟩
  suffices eq : toll (rate H) s false * H (child (C s)) * paid (rate H) s =
      H (child s) * paid (rate H) (C s) by
    have p := mul_pos (heightPos hp r) (paidPos hp (.down r))
    rw [← eq] at p
    exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_left p (paidPos hp r).le)
      (heightPos hp (.down r)).le,eq⟩
  have t := retained (rate H) r
  by_cases h : 2 ≤ s.length
  · rw [closeChild h,exactPaid (closedPart t (bounded r) h)]
    ac_rfl
  obtain ⟨w,rfl⟩ : ∃ w, s = [w] := by
    cases s with
    | nil => contradiction
    | cons w l => cases l with
      | nil => exact ⟨w,rfl⟩
      | cons => simp at h
  obtain ⟨p,rfl,k⟩ := singleton t
  have sm := bounded r _ List.mem_cons_self
  have z : key p = p.path := Ledger.short sm
  have pay := priceShort H (goodKey hp) p sm
  rw [← RootStep.telescope _ _ (priceShort H (goodKey hp)) p sm,z] at pay
  rw [k,show C [p.path] = [] from rfl,exactPaid View.nil,show child [] = [] from rfl,one,
    show child [p.path] = p.path by simp [child],
    show toll (rate H) [p.path] false = rate H p.path by simp [toll,due],mul_one,mul_one]
  exact pay

end Charge
