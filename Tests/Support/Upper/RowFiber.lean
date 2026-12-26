import Growth1324.Upper.Keys.Scan.Octets

/-! Which keys can share a row.

In an accepted table, two keys with the same label, the same active forest and the same
saved forests have different blocks unless they are equal. So the reserves are readable
from the block. The eight lanes of an octet differ in one reserve only, so they use eight
different rows, and a row cache whose scope is one octet never hits. Row reuse must
therefore cross octets, or cross stages as in `Growth1324.Upper.Keys.Scan.JoinedScan`. -/
namespace Graph.Binding.KeyPack
open Forest

variable {d : Tables} {k t k' t' : Key} {s s' : Nat}

/-- At reserve 0, two valid keys in the same block of a checked table that both advance reach equal blocks and reserves. -/
theorem step_same (h : check d = true) (hk : Valid k) (ht : Valid t)
    (same : Bv d (rank k) = Bv d (rank t)) (ek : stop k (0 : Fin 8).val = .go k' s)
    (et : stop t (0 : Fin 8).val = .go t' s') :
    Bv d (rank k') = Bv d (rank t') ∧ s = s' ∧ Valid k' ∧ Valid t' ∧ size k' + 1 = size k := by
  have e := consistent h hk ht same 0
  rw [ek,et,code,code] at e
  obtain ⟨vk,ls,_,_⟩ := next_valid hk 0 ek
  obtain ⟨vt,lt,_,_⟩ := next_valid ht 0 et
  obtain ⟨b,r⟩ := (jump_inj ls lt).mp e
  exact ⟨b,r,vk,vt,next_size hk 0 ek⟩

/-- The block determines every saved reserve. -/
theorem fiber (h : check d = true) (m : Nat) : ∀ (l : Nat) (f : Forest) (st su : Stack),
    size ⟨l,f,st⟩ = m → Valid ⟨l,f,st⟩ → Valid ⟨l,f,su⟩ →
    st.map Prod.fst = su.map Prod.fst →
    Bv d (rank ⟨l,f,st⟩) = Bv d (rank ⟨l,f,su⟩) → st = su := by
  induction m with
  | zero =>
    intro l f st su e hk _ _ _
    have p := size_pos hk
    omega
  | succ m ih =>
    intro l f st su e hk ht bones same
    cases f with
    | z => exact absurd rfl (proper_active hk.1)
    | n x y =>
      cases x with
      | z =>
        cases y with
        | z =>
          cases st with
          | nil =>
            cases su with
            | nil => rfl
            | cons _ _ => simp at bones
          | cons fr st =>
            cases su with
            | nil => simp at bones
            | cons fr' su =>
              obtain ⟨g,s⟩ := fr
              obtain ⟨g',s'⟩ := fr'
              rw [List.map_cons,List.map_cons,List.cons.injEq] at bones
              obtain ⟨eg,bones⟩ := bones
              change g = g' at eg
              subst eg
              have hs : s < 8 := hk.1.2.1
              have hs' : s' < 8 := ht.1.2.1
              have ek : stop ⟨l,.n .z .z,(g,s)::st⟩ (0 : Fin 8).val = .go ⟨l,g,st⟩ s := by
                rw [← window_stop]
                change Next.go ⟨l,g,st⟩ (min 7 (s+0)) = _
                rw [show min 7 (s+0) = s by omega]
              have et : stop ⟨l,.n .z .z,(g,s')::su⟩ (0 : Fin 8).val = .go ⟨l,g,su⟩ s' := by
                rw [← window_stop]
                change Next.go ⟨l,g,su⟩ (min 7 (s'+0)) = _
                rw [show min 7 (s'+0) = s' by omega]
              obtain ⟨b,r,vk,vt,sz⟩ := step_same h hk ht same ek et
              rw [r,ih l g st su (by omega) vk vt bones b]
        | n a b =>
          have ek (sv : Stack) : stop ⟨l,.n .z (.n a b),sv⟩ (0 : Fin 8).val =
              .go ⟨l,.n a b,sv⟩ 0 := by
            rw [← window_stop]
            rfl
          obtain ⟨b',_,vk,vt,sz⟩ := step_same h hk ht same (ek st) (ek su)
          exact ih l (.n a b) st su (by omega) vk vt bones b'
      | n a b =>
        cases y with
        | z =>
          cases st with
          | nil =>
            cases su with
            | nil => rfl
            | cons _ _ => simp at bones
          | cons fr st =>
            cases su with
            | nil => simp at bones
            | cons fr' su =>
              obtain ⟨g,s⟩ := fr
              obtain ⟨g',s'⟩ := fr'
              have hs : s < 8 := hk.1.2.1
              have hs' : s' < 8 := ht.1.2.1
              have ek (g : Forest) (s : Nat) (hs : s < 8) (sv : Stack) :
                  stop ⟨l,.n (.n a b) .z,(g,s)::sv⟩ (0 : Fin 8).val =
                    .go ⟨l,.n a b,(g,s)::sv⟩ 0 := by
                rw [← window_stop]
                change Next.go ⟨l,.n a b,(g,min 7 (s+0))::sv⟩ 0 = _
                rw [show min 7 (s+0) = s by omega]
              obtain ⟨b',_,vk,vt,sz⟩ :=
                step_same h hk ht same (ek g s hs st) (ek g' s' hs' su)
              exact ih l (.n a b) _ _ (by omega) vk vt bones b'
        | n c e' =>
          have ek (sv : Stack) : stop ⟨l,.n (.n a b) (.n c e'),sv⟩ (0 : Fin 8).val =
              .go ⟨l,.n a b,(.n c e',0)::sv⟩ 0 := by
            rw [← window_stop]
            rfl
          obtain ⟨b',_,vk,vt,sz⟩ := step_same h hk ht same (ek st) (ek su)
          have bones' : ((Forest.n c e',0)::st).map Prod.fst =
              ((Forest.n c e',0)::su).map Prod.fst := by
            rw [List.map_cons,List.map_cons,bones]
          have eq := ih l (.n a b) _ _ (by omega) vk vt bones' b'
          exact (List.cons.inj eq).2

/-- The eight lanes of one octet have eight different blocks. -/
theorem lane_distinct {S : Store} (ok : check (tables S) = true) {a r q : Nat}
    (ha : a < 520198) (head : Head a) (hr : r < 8) (hq : q < 8)
    (same : blk S (a+r) = blk S (a+q)) : r = q := by
  obtain ⟨hk,eq⟩ := rank_unrank ha
  obtain ⟨l,x,y,st,e⟩ := head
  rw [e] at hk eq
  have at' (j : Nat) (hj : j < 8) : Valid ⟨l,x,(y,j)::st⟩ ∧
      rank ⟨l,x,(y,j)::st⟩ = a+j := by
    refine ⟨(vary_digit hk ⟨j,hj⟩).1,?_⟩
    rw [rank_digit,eq]
  have blocks : Bv (tables S) (rank ⟨l,x,(y,r)::st⟩) =
      Bv (tables S) (rank ⟨l,x,(y,q)::st⟩) := by
    rw [(at' r hr).2,(at' q hq).2]
    exact same
  have eq := fiber ok _ l x _ _ rfl (at' r hr).1 (at' q hq).1 rfl blocks
  exact (Prod.mk.inj (List.cons.inj eq).1).2

end Graph.Binding.KeyPack
