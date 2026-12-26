import Tests.Upper.Payments.WalkRefusals
import Tests.Support.Shared.Refuses

namespace WalkTests
open PayWalk Sharded PayPack GlobalCheck StanleyWilf Filter Topology

variable (x y : Input) (c v : Hoist.Cache x) (W V : Table x.data.n) (C D : Columns)

theorem ordinal (j k : Fin 5) (own : PayWalk.Ticket x W j.val)
    (_other : PayWalk.Ticket x W k.val) (_changed : PayWalk.Ticket x V j.val)
    (_different : PayWalk.Ticket y (model y) j.val)
    (_outside : PayWalk.Ticket x W 5) : PayWalk.Ticket x W j.val := by
  refuses exact _other
  refuses exact _changed
  refuses exact _different
  refuses exact _outside
  exact own

theorem walk_shape (w : Walk x.data.n) (_short : Vector (Fin x.data.n × ℤ) 10)
    (_long : Vector (Fin x.data.n × ℤ) 12) (_unsigned : Vector (Fin x.data.n × ℕ) 11)
    (_shifted : Vector (Fin (x.data.n+1) × ℤ) 11) : ∃ a : Walk x.data.n, a = w := by
  refine ⟨⟨w.origin,?_⟩,?_⟩
  refuses exact _short
  refuses exact _long
  refuses exact _unsigned
  refuses exact _shifted
  exact w.cells
  rfl

theorem table_shape (W : Table x.data.n) (_long : Vector (Walk x.data.n) (x.data.n+1))
    (_short : Vector (Walk x.data.n) (x.data.n-1))
    (_callback : Fin x.data.n → Walk x.data.n) : ∃ A : Table x.data.n, A = W := by
  refine ⟨?_,?_⟩
  refuses exact _long
  refuses exact _short
  refuses exact _callback
  exact W
  rfl

theorem source_indices (u : Hoist.Cache y) (own : Source x c W C) (_wrongTable : Source x c V C)
    (_wrongCache : Source x v W C) (_wrongPack : Source x c W D)
    (_foreign : Source y u (model y) C)
    (_pre : pre x c W C = true) (_old : Checked x C) : Source x c W C := by
  refuses exact _wrongTable
  refuses exact _wrongCache
  refuses exact _wrongPack
  refuses exact _foreign
  refuses exact _pre
  refuses exact _old
  exact own

theorem payment_indices (own : Payment x c W C) (_changed : Payment x c V C)
    (_cache : Payment x v W C) (_columns : Payment x c W D) (_pass : Pass x C)
    (_base : Complete x PayShard.foundation 4)
    (_codes : ∀ i, checkAt D x i = true) : Payment x c W C := by
  refuses exact _changed
  refuses exact _cache
  refuses exact _columns
  refuses exact _pass
  refine ⟨own.source,?_,?_⟩
  · refuses exact _base
    exact own.base
  refuses exact _codes
  exact own.codes

theorem stale (hc : Hoist.Receipts x c) (j : Fin 26)
    (bad : C.psi j ≠ tree 480 gapOffset x.data.n x.data.n
      (fun k => extend (psiAt x.data.e x.data.q (payBook x.data)) k j)) :
    ¬ Source x c W C := by
  intro h
  have a := h.gap j
  rw [source_eq x c W C hc h.walks] at a
  exact bad (of_decide_eq_true a).1

theorem bad_limit (hc : Hoist.Receipts x c) (i : Fin 23714)
    (fail : spaceAt C x i ≠ true) : ¬ Payment x c W C :=
  fun h => fail (((payment_iff x c W C hc).mp h).2.2.1 i)

theorem bad_label (bad : C.lab 6918 ≠ mix C.thin offset C.phiThin (x.data.label 6918)) :
    ¬ Source x c W C :=
  fun h => bad (of_decide_eq_true (h.labels 6918 (by decide) le_rfl))

theorem wrong_cache (j : Fin 26) (i : Fin x.data.n)
    (bad : Hoist.signed c.values i j ≠ (payBook x.data).φ i j) : ¬ Hoist.Receipts x c :=
  fun h => bad (congrFun (congrFun (phi_eq x c h) i) j)

theorem no_padding (k : ℕ) (large : x.data.n ≤ k) :
    extend (psi x c W) k = fun _ => 0 := by
  rw [extend,dite_eq_right (Nat.not_lt.mpr large)]

theorem false_table (diff : W ≠ model x) : ¬ Payment x c W C :=
  fun h => diff ((full_iff x W).mp h.source.walks)

theorem equiv_index {n : ℕ} (e f : Contour.Site ≃ Fin n) (i : Fin n)
    (s : Contour.State) (_wrong : Scan.init f i = s) (ok : Scan.init e i = s) :
    Scan.init e i = s := by
  refuses exact _wrong
  exact ok

theorem stale_numbering {n : ℕ} (e f : Contour.Site ≃ Fin n) (q : ExactGap.Weights)
    (i : Fin n) (w : Walk n) (t : Fin 11) (ok : walkOK f q i w = true)
    (diff : f (Contour.finish (Contour.advance^[t.val] (Scan.init f i))) ≠
      e (Contour.finish (Contour.advance^[t.val] (Scan.init e i)))) :
    walkOK e q i w ≠ true := by
  apply WalkHostile.wrong_destination e q i w t
  rw [cell_eq f q w ok t]
  exact diff

open RowSource

theorem consumer (b : Bundle) (cache : Hoist.Cache (input b)) (T : Table b.n)
    {d : ContourParts.Directory} {cc cap : ℕ} {ns : List ℕ}
    (r : ContourParts.PacketReceipts (input b) d cc ns) (pos : 0 < cap)
    (h : Hoist.Receipts (input b) cache) (tiers : Receipts b cache d cap)
    (ws : ∀ j : Fin 5, PayWalk.run (input b) T j.val = true)
    (src : pre (input b) cache T C = true)
    (base : Complete (input b) PayShard.foundation 5)
    (codes : ∀ i, checkAt C (input b) i = true)
    (seed : Complete (input b) PayShard.starts 6)
    (keys : Complete (input b) key 128) (masks : Complete (input b) mask 96)
    (rows : Complete (input b) block 96) (copies : Complete (input b) dest 96)
    (tags : Complete (input b) label 2) :
    Bound 12 ∧ (∃ L : ℝ, Tendsto root atTop (𝓝 L) ∧ (∀ m : ℕ, 0 < m → root m ≤ L) ∧
      L ≤ 11999/1000) := by
  apply PayWalk.endpoint C b cache T r pos h tiers _ seed keys masks rows copies tags
  refine ⟨(pre_iff _ _ _ _ h).mpr ⟨?_,src⟩,base,codes⟩
  have tickets (j : Fin 5) : PayWalk.Ticket (input b) T j.val := ⟨ws j⟩
  refuses exact fun _ => tickets 0
  exact tickets

end WalkTests
