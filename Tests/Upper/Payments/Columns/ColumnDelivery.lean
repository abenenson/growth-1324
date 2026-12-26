import Growth1324.Upper.Check.Payments.Rows.TransitionMass
import Tests.Upper.Payments.RootAddresses
import Tests.Support.Shared.Refuses

namespace PayPackedClient
open PayPack FreeRound PayShard GlobalCheck Sharded

variable (x : Input) (C : Columns) (i : Fin 23714)

/-- Combine a successful `precheck`, foundation windows and per-code checks with the other packet premises. -/
theorem typed (sourceOK : precheck x C = true)
    (base : ∀ j, j < pieces x.data.n → foundation x j = true)
    (payments : ∀ k, checkAt C x k = true)
    (seeds : ∀ j, j < 6 → starts x j = true)
    (contour : ContourBinding.accept (book x.data) x.data.tree = true)
    (tiers : tierGuards x = true)
    (keys : Complete x key 128) (masks : Complete x mask 96)
    (rows : Complete x block 96) (copies : Complete x dest 96) (tags : Complete x label 2) :
    StanleyWilf.Bound 12 := by
  have ok : Pass x C := ⟨(precheckIff x C).mp sourceOK,fun j hj => ⟨base j hj⟩,payments⟩
  exact (PayPack.join ok (fun j hj => ⟨seeds j hj⟩) contour tiers keys masks rows copies tags).1

theorem checkOfPacked (ok : Pass x C) :
    PayCheck.check x.data.e x.data.q x.data.d (payBook x.data) = true := by
  exact ((passIff x C).mp ok).2.2

theorem foreignSource (y : Input) (D : Columns)
    (_fromY : Checked y C) (_fromD : Checked x D) (own : Checked x C)
    (hit : checkAt C x i = true) : perCode x i := by
  refuses exact ((atCode _fromY i).mp hit).2
  refuses exact ((atCode _fromD i).mp hit).2
  exact ((atCode own i).mp hit).2

theorem wrongRow (y : Input) (D : Columns) (k : Fin 23714)
    (_other : checkAt C x k = true) (_changed : checkAt D x i = true)
    (_otherPacket : checkAt C y i = true) (own : checkAt C x i = true) :
    checkAt C x i = true := by
  refuses exact _other
  refuses exact _changed
  refuses exact _otherPacket
  exact own

theorem corruptLastLabel
    (bad : C.lab 6918 ≠ mix C.thin offset C.phiThin (x.data.label 6918)) :
    ¬ Pass x C := by
  intro ok
  exact bad (of_decide_eq_true (ok.1.2.2.2.2.2 6918 (by decide) le_rfl))

theorem stalePsi (j : Fin 26)
    (bad : C.psi j ≠ tree 480 gapOffset x.data.n x.data.n
      (fun k => extend (psiAt x.data.e x.data.q (payBook x.data)) k j)) :
    ¬ Checked x C := by
  intro h
  exact bad (of_decide_eq_true (h.2.2.2.1 j)).1

theorem paddedFeature (j : Fin 26)
    (bad : Packed.base (152*x.data.n) ≤ (C.phiThin j).1) :
    precheck x C ≠ true := by
  intro ok
  have h := (precheckIff x C).mp ok
  exact (not_lt.mpr bad) (canonical (h.2.2.1 j)).2

theorem tight (checked : Checked x C) (fail : spaceAt C x i ≠ true) :
    checkAt C x i ≠ true := by
  exact fun ok => fail (((atCode checked i).mp ok).1)

theorem negativePrice (bad : x.data.h (PayShard.code i) ≤ 0) :
    checkAt C x i ≠ true := by
  exact fun ok => bad.not_gt (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1)

theorem negativeGauge (checked : Checked x C) (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (bad : x.data.freeGauge (PayShard.code i) < 0) : checkAt C x i ≠ true := by
  intro ok
  have scalarOK := ((shardIff checked i).mp ok).2.1
  simp only [scalar,ite_eq_right ne,read,Bool.and_eq_true] at scalarOK
  exact bad.not_ge (gauge_bound scalarOK.2.2.2).1

theorem failingSite (checked : Checked x C) (ne : PayShard.code i ≠ []) {a : ℤ}
    (read : direct x.data.d (PayShard.code i) = some a)
    (s : Fin x.data.n)
    (bad : let b := payBook x.data
           let w := PayShard.code i
           let v := vector b a
           let z := transform b.free v (b.g w)
           PayCheck.gapOK x.data.e x.data.q b v z w s ≠ true ∨
             ∃ l ∈ expected w, PayCheck.labelOK (dot v (b.φ s)) (b.h w)
               (dot (b.label l) (b.φ s)) ≠ true) :
    checkAt C x i ≠ true := by
  intro ok
  have nz : i.val ≠ 0 := fun eq => ne ((emptyIndex i).mpr eq)
  have all := ((shardIff checked i).mp ok).2.2 nz
  have owns : s.val / 4096 < pieces x.data.n := by
    unfold pieces
    omega
  exact PayAdversary.freeOrLabel x i ne read s bad (all _ owns).success

end PayPackedClient
