import Tests.Paper.SurvivalCondition

/-! # How the reading of a forest is composed

Section 3.4, (16). -/

namespace PaperUpper
open RootCut Tests.Paper.ReaderEstimate
noncomputable section

/-- min(r+t,7) for two records r and t. -/
def addRecord (r t : Fin 8) : Fin 8 := ⟨min (r.val + t.val) 7,by omega⟩

/-- (16), (eq:node): (E_{•c d} U)(r,i) = Γ[(r',i') ↦ E_c[(t,j) ↦ (E_d U)(min(r'+t,7),j)](0,i')](r,i). The forest
`.node c d` is the tree with the child forest c, followed by the forest d. -/
theorem eq_node (c d : StanleyWilf.Forest) (U : Reward) (r : Fin 8) (i : Fin pkt.n) :
    E (.node c d) U (r,i) =
      Γ (fun z ↦ E c (fun s ↦ E d U (addRecord z.1 s.1,s.2)) (0,z.2)) (r,i) := by
  have inner (z : Signed.Reserve pkt.n) :
      E c (fun s ↦ E d U (addRecord z.1 s.1,s.2)) (0,z.2) =
        ReturnLaw.eval pkt.e b α c
          (fun s ↦ ReturnLaw.eval pkt.e b α d U (Floor.join z.1 s.1,s.2)) (0,z.2) :=
    (E_eq c _ _).trans (congrArg (fun L : Reward ↦ ReturnLaw.eval pkt.e b α c L (0,z.2))
      (funext fun s ↦ E_eq d U (addRecord z.1 s.1,s.2)))
  rw [E_eq (.node c d) U (r,i),Γ_eq,ReturnLaw.node pkt.e b α_pos α_lt_one.le]
  exact congrArg (fun L : Reward ↦ Signed.Gap.RealGap.value α (Scan.B pkt.e b) L (r,i))
    (funext fun z ↦ (inner z).symm)

/-- E_{p q} = E_p E_q for two forests written one after the other. -/
theorem E_join (p q : StanleyWilf.Forest) (U : Reward) (j : Signed.Reserve pkt.n) :
    E (p.join q) U j = E p (E q U) j := by
  have second : E q U = ReturnLaw.eval pkt.e b α q U := funext (E_eq q U)
  rw [second,E_eq p,E_eq (p.join q)]
  exact ReturnLaw.continueAt pkt.e b α_pos α_lt_one.le p q U j

/-- info: 'PaperUpper.eq_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms eq_node
/-- info: 'PaperUpper.E_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms E_join

end
end PaperUpper
