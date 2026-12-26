import Growth1324.Upper.Check.Contours.Rows.ContourBound

/-! Rejections of malformed inputs and exact boundary tests on synthetic literals. -/
namespace ContourBinding
open Contour Folded.Order RootBinding Packed

variable {B : Book} {T : Tree}

theorem omitted (i : State) (absent : i ∉ order T) : accept B T ≠ true := by
  exact fun h => absent (cover (accepted h).1 i)

theorem omitted_trace (i : State) (absent : i ∉ (passed T).map Prod.fst) :
    accept B T ≠ true := by
  intro h
  exact absent (List.mem_map.mpr ⟨_,(all_rows h i).2.1,rfl⟩)

theorem root_only (x : Literal) :
    accept B ⟨ao,x,.nil⟩ ≠ true := by
  apply omitted (enter start)
  simp only [order,keys,List.mem_singleton]
  intro h
  have d := congrArg (fun i : State => i.val.length) h
  change 0 = 10 at d
  contradiction

theorem wrong_key (i : State) (bad : B.expiry i ≠ oldest i.val) :
    accept B T ≠ true := by
  intro h
  exact bad (((keys_iff B i).mp (fields h i).1).1.trans (oldest_eq i.val).symm)

def ninth : State := advance^[9] (enter start)

theorem early (e : B.expiry ninth ≠ none) : accept B T ≠ true := by
  exact wrong_key ninth e

theorem absent_loop (e : B.expiry ao = none) : accept B T ≠ true := by
  intro h
  rw [(fixed_row h).2.1] at e
  contradiction

theorem raw_loop (e : B.expiry ao = some (suffix ao.val)) : accept B T ≠ true := by
  intro h
  have z := e.symm.trans (fixed_row h).2.1
  change some (List.replicate 10 true) = some (List.replicate 10 false) at z
  exact (by decide : some (List.replicate 10 true) ≠ some (List.replicate 10 false)) z

/-- Close a leaf inside the oldest frame before the final eight opens. -/
def bent : State := advance^[8] (enter (finish (advance (advance (enter start)))))

def bentCode : Graph.Word := false :: true :: List.replicate 9 false

theorem asymmetric : oldest bent.val = some bentCode ∧
    bentCode.reverse ≠ bentCode ∧ bits bentCode ≠ bentCode := by
  exact ⟨rfl,by decide,by decide⟩

theorem reverse_rejected (e : B.expiry bent = some bentCode.reverse) :
    accept B T ≠ true := by
  apply wrong_key bent
  rw [e,asymmetric.1]
  exact fun t => asymmetric.2.1 (Option.some.inj t)

theorem polarity_rejected (e : B.expiry bent = some (bits bentCode)) :
    accept B T ≠ true := by
  apply wrong_key bent
  rw [e,asymmetric.1]
  exact fun t => asymmetric.2.2 (Option.some.inj t)

theorem wrong_H (i : State) (bad : B.H (suffix i.val) ≠ B.H (current i.val)) :
    accept B T ≠ true := by
  exact fun h => bad ((keys_iff B i).mp (fields h i).1).2

theorem wrong_parent {i : State} {x p : Literal} (t : (i,x,p) ∈ passed T)
    (bad : p.hs ≠ B.H (current (O i.val))) : accept B T ≠ true := by
  exact fun h => bad (reads h t).2.2.2.2.2.1

theorem wrong_due {x p : Literal} (t : (bent,x,p) ∈ passed T)
    (bad : x.ho ≠ some (B.H bentCode)) : accept B T ≠ true := by
  intro h
  obtain ⟨rfl,_⟩ := (passed_iff (accepted h).1 _ _ _).mp t
  apply bad
  change (B.expiry bent).map B.H = _
  have eq : B.expiry bent = some bentCode :=
    ((keys_iff B bent).mp (fields h bent).1).1
  rw [eq]
  rfl

theorem wrong_bias (b : Scan.Bias) (i : State) (bad : b.q i ≠ q B i)
    (h : accept B T = true) : alignedBook B T b ≠ true := by
  intro a
  rw [(common h b a).1] at bad
  exact bad rfl

theorem wrong_unit (e : B.H [] ≠ U) : accept B T ≠ true := by
  exact fun h => e (accepted h).2.2.1

theorem close_boundary :
    closeOK 1 Q (Q-1) = true ∧ closeOK 1 (Q+1) Q = false ∧
    Q*Q = (Q-1)*(Q+1)+1 := by
  decide

theorem plain_boundary :
    plainOK 1 (N*Q) 1 D 1 = true ∧ plainOK 1 (N*Q-1) 1 D 1 = false ∧
    plainOK 1 (N*Q) 1 (D+1) 1 = false := by
  decide

theorem lapse_boundary :
    lapseOK (Q/2) 1 (N*Q) 1 D 1 (U/2) = true ∧
    lapseOK (Q/2) 1 (N*Q) 1 D 1 (U/2+1) = false ∧
    lapseOK (Q/2+1) 1 (N*Q) 1 D 1 (U/2) = false := by
  decide

def edgeLiteral (v : Option ℕ) : Literal :=
  ⟨1,N*Q,0,1,v,none,none,[0,1,2,3,4,5,7]⟩

theorem branch_boundary :
    let p := { edgeLiteral none with g := D }
    branch (Q/2) (edgeLiteral none) p = true ∧
    branch (Q/2) (edgeLiteral (some (U/2))) p = true ∧
    branch (Q/2) (edgeLiteral (some (U/2+1))) p = false ∧
    branch (Q/2) (edgeLiteral (some 0)) p = false := by
  decide

end ContourBinding
