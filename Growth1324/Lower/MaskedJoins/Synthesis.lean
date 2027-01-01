module

public import Growth1324.Lower.MaskedJoins.Order

@[expose] public section

namespace Growth1324.Lower.MaskedJoins
open BlockRenewal PositiveCircuit
noncomputable section
variable {B : Library} {h : ℝ} {hh : PriceOK h} {n : ℕ}

namespace Schedule
variable (s : Schedule B hh) (coord : Fin n ≃ Index B)

def key (i : Fin s.count) : Parameter B :=
  match s.label i with
  | .param x => x
  | _ => .inl 0

def valid (i : Fin s.count) : Op n s.count (Fin s.count) → Prop
  | .input a => s.label i = .input (coord a)
  | .param p => s.label i = .param (s.key p)
  | .add a b => s.label i = .add (s.label a) (s.label b)
  | .mul a b => s.label i = .mul (s.label a) (s.label b)
  | .recip a => ∃ b, s.label i = .geom b ∧ s.label a = operand hh b

theorem instruction (i : Fin s.count) :
    ∃ op : Op n s.count (Fin i.val),
      s.valid coord i (op.map (fun j => ⟨j.val,j.isLt.trans i.isLt⟩)) := by
  cases e : s.label i with
  | input a => exact ⟨.input (coord.symm a),by simp [Op.map,valid,e]⟩
  | param p => exact ⟨.param i,by simp [Op.map,valid,e,key]⟩
  | add a b =>
    obtain ⟨j,u,v⟩ := s.prior i a (by simp [e,needs])
    obtain ⟨k,w,z⟩ := s.prior i b (by simp [e,needs])
    refine ⟨.add ⟨j.val,u⟩ ⟨k.val,w⟩,?_⟩
    change s.label i = .add (s.label j) (s.label k)
    rw [e,v,z]
  | mul a b =>
    obtain ⟨j,u,v⟩ := s.prior i a (by simp [e,needs])
    obtain ⟨k,w,z⟩ := s.prior i b (by simp [e,needs])
    refine ⟨.mul ⟨j.val,u⟩ ⟨k.val,w⟩,?_⟩
    change s.label i = .mul (s.label j) (s.label k)
    rw [e,v,z]
  | geom b =>
    obtain ⟨j,u,v⟩ := s.prior i (operand hh b) (by simp [e,needs])
    exact ⟨.recip ⟨j.val,u⟩,b,e,v⟩

/-- Existence of a finite source with shared input and output order.
The addresses may repeat labels. Only earlier addresses can be operands. -/
theorem synthesize (hh : PriceOK h) (out : Index B → Expr B)
    (coord : Fin n ≃ Index B) :
    ∃ m, ∃ d : Source n m m, Nonempty (Wiring hh out d) := by
  let start : Schedule B hh := ⟨0,Fin.elim0,fun i => Fin.elim0 i⟩
  obtain ⟨t,_,done⟩ := many (fun j => out (coord j)) Finset.univ.toList
    (fun _ => can_all hh _) start
  have hits (j : Fin n) : ∃ i, t.label i = out (coord j) := done j (by simp)
  choose code correct using t.instruction coord
  choose result good using hits
  let d : Source n t.count t.count := ⟨code,Vector.ofFn result⟩
  have ok (i) : t.valid coord i (d.node i) := correct i
  refine ⟨t.count,d,⟨⟨coord,t.key,t.label,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i j e
    have a := ok i
    rw [e] at a
    exact a
  · intro i j e
    have a := ok i
    rw [e] at a
    exact a
  · intro i j k e
    have a := ok i
    rw [e] at a
    exact a
  · intro i j k e
    have a := ok i
    rw [e] at a
    exact a
  · intro i j e
    have a := ok i
    rw [e] at a
    exact a
  · intro j
    simpa [d] using good j

end Schedule
end
end Growth1324.Lower.MaskedJoins
