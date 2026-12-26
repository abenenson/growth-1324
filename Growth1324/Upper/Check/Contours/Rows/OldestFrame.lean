import Growth1324.Upper.Check.Contours.Rows.IntegerRows

/-! An executable view of the oldest retained frame. -/
namespace ContourBinding
open Contour Folded.Order RootBinding

/-- Close the remaining children in the oldest frame before switching alphabets. -/
def current (s : Stack) : Graph.Word :=
  bits (s.getLast?.getD [] ++ List.replicate (s.length - 1) false)

/-- The tenth opening is part of the expired word. -/
def oldest (s : Stack) : Option Graph.Word :=
  (s.getLast?.bind fun w => if size w = 9 then some (w ++ [true]) else none).map bits

theorem current_eq (s : Stack) : current s = bits (Charge.child s) := by
  rfl

theorem oldest_eq (s : Stack) : oldest s = (Charge.expire s).map bits := by
  rfl

theorem orientation (a : Stack) (w : Word) :
    suffix (a ++ [w]) = true :: w ∧
    current (a ++ [w]) = bits w ++ List.replicate a.length true ∧
    oldest (a ++ [w]) = if size w = 9 then some (bits w ++ [false]) else none := by
  rw [current_eq,Charge.finalChild]
  by_cases h : size w = 9 <;> simp [suffix,oldest,h,bits]

theorem current_member (i : State) : current i.val ∈ Graph.codes := by
  obtain ⟨f,h,_⟩ := Charge.keyChild (Charge.retained (fun _ => 1) i.property)
    (Charge.bounded i.property)
  rw [current_eq,h]
  exact member f

theorem oldest_member (i : State) {v : Graph.Word} (e : oldest i.val = some v) :
    v ∈ Graph.codes ∧ Graph.opens v = 10 := by
  obtain ⟨s,r⟩ := i
  change oldest s = some v at e
  rw [oldest_eq] at e
  rcases Charge.opening r (fun _ => 0) with ⟨z,_⟩ | ⟨a,w,rfl,hw,ep,_⟩
  · rw [z] at e
    contradiction
  rw [ep, Option.map_some, Option.some.injEq] at e
  subst v
  obtain ⟨p,_,_,z,_⟩ := Charge.splitLast (Charge.retained (fun _ => 1) r)
  exact ⟨(Charge.crossingFront r hw z).1,by rw [opens,sizeO,hw]⟩

/-- Raw suffixes of nonempty stacks start with true. Every nonempty graph code starts with false. -/
theorem separate {a : Stack} {w : Word} : suffix (a ++ [w]) ∉ Graph.codes := by
  rw [(orientation a w).1,Graph.codes_mem]
  rintro (h|h) <;> have z := h.1 <;> simp [Graph.need] at z

def keysOK (B : Book) (s : State) : Bool :=
  decide (B.expiry s = oldest s.val ∧ B.H (suffix s.val) = B.H (current s.val))

theorem keys_iff (B : Book) (s : State) :
    keysOK B s = true ↔ B.expiry s = (Charge.expire s.val).map bits ∧
      B.H (suffix s.val) = B.H (bits (Charge.child s.val)) := by
  rw [keysOK,decide_eq_true_eq,oldest_eq,current_eq]

theorem decode {B : Book} {s : State} (k : keysOK B s = true) :
    (B.expiry s).map bits = Charge.expire s.val := by
  rw [((keys_iff B s).mp k).1]
  cases Charge.expire s.val <;> simp [undo]

end ContourBinding
