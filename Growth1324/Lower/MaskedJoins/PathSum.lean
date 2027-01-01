module

public import Growth1324.Lower.MaskedJoins.Paths

@[expose] public section

namespace Growth1324.Lower.MaskedJoins.Automaton
open BlockRenewal
open scoped Classical ENNReal
noncomputable section
variable {B : Library}

def FirstReturn (w : List (Token B)) :=
  Path (.pre []) w ∧ w ≠ [] ∧ ∀ u v, w = u ++ v →
    Path (.pre []) u → Path (.pre []) v → u = [] ∨ v = []

theorem stream_nil {J : List (Index B)} : stream J = [] ↔ J = [] := by
  constructor
  · intro e
    simpa [e] using (read_stream J).2.symm
  · rintro rfl; rfl

theorem first_iff (w : List (Token B)) :
    FirstReturn w ↔ ∃ i, w = block i := by
  constructor
  · rintro ⟨a,n,f⟩
    obtain ⟨(_ | ⟨i,J⟩),rfl,_⟩ := (factorization _).mp a
    · contradiction
    have e : stream (i::J) = stream [i] ++ stream J := by simp [stream]
    have z := (f _ _ e (accepts [i]) (accepts J)).resolve_left (by simp [stream_nil])
    exact ⟨i,by rw [stream_nil.mp z]; simp [stream]⟩
  · rintro ⟨i,rfl⟩
    have e : block i = stream [i] := by simp [stream]
    refine ⟨e.symm ▸ accepts [i],by rw [e]; simp [stream_nil],?_⟩
    intro u v eq a b
    obtain ⟨I,rfl,_⟩ := (factorization _).mp a
    obtain ⟨J,rfl,_⟩ := (factorization _).mp b
    have t := congrArg (List.filterMap Prod.snd) eq
    rw [(read_block i).2,List.filterMap_append,(read_stream I).2,(read_stream J).2] at t
    cases I with
    | nil => exact .inl rfl
    | cons x I =>
      have g := (List.cons.inj t).2
      exact .inr (stream_nil.mpr (List.append_eq_nil_iff.mp g.symm).2)

def toll (v : Values B) (x : Token B) : ℝ≥0∞ :=
  match x.2 with
  | none => 1
  | some i => nn v i

theorem toll_eq (v : Values B) (w : List (Token B)) :
    pay (toll v) w = pay (nn v) (w.filterMap Prod.snd) := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [pay_cons,ih,List.filterMap_cons]
    unfold toll
    cases x.2 <;> simp [pay_cons]

theorem total_paths (v : Values B) (f : Series B) :
    total v f = vol (Path (.pre [])) (fun w : List (Token B) =>
      pay (toll v) w * f (w.filterMap Prod.snd)) := by
  rw [vol_map (P := fun _ => True) stream _ ?_ ?_ ?_]
  · simp only [vol,ite_true,toll_eq,fun J : List (Index B) => (read_stream J).2,total]
  · exact fun J _ => accepts J
  · intro I J _ _ e
    exact (read_stream I).2.symm.trans
      ((congrArg (List.filterMap Prod.snd) e).trans (read_stream J).2)
  · intro w a
    obtain ⟨J,e,_⟩ := (factorization _).mp a
    exact ⟨J,trivial,e.symm⟩

theorem returns (v : Values B) (nv : 0 ≤ v) {h : ℝ} (lo : 0 ≤ h) :
    vol (fun w : List (Token B) => FirstReturn w ∧ ∀ x ∈ w, x.1 = B.single)
      (fun w => pay (toll v) w * ENNReal.ofReal (h^w.length)) =
      ENNReal.ofReal (discount h v) := by
  rw [← ReadingMap.single_returns lo nv,vol_map (P := ReadingMap.Singles) block _ ?_ ?_ ?_]
  · apply vol_congr (fun _ => Iff.rfl)
    intro i _
    have len := congrArg List.length (read_block i).1
    rw [List.length_map] at len
    rw [toll_eq,(read_block i).2,len]
    simp [pay]
  · intro i hi
    refine ⟨(first_iff _).mpr ⟨i,rfl⟩,fun x hx => hi _ ?_⟩
    rw [← (read_block i).1]
    exact List.mem_map_of_mem hx
  · intro i j _ _ e
    have a := congrArg (List.map Prod.fst) e
    rw [(read_block i).1,(read_block j).1] at a
    exact Subtype.ext a
  · rintro w ⟨a,b⟩
    obtain ⟨i,rfl⟩ := (first_iff _).mp a
    refine ⟨i,?_,rfl⟩
    intro x hx
    rw [← (read_block i).1] at hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact b y hy

end
end Growth1324.Lower.MaskedJoins.Automaton
