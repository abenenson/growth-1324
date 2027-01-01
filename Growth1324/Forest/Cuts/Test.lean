module

public import Growth1324.Forest.Cuts.Ranks

@[expose] public section

/-! At an X before a Y, test the two spans against the numbers of X and Y
strictly between the endpoints. A free endpoint always reaches across. -/
namespace Growth1324.Forest.Cuts
open Trace Bundle
variable {z : Triple} {s t i j n : Nat} {a : Mark}

def Risk (x : Bool) (a : Mark) (n : Nat) : Prop :=
  match a with
  | none => True
  | some v => n < v.count x

theorem rank_bound (w : Bits) (x : Bool) (i : Nat) : rank w x i ≤ w.count x := by
  have h := congrArg (List.count x) (List.take_append_drop i w)
  rw [List.count_append] at h
  exact Nat.le.intro h

theorem late_risk (agree : Bundle.Agree z) (e : z.shuffle[t]? = some false)
    (al : Aligned z true s i) (lab : Label z.first true i a)
    (d : rank z.shuffle true t = rank z.first true i + 1 + n) :
    (UnmatchedOpen z.first i ∨ Late z i t) ↔ Risk true a n := by
  obtain ⟨_, _, h⟩ := al
  change Occ z.first true _ i at h
  cases a with
  | none => exact iff_of_true (Or.inl ⟨(occ_iff.mp h).1, lab⟩) trivial
  | some v =>
    obtain ⟨j, p, eq⟩ := lab
    change Pair z.first i j at p
    rw [min_eq_left p.lt.le, max_eq_right p.lt.le] at eq
    have count := (interval_count p).1
    rw [eq] at count
    change _ ↔ n < v.count true
    constructor
    · rintro (un | ⟨u, k, q, r, tu, ⟨b, hu, hk⟩, outer, inner, _, rj⟩)
      · exact (un.2 ⟨j, p⟩).elim
      have same := p.unique_close outer
      have a := mt (rank_lt_cut (j := t) hu).mp (Nat.not_lt_of_ge tu.le)
      have c := (rank_lt_cut (j := j) hk).mpr (show k < j by have := inner.lt; omega)
      change b < rank z.first true j at c
      omega
    · intro bad
      have lt : rank z.shuffle true t < rank z.first true j := by omega
      have bound := lt_of_lt_of_le lt (rank_bound z.first true j)
      obtain ⟨k, hk⟩ := occ_exists bound
      rw [agree.1] at bound
      obtain ⟨u, hu⟩ := occ_exists bound
      obtain ⟨r, inner, l, h⟩ := inside p hk (by rw [rank_step p.ends.1]; omega) lt
      have tu : t < u := by
        have ne : u ≠ t := by
          rintro rfl
          have := (occ_iff.mp hu).1
          simp [e] at this
        have := mt (rank_lt_cut (j := t) hu).mpr (Nat.lt_irrefl _)
        omega
      exact Or.inr ⟨u, k, j, r, tu, ⟨_, hu, hk⟩, p, inner, by omega, by omega⟩

theorem early_risk (agree : Bundle.Agree z) (al : Aligned z false t j)
    (lab : Label z.second false j a)
    (d : rank z.second false j = rank z.shuffle false s + n) :
    (UnmatchedClose z.second j ∨ Early z j s) ↔ Risk false a n := by
  obtain ⟨_, _, h⟩ := al
  change Occ z.second false _ j at h
  cases a with
  | none => exact iff_of_true (Or.inl ⟨(occ_iff.mp h).1, lab⟩) trivial
  | some v =>
    obtain ⟨i, p, eq⟩ := lab
    change Pair z.second i j at p
    rw [min_eq_right p.lt.le, max_eq_left p.lt.le] at eq
    have count := congrArg (List.count false) (rank_interval p)
    rw [List.count_append, eq] at count
    change rank z.second false (i+1) + v.count false = rank z.second false j at count
    change _ ↔ n < v.count false
    constructor
    · rintro (un | ⟨u, k, q, r, us, ⟨b, hu, hk⟩, outer, inner, qr, _⟩)
      · exact (un.2 ⟨i, p⟩).elim
      have same := p.unique_open outer
      have a := (rank_lt_cut hu).mpr us
      have c := mt (rank_lt_cut (j := i+1) hk).mp
        (show ¬ k < i+1 by have := inner.lt; omega)
      change ¬ b < rank z.second false (i+1) at c
      omega
    · intro bad
      have lt : rank z.second false (i+1) < rank z.shuffle false s := by omega
      have lt' := lt_of_lt_of_le lt (rank_bound z.shuffle false s)
      obtain ⟨u, hu⟩ := occ_exists lt'
      rw [← agree.2] at lt'
      obtain ⟨k, hk⟩ := occ_exists lt'
      obtain ⟨r, inner, l, h⟩ := inside p hk le_rfl (by omega)
      exact Or.inr ⟨u, k, i, r, (rank_lt_cut hu).mp lt, ⟨_, hu, hk⟩, p, inner,
        by omega, by omega⟩

abbrev Tape := List (Bool × Mark)

def bits (d : Tape) : Bits := d.map Prod.fst
def side (x : Bool) (d : Tape) : Marks :=
  d.filterMap fun e => if e.1 = x then some e.2 else none

@[simp] theorem bits_append (d e : Tape) : bits (d ++ e) = bits d ++ bits e := List.map_append
@[simp] theorem bits_cons (x : Bool) (a : Mark) (d : Tape) :
    bits ((x,a) :: d) = x :: bits d := rfl
@[simp] theorem side_append (x : Bool) (d e : Tape) :
    side x (d ++ e) = side x d ++ side x e := List.filterMap_append
@[simp] theorem side_cons (x y : Bool) (a : Mark) (d : Tape) :
    side x ((y,a) :: d) = if y = x then a :: side x d else side x d := by
  by_cases h : y = x <;> simp [side, h]

@[simp] theorem bits_len (d : Tape) : (bits d).length = d.length := by simp [bits]

theorem side_len (x : Bool) (d : Tape) : (side x d).length = (bits d).count x := by
  induction d with
  | nil => rfl
  | cons e d ih => obtain ⟨y, a⟩ := e; cases x <;> cases y <;> simp_all

structure Reads (z : Triple) (d : Tape) : Prop where
  sh : z.shuffle = bits d
  op : marks true z.first = side true d
  cl : marks false z.second = side false d

theorem Reads.agree {d : Tape} (h : Reads z d) : Bundle.Agree z := by
  rw [Bundle.Agree, h.sh, ← side_len, ← side_len, ← h.op, ← h.cl, marks_length, marks_length]
  exact ⟨rfl, rfl⟩

theorem decorate (w : Bits) (l r : Marks) (a : l.length = w.count true)
    (b : r.length = w.count false) : ∃ d, w = bits d ∧ l = side true d ∧ r = side false d := by
  induction w generalizing l r with
  | nil =>
    simp at a b
    exact ⟨[], rfl, a, b⟩
  | cons x w ih =>
    cases x
    · cases r with
      | nil => simp at b
      | cons m r =>
        obtain ⟨d, h, g, f⟩ := ih l r (by simpa using a) (by simpa using b)
        exact ⟨(false,m)::d, by simp [h, g, f]⟩
    · cases l with
      | nil => simp at a
      | cons m l =>
        obtain ⟨d, h, g, f⟩ := ih l r (by simpa using a) (by simpa using b)
        exact ⟨(true,m)::d, by simp [h, g, f]⟩

theorem reads_exists (h : Bundle.Agree z) : ∃ d, Reads z d := by
  obtain ⟨d, a, b, c⟩ := decorate z.shuffle (marks true z.first) (marks false z.second)
    (by simpa using h.1) (by simpa using h.2)
  exact ⟨d, a, b, c⟩

def Legal (d : Tape) : Prop :=
  ∀ (l m r : Tape) (a b : Mark), d = l ++ (true,a) :: (m ++ (false,b) :: r) →
    ¬ (Risk true a (side true m).length ∧ Risk false b (side false m).length)

theorem endpoint {l r : Tape} {x : Bool} (h : Reads z (l ++ (x,a) :: r)) :
    ∃ i, Aligned z x l.length i ∧ Label (track z x) x i a ∧
      rank (track z x) x i = (side x l).length := by
  have e : marks x (track z x) = side x l ++ a :: side x r := by
    cases x
    · simpa [track] using h.cl
    · simpa [track] using h.op
  have lt : (side x l).length < (track z x).count x := by
    rw [← marks_length, e, List.length_append, List.length_cons]
    omega
  obtain ⟨i, hi⟩ := occ_exists lt
  exact ⟨i, ⟨_, ⟨bits l, bits r, by simp [h.sh], (side_len x l).symm, bits_len l⟩, hi⟩,
    (marks_iff hi).mp (by simp [e]), (occ_iff.mp hi).2⟩

theorem shuffle_cut {l r : Tape} (h : Reads z (l ++ r)) (x : Bool) :
    rank z.shuffle x l.length = (side x l).length := by
  rw [rank, h.sh, bits_append, ← bits_len l, List.take_left, side_len]

theorem compare_pair {l m r : Tape} {b : Mark}
    (h : Reads z (l ++ (true,a) :: (m ++ (false,b) :: r))) :
    ∃ i j, Aligned z true l.length i ∧ Aligned z false (l.length+1+m.length) j ∧
      ((UnmatchedOpen z.first i ∨ Late z i (l.length+1+m.length)) ∧
        (UnmatchedClose z.second j ∨ Early z j l.length) ↔
        Risk true a (side true m).length ∧ Risk false b (side false m).length) := by
  obtain ⟨i, ai, li, ri⟩ := endpoint h
  have h' : Reads z ((l ++ (true,a) :: m) ++ (false,b) :: r) := by simpa using h
  obtain ⟨j, aj, lj, rj⟩ := endpoint h'
  have len : (l ++ (true,a) :: m).length = l.length+1+m.length := by simp; omega
  have rt := shuffle_cut h' true
  rw [len] at aj rt
  have e : z.shuffle[l.length+1+m.length]? = some false := by
    obtain ⟨_, f, _⟩ := aj
    exact (occ_iff.mp f).1
  refine ⟨i, j, ai, aj, and_congr (late_risk h.agree e ai li ?_) (early_risk h.agree aj lj ?_)⟩
  · change rank z.first true i = _ at ri
    rw [rt, ri]
    simp
    omega
  · change rank z.second false j = _ at rj
    rw [rj, shuffle_cut h false]
    simp

theorem split_bit {d : Tape} {x : Bool} (h : (bits d)[i]? = some x) :
    ∃ l a r, d = l ++ (x,a) :: r ∧ l.length = i := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [bits_len] at lt
  have eq : d[i].1 = x := by simpa [bits, List.getElem?_eq_getElem lt] using h
  refine ⟨d.take i, d[i].2, d.drop (i+1), ?_, by simp [Nat.min_eq_left lt.le]⟩
  rw [← eq]
  change d = d.take i ++ d[i] :: d.drop (i+1)
  rw [List.cons_getElem_drop_succ, List.take_append_drop]

theorem Reads.test {d : Tape} (h : Reads z d) : PartialTest z ↔ Legal d := by
  constructor
  · intro ok l m r a b eq bad
    subst d
    obtain ⟨i, j, ai, aj, q⟩ := compare_pair h
    exact ok.2 _ _ _ _ (by omega) ai aj (q.mpr bad)
  · refine fun ok => ⟨h.agree, ?_⟩
    intro s t i j st ai aj bad
    have e : (bits d)[s]? = some true := by
      obtain ⟨_, f, _⟩ := ai
      rw [← h.sh]
      exact (occ_iff.mp f).1
    have f : (bits d)[t]? = some false := by
      obtain ⟨_, g, _⟩ := aj
      rw [← h.sh]
      exact (occ_iff.mp g).1
    obtain ⟨l, a, u, rfl, rfl⟩ := split_bit e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show l.length+1 ≤ t from st)
    rw [bits_append, bits_cons, Nat.add_assoc, List.getElem?_append_right (by simp),
      bits_len, Nat.add_sub_cancel_left, Nat.add_comm 1, List.getElem?_cons_succ] at f
    obtain ⟨m, b, r, rfl, rfl⟩ := split_bit f
    obtain ⟨i', j', ai', aj', q⟩ := compare_pair h
    have uniq {x : Bool} {s i j : Nat} (p : Aligned z x s i) (q : Aligned z x s j) : i = j := by
      obtain ⟨k, a, b⟩ := p
      obtain ⟨k', c, d⟩ := q
      have e := (occ_iff.mp a).2.symm.trans (occ_iff.mp c).2
      subst k'
      exact occ_unique b d
    rw [uniq ai ai', uniq aj aj'] at bad
    exact ok l m r a b rfl (q.mp bad)

end Growth1324.Forest.Cuts
