import Growth1324.Upper.Check.Rows.Blocks.BlockNorm
import Growth1324.Upper.Check.Packet.WindowTests

open Coefficient Assembly Graph.Binding Graph.Binding.Mask
namespace BlockZ

structure TablesZ {n : ℕ} (D : Tier n) where
  t : ℕ
  wc : ℤ
  cap : Key D → ℤ
  C : Fin 8 → Key D → ℤ
  u : ℕ
  b : ℕ
  H : Col D.k → ℤ

variable {n : ℕ} (D : Tier n) (d : Data D) (L : TablesZ D) (x : Input D)
    (b : PayCheck.Book n) (p : Plan) (u : CopiesInt) (c : ℕ) (P : Bool → Policy) (T : Tables)

def ready (q : Policy) :=
  aligned D d && normRoom D L.u L.b (fun j => L.cap (.inl j)) L.H &&
  PayCheck.every fun s : Fin 8 => colOK L.t (L.C s) (matrix D d s) &&
    rowRoom q L.t d.r L.cap L.wc (matrix D d s)

def inputOK := decide (∀ j, |dataVec D x j| ≤ L.cap j)
def outputOK (w : FreeRound.Vec) := decide (∀ i, |w i| ≤ L.wc)

def write (q : Policy) (s : Fin 8) :=
  if Used p c s then
    outputOK D L (b.out c s) &&
    rowTest q L.t d.r (dot (dataVec D x) (L.C (Floor.cap s))) (b.out c s)
  else true

def storeZ (q : Policy) := PayCheck.every (write D d L x b p c q)

def guards :=
  inputOK D L x && room L.u D.r L.b (allowance D x) &&
  PayCheck.every fun s : Fin 8 => decide (Used p c s → outputOK D L (b.out c s) = true)

def check :=
  inputOK D L x && routeOK T p c x.coarse x.code && normTest D x L.u L.b L.H &&
  reads b p u c P D (block D d x) (expansion D d) &&
  storeZ D d L x b p c (P (p.coarse c))

theorem storage (q : Policy) (h : ready D d L q = true) (g : inputOK D L x = true) :
    storeZ D d L x b p c q = true ↔
      (∀ s : Fin 8, Used p c s → outputOK D L (b.out c s) = true) ∧
      store b q D (block D d x) (expansion D d) p c = true := by
  simp only [ready,Bool.and_eq_true,PayCheck.all_sites] at h
  have eq (s : Fin 8) (used : Used p c s) (hw : outputOK D L (b.out c s) = true) :
      write D d L x b p c q s = true ↔
        roundedOK q (result D (block D d x) (expansion D d) (Floor.cap s)) (b.out c s) = true := by
    obtain ⟨a,r⟩ := h.2 (Floor.cap s)
    have hw' := hw
    unfold outputOK at hw'
    rw [decide_eq_true_eq] at hw'
    unfold inputOK at g
    rw [decide_eq_true_eq] at g
    have row := rowLin (x := dataVec D x) (w := b.out c s) a r
      g hw'
    simp only [write,ite_eq_left used,Bool.and_eq_true,resultEq D d x h.1.1]
    exact (and_iff_right hw).trans row
  simp only [storeZ,store,PayCheck.all_sites,decide_eq_true_eq]
  constructor
  · intro all
    have hw (s : Fin 8) (us : Used p c s) : outputOK D L (b.out c s) = true := by
      have ok := all s
      rw [write,ite_eq_left us,Bool.and_eq_true] at ok
      exact ok.1
    exact ⟨hw,fun s us => (eq s us (hw s us)).mp (all s)⟩
  rintro ⟨hw,ok⟩ s
  by_cases us : Used p c s
  · exact (eq s us (hw s us)).mpr (ok s us)
  simp [write,us]
/-- Under readiness, the integer block check is equivalent to the guards and the smallBlock check together. -/
theorem client (h : ready D d L (P (p.coarse c)) = true) :
    check D d L x b p u c P T = true ↔ guards D L x b p c = true ∧
      smallBlock b p u c P D (block D d x) (expansion D d) T = true := by
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1)
  by_cases g : inputOK D L x = true
  · have v := normSpec D d x a.1 a.2 (fun j => of_decide_eq_true g (.inl j))
    have w := storage D d L x b p c _ h g
    simp only [check,guards,smallBlock,Bool.and_eq_true,g,v,w,PayCheck.all_sites,
      decide_eq_true_eq,true_and]
    constructor
    · rintro ⟨⟨⟨route,room',coef⟩,read⟩,out,st⟩
      exact ⟨⟨room',out⟩,⟨⟨route,coef⟩,read⟩,st⟩
    rintro ⟨⟨room',out⟩,⟨⟨route,coef⟩,read⟩,st⟩
    exact ⟨⟨⟨route,room',coef⟩,read⟩,out,st⟩
  simp [check,guards,g]

def active :=
  if p.use c = 0 then true else
    ready D d L (P (p.coarse c)) && check D d L x b p u c P T

theorem typed (z : Sharded.Input) (i : Fin 392348)
    (a : Data (z.data.tiers (z.data.p.coarse i)))
    (l : TablesZ (z.data.tiers (z.data.p.coarse i)))
    (v : Input (z.data.tiers (z.data.p.coarse i)))
    (hb : z.data.rows i = block _ a v)
    (he : z.expansion (z.data.p.coarse i) = expansion _ a)
    (ok : active _ a l v (GlobalCheck.payBook z.data) z.data.p z.data.u i z.policy z.data.d = true) :
    Sharded.row z i = true := by
  apply decide_eq_true
  intro used
  rw [active,ite_eq_right used,Bool.and_eq_true] at ok
  rw [hb,he]
  exact ((client _ a l v _ _ _ _ _ _ ok.1).mp ok.2).2

end BlockZ
