module

public import Growth1324.Lower.Analytic.Slope.Sum.Chunks.OverTables

/-! # Controls of the direct form

Requires `autoImplicit = false`. Unnamed examples on the label at place 29901, or on the first two places. The first two are accepted. Every other one changes one thing and is refused. -/
@[expose] public section
namespace Domino.Motif.Bind.PlaceRefuse
open Eight.Trajectory.SlopePage (Wide)
set_option Elab.async false
set_option maxRecDepth 100000
open Eight.Trajectory.SlopePage (placesOk)
open Eight.Arith.Pack (Env env)
open Rule.Real (label pointer ratePos)
noncomputable section

def one : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 380001694)),(.ofNat (nat_lit 380002015)),true⟩,
      ⟨(.ofNat (nat_lit 954787498)),(.ofNat (nat_lit 954787819)),true⟩,
      ⟨(.ofNat (nat_lit 3117609327617)),(.ofNat (nat_lit 3117609327938)),true⟩,
      ⟨(.ofNat (nat_lit 1109575728069)),(.ofNat (nat_lit 1109575728390)),true⟩,
      ⟨(.ofNat (nat_lit 243413553313)),(.ofNat (nat_lit 243413553634)),true⟩,
      ⟨(.ofNat (nat_lit 412311662937)),(.ofNat (nat_lit 412311663258)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 26476626075063)),(.ofNat (nat_lit 26476626091920)),true⟩,
      ⟨(.ofNat (nat_lit 9561442642230)),(.ofNat (nat_lit 9561442649639)),true⟩,
      ⟨(.ofNat (nat_lit 2110102873449)),(.ofNat (nat_lit 2110102875560)),true⟩,
      ⟨(.ofNat (nat_lit 3547950179374)),(.ofNat (nat_lit 3547950182509)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4123903)),(.ofNat (nat_lit 4124224)),true⟩,
      ⟨(.ofNat (nat_lit 10331812)),(.ofNat (nat_lit 10332133)),true⟩,
      ⟨(.ofNat (nat_lit 18118331406)),(.ofNat (nat_lit 18118331727)),true⟩,
      ⟨(.ofNat (nat_lit 5633648015)),(.ofNat (nat_lit 5633648336)),true⟩,
      ⟨(.ofNat (nat_lit 1384133314)),(.ofNat (nat_lit 1384133635)),true⟩,
      ⟨(.ofNat (nat_lit 1896868131)),(.ofNat (nat_lit 1896868452)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 155979742353)),(.ofNat (nat_lit 155979742808)),true⟩,
      ⟨(.ofNat (nat_lit 46302100258)),(.ofNat (nat_lit 46302100617)),true⟩,
      ⟨(.ofNat (nat_lit 10838509974)),(.ofNat (nat_lit 10838510303)),true⟩,
      ⟨(.ofNat (nat_lit 14659573592)),(.ofNat (nat_lit 14659573924)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1041171983056971180)),(.ofNat (nat_lit 1041171983056971208)),true⟩⟩

def two : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 707185946)),(.ofNat (nat_lit 707186587)),true⟩,
      ⟨(.ofNat (nat_lit 1774185571)),(.ofNat (nat_lit 1774186212)),true⟩,
      ⟨(.ofNat (nat_lit 5932822375596)),(.ofNat (nat_lit 5932822376237)),true⟩,
      ⟨(.ofNat (nat_lit 2110914312952)),(.ofNat (nat_lit 2110914313593)),true⟩,
      ⟨(.ofNat (nat_lit 463033854945)),(.ofNat (nat_lit 463033855586)),true⟩,
      ⟨(.ofNat (nat_lit 783720138001)),(.ofNat (nat_lit 783720138642)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 320)),(.ofNat (nat_lit 321)),true⟩,
      ⟨(.negSucc (nat_lit 320)),(.ofNat (nat_lit 321)),true⟩,
      ⟨(.ofNat (nat_lit 50183375233273)),(.ofNat (nat_lit 50183375265176)),true⟩,
      ⟨(.ofNat (nat_lit 18121673482986)),(.ofNat (nat_lit 18121673497045)),true⟩,
      ⟨(.ofNat (nat_lit 3999355781308)),(.ofNat (nat_lit 3999355785341)),true⟩,
      ⟨(.ofNat (nat_lit 6721816836734)),(.ofNat (nat_lit 6721816842703)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 38391963)),(.ofNat (nat_lit 38392604)),true⟩,
      ⟨(.ofNat (nat_lit 88494125)),(.ofNat (nat_lit 88494766)),true⟩,
      ⟨(.ofNat (nat_lit 83087707526)),(.ofNat (nat_lit 83087708167)),true⟩,
      ⟨(.ofNat (nat_lit 26176941532)),(.ofNat (nat_lit 26176942173)),true⟩,
      ⟨(.ofNat (nat_lit 6523073432)),(.ofNat (nat_lit 6523074073)),true⟩,
      ⟨(.ofNat (nat_lit 8893931958)),(.ofNat (nat_lit 8893932599)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 320)),(.ofNat (nat_lit 321)),true⟩,
      ⟨(.negSucc (nat_lit 320)),(.ofNat (nat_lit 321)),true⟩,
      ⟨(.ofNat (nat_lit 637889207787)),(.ofNat (nat_lit 637889208950)),true⟩,
      ⟨(.ofNat (nat_lit 189958370298)),(.ofNat (nat_lit 189958371085)),true⟩,
      ⟨(.ofNat (nat_lit 44613058939)),(.ofNat (nat_lit 44613059613)),true⟩,
      ⟨(.ofNat (nat_lit 59997390600)),(.ofNat (nat_lit 59997391284)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1759205156586076083)),(.ofNat (nat_lit 1759205156586076139)),true⟩⟩

def less : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 17467892)),(.ofNat (nat_lit 17468149)),true⟩,
      ⟨(.ofNat (nat_lit 47752497)),(.ofNat (nat_lit 47752754)),true⟩,
      ⟨(.ofNat (nat_lit 326936885913)),(.ofNat (nat_lit 326936886170)),true⟩,
      ⟨(.ofNat (nat_lit 116132191393)),(.ofNat (nat_lit 116132191650)),true⟩,
      ⟨(.ofNat (nat_lit 25411420898)),(.ofNat (nat_lit 25411421155)),true⟩,
      ⟨(.ofNat (nat_lit 43042708705)),(.ofNat (nat_lit 43042708962)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 128)),(.ofNat (nat_lit 129)),true⟩,
      ⟨(.negSucc (nat_lit 128)),(.ofNat (nat_lit 129)),true⟩,
      ⟨(.ofNat (nat_lit 3148273620800)),(.ofNat (nat_lit 3148273623050)),true⟩,
      ⟨(.ofNat (nat_lit 1134059871874)),(.ofNat (nat_lit 1134059872963)),true⟩,
      ⟨(.ofNat (nat_lit 249798709269)),(.ofNat (nat_lit 249798709733)),true⟩,
      ⟨(.ofNat (nat_lit 420436022424)),(.ofNat (nat_lit 420436023008)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4123903)),(.ofNat (nat_lit 4124224)),true⟩,
      ⟨(.ofNat (nat_lit 10331812)),(.ofNat (nat_lit 10332133)),true⟩,
      ⟨(.ofNat (nat_lit 18118331406)),(.ofNat (nat_lit 18118331727)),true⟩,
      ⟨(.ofNat (nat_lit 5633648015)),(.ofNat (nat_lit 5633648336)),true⟩,
      ⟨(.ofNat (nat_lit 1384133314)),(.ofNat (nat_lit 1384133635)),true⟩,
      ⟨(.ofNat (nat_lit 1896868131)),(.ofNat (nat_lit 1896868452)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 155979742353)),(.ofNat (nat_lit 155979742808)),true⟩,
      ⟨(.ofNat (nat_lit 46302100258)),(.ofNat (nat_lit 46302100617)),true⟩,
      ⟨(.ofNat (nat_lit 10838509974)),(.ofNat (nat_lit 10838510303)),true⟩,
      ⟨(.ofNat (nat_lit 14659573592)),(.ofNat (nat_lit 14659573924)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 299463354017459419)),(.ofNat (nat_lit 299463354017459442)),true⟩⟩

def thin : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 380001694)),(.ofNat (nat_lit 380002015)),true⟩,
      ⟨(.ofNat (nat_lit 954787498)),(.ofNat (nat_lit 954787819)),true⟩,
      ⟨(.ofNat (nat_lit 3117609327617)),(.ofNat (nat_lit 3117609327938)),true⟩,
      ⟨(.ofNat (nat_lit 1109575728069)),(.ofNat (nat_lit 1109575728390)),true⟩,
      ⟨(.ofNat (nat_lit 243413553313)),(.ofNat (nat_lit 243413553634)),true⟩,
      ⟨(.ofNat (nat_lit 412311662937)),(.ofNat (nat_lit 412311663258)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 26476626075063)),(.ofNat (nat_lit 26476626075063)),true⟩,
      ⟨(.ofNat (nat_lit 9561442642230)),(.ofNat (nat_lit 9561442649639)),true⟩,
      ⟨(.ofNat (nat_lit 2110102873449)),(.ofNat (nat_lit 2110102875560)),true⟩,
      ⟨(.ofNat (nat_lit 3547950179374)),(.ofNat (nat_lit 3547950182509)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4123903)),(.ofNat (nat_lit 4124224)),true⟩,
      ⟨(.ofNat (nat_lit 10331812)),(.ofNat (nat_lit 10332133)),true⟩,
      ⟨(.ofNat (nat_lit 18118331406)),(.ofNat (nat_lit 18118331727)),true⟩,
      ⟨(.ofNat (nat_lit 5633648015)),(.ofNat (nat_lit 5633648336)),true⟩,
      ⟨(.ofNat (nat_lit 1384133314)),(.ofNat (nat_lit 1384133635)),true⟩,
      ⟨(.ofNat (nat_lit 1896868131)),(.ofNat (nat_lit 1896868452)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 155979742353)),(.ofNat (nat_lit 155979742808)),true⟩,
      ⟨(.ofNat (nat_lit 46302100258)),(.ofNat (nat_lit 46302100617)),true⟩,
      ⟨(.ofNat (nat_lit 10838509974)),(.ofNat (nat_lit 10838510303)),true⟩,
      ⟨(.ofNat (nat_lit 14659573592)),(.ofNat (nat_lit 14659573924)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1041171983056971180)),(.ofNat (nat_lit 1041171983056971208)),true⟩⟩

def moved : Wide :=
  ⟨⟨⟨⟨(.ofNat (nat_lit 380001694)),(.ofNat (nat_lit 380002015)),true⟩,
      ⟨(.ofNat (nat_lit 954787498)),(.ofNat (nat_lit 954787819)),true⟩,
      ⟨(.ofNat (nat_lit 3117609327617)),(.ofNat (nat_lit 3117609327938)),true⟩,
      ⟨(.ofNat (nat_lit 1109575728069)),(.ofNat (nat_lit 1109575728390)),true⟩,
      ⟨(.ofNat (nat_lit 243413553313)),(.ofNat (nat_lit 243413553634)),true⟩,
      ⟨(.ofNat (nat_lit 412311662937)),(.ofNat (nat_lit 412311663258)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 26476626075063)),(.ofNat (nat_lit 26476626091920)),true⟩,
      ⟨(.ofNat (nat_lit 9561442642230)),(.ofNat (nat_lit 9561442649639)),true⟩,
      ⟨(.ofNat (nat_lit 2110102873449)),(.ofNat (nat_lit 2110102875560)),true⟩,
      ⟨(.ofNat (nat_lit 3547950179374)),(.ofNat (nat_lit 3547950182509)),true⟩⟩⟩,
   ⟨⟨⟨(.ofNat (nat_lit 4123903)),(.ofNat (nat_lit 4124224)),true⟩,
      ⟨(.ofNat (nat_lit 10331812)),(.ofNat (nat_lit 10332133)),true⟩,
      ⟨(.ofNat (nat_lit 18118331406)),(.ofNat (nat_lit 18118331727)),true⟩,
      ⟨(.ofNat (nat_lit 5633648015)),(.ofNat (nat_lit 5633648336)),true⟩,
      ⟨(.ofNat (nat_lit 1384133314)),(.ofNat (nat_lit 1384133635)),true⟩,
      ⟨(.ofNat (nat_lit 1896868131)),(.ofNat (nat_lit 1896868452)),true⟩⟩,
     ⟨⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.negSucc (nat_lit 160)),(.ofNat (nat_lit 161)),true⟩,
      ⟨(.ofNat (nat_lit 155979742353)),(.ofNat (nat_lit 155979742808)),true⟩,
      ⟨(.ofNat (nat_lit 46302100258)),(.ofNat (nat_lit 46302100617)),true⟩,
      ⟨(.ofNat (nat_lit 10838509974)),(.ofNat (nat_lit 10838510303)),true⟩,
      ⟨(.ofNat (nat_lit 14659573592)),(.ofNat (nat_lit 14659573924)),true⟩⟩⟩,
   ⟨(.ofNat (nat_lit 1041171983056971209)),(.ofNat (nat_lit 1041171983056971237)),true⟩⟩

/-- One rate of the label changed by `g`. -/
def other (b : Bool) (e : ℕ) (g : ℕ → ℕ) (c : Bool) (i d : ℕ) : ℕ :=
  cond (Nat.beq i 29901 && (Nat.beq d e && (cond b c (!c)))) (g (ratePos c i d)) (ratePos c i d)

/-- The rates of depths 0 and 1 exchanged. -/
def swapped (c : Bool) (i d : ℕ) : ℕ := ratePos c i (cond (Nat.beq d 0) 1 (cond (Nat.beq d 1) 0 d))

/-- One constant of the line with its flag set. -/
def flagged : Env := {env with l := {env.l with x := {env.l.x with b := 1}}}
/-- One depth of the empty label missing. -/
def fourDepths : Env := {env with nils := env.nils.take 4}

/-! The unchanged label. -/
example : chunkAt [(nat_lit 29901)] one = true := by decide +kernel

/-! Places 29901 and 29902. -/
example : chunkAt [(nat_lit 29901),(nat_lit 29902)] two = true := by decide +kernel

/-! One masked rate one tick higher. -/
example : placesOk env label (other true 0 Nat.succ) (pointer 2) [(nat_lit 29901)] one = false := by decide +kernel

/-! The mass cell moved by its width and one unit. -/
example : chunkAt [(nat_lit 29901)] moved = false := by decide +kernel

/-! Cells computed without the promoted row at depth 0. -/
example : chunkAt [(nat_lit 29901)] less = false := by decide +kernel

/-! One label left out. -/
example : chunkAt [(nat_lit 29901)] two = false := by decide +kernel

/-! One label twice. -/
example : chunkAt [(nat_lit 29901),(nat_lit 29901)] two = false := by decide +kernel

/-! The next label in place of this one. -/
example : chunkAt [(nat_lit 29902)] one = false := by decide +kernel

/-! The rates of two depths exchanged. -/
example : placesOk env label swapped (pointer 2) [(nat_lit 29901)] one = false := by decide +kernel

/-! The rate of the label itself in place of the promoted one. -/
example : placesOk env label ratePos id [(nat_lit 29901)] one = false := by decide +kernel

/-! The width of one published cell set to zero. -/
example : chunkAt [(nat_lit 29901)] thin = false := by decide +kernel

/-! A masked rate of zero. -/
example : placesOk env label (other true 0 fun _ ↦ 0) (pointer 2) [(nat_lit 29901)] one = false := by decide +kernel

/-! A flag set in one constant of the line. -/
example : placesOk flagged label ratePos (pointer 2) [(nat_lit 29901)] one = false := by decide +kernel

/-! A missing depth. -/
example : placesOk fourDepths label ratePos (pointer 2) [(nat_lit 29901)] one = false := by decide +kernel

/-! The empty label. -/
example : chunkAt [(nat_lit 0)] one = false := by decide +kernel

/-! A position outside the menu. -/
example : chunkAt [(nat_lit 60000)] one = false := by decide +kernel

end

end Domino.Motif.Bind.PlaceRefuse
