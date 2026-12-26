module

public import Growth1324.Lower.Analytic.Turn.Center.CenterRadical

/-! # Center red values and time derivatives -/
@[expose] public section
namespace Domino.Motif.Eight.CenterJet
open Station SourceBox Spatial
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

def denom : Grid := ⟨1319904202389018090955250184187613987962946,1319904202389018090955250184187613987962961,true⟩
def vc : Grid := ⟨1515261483659202617137267796652115113774183,1515261483659202617137267796652115113774201,true⟩
def wc : Grid := ⟨1194935374469607021625815886730503237129767,1194935374469607021625815886730503237129772,true⟩
def dvc : Grid := ⟨5075021029423225362762709247629583303275564,5075021029423225362762709247629583303275760,true⟩

def dl := mc + wt 42 20000*tc*nc₂
def dupp := -(Compact.Cell.one+Xc+wt 42 20000*tc*wt 42 2490+wt 42 30000*(tc*tc)*nc)
def dbeta := Xc*tc*(wt 42 20000*lowL+tc*dl)

def red : SharedRed.Values 42 :=
  ⟨⟨1268069818697750031095011391906796573484188,1268069818697750031095011391906796573484209,true⟩,
   ⟨195539372260431941631885905734364929463336,195539372260431941631885905734364929463342,true⟩,
   ⟨2386045721431287307284104970494858439246016,2386045721431287307284104970494858439246206,true⟩,
   ⟨1792662750574769941006073867045184057174240,1792662750574769941006073867045184057174299,true⟩⟩

def site : Site 42 := ⟨sc,tc,zc,red⟩

theorem pivots : 0 < denom.lo ∧ 0 < wc.lo ∧ 0 < (wc*wc).lo := by
  decide +kernel

theorem redSteps :
    highU+root = denom ∧ wt 42 20000/denom = vc ∧ Compact.Cell.one+tc*Xc*vc = wc ∧
    vc*(dbeta*vc-dupp)/root = dvc := by
  decide +kernel

theorem redExact :
    (⟨vc/wc,tc*lowL*vc,(dvc-Xc*vc*vc)/(wc*wc),
      (lowL+tc*dl)*vc+tc*lowL*dvc⟩ : SharedRed.Values 42) = red := by
  decide +kernel

theorem redBound : SharedRed.Covers red (T Station.center) := by
  obtain ⟨hden, hv, hw, hdv⟩ := redSteps
  obtain ⟨X, m, n, n₂⟩ := coeffs
  obtain ⟨l, u₀, _⟩ := scalarBounds
  obtain ⟨two, three, _⟩ := constants
  have t := coordinates.2.1
  have a := (aTracks (x := Station.center) (p := 42) (by decide)).val
  have d := u₀.add radical.2
  rw [hden] at d
  have v₀ : Bound vc (v (T Station.center)) := by
    rw [← hv]
    exact two.div d pivots.1
  have w₀ : Bound wc (Short.w (T Station.center)) := by
    rw [← hw]
    exact oneBound.add ((t.mul X).mul v₀)
  have l' : Bound dl (Short.dL (T Station.center)) := m.add ((two.mul t).mul n₂)
  have u' : Bound dupp (Short.dU (T Station.center)) :=
    (((oneBound.add X).add ((two.mul t).mul a)).add ((three.mul (t.mul t)).mul n)).neg
  have b' : Bound dbeta (Short.dBeta (T Station.center)) :=
    (X.mul t).mul ((two.mul l).add (t.mul l'))
  have v' : Bound dvc (Short.dv (T Station.center)) := by
    rw [← hdv]
    exact (v₀.mul ((b'.mul v₀).sub u')).div radical.2 rootExact.2
  rw [← redExact]
  exact ⟨v₀.div w₀ pivots.2.1, (t.mul l).mul v₀,
    (v'.sub ((X.mul v₀).mul v₀)).div (w₀.mul w₀) pivots.2.2,
    ((l.add (t.mul l')).mul v₀).add ((t.mul l).mul v')⟩

theorem fits : Fits site Station.center := by
  exact ⟨by decide, region, coordinates.1, coordinates.2.1, coordinates.2.2, redBound⟩

theorem redControls :
    (delta.radical (-root.hi) (-root.lo)).ok = false ∧
    (delta.radical (root.lo+1) root.hi).ok = false ∧
    (delta.radical root.lo (root.hi-1)).ok = false ∧
    (vc/({wc with lo := 0} : Grid)).ok = false ∧
    (dvc+Xc*vc*vc)/(wc*wc) ≠ red.du := by
  decide +kernel

end Domino.Motif.Eight.CenterJet
