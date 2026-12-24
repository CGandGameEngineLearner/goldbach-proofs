import Conjectures.Bsd.ClosureDotPort03.DOT3_R511_RackIdealCauchy
import Conjectures.Bsd.ClosureDotPort03.DOT3_R512_RackDegreeRates
/-! Actual rate receiver discharges the three degree hypotheses of R511. Real supplied RRack and Ranked for the constructed length remain; no RPack. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04

theorem rackIdealCauchyWithRatesR512 {W : Coh} [W.Here] [W.Metric] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine] (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    ∀ [r.cat.Ranked] (X : r.cat.Ob) {l : Filter r.cat.Cut},
      Cauchy l → l ≤ Filter.principal (Set.Iic X.full) →
      ∃ T : r.cat.Cut, T ≤ X.full ∧ l ≤ 𝓝 T := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  intro inst X l cf hc
  letI : r.cat.Ranked := inst
  obtain ⟨σ,hσ,hd⟩ := existsRackDegreeRatesR512 r
  exact rackIdealCauchyLimitR511 r X cf hc σ hσ (hd X)
end Dot3Private
