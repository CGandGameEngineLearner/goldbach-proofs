import Conjectures.Bsd.ClosureDotPort03.DOT3_R504_RackRecovery
/-! Private actual balanced recovery to Cauchy convergence on source principal ideal.
Original Pack 5416238561110a63c1628cfcdbb28a846c50250e.
Actual tape-one isometry explicitly required; no RPack or full completeness assumed. NEED-PC1. -/
namespace Dot3Private
open Filter Topology
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04

theorem recoverRackCauchyLimitR505 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotTheory] [SlotAffine] (r : W.RRack P)
    [r.cat.Length] [r.cat.Ranked] {X : r.cat.Ob}
    {l : Filter r.cat.Cut} (hc : l ≤ Filter.principal (Set.Iic X.full))
    (V : SlotV → W.G.Cut)
    (hr : ∀ i, W.Reg ((r.table X).obj i) (V i))
    (hv : ∀ i, Tendsto (fun U : r.cat.Cut => W.η.cut ((r.pt i).cut U))
      l (𝓝 (V i)))
    (hs : W.Balanced (r.table X) (fun i => W.sat ((r.table X).obj i) (V i)))
    (hiso : ∀ U T : r.cat.Cut, U ≤ X.full → T ≤ X.full →
      dist (W.η.cut ((r.pt (.tape 1)).cut U))
        (W.η.cut ((r.pt (.tape 1)).cut T)) = dist U T) :
    ∃ T : r.cat.Cut, T ≤ X.full ∧ l ≤ 𝓝 T := by
  obtain ⟨T,hT,hrec⟩ := rackExistsBalancedCutR504 r hs
  have hproj (i : SlotV) : W.η.cut ((r.pt i).cut T) = V i := by
    rw [hrec i]
    exact (ClosureP02DomChargeSpecAux.sat_spec (hr i)).2
  have hlim : Tendsto (fun U : r.cat.Cut => W.η.cut ((r.pt (.tape 1)).cut U))
      l (𝓝 (W.η.cut ((r.pt (.tape 1)).cut T))) := by
    rw [hproj]
    exact hv (.tape 1)
  have ev : ∀ᶠ U in l, U ≤ X.full := le_principal_iff.mp hc
  have hTlim : Tendsto id l (𝓝 T) :=
    tendsto_iff_dist_tendsto_zero.mpr
      ((tendsto_iff_dist_tendsto_zero.mp hlim).congr'
        (ev.mono fun U hU => hiso U T hU hT))
  exact ⟨T,hT,tendsto_id'.mp hTlim⟩
end Dot3Private
