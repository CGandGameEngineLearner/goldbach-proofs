import Conjectures.Bsd.ClosureDotPort03.DOT3_R497_VertexRates
import Conjectures.Bsd.ClosureDotPort03.DOT3_R506_RackMeasured
import Conjectures.Bsd.ClosureDotPort03.DOT3_R507_RackPullLength
import Conjectures.Bsd.ClosureP15RRightNeutral
/-! Actual supplied rack degree lower law: strict sub object charge and same-generic-cut saturation monotonicity; original Pack 5416238561110a63c1628cfcdbb28a846c50250e. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC04
open Sheet.Map.Total ClosureP15RKernelBalancedAux ClosureP02DomChargeSpecAux

private theorem rackCutDegreeLowerR512 {W : Coh} [W.Here] {P : GoodSet}
    (r : W.RRack P) [r.cat.Length]
    (ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk)
    (σ : SlotV → ℝ)
    (hRate : ∀ {F : W.C.RF}, F.IsRF P → ∀ i, W.d (F.obj i) = F.ρ * σ i)
    (X : r.cat.Ob) (i : SlotV) {U : r.cat.Cut} (hu : U ≤ X.full) :
    len U * σ i ≤ W.deg ((r.table X).obj i) (W.η.cut ((r.pt i).cut U)) := by
  let A := (r.pt i).ob X
  let S := (r.pt i).cut U
  have hS : S ≤ A.full := (r.pt i).cut_le_full (all _) hu
  have hA : W.Bundle A := (r.property X).toWeakRF.toSharpRF.toPeriodRF.toBaseRF.bundle i
  have hreg : W.Reg A (W.η.cut S) :=
    ⟨⟨hA,W.η.cut_le_full (all _) hS⟩,S,hS,rfl⟩
  obtain ⟨hs,he⟩ := sat_spec hreg
  have hl : S ≤ W.sat A (W.η.cut S) := RNeutral.below_sat hreg hS le_rfl
  have hch := chargeLeOfCut W hl hs.le (le_of_eq he)
  change W.charge.eval S ≤ W.deg A (W.η.cut S) at hch
  have hi := Map.StrictSub.incl (F := r.pt i) X U (all _) (all _) hu
  have ho : (r.pt i).ob (X.sub U) = A.sub S := by
    have e := congrArg Arr.src hi
    rw [(r.pt i).src_arr, Ob.src_incl, Ob.src_incl] at e
    exact e
  change len U * σ i ≤ W.deg A (W.η.cut S)
  calc
    len U * σ i = (X.sub U).rk * σ i := by rw [rankOfSubCutR506 hu]
    _ = (r.table (X.sub U)).ρ * σ i := by rw [rackRhoFromTapeR506 r ht (X.sub U)]
    _ = W.d ((r.table (X.sub U)).obj i) := (hRate (r.property (X.sub U)) i).symm
    _ = W.d (A.sub S) := congrArg W.d ho
    _ = W.charge.eval S := W.charge.obj_sub A S hS
    _ ≤ W.deg A (W.η.cut S) := hch

theorem existsRackDegreeRatesR512 {W : Coh} [W.Here] {P : GoodSet}
    [W.KD P] [SlotAffine] (r : W.RRack P) :
    letI := rackPullLengthActualR507 r
    ∃ σ : SlotV → ℝ, (∀ w : ℝ, σ (.tape w) = 0) ∧
      (∀ (X : r.cat.Ob) (i : SlotV) (U : r.cat.Cut), U ≤ X.full →
        len U * σ i ≤ W.deg ((r.table X).obj i) (W.η.cut ((r.pt i).cut U))) := by
  letI : r.cat.Length := rackPullLengthActualR507 r
  have ht : ∀ Y : r.cat.Ob, W.r ((r.pt (.tape 1)).ob Y) = Y.rk :=
    rackPullRankActualR507 r
  obtain ⟨σ,htape,hRate⟩ := existsVertexRatesR497 (W := W) (P := P)
  exact ⟨σ,htape,fun X i U hu => rackCutDegreeLowerR512 r ht σ hRate X i hu⟩
end Dot3Private
