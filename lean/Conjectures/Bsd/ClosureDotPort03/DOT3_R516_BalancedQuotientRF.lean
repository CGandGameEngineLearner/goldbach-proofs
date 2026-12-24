import Conjectures.Bsd.ClosureP15RBalancedSub
/-! Actual balanced quotient IsRF, symmetric finish of accepted fcc8bf84b6a257b1238f8aec250fe8728b39375d for genuine BSub.Q. Needed for wide diagram cokernel; not full RRack. NEED-PC1. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Sheet.Map.Total RNeutral ClosureP15RKernelBalancedAux
open MeasureTheory Filter Topology BStage
open BSub

theorem balancedQuotientIsRFR516 {W : Coh} [W.Here] {P : GoodSet}
    [SlotTheory] [SlotAffine] [W.KD P]
    {F : W.C.RF} {U : SlotV → W.C.Cut}
    (f : F.IsRF P) (h : W.Balanced F U) : (BSub.Q F U).IsRF P := by
  obtain ⟨l,r⟩ := BSub.weak f h
  refine ⟨r,fun B => ?_⟩
  by_cases z : F.ρ = 0
  · have e := BSub.rSplit h
    rw [z,eq_comm,add_eq_zero_iff_of_nonneg (BSub.nonnegR _) (BSub.nonnegR _)] at e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop B.mass] with w hw
    have k := BSub.defectPos r B w hw
    have a := r.toRFLaws.valid.eval B w
    have b : W.Bundle ((BSub.Q F U).eval B w).tgt := by
      rw [a.tgt]
      exact r.bundle_S B w
    have nn := chargeNonpos W (r.tape.neutral w)
      (show ((BSub.Q F U).eval B w).ker ≤ ((BSub.Q F U).T w).full by
        rw [← a.src]
        exact Arr.ker_le_full _)
    refine le_antisymm k ?_
    rw [Table.defect,BSub.slot_zero r.toSharpRF e.2,zero_add,Table.evalKer,Coh.deg,
      (sat_kernel (r.tape.bundle w) b a.src).1]
    exact nn
  have sum (w : ℝ) : (F.sub U).defect B w + (BSub.Q F U).defect B w = F.defect B w := by
    have d : W.d (F.S B w) = W.d ((F.sub U).S B w) + W.d ((BSub.Q F U).S B w) :=
      BSub.splitD h (.slot B w)
    apply mul_right_cancel₀ z
    unfold Table.defect
    linear_combination Coh.deg_evalKer_prop l f.toWeakRF B w +
      Coh.deg_evalKer_prop r f.toWeakRF B w - F.ρ * d - W.deg (F.T w) (F.evalKer B w) * BSub.rSplit h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (f.full B)
    ((eventually_ge_atTop B.mass).mono (BSub.defectPos r B)) ?_
  filter_upwards [eventually_ge_atTop B.mass] with w hw
  rw [← sum w]
  exact le_add_of_nonneg_left (BSub.defectPos l B w hw)
end Dot3Private
