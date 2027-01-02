import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattTrace
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack55
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.Base
import Conjectures.Goldbach.FrontierKloostermanModulatedSevenOver32.DiagModuli

noncomputable section

namespace WattDS

open Finset Erdos287.BesselOrder Erdos287.BesselTransform Erdos287.KuznetsovRadial
open Erdos287.MaassPoincare
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

private lemma ordinary_eq_diagonal {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {Y : ℝ} (hY : 0 < Y) (g : LogTest Y) :
    ordinaryPhysicalGeometricSum (n := (n : ℤ)) (m := (n : ℤ)) N
      (by exact_mod_cast hn.ne') (by exact_mod_cast hn.ne')
      (div_pos (Real.exp_pos (-10)) hY) g.physical =
    geom 1 N 1 g.physical n n := by
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have hl := div_pos (Real.exp_pos (-10)) hY
  simp only [ordinaryPhysicalGeometricSum, ordinaryPhysicalArgument, Int.natAbs_natCast]
  refine finite_diagonal_eq hN n _ g.physical ?_
  intro q hq
  by_contra hne
  apply hq
  apply (mem_ordinaryPhysicalModuli_iff hn0 hn0 hl q).mpr
  simpa only [ordinaryPhysicalArgument, Int.natAbs_natCast] using
    (Erdos287.SpectralProbe.logTest_physical_support g hY hne).1

private def diagonalProfile (u : ℝ) : ℂ := logDensity u

private lemma diagonalProfile_smooth : ContDiff ℝ ∞ diagonalProfile :=
  Complex.ofRealCLM.contDiff.comp logDensity_contDiff

private lemma diagonalProfile_support : Function.support diagonalProfile ⊆ Set.Icc (-8 : ℝ) 8 := by
  intro u hu
  have ha : logDensity u ≠ 0 := by
    intro h
    exact hu (by simp [diagonalProfile, h])
  have ht := support_logDensity ha
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Translating the fixed profile by the log of the inverse scale recovers the source test. -/
private lemma diagonalProfile_physical {Y : ℝ} (hY : 1 ≤ Y) (w : ℝ) (hw : 0 < w) :
    (sourceLogTest Y hY).physical w = diagonalProfile (Real.log (w / diagonalScale Y)) := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  rw [sourceLogTest_physical, phi, ite_eq_left hw, diagonalProfile, diagonalScale,
    Real.log_div hw.ne' (by positivity : (1000 * Y : ℝ)⁻¹ ≠ 0), Real.log_inv, sub_neg_eq_add]

/-- The singleton trace at level `N` gives logarithmic growth for the diagonal source sum. -/
theorem diagonal_bound {K : ℝ} (hK : 0 < K) (hflat : WattLocal.FlatTrace K) :
    DiagonalBound := by
  intro N _ hN n hn
  obtain ⟨C, hC, hdiag⟩ := flat_diagonal hK hflat hN hn
    diagonalProfile_smooth diagonalProfile_support
  refine ⟨C, hC, fun Y hY => ?_⟩
  rw [ordinary_eq_diagonal hN hn (zero_lt_one.trans_le hY) (sourceLogTest Y hY)]
  rw [r7_geom_pos (r := 1) zero_lt_one N 1 hn hn (diagonalProfile_physical hY)]
  exact hdiag Y hY

end WattDS
