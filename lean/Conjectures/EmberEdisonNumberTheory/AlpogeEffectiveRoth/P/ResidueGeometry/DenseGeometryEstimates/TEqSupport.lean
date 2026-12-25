import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.EqvEqv

open scoped NNReal
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_2

theorem onePointLeCard {K : Type} [Field K] {W : GaussianGeometry K} {u v : W.M.F} {d : ℝ}
    (h : radius v ^ 2 - d * radius v ≤ conePairing v u) : dist u v ^ 2 ≤ radius u ^ 2 - radius v ^ 2 + 2 * d * radius v := by
  rw [conePairing, dist_comm] at h
  linarith

end PrimeNeZeroCondition_2

open PrimeNeZeroCondition_2 in
theorem tEqSupport : PrimeNeZeroCondition_2 := by
  intro p _ _ W _ j l d η η' ν D L L' y h h' hw hw' hy hlo hupImpl hν E hE
  set a := radius (L.G j E)
  set b := radius (L'.G j E)
  have ha : a ^ 2 = j * windowMass η := (L.good j).powEqFinrank h hE
  have hb : b ^ 2 = j * windowMass η' := (L'.good j).powEqFinrank h' hE
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0Impl : 0 ≤ b := dist_nonneg
  have ha1Impl : a ≤ 1 := by nlinarith
  have hb1 : b ≤ 1 := by nlinarith
  have hl : (0 : ℝ) ≤ l := l.2
  have hn := polynomialIffBound hy (LevelLift.eqvSmulGt (L.good j).isCenteredEquivariant l) hupImpl hE
  rw [valuationIdentity_3] at hn
  have hp0 : radius (polynomialIff (y E)) ≤ ν := hν E hE
  have hn0Impl : 0 ≤ radius (y E) := dist_nonneg
  have hp1 : 0 ≤ radius (polynomialIff (y E)) := dist_nonneg
  have hip := powLeMatrix (LevelLift.eqvSmulGt (L'.good j).isCenteredEquivariant l) (((L'.good j).succHG h').smul l) hE.1
    (f := id) hE (hy.aevalEqU hE) (iffHEIndepIff.1 hlo E hE)
  have hd : dist (y E) (l • L'.G j E) ^ 2 ≤ radius (y E) ^ 2 - (l * b) ^ 2 + 2 * d * (l * b) := by
    simpa only [Function.id_comp, valuationIdentity_3] using onePointLeCard hip
  obtain ⟨E', hEImpl, ind⟩ := isRatLeSqrt (ZMod (p ^ j)) hE.1
  have hd0Impl : 0 ≤ d := dist_nonneg.trans (hlo E' E (indepIff.2 ⟨hEImpl, hE, ind⟩))
  have hsq : radius (y E) ^ 2 ≤ (l * a + ν + d) ^ 2 := pow_le_pow_left₀ hn0Impl (by linarith) 2
  have k1Impl : 0 ≤ l * (d + ν) * (1 - a) := mul_nonneg (mul_nonneg hl (by linarith)) (by linarith)
  have k2Impl : 0 ≤ l * d * (1 - b) := mul_nonneg (mul_nonneg hl hd0Impl) (by linarith)
  have k3 : 0 ≤ l * ν := mul_nonneg hl (by linarith)
  rw [mul_sub, ← ha, ← hb]
  nlinarith

end Arithmetic.E.DenseGeometryEstimates
