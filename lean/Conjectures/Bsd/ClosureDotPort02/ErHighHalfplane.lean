import Conjectures.Bsd.ClosureErCoreContinuedScores
import Conjectures.Bsd.ClosureHwExistsEnvGeneral
import Conjectures.Bsd.ClosureEcExistence

/-
SPDX-License-Identifier: Apache-2.0
Internal high-half-plane Euler product proof.
Uses the actual cofinite good-factor environment and the verified
EulerAnglesProd logarithmic product. No short or wide cell test is needed.
-/

noncomputable section

open Set Filter

namespace DotTwoBSDPrivateErHigh

open ContinuedScoresLocal

theorem high_halfplane_nonzero
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic)
    (L : ℂ → ℂ)
    (hEuler : ∀ s : ℂ, 3/2 < s.re → HasProd (factor E s) (L s)) :
    ∀ s : ℂ, 3/2 < s.re → L s ≠ 0 := by
  classical
  letI : E.IsElliptic := hE
  obtain ⟨e,he,hgood⟩ :=
    Conjectures.Bsd.ClosureHwExistsEnvGeneral
      Conjectures.Bsd.ClosureEcExistence E 0 (by simp)
  let S : Set Nat.Primes :=
    {p | Conjectures.Bsd.SeedTests.HW.Nice E p (e.angle p)}
  have hS : Sᶜ.Finite := by
    change ∀ᶠ p : Nat.Primes in Filter.cofinite, p ∈ S
    filter_upwards [hgood] with p hp
    exact hp.1
  have hNice : ∀ p ∈ S, Conjectures.Bsd.SeedTests.HW.Nice E p (e.angle p) :=
    fun p hp => hp
  intro s hs
  have hz : 1/2 < (s-1).re := by
    simp only [Complex.sub_re,Complex.one_re]
    linarith
  have hProd := Conjectures.Bsd.ClosureErEulerAnglesProd
    E S (fun p => e.angle p) hNice hS (s-1) hz
  have hshift : 1 + (s-1) = s := by ring
  rw [hshift] at hProd
  have heq := (hEuler s hs).unique hProd
  rw [heq]
  have hOne : 1 ≤ s.re := by linarith
  exact mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun p _ =>
      (ContinuedScoresLocal.localFactor_reg E p hOne).2)
    (Complex.exp_ne_zero _)

end DotTwoBSDPrivateErHigh
