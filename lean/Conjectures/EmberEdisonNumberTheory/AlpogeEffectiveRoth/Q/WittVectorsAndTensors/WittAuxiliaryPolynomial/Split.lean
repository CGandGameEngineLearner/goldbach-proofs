module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace DvdNotUnitWellFoundedDvdNotUnitTheory

theorem weightedTotalDegreeEqZero (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 :=
  Nat.le_zero.1 ((polynomialConditionIffWeighted 0 _).1 (by simpa using (PolynomialCondition.C (w := w) 0 (1 : k))))

theorem weightedTotalDegreeIdentity_2 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero =>
    rw [pow_zero, zero_mul, weightedTotalDegreeEqZero]
  | succ n ih => rw [pow_succ, weightedTotalDegreeIdentity (pow_ne_zero _ hF) hF, ih]; ring

theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | _ P ih =>
  by_cases hallImpl : ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P → 2 * a < s
  · exact ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, dvd_refl _, by simp only [weightedTotalDegreeEqZero]; omega, hallImpl⟩
  push Not at hallImpl
  obtain ⟨F, a, hF, ⟨Q, hQ⟩, ha⟩ := hallImpl
  have ha1Impl : a ≠ 0 := by omega
  have hPowNePowNeZero_15 : F ^ a ≠ 0 := pow_ne_zero _ hF.ne_zero
  have hAevalGtElim : Q ≠ 0 := by
    rintro rfl; rw [mul_zero] at hQ; exact hP hQ
  have hlt : DvdNotUnit Q P :=
    ⟨hAevalGtElim, F ^ a, fun hu => hF.not_isUnit ((isUnit_pow_iff ha1Impl).1 hu), by rw [hQ, mul_comm]⟩
  obtain ⟨H', U', P₁, r', hHImpl, hQe, hU', hdegImpl, hrestImpl⟩ := ih Q hlt hAevalGtElim
  have hCoeffIdentity_13 : U' ≠ 0 := left_ne_zero_of_mul (hQe ▸ hAevalGtElim)
  refine ⟨F * H', F ^ a * U', P₁, a + r', mul_ne_zero hF.ne_zero hHImpl, by rw [hQ, hQe, mul_assoc],
    ?_, ?_, hrestImpl⟩
  · rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ (by omega)) (hU'.trans (pow_dvd_pow _ (by omega)))
  · rw [weightedTotalDegreeIdentity hF.ne_zero hHImpl, weightedTotalDegreeIdentity hPowNePowNeZero_15 hCoeffIdentity_13, weightedTotalDegreeIdentity_2 w hF.ne_zero]
    have h1 := Nat.mul_le_mul_right (weightedTotalDegree w F) ha
    nlinarith

end DvdNotUnitWellFoundedDvdNotUnitTheory

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : PolynomialCondition w N P) (hs : 0 < s)
    (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ PolynomialCondition w (2 * M) H ∧ P = U * P₁ ∧
      U ∣ H ^ r ∧ ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, hdegImpl, hrestImpl⟩ := DvdNotUnitWellFoundedDvdNotUnitTheory.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, hrestImpl⟩
  have hU0Impl : U ≠ 0 := left_ne_zero_of_mul (hPe ▸ hP)
  have hP1 : P₁ ≠ 0 := right_ne_zero_of_mul (hPe ▸ hP)
  rw [polynomialConditionIffWeighted] at hN ⊢
  rw [hPe, weightedTotalDegreeIdentity hU0Impl hP1] at hN
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs

end WittVectorDegrees
