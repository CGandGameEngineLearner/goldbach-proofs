import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

namespace Arithmetic.ChartVanishingPolynomial

theorem finsuppIdentity_42 {σ : Type*} (s : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => s * (w v : ℤ)) a = s * Finsupp.weight w a := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

theorem addIdentity_237 (p : ℕ) {m : ℕ} (b : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    mapDomainEqDegree p b 0 + mapDomainEqDegree p b 1 = XNeZeroWeightTheory.wt p b := by
  simp only [mapDomainEqDegree, XNeZeroWeightTheory.wt, Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_add_distrib,
    ← smul_add]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rcases Fin.exists_fin_two.mp ⟨v.1.1, rfl⟩ with h | h <;> simp [h]

variable {p : ℕ} {K : Type} [Field K] {m : ℕ}

theorem finsuppBound_9 {u ω : elimInr (depInProof 2 (m + 1)) → ℤ}
    {z : Pt p (Fin 2) (idealMvPowerSeries K (depInProof 2 (m + 1)))}
    (hz : ∀ v : elimInr (depInProof 2 (m + 1)), (z v.1.1).coeff v.1.2 ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (ω v))
    (a : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ∀ b ∈ (ev K _ z (monomial a 1)).support, Finsupp.weight u b ≤ Finsupp.weight ω a := by
  refine WittVectorDegrees.mvPolynomialIffSupport.1 (WittVectorDegrees.MulCompatibleAddSubgroups.mvPolynomialEqAlgebraMap_2 _ (fun r => ?_) ω _ _ _ (fun v _ => hz v) fun b hb => ?_)
  · rw [algebraMap_eq]
    exact WittVectorDegrees.mvPolynomialMembership u r
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

theorem wittVectorMemMvPolynomial {ι : Type} {dep : ι → ℕ} (l : ι) {u : elimInr dep → ℤ} {c : ℕ → ℤ}
    (hc : 0 ≤ c 0) (hle : ∀ j (hj : j < dep l), 0 < j → u ⟨(l, j), hj⟩ ≤ c j) (j : ℕ) :
    (WittVectorDegrees.wittVector_7 p (aevalIdentity p dep K l).coeff).coeff j ∈ (WittVectorDegrees.mvPolynomialInProof_14 K u).F (c j) := by
  simp only [WittVectorDegrees.wittVector_7, aevalIdentity, WittVector.coeff_mk]
  split_ifs with hMulLeAdd hj
  · subst hMulLeAdd
    exact WittVectorDegrees.monotoneMvPolynomial u hc (WittVectorDegrees.mvPolynomialInProof_14 K u).one
  · exact WittVectorDegrees.monotoneMvPolynomial u (hle j hj (Nat.pos_of_ne_zero hMulLeAdd)) (WittVectorDegrees.mvPolynomialMembership_2 u _)
  · exact zero_mem _

end Arithmetic.ChartVanishingPolynomial
