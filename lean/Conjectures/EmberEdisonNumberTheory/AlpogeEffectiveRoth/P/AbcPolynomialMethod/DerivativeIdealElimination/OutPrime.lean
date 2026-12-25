import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionMonicCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def mvPolynomialElimInr_9 (q : Ideal (idealMvPowerSeries K (depInProof r n))) :
    idealMvPowerSeries K (depInProof r n) →+* MvPolynomial (elimInr (depInProof r n)) (idealMvPowerSeries K (depInProof r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (isRelPrimeBind p (depInProof r n) K).toRingHom

private theorem supportIff_8 (q : Ideal (idealMvPowerSeries K (depInProof r n))) (F : idealMvPowerSeries K (depInProof r n)) (I : ProjectiveVarietiesCondition (depInProof r n)) :
    I ∈ (mvPolynomialElimInr_9 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def SupportCondition_2 (q : Ideal (idealMvPowerSeries K (depInProof r n))) (F : idealMvPowerSeries K (depInProof r n)) : Prop :=
  ∃ I ∈ (mvPolynomialElimInr_9 p K q F).support, ∃ a ∈ F.support, asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p

theorem outPrime_5 : ArithmeticCondition_96 := by
  intro ext p _ K _ r n q R θ hq hR hdegImpl hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : elimInr (depInProof r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * natDegreeBound p v
  have hw : ∀ a : ProjectiveVarietiesCondition (depInProof r n), asIdealEqP p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : idealMvPowerSeries K (depInProof r n), x ≠ 0 → x ∣ R → SupportCondition_2 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have hValueNonneg_47 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (supportIff_8 q _ 0).2 ?_, 0, ?_, by simp [asIdealEqP]⟩
      · have hcop : isRelPrimeBind p (depInProof r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (isRelPrimeBind p (depInProof r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih hfaImpl hdivImpl
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans hdivImpl)
      obtain ⟨a₁, ha₁, hUnivGtGood⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans hdivImpl)
      unfold ArithmeticCondition_40 at hUnivGtGood
      push Not at hUnivGtGood
      obtain ⟨I₁, hle₁, hI₁⟩ := hUnivGtGood
      rw [← supportIff_8] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', hAlgebraMapEqBy_8⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : asIdealEqP p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 hdegImpl) ha
  have hθ : asIdealEqP p 1 I ≤ θ := by
    calc asIdealEqP p 1 I ≤ asIdealEqP p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (supportIff_8 q R I).1 hI (hind I hθ)

end Arithmetic.WittCoordinateVanishing
