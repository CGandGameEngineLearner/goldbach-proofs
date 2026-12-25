import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AuxiliaryBinaryForms.Chart

open MvPolynomial
namespace Arithmetic.ChartVanishingPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

private theorem pMemSubmodule_11 {P : idealMvPowerSeries K (depInProof 2 (m + 1))} {v : Fin 3} {e : ℕ} {g g' : ℝ}
    (hP : P ∈ submoduleInProof_122 p K m v e g) (hg : g' ≤ g) : P ∈ submoduleInProof_122 p K m v e g' :=
  submoduleIffSig.2 fun I => (mem_restrictSupport_iff _).2 fun _ ha =>
    (sub_le_sub_right hg _).trans ((mem_restrictSupport_iff _).1 (submoduleIffSig.1 hP I) ha)

private theorem pMemSubmodule_9 (P : idealMvPowerSeries K (depInProof 2 (m + 1))) {v : Fin 3} {e : ℕ} {g : ℝ}
    (hg : g ≤ 0) : P ∈ submoduleInProof_122 p K m v e g :=
  submoduleIffSig.2 fun I => (mem_restrictSupport_iff _).2 fun _ _ =>
    (sub_nonpos.2 (hg.trans (mul_nonneg (by positivity)
      (degreeNonneg (fun _ => zero_le_one) I)))).trans (by positivity)

private theorem depMembership_15 {ω : Fin 2 → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) :
    (1 : idealMvPowerSeries K (depInProof 2 (m + 1))) ∈ submoduleDep p _ K ω γ := by
  refine depIffSupport.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simpa [asIdealEqP] using hγ

private theorem oneNeZeroIsHomogeneousOne_2 {l : ℕ} (hl : l < 3) (k : ℕ) :
    modularFormCard.IsDomainIsUnitCondition 4 l k (factorialSizeDepth l) := by
  intro p _ K _ _ _ r _ _
  refine ⟨1, 0, one_ne_zero, isHomogeneous_one _ _, Nat.zero_le _, ?_⟩
  rw [map_one]
  refine Submodule.subset_span ⟨1, pMemSubmodule.2 ⟨fun i => depMembership_15 (by positivity),
    fun v e he _ => pMemSubmodule_9 _ ?_⟩, 1, depMembership_15 (by simp), (mul_one 1).symm⟩
  have hl' : (l : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hl
  have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
  push_cast
  nlinarith

theorem monicConditionInl : FactorialConditionMonicCondition_3 := by
  intro logBound aux elim l
  by_cases hl : l < 3
  · exact oneNeZeroIsHomogeneousOne_2 hl _
  obtain ⟨h, rfl⟩ : ∃ h, l = h + 3 := ⟨l - 3, by omega⟩
  have primeCondition_24 : sizeDepthFactorial (h + 3) = 2 ^ h := by simp [sizeDepthFactorial]
  intro p _ K _ _ _ r hr hκ
  unfold factorialSizeDepth at hκ
  rw [primeCondition_24] at hκ ⊢
  generalize ht : 2 * (2 ^ h + 1) ^ 2 = t
  have hpowImpl : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hAuxInProof : 5 ≤ t := by rw [← ht]; nlinarith
  have hAddLeFoldl := logBound h t hAuxInProof
  have evalEqNatDegree : (0 : ℝ) < 4 * t / Real.log 2 := by
    have : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
    exact div_pos (by positivity) (Real.log_pos one_lt_two)
  obtain ⟨P, hP0, hPN, hPdeg, hPinfEqMax⟩ := aux p K (2 ^ h) _ _ _ _ evalEqNatDegree hpowImpl (by omega) hAddLeFoldl
  have hN : 8 * t * (h + 3) + 17 * t = sizeDepth (h + 3) := by
    rw [sizeDepth, primeCondition_24, ← ht]; ring
  rw [hN] at hPN
  obtain ⟨f, δ, rEqZero, hf, hδ, hideal_2⟩ := elim p K 2 (2 ^ h) (sizeDepth (h + 3)) P _
    (Nat.succ_le_of_lt (by unfold sizeDepth; positivity)) hκ hP0 hPN le_rfl
  refine ⟨f, δ, rEqZero, hf, hδ, Submodule.span_mono ?_
    (rMemSubmodule hPN (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos _) hf) hideal_2)⟩
  rintro _ ⟨I, memRestrictSupportIff_2, A, hA, rfl⟩
  refine ⟨_, pMemSubmodule.2 ⟨fun j => ?_, fun v e he torsionPoints_2 => ?_⟩, A, hA, rfl⟩
  ·
    have valuationSubringInProof_116 := depMembership I (hPdeg j)
    have hI0 : 0 ≤ asIdealEqP p (valuationLtOne_2 {j}) I :=
      degreeNonneg (fun l => by unfold valuationLtOne_2; split_ifs <;> norm_num) I
    refine depIffSupport.2 fun a ha => (depIffSupport.1 valuationSubringInProof_116 a ha).trans ?_
    have hsub : ((8 * t * (h + 3) + 17 * t : ℕ) : ℝ) - ((4 * t * (h + 3) : ℕ) : ℝ) - (t : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * (((h + 3 : ℕ) : ℝ) + ((4 : ℕ) : ℝ)) := by
      subst ht; push_cast; ring
    linarith
  · have hp : ¬ p ∣ e := Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)
    refine pMemSubmodule_11 (submoduleMembership_31 (hPinfEqMax v e hp) I) ?_
    have hD : ((4 * t * (h + 3) : ℕ) : ℝ) =
        ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) * ((h + 3 : ℕ) : ℝ) := by
      subst ht; push_cast; ring
    have hderivPowAt : ((8 * (2 ^ h + 1) ^ 2 : ℕ) : ℝ) = 8 * (((2 ^ h : ℕ) : ℝ) + 1) ^ 2 := by
      push_cast; ring
    have hx : (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ) := by exact_mod_cast hpowImpl
    have hI0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
    have hByIdentity_12 : asIdealEqP p 1 I ≤ 4 * ((2 ^ h : ℕ) : ℝ) + 3 := by
      push_cast at memRestrictSupportIff_2 ⊢
      linarith
    have heImpl : (1 : ℝ) ≤ e := by exact_mod_cast he
    rw [hD, hderivPowAt, Nat.cast_ofNat]
    set x : ℝ := ((2 ^ h : ℕ) : ℝ)
    have hPowLeJ_5 : ((e : ℝ) + x + 1) * asIdealEqP p 1 I ≤ ((e : ℝ) * (x + 2)) * (4 * (x + 1)) :=
      mul_le_mul (by nlinarith) (by linarith) hI0 (by positivity)
    have hrestImpl : 0 ≤ (e : ℝ) * ((x + 1) * (7 * x + 6)) := by positivity
    linarith

end Arithmetic.ChartVanishingPolynomial
