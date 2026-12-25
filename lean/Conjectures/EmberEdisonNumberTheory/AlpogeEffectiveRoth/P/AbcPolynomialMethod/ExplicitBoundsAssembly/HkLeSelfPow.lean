import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAtomBounds.MonomialMemSubmoduleDep

noncomputable section
namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mulMemDep_2 {S : Submodule K (idealMvPowerSeries K dep)} {γ γ' : ℝ} {x y : idealMvPowerSeries K dep}
    (hx : x ∈ S * submoduleDep p dep K 1 γ) (hy : y ∈ submoduleDep p dep K 1 γ') :
    x * y ∈ S * submoduleDep p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (mulMemDep hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem depBound_9 {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K 1 γ ≤ submoduleDep p dep K 1 γ' :=
  fun _ hx => SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) h hx

private theorem mulBoundInProof_120 {M N P Q : Submodule K (idealMvPowerSeries K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem hkLeSelfPow : ArithmeticConditionCondition_11 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minSize at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have hDepPos_3 : ∀ l : EncodingVar r, 1 ≤ (fun _ : EncodingVar r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : idealMvPowerSeries (PrimeFieldClosure p) (fun _ : EncodingVar r => m + 1) :=
    grpOver p _ (PrimeFieldClosure p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have coefficientNormInProof : T ∈ submoduleDep p _ (PrimeFieldClosure p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (EncodingVar r)
        (PrimeFieldClosure p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (p := p) (K := PrimeFieldClosure p) hDepPos_3 (hl.pow (2 * κ + 1)))
  have ncardInProof_5 : T ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k :=
    SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) (by exact_mod_cast
                                                    (by omega : 2 * (2 * κ + 1) ≤ k)) coefficientNormInProof
  have hLe_103 : T ∈ submoduleDep p _ (PrimeFieldClosure p) τ ((2 * κ + 1) / 2) := by
    refine depIffSupport.2 fun a ha => ?_
    have h1 := supportIdentitySumLeSumLe (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [SupportMonomialSubsetWeightTheory.mulIdentity_103] at h1
    have h2 := depIffSupport.1 coefficientNormInProof a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (q₁ q₂ : MvPolynomial (Fin 2) (PrimeFieldClosure p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = grpOver p _ (PrimeFieldClosure p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (PrimeFieldClosure p) {V} ⊔ submoduleInProof_15 p (PrimeFieldClosure p) (m + 1) k (placeCarrier p (PrimeFieldClosure p) r m) ⊔
        submoduleInProof_89 p (PrimeFieldClosure p) r m D N κ k τ 1) * submoduleDep p _ (PrimeFieldClosure p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have hTe : T = mvPolynomialInProof_118 p (PrimeFieldClosure p) r m (grpOver p _ (PrimeFieldClosure p) h) * grpOver p _ (PrimeFieldClosure p) (rename Sum.inl q₁) +
        V * grpOver p _ (PrimeFieldClosure p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => grpOver p (fun _ : EncodingVar r => m + 1) (PrimeFieldClosure p) (rename Sum.inl f)) e
      rw [hV, (hU p (PrimeFieldClosure p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : mvPolynomialInProof_118 p (PrimeFieldClosure p) r m (grpOver p _ (PrimeFieldClosure p) h) ∈
        submoduleInProof_89 p (PrimeFieldClosure p) r m D N κ k τ 1 * submoduleDep p _ (PrimeFieldClosure p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (mvPolynomialInProof_118 p (PrimeFieldClosure p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine mulBoundInProof_120 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (PrimeFieldClosure p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (PrimeFieldClosure p) r m).1 1 δ P hP
    have realInProof_85 : grpOver p _ (PrimeFieldClosure p) (rename Sum.inl q₁) ∈ submoduleDep p _ (PrimeFieldClosure p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep hDepPos_3 (hq₁.rename_isHomogeneous))
    have hGrpOverIdentity_8 : grpOver p _ (PrimeFieldClosure p) (rename Sum.inl q₂) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k :=
      SupportMonomialSubsetWeightTheory.qMemDep_2 (fun _ => le_rfl) (by exact_mod_cast
                                                      (by omega : 2 * (2 * κ + 1) -
                                                            (3 * κ + 2) ≤ k))
        (SupportMonomialSubsetWeightTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep hDepPos_3 (hq₂.rename_isHomogeneous)))
    rw [hTe]
    refine add_mem ?_ ?_
    · refine mulBoundInProof_120 le_sup_right (depBound_9 ?_) (mulMemDep_2 hA realInProof_85)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) hGrpOverIdentity_8
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨ncardInProof_5, hLe_103⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [stageMultiplicity] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : idealMvPowerSeries (PrimeFieldClosure p) fun _ : EncodingVar r => m + 1)))) ncardInProof_5
  · have hPowEqInvMulCancel : δ ≤ 2 * κ + 1 := by omega
    have hAddIdentity_120 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   SupportMonomialSubsetWeightTheory.isHomogeneousEqPow_2 h0 hh hPowEqInvMulCancel hAddIdentity_120
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [stageFactor, stageMultiplicity, abcForm])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   SupportMonomialSubsetWeightTheory.isHomogeneousEqPow_3 h0 hh hPowEqInvMulCancel hAddIdentity_120
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [stageFactor, stageMultiplicity, abcForm])

end ExplicitBounds.EffectiveInequalities.RationalAbc
