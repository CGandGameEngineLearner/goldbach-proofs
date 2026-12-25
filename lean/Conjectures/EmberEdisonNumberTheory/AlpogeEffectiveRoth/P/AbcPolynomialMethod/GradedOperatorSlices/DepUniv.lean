import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open MvPolynomial

namespace Arithmetic.AbcPolynomialMethod

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure)

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

private theorem powBoundInProof_1909 {n : ℕ} (hn : ∀ l, dep l ≤ n) (v : elimInr dep) :
    1 / (p : ℝ) ^ n ≤ natDegreeBound p v := by
  have hp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  have h0 : (0 : ℝ) < (p : ℝ) ^ dep v.1.1 := pow_pos (by linarith) _
  rw [natDegreeBound]
  calc 1 / (p : ℝ) ^ n ≤ 1 / (p : ℝ) ^ dep v.1.1 :=
        one_div_le_one_div_of_le h0 (pow_le_pow_right₀ hp (hn _))
    _ ≤ (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ dep v.1.1 :=
        div_le_div_of_nonneg_right (one_le_pow₀ hp) h0.le

private theorem powBoundInProof_1002 {n : ℕ} (hn : ∀ l, dep l ≤ n) {a : ProjectiveVarietiesCondition dep} (ha : a ≠ 0) :
    1 / (p : ℝ) ^ n ≤ asIdealEqP p 1 a := by
  obtain ⟨v, hvImpl⟩ : ∃ v, a v ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
  have hsum : asIdealEqP p 1 a = ∑ u ∈ a.support, (a u : ℝ) * natDegreeBound p u := by
    simp [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  have h1 : (1 : ℝ) ≤ a v := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hvImpl)
  rw [hsum]
  calc 1 / (p : ℝ) ^ n ≤ natDegreeBound p v := powBoundInProof_1909 hn v
    _ ≤ (a v : ℝ) * natDegreeBound p v := le_mul_of_one_le_left (valuePos_16 v).le h1
    _ ≤ ∑ u ∈ a.support, (a u : ℝ) * natDegreeBound p u :=
        Finset.single_le_sum (f := fun u => (a u : ℝ) * natDegreeBound p u)
          (fun u _ => mul_nonneg (Nat.cast_nonneg _) (valuePos_16 u).le) (Finsupp.mem_support_iff.2 hvImpl)

variable {K : Type} [Field K]

private theorem depMemSubmoduleDep_24 [Finite ι] (y : Pt p ι K) {Q : idealMvPowerSeries K dep} {γ : ℝ}
    (h : Q ∈ submoduleDep p dep K 1 γ) : algebraicIndependentEqZero dep K y Q ∈ submoduleDep p dep K 1 γ := by
  classical
  have := Fintype.ofFinite ι
  refine depIffSupport.2 fun a ha => le_of_forall_pos_lt_add fun ε hε => ?_
  have hQ : Q ∈ submoduleDep_6 p dep K 1 (γ + ε) :=
    depIffSupport_4.2 fun b hb => (depIffSupport.1 h b hb).trans_lt (lt_add_of_pos_right γ hε)
  exact depIffSupport_4.1 (depMembership_16 (fun _ => zero_le_one) y hQ) a ha

private theorem depEqQ_3 (y : Pt p ι K) (Q : idealMvPowerSeries K dep) : algebraicIndependentEqZero dep K y (algebraicIndependentEqZero dep K (-y) Q) = Q := by
  rw [← trdegIdentity_2, add_neg_cancel, depEqAlgHom, AlgHom.id_apply]

private theorem qMemSubmoduleDep_23 {Q : idealMvPowerSeries K dep} {θ γ : ℝ} (hθ : θ < γ)
    (h : Q ∈ submoduleDep_3 p dep K 1 γ) : Q ∈ submoduleDep_7 p dep K 1 θ :=
  depIffSupport_5.2 fun a ha => hθ.trans_le (depIffSupport_3.1 h a ha)

private theorem qMemSubmoduleDep_13 (Q : idealMvPowerSeries K dep) : Q ∈ submoduleDep_3 p dep K 1 0 :=
  depIffSupport_3.2 fun a _ => degreeNonneg (fun _ => zero_le_one) a

theorem depUniv_5 : PrimeDepCondition_35 := by
  intro p _ ι _ _ dep z F G x hF
  classical
  have honeImpl : valuationLtOne_2 (Finset.univ : Finset ι) = 1 := funext fun l => by simp [valuationLtOne_2]
  rw [honeImpl]
  generalize wittVector_2 p (intermediateFieldAlgebraicClosure p) z = y at hF ⊢
  obtain ⟨F', hF'⟩ : ∃ F', F' = algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) y F := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', G' = algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) y G := ⟨_, rfl⟩
  have hcF : constantCoeff F' = ev (intermediateFieldAlgebraicClosure p) dep y F := by
    rw [hF', constantCoeff_eq, depIdentity_14, depEqOne, Module.End.one_apply]
  generalize ev (intermediateFieldAlgebraicClosure p) dep y F = c at hF hcF
  obtain ⟨u, hu⟩ : ∃ u : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep, u = 1 - C c⁻¹ * F' := ⟨_, rfl⟩
  have hu0 : constantCoeff u = 0 := by
    rw [hu, map_sub, map_one, map_mul, constantCoeff_C, hcF, inv_mul_cancel₀ hF, sub_self]
  obtain ⟨n, hn⟩ : ∃ n, ∀ l, dep l ≤ n :=
    ⟨Finset.univ.sup dep, fun l => Finset.le_sup (Finset.mem_univ l)⟩
  obtain ⟨δ, hAddIdentity_8⟩ : ∃ δ : ℝ, δ = 1 / (p : ℝ) ^ n := ⟨_, rfl⟩
  have hδ : 0 < δ := hAddIdentity_8 ▸ one_div_pos.2 (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n)
  have hSubmoduleDepEqPowBound : u ∈ submoduleDep_3 p dep (intermediateFieldAlgebraicClosure p) 1 δ := depIffSupport_3.2 fun a ha => hAddIdentity_8 ▸ powBoundInProof_1002 hn (by
    rintro rfl
    exact (mem_support_iff.1 ha) (by rw [← constantCoeff_eq, hu0]))
  obtain ⟨k, hk⟩ := exists_nat_gt (x / δ)
  have hxk : x < k * δ := (div_lt_iff₀ hδ).1 hk
  obtain ⟨TrdegGeneralTypeCondition, mvPolynomialEval_43⟩ : ∃ TrdegGeneralTypeCondition : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep, TrdegGeneralTypeCondition = C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G' :=
    ⟨_, rfl⟩
  have hcc : C c * C c⁻¹ = (1 : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep) := by rw [← C_mul, mul_inv_cancel₀ hF, C_1]
  have hFu : F' = C c * (1 - u) := by
    rw [hu, sub_sub_cancel, ← mul_assoc, hcc, one_mul]
  have key : F' * TrdegGeneralTypeCondition = (1 - u ^ k) * G' := by
    linear_combination (C c⁻¹ * (∑ i ∈ Finset.range k, u ^ i) * G') * hFu +
      ((1 - u) * (∑ i ∈ Finset.range k, u ^ i) * G') * hcc + G' * mul_neg_geom_sum u k +
      F' * mvPolynomialEval_43
  obtain ⟨H', hLogHeight_14⟩ : ∃ H' : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep,
      H' = ∑ a ∈ TrdegGeneralTypeCondition.support.filter (fun a => asIdealEqP p 1 a ≤ x), monomial a (TrdegGeneralTypeCondition.coeff a) := ⟨_, rfl⟩
  obtain ⟨sumMemSubmodule_2, hDep_9⟩ : ∃ sumMemSubmodule_2 : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep,
      sumMemSubmodule_2 = ∑ a ∈ TrdegGeneralTypeCondition.support.filter (fun a => ¬asIdealEqP p 1 a ≤ x), monomial a (TrdegGeneralTypeCondition.coeff a) :=
    ⟨_, rfl⟩
  have hsplit : TrdegGeneralTypeCondition = H' + sumMemSubmodule_2 := by
    rw [hLogHeight_14, hDep_9, Finset.sum_filter_add_sum_filter_not]
    exact TrdegGeneralTypeCondition.as_sum
  have hHImpl : H' ∈ submoduleDep p dep (intermediateFieldAlgebraicClosure p) 1 x := hLogHeight_14 ▸ Submodule.sum_mem _ fun a ha =>
    depIffSupport.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact (Finset.mem_filter.1 ha).2
  have hrestImpl : sumMemSubmodule_2 ∈ submoduleDep_7 p dep (intermediateFieldAlgebraicClosure p) 1 x := hDep_9 ▸ Submodule.sum_mem _ fun a ha =>
    depIffSupport_5.2 fun b hb => by
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      exact not_le.1 (Finset.mem_filter.1 ha).2
  have e : G' - F' * H' = u ^ k * G' + sumMemSubmodule_2 * F' := by
    linear_combination (-1 : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep) * key + F' * hsplit
  refine ⟨algebraicIndependentEqZero dep (intermediateFieldAlgebraicClosure p) (-y) H', depMemSubmoduleDep_24 (-y) hHImpl, ?_⟩
  refine Submodule.mem_comap.2 ?_
  rw [AlgHom.toLinearMap_apply, map_sub, map_mul, depEqQ_3, ← hF', ← hG', e]
  refine Submodule.add_mem _ (qMemSubmoduleDep_23 (hxk.trans_eq (add_zero _).symm)
    (mulMemDep_4 (powMemDep_5 hSubmoduleDepEqPowBound k) (qMemSubmoduleDep_13 G'))) ?_
  simpa using mulMemDep_6 hrestImpl (qMemSubmoduleDep_13 F')

end Arithmetic.AbcPolynomialMethod
