import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.ArithmeticCondition

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic.WittCoordinateVanishing

variable {σ φ K : Type} [Field K] {w : σ → ℕ} {u : φ → ℕ}

private lemma coeffEqAdd_3 {c d : Polynomial (MvPolynomial σ K)} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ ((c * d).coeff i).support) :
    ∃ j k, ∃ m₁ ∈ (c.coeff j).support, ∃ m₂ ∈ (d.coeff k).support, m = m₁ + m₂ := by
  classical
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  exact ⟨x.1, x.2, m₁, hm₁, m₂, hm₂, rfl⟩

private lemma coeffMemUnion {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : CoeffSupportCondition_3 w u F y) (hF' : CoeffSupportCondition_3 w u F' y) : CoeffSupportCondition_3 w u (F + F') y := by
  classical
  intro β i m hm
  have haddImpl : ((F + F').coeff β).coeff i = (F.coeff β).coeff i + (F'.coeff β).coeff i := by simp
  rw [haddImpl] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hm | hm
  exacts [hF β i m hm, hF' β i m hm]

private lemma coeffNegPolynomial {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}
    (hF : CoeffSupportCondition_3 w u F y) : CoeffSupportCondition_3 w u (-F) y := by
  intro β i m hm
  rw [coeff_neg, Polynomial.coeff_neg, support_neg] at hm
  exact hF β i m hm

private lemma monomialInProof_7 {β : φ →₀ ℕ} {c : Polynomial (MvPolynomial σ K)} {y : ℕ}
    (hc : ∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) :
    CoeffSupportCondition_3 w u (monomial β c) y := by
  classical
  intro γ i m hm
  rw [coeff_monomial] at hm
  split_ifs at hm with h
  · exact h ▸ hc i m hm
  · simp at hm

private def SupportIdealCondition (w : σ → ℕ) (u a : φ → ℕ) (G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (y : ℕ) (F : MvPolynomial φ (Polynomial (MvPolynomial σ K))) : Prop :=
  ∃ R, (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G) ∧ CoeffSupportCondition_3 w u R y

variable {a : φ → ℕ} {G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K))} {y : ℕ}

private lemma arithmeticInProof_242 : SupportIdealCondition w u a G y 0 :=
  ⟨0, by simp, by simp, fun β i m hm => by simp at hm⟩

private lemma SupportIdealCondition.add {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : SupportIdealCondition w u a G y F) (hF' : SupportIdealCondition w u a G y F') : SupportIdealCondition w u a G y (F + F') := by
  classical
  obtain ⟨R, hR, hSubMemIdeal, natAddInProof_5⟩ := hF
  obtain ⟨R', hR', hIsIntegralEqBy_17, hToExtEqBy_2⟩ := hF'
  refine ⟨R + R', fun β hβ => ?_, ?_, coeffMemUnion natAddInProof_5 hToExtEqBy_2⟩
  · rcases Finset.mem_union.mp (MvPolynomial.support_add hβ) with hβ | hβ
    exacts [hR β hβ, hR' β hβ]
  · rw [add_sub_add_comm]
    exact add_mem hSubMemIdeal hIsIntegralEqBy_17

private lemma SupportIdealCondition.existsCharZeroIsAlgClosed {F : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF : SupportIdealCondition w u a G y F) : SupportIdealCondition w u a G y (-F) := by
  obtain ⟨R, hR, hSubMemIdeal, natAddInProof_5⟩ := hF
  refine ⟨-R, fun β hβ => hR β (by rwa [support_neg] at hβ), ?_, coeffNegPolynomial natAddInProof_5⟩
  rw [neg_sub_neg, ← neg_sub]
  exact neg_mem hSubMemIdeal

private lemma SupportIdealCondition.hFSubAddSubCancel {F F' : MvPolynomial φ (Polynomial (MvPolynomial σ K))}
    (hF' : SupportIdealCondition w u a G y F') (h : F - F' ∈ Ideal.span (Set.range G)) : SupportIdealCondition w u a G y F := by
  obtain ⟨R, hR, hSubMemIdeal, natAddInProof_5⟩ := hF'
  refine ⟨R, hR, ?_, natAddInProof_5⟩
  rw [← sub_add_sub_cancel F F' R]
  exact add_mem h hSubMemIdeal

private lemma sumMembership_53 {ι : Type} (s : Finset ι) (F : ι → MvPolynomial φ (Polynomial (MvPolynomial σ K)))
    (hF : ∀ i ∈ s, SupportIdealCondition w u a G y (F i)) : SupportIdealCondition w u a G y (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => SupportIdealCondition.add) arithmeticInProof_242 hF

private lemma polynomialMvPolynomial_49 {g : ℕ} (hG : SupportWeightCondition u a g G) (hFInProof : ∀ v, CoeffSupportCondition_3 w u (G v) g)
    (n : ℕ) : ∀ (β : φ →₀ ℕ) (c : Polynomial (MvPolynomial σ K)), weight u β = n →
      (∀ i, ∀ m ∈ (c.coeff i).support, weight w m + weight u β ≤ y) → SupportIdealCondition w u a G y (monomial β c) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro β c hPowBound_87 hc
  by_cases prodMulDistribHprod : ∀ v, β v < a v
  · refine ⟨monomial β c, fun γ hγ => ?_, by simp, monomialInProof_7 hc⟩
    rw [Finset.mem_singleton.mp (support_monomial_subset hγ)]
    exact prodMulDistribHprod
  push Not at prodMulDistribHprod
  obtain ⟨v, hvImpl⟩ := prodMulDistribHprod
  obtain ⟨hav, hlowImpl⟩ := hG.2 v
  set β' := β - Finsupp.single v (a v)
  have hβ : β = β' + Finsupp.single v (a v) := (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hvImpl)).symm
  have hValuationIdentity_13 : weight u β = weight u β' + g := by
    rw [hβ, map_add, weight_single, smul_eq_mul, hav]
  set H := G v - X v ^ a v
  have hsplit : monomial β c = monomial β' c * G v - ∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ) := by
    simp_rw [← monomial_mul_monomial, ← Finset.mul_sum, ← as_sum, H, mul_sub, X_pow_eq_monomial, monomial_mul_monomial, mul_one,
      ← hβ, sub_sub_cancel]
  have hsum : SupportIdealCondition w u a G y (∑ γ ∈ H.support, monomial (β' + γ) (c * H.coeff γ)) := by
    refine sumMembership_53 _ _ fun γ hγ => ?_
    have hCardLeG_3 := hlowImpl γ hγ
    have hNeInProof : Finsupp.single v (a v) ≠ γ := by
      rintro rfl
      rw [weight_single, smul_eq_mul, hav] at hCardLeG_3
      exact lt_irrefl _ hCardLeG_3
    have hCoeffIdentity_16 : H.coeff γ = (G v).coeff γ := by
      simp [H, coeff_X_pow, hNeInProof]
    refine ih _ ?_ _ _ rfl fun i m hm => ?_
    · rw [← hPowBound_87, map_add, hValuationIdentity_13]
      omega
    obtain ⟨j, k, m₁, hm₁, m₂, hm₂, rfl⟩ := coeffEqAdd_3 hm
    have h₁ := hc j m₁ hm₁
    have h₂ := hFInProof v γ k m₂ (hCoeffIdentity_16 ▸ hm₂)
    rw [map_add, map_add]
    omega
  rw [hsplit]
  refine hsum.existsCharZeroIsAlgClosed.hFSubAddSubCancel ?_
  rw [sub_neg_eq_add, sub_add_cancel]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)

theorem asSumSumMembership : MvPolynomialPolynomialCondition_4 := by
  intro σ φ K _ _ w u a g y G F hG hFInProof hF
  classical
  rw [as_sum F]
  exact sumMembership_53 _ _ fun β _ => polynomialMvPolynomial_49 hG hFInProof _ β _ rfl fun i m hm => hF β i m hm

end Arithmetic.WittCoordinateVanishing
