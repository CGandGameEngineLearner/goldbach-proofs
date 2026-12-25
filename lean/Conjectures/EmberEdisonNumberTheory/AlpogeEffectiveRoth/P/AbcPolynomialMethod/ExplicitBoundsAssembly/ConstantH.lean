import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.IntegerPointAtomBounds.ConstantTuple
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AbcOverRationals.TripleLogb

noncomputable section
namespace ExplicitBounds.IntegerPointReduction
open ArithmeticProofFramework Arithmetic Arithmetic.E MvPolynomial

private theorem cardBound_51 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (ExplicitBoundsCarrier_3 ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (ExplicitBoundsCarrier_4 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ explicitBounds_17 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have pointsInProof_14 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hkkImpl : k ≤ k * k := Nat.le_mul_self k
  have hCardEqMulLeMulLeft : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [explicitBounds_17, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem maxInProof_61 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : PairwiseIsCoprimeCondition (ExplicitBoundsCarrier_3 ι φ s) (ExplicitBoundsCarrier_4 κ φ s) φ n s (explicitBounds_17 k) J₀ Q) :
    IntegerPrimeVanishingCriterion ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M hJImpl hz hρ hu hM hMJ
  obtain ⟨-, -, -, -, -, hkkImpl, hk⟩ := cardBound_222 hι hκ hφ hn hnk hs
  have hC : ConstantTuple.EvalPairwiseCondition s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans hJImpl
  have hIdealEqBy : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have hJ0Impl : (J₀ : ℝ) ≤ explicitBounds_33 k * J := by
    have h : (1 : ℝ) ≤ explicitBounds_33 k := by unfold explicitBounds_33; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans hJImpl).trans (le_mul_of_one_le_left hIdealEqBy.le h)
  obtain ⟨hτ', hplImpl, hM0Impl, lamInProof_80⟩ := evalArithmeticLe hι hκ hφ hn hnk hs hIdealEqBy hC hM hMJ
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF (explicitBounds_33 k * J) (inrInl_13 s)
    (fun j f => eval z (u j f)) g (inlInr_40 n k τ u) (explicitBounds_37 k γ) (evalInProof_19 s z u M)
    hJ0Impl hτ' hplImpl hM0Impl lamInProof_80
  obtain ⟨p, hp, hHkillMvPolynomial, hkp, hkill⟩ := hallImpl (inlInr_43 n k q J z u)
    (inlLog n k q J τ z u) (mvPolynomialInProof_147 n k τ ρ u)
    (fun l => inlLogLeInlInr hι hκ hφ hn hnk hs hJ' le_rfl hC hq hq2Impl l)
    (fun i => arithmeticEqZero hι hκ hφ hn hnk hs hJ' le_rfl hC hq hq2Impl i)
    (fun j hj f => evalIdentity_192 z u hj f)
  refine ⟨p, hp, fun hd => hHkillMvPolynomial (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    hkkImpl.trans hkp, ?_⟩
  exact constantTuple_2 hι hκ hφ hn hnk hs hIdealEqBy hC p (fun h => hHkillMvPolynomial (dvd_mul_of_dvd_left h _))
    hkill

theorem constantHInProof : RationalAbc.CardConditionCondition_2 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', hRels⟩ := cardBound_51 (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    cardBound_222 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (explicitBounds_17 k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (explicitBounds_17 k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (maxInProof_61 ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) hRels hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end ExplicitBounds.IntegerPointReduction
