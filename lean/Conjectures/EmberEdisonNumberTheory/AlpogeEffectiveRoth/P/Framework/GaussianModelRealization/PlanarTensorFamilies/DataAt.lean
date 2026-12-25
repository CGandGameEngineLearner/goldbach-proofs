module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.RecZModLab
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.MvPolynomialEqAeval

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
variable {H : PostCarrier_2} {K : Type} [Fintype K] {F : Flat} {h s G R c : ℝ}

omit [Fintype K] in
theorem elimInr_58 (A B C : subringInProof_5 H K) : (A ⊞ B ⊞ C).MeasureSubgroupEquivCondition (B ⊞ A ⊞ C) :=
  .iteMulIteNeRightIff (Sum.elim (.inr ∘ .inl) (Sum.map id .inr)) (Sum.elim (.inr ∘ .inl) (Sum.map id .inr))
    (by rintro (_ | _ | _) (_ | _ | _) <;> rfl) (by rintro (_ | _ | _) <;> exact le_rfl)

theorem Le.iterate {A B C : subringInProof_5 H K} (h₁ : Le F h s G c (A ⊞ C) (B ⊞ C)) (hc : 0 ≤ c) (hG : 0 < G) (n : ℕ) :
    Le F h s G (c ^ n) (existsMatrixDiagonal (Fin n) A ⊞ C) (existsMatrixDiagonal (Fin n) B ⊞ C) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact (MeasureSubgroupEquivCondition.elimSumSumType (A := existsMatrixDiagonal (Fin 0) A) (B := existsMatrixDiagonal (Fin 0) B) (.iteMulIteNeRightIff (fun a => a.1.elim0)
      (fun b => b.1.elim0) (fun a => a.1.elim0)
      fun a => a.1.elim0) C).le hG
  | succ n ih =>
    have hn := pow_nonneg hc n
    have hn' := mul_nonneg hn hc
    have step : Le F h s G (c ^ n * c) (A ⊞ existsMatrixDiagonal (Fin n) A ⊞ C) (B ⊞ existsMatrixDiagonal (Fin n) B ⊞ C) :=
      (((ih.mulOneInProof A hn hG).mulOneInProof_2 (elimInr_58 _ _ _) hn hG).trans (h₁.mulOneInProof _ hc hG) hn).mulOneInProof_2
        (elimInr_58 _ _ _) hn' hG
    rw [pow_succ]
    refine ((iteCongrPropext A _ (finSuccEquiv n).injective).elimSumSumType C).oneMulZeroLeOne ?_ hG
    refine ((elimInl_7 A).elimSumSumType C).oneMulZeroLeOne ((equivSumAssoc _ _ _).oneMulZeroLeOne ?_ hG) hG
    refine Le.mulOneInProof_2 ?_ ((iteCongrPropext B _ (finSuccEquiv n).symm.injective).elimSumSumType C) hn' hG
    exact (step.mulOneInProof_2 (equivSumAssoc_2 _ _ _) hn' hG).mulOneInProof_2 ((elimExacts B).elimSumSumType C) hn' hG

variable [Nonempty K] {Y : subringInProof_5 H K} {ι : Type} [Fintype ι] {J : ι → Y.O} {g : ℝ}

theorem sLeStep (k₀ : K) (hY : (submoduleMembership_2 H K).MeasureSubgroupEquivCondition Y) (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (addBound_20 R G ^ 2) (submoduleMembership_2 H K ⊞ (Y.intermediateFieldGt J).symDistinct K) ((Y.intermediateFieldGt J ⊞ (mvPolynomialEqAeval H k₀ g).symDistinct K) ⊞ (Y.intermediateFieldGt J).symDistinct K) := by
  have hc : 0 ≤ addBound_20 R G ^ 2 := sq_nonneg _
  have h0 : (Y.recZMod h h).T ≠ 0 := fun e =>
    (Real.exp_pos _).not_ge (((expLeSubmoduleMembership F hh hh.le).trans (hY.sumLeCard F hh)).trans_eq (ite_eq_left e))
  have hvImpl : Y.ex F h h h ≤ (Y.intermediateFieldGt J ⊞ mvPolynomialEqAeval H k₀ g).ex F h h h :=
    hg.trans (evalNeZero_6 F k₀ g hh ▸ addBound_160 F (Y.intermediateFieldGt J) (mvPolynomialEqAeval H k₀ g) hh le_rfl)
  have h1 : Le F h s G (addBound_20 R G ^ 2) (Y.symDistinct K) ((mvPolynomialEqAeval H k₀ g).symDistinct K ⊞ (Y.intermediateFieldGt J).symDistinct K) :=
    ((addBoundSymDistinct F h0 hvImpl hG hh hR hd).mulOneInProof_2 (symDistinct_2 _ _) hc hG).mulOneInProof_2 (swapLeRfl _ _) hc hG
  have h2 := (valuationBound_3 Y J hG).trans (h1.elimSumSumType (Y.intermediateFieldGt J) hc hG) zero_le_one
  rw [one_mul] at h2
  exact (hY.elimSumSumType _).oneMulZeroLeOne ((h2.mulOneInProof_2 (swapLeRfl _ _) hc hG).mulOneInProof_2 (equivSumAssoc_2 _ _ _) hc hG) hG

theorem dataAt (hY : (submoduleMembership_2 H K).MeasureSubgroupEquivCondition Y) (hg : Y.ex F h h h ≤ (Y.intermediateFieldGt J).ex F h h h + Real.exp (g / h))
    (hh : 0 < h) (hs : h ≤ s) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) (hG : s + Real.pi * R ≤ G) (n : ℕ) :
    Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤ (addBound_20 R G ^ 2) ^ (n + 1) *
      (Real.exp (h * Real.log (n + 1) / G) *
        ((Y.intermediateFieldGt J).ex F h s G + Real.exp (g / G) * Real.exp ((s - h) * Real.log (Fintype.card K) / G)) +
        2 * ((Y.intermediateFieldGt J).ex F h h G * Real.exp ((s - h) * Real.log (Fintype.card K) / G))) := by
  obtain ⟨k₀⟩ := ‹Nonempty K›
  have hG0Impl : 0 < G := by nlinarith [Real.pi_pos]
  have hV := (H.vleftLeAdd_2 hh.le hs hR hd).trans hG
  have key := (sLeStep (s := s) k₀ hY hg hG0Impl hh hR hd).iterate (sq_nonneg _) hG0Impl (n + 1) ((Y.intermediateFieldGt J).symDistinct K)
  have hcard : (Fintype.card (Fin (n + 1)) : ℝ) = n + 1 := by simp
  have low : Real.exp (h * Real.log (n + 1) / G) * Real.exp (s * Real.log (Fintype.card K) / G) ≤
      (existsMatrixDiagonal (Fin (n + 1)) (submoduleMembership_2 H K)).ex F h s G := by
    rw [expIdentity_47 F _ hG0Impl hh.le, hcard]
    exact mul_le_mul_of_nonneg_left (expLeSubmoduleMembership F hG0Impl (hh.le.trans hs)) (Real.exp_pos _).le
  have hD := symDistinctLeExp (K := K) F (Y.intermediateFieldGt J) hG0Impl hs
  have hp := symDistinctLeExp (K := K) F (mvPolynomialEqAeval H k₀ g) hG0Impl hs
  rw [evalNeZero_6 F k₀ g hG0Impl] at hp
  have hX := (addBound_182 F (Y.intermediateFieldGt J) ((mvPolynomialEqAeval H k₀ g).symDistinct K) hG0Impl hV).trans (add_le_add le_rfl hp)
  have hC := mul_le_mul_of_nonneg_left hX (Real.exp_pos (h * Real.log (n + 1) / G)).le
  rw [← hcard, ← expIdentity_47 F _ hG0Impl hh.le, hcard] at hC
  refine low.trans ((((inlLeRfl_2 _ _).sumLeCard F hG0Impl).trans ((inlLeRfl_2 _ _).sumLeCard F hG0Impl)).trans (key.trans ?_))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sq_nonneg _) _)
  refine (addBound_182 F _ _ hG0Impl hV).trans ((add_le_add (addBound_182 F _ _ hG0Impl hV) le_rfl).trans ?_)
  linarith

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
