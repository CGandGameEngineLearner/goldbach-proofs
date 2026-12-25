import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (isHomogeneousEqPow)

section Shift

variable {K : Type} [Field K]

private def mvPolynomialInProof_382 (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - X 0] h

private lemma mvPolynomialNeZero_61 {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) :
    mvPolynomialInProof_382 h ≠ 0 := by
  have hidImpl : (aeval ![X 0, X 0 + X 1]).comp (aeval ![X 0, X 1 - X 0]) =
      AlgHom.id K (MvPolynomial (Fin 2) K) :=
    algHom_ext fun j => by fin_cases j <;> simp
  intro e
  apply h0
  rw [← AlgHom.id_apply (R := K) h, ← hidImpl, AlgHom.comp_apply]
  exact (congrArg _ e).trans (map_zero _)

private lemma mvPolynomialIsHomogeneous_15 {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) : (mvPolynomialInProof_382 h).IsHomogeneous δ := by
  have hx (j : Fin 2) : (![X 0, X 1 - X 0] j : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
    fin_cases j
    · exact isHomogeneous_X K 0
    · exact (isHomogeneous_X K 1).sub (isHomogeneous_X K 0)
  simpa [mvPolynomialInProof_382] using hh.aeval _ hx

end Shift

variable {K : Type} [Field K] {d r : ℕ}

private lemma renameIdentity_41 (h : MvPolynomial (Fin 2) K) (i : Fin d) :
    rename ![((Arithmetic.modularFormCard.LtImpl.a : Arithmetic.modularFormCard.LtImpl r), i), (Arithmetic.modularFormCard.LtImpl.c, i)] (mvPolynomialInProof_382 h) =
        mvPolynomialArithmetic K d r h i := by
  have : (rename ![((Arithmetic.modularFormCard.LtImpl.a : Arithmetic.modularFormCard.LtImpl r), i), (Arithmetic.modularFormCard.LtImpl.c, i)]).comp (aeval
      ![X 0, X 1 - X 0]) =
      aeval (R := K) ![X (Arithmetic.modularFormCard.LtImpl.a, i), X (Arithmetic.modularFormCard.LtImpl.c, i) - X (Arithmetic.modularFormCard.LtImpl.a,
          i)] :=
    algHom_ext fun j => by fin_cases j <;> simp
  exact DFunLike.congr_fun this h

private def mvPolynomialArithmetic_4 (i : Fin d) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
  X (Arithmetic.modularFormCard.LtImpl.t, i) * X (Arithmetic.modularFormCard.LtImpl.a, i) + X (Arithmetic.modularFormCard.LtImpl.s, i) * (X
      (Arithmetic.modularFormCard.LtImpl.c, i) - X (Arithmetic.modularFormCard.LtImpl.a, i))

private lemma isHomogeneousIsHomogeneousX (i : Fin d) :
    (mvPolynomialArithmetic_4 (K := K) (r := r) i).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).add
    ((isHomogeneous_X K _).mul ((isHomogeneous_X K _).sub (isHomogeneous_X K _)))

private lemma isHomogeneousEqArithmetic (h : MvPolynomial (Fin 2) K) (δ G : ℕ)
    (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K, Q₁.IsHomogeneous (2 * G) ∧
      Q₂.IsHomogeneous (G + δ) ∧
      X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * mvPolynomialArithmetic_4 i ^ G =
        mvPolynomialArithmetic K d r h i * Q₁ + X (Arithmetic.modularFormCard.LtImpl.c, i) ^ G * Q₂ := by
  have key (k : Fin (G + 1)) : ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧
      q₂.IsHomogeneous δ ∧
      X 1 ^ δ * (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k)) = mvPolynomialInProof_382 h * q₁ + X 1 ^ G * q₂ := by
    have hF : (X 0 ^ (k : ℕ) * (X 1 - X 0) ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
      convert (isHomogeneous_X_pow (0 : Fin 2) (k : ℕ)).mul
        (((isHomogeneous_X K (1 : Fin 2)).sub (isHomogeneous_X K 0)).pow (G - k)) using 1
      have := k.is_lt
      omega
    simpa using isHomogeneousEqPow (mvPolynomialNeZero_61 h0) (mvPolynomialIsHomogeneous_15 hh) hF le_rfl
  choose q₁ q₂ h₁ h₂ e using key
  let f := ![((Arithmetic.modularFormCard.LtImpl.a : Arithmetic.modularFormCard.LtImpl r), i), (Arithmetic.modularFormCard.LtImpl.c, i)]
  let w (k : Fin (G + 1)) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
    X (Arithmetic.modularFormCard.LtImpl.t, i) ^ (k : ℕ) * X (Arithmetic.modularFormCard.LtImpl.s, i) ^ (G - k) * C (G.choose k : K)
  have hw (k : Fin (G + 1)) : (w k).IsHomogeneous G := by
    convert ((isHomogeneous_X_pow (R := K) (Arithmetic.modularFormCard.LtImpl.t, i) (k : ℕ)).mul
      (isHomogeneous_X_pow (Arithmetic.modularFormCard.LtImpl.s, i) (G - k))).mul (isHomogeneous_C _ (G.choose k :
          K)) using 1
    have := k.is_lt
    omega
  refine ⟨∑ k, w k * rename f (q₁ k), ∑ k, w k * rename f (q₂ k),
    IsHomogeneous.sum _ _ _ fun k _ => by
      simpa [two_mul] using (hw k).mul ((h₁ k).rename_isHomogeneous),
    IsHomogeneous.sum _ _ _ fun k _ => (hw k).mul ((h₂ k).rename_isHomogeneous), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mvPolynomialArithmetic_4, add_pow,
    Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  have algebraMapIdentity_6 := congrArg (rename f) (e k)
  simp only [map_mul, map_add, map_pow, map_sub, rename_X, renameIdentity_41, f,
    Matrix.cons_val_zero, Matrix.cons_val_one] at algebraMapIdentity_6
  simp only [w, mul_pow, map_natCast]
  linear_combination
    X (Arithmetic.modularFormCard.LtImpl.t, i) ^ (k : ℕ) * X (Arithmetic.modularFormCard.LtImpl.s, i) ^ (G - k) * (G.choose k :
        MvPolynomial _ K) * algebraMapIdentity_6

private lemma arithmeticIdentity_59 (i : Fin d) :
    mvPolynomialPlaceCarrier K d r 4 i = X (Arithmetic.modularFormCard.LtImpl.c, i) - (X (Arithmetic.modularFormCard.LtImpl.a, i) + X
        (Arithmetic.modularFormCard.LtImpl.b, i)) := by
  simp [mvPolynomialPlaceCarrier, Arithmetic.modularFormCard.rel]

private lemma arithmeticIdentity_53 (i : Fin d) :
    mvPolynomialPlaceCarrier K d r 5 i =
      X (Arithmetic.modularFormCard.LtImpl.m, i) - (X (Arithmetic.modularFormCard.LtImpl.s, i) * X (Arithmetic.modularFormCard.LtImpl.b, i) + X
          (Arithmetic.modularFormCard.LtImpl.t, i) * X (Arithmetic.modularFormCard.LtImpl.a, i)) := by
  simp [mvPolynomialPlaceCarrier, Arithmetic.modularFormCard.rel]

theorem totalDegreeEqArithmetic (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K)
    (δ G : ℕ) (i : Fin d) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) :
    ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧
      Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
      X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * X (Arithmetic.modularFormCard.LtImpl.m, i) ^ G =
        mvPolynomialArithmetic K d r h i * Q₁ + X (Arithmetic.modularFormCard.LtImpl.c, i) ^ G * Q₂ + mvPolynomialPlaceCarrier K d r 4 i * Q₃
            +
          mvPolynomialPlaceCarrier K d r 5 i * Q₄ := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := isHomogeneousEqArithmetic (r := r) h δ G i h0 hh
  let D : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
    ∑ j ∈ Finset.range G, X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * (X (Arithmetic.modularFormCard.LtImpl.m, i) ^ j *
        mvPolynomialArithmetic_4 i ^ (G - 1 - j))
  have hD (j : ℕ) :
      (X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * (X (Arithmetic.modularFormCard.LtImpl.m, i) ^ j * mvPolynomialArithmetic_4 (K := K)
          (r := r) i ^ (G - 1 - j))
        ).IsHomogeneous (δ + (j + 2 * (G - 1 - j))) :=
    (isHomogeneous_X_pow _ _).mul ((isHomogeneous_X_pow _ _).mul
      ((isHomogeneousIsHomogeneousX i).pow _))
  have hNatDegreeIdentity_6 : D.totalDegree ≤ 2 * G + δ := by
    refine totalDegree_finsetSum_le fun j hj => (hD j).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  refine ⟨Q₁, Q₂, -(X (Arithmetic.modularFormCard.LtImpl.s, i) * D), D, hQ₁.totalDegree_le, hQ₂.totalDegree_le, ?_,
    hNatDegreeIdentity_6.trans (by omega), ?_⟩
  · rw [totalDegree_neg, Finset.mul_sum]
    refine totalDegree_finsetSum_le fun j hj => ?_
    refine ((isHomogeneous_X K _).mul (hD j)).totalDegree_le.trans ?_
    have := Finset.mem_range.mp hj
    omega
  · have hg := geom_sum₂_mul (X (Arithmetic.modularFormCard.LtImpl.m, i) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d)
      K) (mvPolynomialArithmetic_4 i) G
    rw [arithmeticIdentity_59, arithmeticIdentity_53]
    simp only [D, ← Finset.mul_sum]
    unfold mvPolynomialArithmetic_4 at hsum hg ⊢
    linear_combination hsum - X (Arithmetic.modularFormCard.LtImpl.c, i) ^ δ * hg

end ExplicitBounds.DepRelTheory
