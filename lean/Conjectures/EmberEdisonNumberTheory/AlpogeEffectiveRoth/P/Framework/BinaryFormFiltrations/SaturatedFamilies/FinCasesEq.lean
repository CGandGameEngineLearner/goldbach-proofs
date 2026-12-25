module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Chart
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Length

@[expose] public section

open Polynomial Topology
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
open Filter (Tendsto atTop)
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (𝔟 : SaturatedFamily M) (Λ : Frobenius K)

theorem pullEqSum_3 (e : ℕ) : rank ((𝔟.pull Λ).b e) = ∑ r : Fin Λ.q, rank (𝔟.b (lengthInProof Λ.q r e)) := pullEqSum_2 Λ.q_pos 𝔟.b e

theorem pullEqAdd (e : ℕ) :
    rank ((𝔟.pull Λ).b (e + 1)) - rank ((𝔟.pull Λ).b e) = rank (𝔟.b (e / Λ.q + 1)) - rank (𝔟.b (e / Λ.q)) := by
  rw [pullEqSum_3, pullEqSum_3, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single ⟨e % Λ.q, Nat.mod_lt _ Λ.q_pos⟩ (fun r _ hr => ?_) (by simp)]
  · obtain ⟨h, h'⟩ := (addIdentity_257 Λ.q_pos _ e).1 rfl
    rw [h, h']
  · rw [(addIdentity_257 Λ.q_pos r e).2 hr, sub_self]

theorem pullIdentity_11 : (𝔟.pull Λ).rank = 𝔟.rank := by
  simp only [SaturatedFamily.rank, pullEqAdd]
  exact Function.Surjective.iSup_comp (f := fun e => e / Λ.q)
    (fun m => ⟨Λ.q * m, Nat.mul_div_cancel_left m Λ.q_pos⟩) fun m => rank (𝔟.b (m + 1)) - rank (𝔟.b m)

theorem pullEqMul_3 (m : ℕ) : ((Λ.q * m : ℕ) : ℝ) * (𝔟.pull Λ).rank - rank ((𝔟.pull Λ).b (Λ.q * m)) =
    Λ.q * (m * 𝔟.rank - rank (𝔟.b m)) := by
  rw [pullIdentity_11, pullEqSum_3, Finset.sum_congr rfl fun r _ => by rw [mulEqM r.2]]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem pullIff_2 : (𝔟.pull Λ).HasFiniteDegree ↔ 𝔟.HasFiniteDegree := by
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c / Λ.q, Set.forall_mem_range.2 fun m => ?_⟩
    rw [le_div_iff₀' hq, ← pullEqMul_3]
    exact hc ⟨_, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨Λ.q * c, Set.forall_mem_range.2 fun e => ?_⟩
    refine ((𝔟.pull Λ).monotoneGtMul (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    exact (pullEqMul_3 𝔟 Λ e).trans_le (mul_le_mul_of_nonneg_left (hc ⟨e, rfl⟩) hq.le)

theorem pullIdentity_2 : (𝔟.pull Λ).degree = Λ.q * 𝔟.degree := by
  by_cases h : 𝔟.HasFiniteDegree
  · have h' := ((pullIff_2 𝔟 Λ).2 h).tendstoGtAtTop_5.comp (Filter.tendsto_id.const_mul_atTop' Λ.q_pos)
    exact tendsto_nhds_unique (h'.congr (pullEqMul_3 𝔟 Λ)) (h.tendstoGtAtTop_5.const_mul _)
  · rw [SaturatedFamily.degree, SaturatedFamily.degree, Real.iSup_of_not_bddAbove h, Real.iSup_of_not_bddAbove (mt (pullIff_2 𝔟 Λ).1 h), mul_zero]

theorem submatrixEqPow (p : K × K) (e : ℕ) (r : Fin Λ.q) : (monomialRow p e).submatrix id (comapDistinct e r) =
    (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - Λ.q * (lengthInProof Λ.q r e - 1))) • monomialRow (Λ.φ p.1, Λ.φ p.2) (lengthInProof Λ.q r e) := by
  ext _ j
  have h := (addIff_13 r.2).1 (show lengthInProof Λ.q r e - 1 < lengthInProof Λ.q r e by have := j.2; omega)
  obtain ⟨d, hd⟩ : ∃ d, lengthInProof Λ.q r e - 1 = j + d := ⟨lengthInProof Λ.q r e - 1 - j, by have := j.2; omega⟩
  have he : e - 1 - (Λ.q * j + r) = e - 1 - r - Λ.q * (j + d) + Λ.q * d := by
    rw [hd, mul_add] at h
    rw [mul_add]
    omega
  simp only [Matrix.submatrix_apply, monomialRow, comapDistinct, Matrix.smul_apply, Λ.apply_eq_pow, smul_eq_mul, hd, he,
    Nat.add_sub_cancel_left, ← pow_mul]
  ring

theorem pullIdentity_3 {p : K × K} (hp : p ≠ 0) : (𝔟.pull Λ).fiber p = 𝔟.fiber (Λ.φ p.1, Λ.φ p.2) := by
  refine aEqB_9 (iSup_le fun e => ?_) ?_
  · refine (congrArg (SubmoduleSystem.Sub.map _) (pullEqApprox 𝔟.b e)).trans_le
      (bBound_6 (bijectiveGtComapDistinct Λ.q_pos e) fun r => ?_)
    rw [submatrixEqPow]
    exact (matrixLeS _ _ _).trans (le_iSup (fun e => (𝔟.b e).map (monomialRow (Λ.φ p.1, Λ.φ p.2) e)) _)
  · rw [SaturatedFamily.tendstoNhdsUniqueEq _ hp, SaturatedFamily.tendstoNhdsUniqueEq _ (valueNeZero_107 Λ hp), pullIdentity_11]

theorem powEqExpand_3 (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : rowPolynomial g i ^ Λ.q = expand K Λ.q (rowPolynomial (g.map Λ.φ) i) :=
  powEqExpand Λ (g i 0) (g i 1)

theorem truncEqCoeff (g : Matrix (Fin 2) (Fin 2) K) (n m : ℕ) (r' r : Fin Λ.q) :
    (trunc K n (Λ.q * m) * symPowMatrix g (Λ.q * m)).submatrix (comapDistinct n r') (comapDistinct _ r) =
      (rowPolynomial g 0 ^ (r : ℕ) * rowPolynomial g 1 ^ (Λ.q - 1 - r)).coeff r' •
        (trunc K (lengthInProof Λ.q r' n) (lengthInProof Λ.q r (Λ.q * m)) * symPowMatrix (g.map Λ.φ) (lengthInProof Λ.q r (Λ.q * m)) :
          Matrix (Fin _) (Fin _) K) := by
  rw [truncEqDistBound, truncEqDistBound]
  refine submatrixEqCoeff (f := fun j => rowPolynomial g 0 ^ (comapDistinct _ r j : ℕ) * rowPolynomial g 1 ^ (Λ.q * m - 1 - comapDistinct _ r j))
    (natDegreeLtE g r) (fun j => ?_) n r'
  have hm := mulEqM r.2 m
  obtain ⟨d, hd⟩ : ∃ d, m = j + d + 1 := ⟨m - 1 - j, by have := j.2; omega⟩
  have h₁ : lengthInProof Λ.q r (Λ.q * m) - 1 - j = d := by omega
  have h₂ : Λ.q * m - 1 - (Λ.q * j + r) = Λ.q - 1 - r + Λ.q * d := by
    have := congrArg (Λ.q * ·) hd
    simp only [mul_add, mul_one] at this
    omega
  simp only [comapDistinct, h₁, h₂, map_mul, _root_.map_pow, ← powEqExpand_3, ← pow_mul, pow_add]
  ring

theorem pullEqFam {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (n : ℕ) :
    (𝔟.pull Λ).supportMemIdeal g n = GradedFamily.pull Λ.q (𝔟.supportMemIdeal (g.map Λ.φ)) n := by
  have hinv : g⁻¹.map Λ.φ * g.map Λ.φ = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul g hg.isUnit, Matrix.map_one _ (map_zero _) (_root_.map_one _)]
  have hg' : (g.map Λ.φ).det ≠ 0 := (Matrix.isUnit_det_of_left_inverse hinv).ne_zero
  refine aEqB_9 (iSup_le fun e => ?_) ?_
  · refine (monotoneGtTrunc (chartImpl _ hg) n (Nat.le_mul_of_pos_left e Λ.q_pos)).trans ?_
    refine ((congrArg (SubmoduleSystem.Sub.map _) (comapSubmoduleEqMatrix hg _)).trans (SubmoduleSystem.Sub.hIdentity _ _ _)).trans_le ?_
    refine pullBound Λ.q_pos fun r' r => ?_
    rw [truncEqCoeff, ← Matrix.inv_eq_left_inv hinv]
    refine (matrixLeS _ _ _).trans ?_
    rw [← SubmoduleSystem.Sub.hIdentity, ← comapSubmoduleEqMatrix hg']
    exact le_iSup (fun e => ((𝔟.b e).comap (symPowMatrix (g.map Λ.φ) e)).map (trunc K _ e)) _
  · simp only [pullEqSum_2 Λ.q_pos, mulIdentity_17 _ hg, mulIdentity_17 _ hg', pullIdentity_11, ← Finset.sum_mul, ← Nat.cast_sum,
      icoEqExp Λ.q_pos, le_refl]

theorem finCasesEq_2 (s : OnePoint K) : toZeroMatrix (Λ.up 1 s) = (toZeroMatrix s).map Λ.φ := by
  ext i j
  cases s <;> fin_cases i <;> fin_cases j <;> simp [toZeroMatrix, Frobenius.up]

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
