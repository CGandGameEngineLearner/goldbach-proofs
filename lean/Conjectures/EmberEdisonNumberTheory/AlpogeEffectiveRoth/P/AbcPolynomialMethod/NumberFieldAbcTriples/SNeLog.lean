import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.Arithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.PowLeMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.UNeInfinitePlace
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RelNorm

section

noncomputable section

namespace ExplicitBounds.AbsNormFinrankPosTheory

open _root_.NumberField Module

private theorem logDiscrNonneg_2 (F : Type) [Field F] [NumberField F] : 0 ≤ Arithmetic.modularFormCard.logDiscr F :=
  add_nonneg zero_le_one <| Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem sNeLog {F : Type} [Field F] [NumberField F] (r : ℕ) (hr : 1 ≤ r) (y : 𝓞 F)
    (hy : y ≠ 0) :
    ∃ (ζ α : 𝓞 F) (s : ℤ), s ≠ 0 ∧ ζ * α = s ∧ Real.log |(s : ℝ)| ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr
        F ∧
      Arithmetic.modularFormCard.varLocalHeight (y * ζ ^ r) ≤ normFinrank y / finrank ℚ F + r * Arithmetic.modularFormCard.logDiscr F ∧
      Arithmetic.modularFormCard.varLocalHeight α ≤ Arithmetic.modularFormCard.varLocalHeight y / r + finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hOneLeLogDiscr := logDiscrNonneg_2 F
  have hN := (normFinrankNonneg y hy).1
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨g, hg⟩ : ∃ g : InfinitePlace F → ℝ,
      ∀ w, g w = (normFinrank y / finrank ℚ F - Real.log (w (y : F))) / r := ⟨_, fun _ ↦ rfl⟩
  have hrgImpl : ∀ w, (r : ℝ) * g w = normFinrank y / finrank ℚ F - Real.log (w (y : F)) := fun w ↦ by
    rw [hg, mul_div_assoc', mul_div_cancel_left₀ _ hr'.ne']
  have hMultIdentity_3 : ∑ w, (w.mult : ℝ) * g w = 0 := by
    have : ∑ w, (w.mult : ℝ) * g w = ((∑ w : InfinitePlace F, (w.mult : ℝ)) *
        (normFinrank y / finrank ℚ F) -
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun w _ ↦ by rw [hg]; ring
    rw [this, hm, infinitePlaceEqNormFinrank_2 y hy, mul_div_cancel₀ _ hd.ne', sub_self, zero_div]
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := uNeInfinitePlace (⊤ : Ideal (𝓞 F)) top_ne_bot
    (fun w ↦ Real.exp (g w)) (fun _ ↦ Real.exp_pos _) <| le_of_eq <| by
      rw [Ideal.absNorm_top, Nat.cast_one]
      simp_rw [← Real.exp_nat_mul, ← Real.exp_sum, hMultIdentity_3, Real.exp_zero]
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have hInfinitePlaceIdentity_3 : ∀ w : InfinitePlace F, 0 < w (ζ : F) := fun w ↦ InfinitePlace.pos_iff.2 hζ'
  have hLogEqBy_94 : ∀ w, Real.log (w (ζ : F)) ≤ Arithmetic.modularFormCard.logDiscr F + g w := fun w ↦ by
    rw [Real.log_le_iff_le_exp (hInfinitePlaceIdentity_3 w), Real.exp_add]
    exact hζ w
  obtain ⟨ρ, hAevalGt_3⟩ : ∃ ρ : InfinitePlace F → ℝ,
      ∀ w, ρ w = Real.log (w (ζ : F)) - (Arithmetic.modularFormCard.logDiscr F + g w) := ⟨_, fun _ ↦ rfl⟩
  have kInProof : ∀ w, ρ w ≤ 0 := fun w ↦ by
    rw [hAevalGt_3]
    exact sub_nonpos.2 (hLogEqBy_94 w)
  have hLogEqMulNonneg_7 : ∀ w, (w.mult : ℝ) * ρ w ≤ 0 := fun w ↦
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (kInProof w)
  have hIsPrimitiveRootIdentity : normFinrank ζ = finrank ℚ F * Arithmetic.modularFormCard.logDiscr F + ∑ w, (w.mult : ℝ) * ρ w := by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (ζ : F)) =
        w.mult * Arithmetic.modularFormCard.logDiscr F + w.mult * g w + w.mult * ρ w := fun w ↦ by rw [hAevalGt_3]; ring
    rw [← infinitePlaceEqNormFinrank_2 ζ hValueNonneg_2, Finset.sum_congr rfl fun w _ ↦ e w,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hMultIdentity_3, ← Finset.sum_mul, hm, add_zero]
  have hMultIdentity_4 : ∀ w, ∑ w', (w'.mult : ℝ) * ρ w' ≤ ρ w := fun w ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    refine add_le_of_le_of_nonpos ?_ (Finset.sum_nonpos fun w' _ ↦ hLogEqMulNonneg_7 w')
    exact (mul_le_mul_of_nonpos_right InfinitePlace.one_le_mult (kInProof w)).trans_eq (one_mul _)
  have logInProof_155 : normFinrank ζ ≤ finrank ℚ F * Arithmetic.modularFormCard.logDiscr F := by
    rw [hIsPrimitiveRootIdentity]
    exact add_le_of_nonpos_right (Finset.sum_nonpos fun w _ ↦ hLogEqMulNonneg_7 w)
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = |Algebra.norm ℤ ζ| := ⟨_, rfl⟩
  have hMulEqMulComm_2 : ζ * α = s := by rw [mul_comm, hα, hs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hs0 : s ≠ 0 := hs ▸ abs_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hValueNonneg_2)
  have hLogEqNormFinrank : Real.log |(s : ℝ)| = normFinrank ζ := by
    rw [hs, Int.cast_abs, abs_abs]
    rfl
  refine ⟨ζ, α, s, hs0, hMulEqMulComm_2, hLogEqNormFinrank ▸ logInProof_155, ?_, ?_⟩
  · refine arithmeticLeS _ (add_nonneg (div_nonneg hN hd.le)
      (mul_nonneg hr'.le hOneLeLogDiscr)) fun w ↦ ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    change w ((y : F) * (ζ : F) ^ r) ≤ _
    rw [map_mul, map_pow, ← Real.log_le_iff_le_exp (mul_pos hwy (pow_pos (hInfinitePlaceIdentity_3 w) r)),
      Real.log_mul hwy.ne' (pow_pos (hInfinitePlaceIdentity_3 w) r).ne', Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (hLogEqBy_94 w) hr'.le
    rw [mul_add, hrgImpl] at h
    linear_combination h
  · refine arithmeticLeS _ (add_nonneg
      (div_nonneg (Real.log_nonneg (le_max_left _ _)) hr'.le) (mul_nonneg hd.le hOneLeLogDiscr)) fun w ↦ ?_
    have hF : (ζ : F) * α = s := by
      rw [← map_intCast (algebraMap (𝓞 F) F), ← hMulEqMulComm_2, map_mul]
    have hα' : (α : F) ≠ 0 := right_ne_zero_of_mul (hF ▸ Int.cast_ne_zero.2 hs0)
    have hFinsuppIdentity_2 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hw : w (ζ : F) * w (α : F) = |(s : ℝ)| := by
      rw [← map_mul, hF, InfinitePlace.map_intCast, Int.norm_eq_abs]
    have hLogIdentity_40 : Real.log (w (α : F)) = normFinrank ζ - Real.log (w (ζ : F)) := by
      rw [← hLogEqNormFinrank, ← hw, Real.log_mul (hInfinitePlaceIdentity_3 w).ne' hFinsuppIdentity_2.ne']
      ring
    have hEvalEqZero : -g w ≤ Arithmetic.modularFormCard.varLocalHeight y / r := by
      have h3 : -g w = (Real.log (w (y : F)) - normFinrank y / finrank ℚ F) / r := by
        rw [hg]
        ring
      rw [h3, div_le_div_iff_of_pos_right hr']
      linear_combination logLeArithmetic_2 y hy w + div_nonneg hN hd.le
    rw [← Real.log_le_iff_le_exp hFinsuppIdentity_2, hLogIdentity_40, hIsPrimitiveRootIdentity]
    linear_combination hMultIdentity_4 w + hEvalEqZero + hOneLeLogDiscr + hAevalGt_3 w

end ExplicitBounds.AbsNormFinrankPosTheory
