import GbActualFarGramPoissonAssembly

namespace GoldbachActualLargeGcdRegroup

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported supported_mul_iff)
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors sum_moebius_divisors)
open GoldbachSexticGcdEnergy
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators

noncomputable section

local notation "Id" => Ideal O

def divisorPool (T : Finset Id) : Finset Id := T.biUnion idealDivisors

theorem coprime_mask (T : Finset Id) {A B : Id} (hAT : A ∈ T) (hA : A ≠ 0) :
    (if IsCoprime A B then (1 : ℂ) else 0) =
      ∑ Q ∈ (divisorPool T).filter (fun Q => Q ∣ A ∧ Q ∣ B), (moebius Q : ℂ) := by
  have hAB : A ⊔ B ≠ 0 := by
    intro h
    exact hA (le_bot_iff.mp (le_sup_left.trans_eq h))
  have hFilters : (divisorPool T).filter (fun Q => Q ∣ A ∧ Q ∣ B) = idealDivisors (A ⊔ B) := by
    ext Q
    simp only [Finset.mem_filter, mem_idealDivisors hAB, Ideal.dvd_iff_le, sup_le_iff]
    simp only [← Ideal.dvd_iff_le]
    constructor
    · exact And.right
    · intro hdiv
      exact ⟨Finset.mem_biUnion.mpr ⟨A, hAT, (mem_idealDivisors hA).mpr hdiv.1⟩, hdiv⟩
  rw [hFilters, sum_moebius_divisors _ hAB]
  by_cases h : IsCoprime A B
  · simp [h, h.sup_eq]
  · have hu : A ⊔ B ≠ ⊤ := fun he => h (Ideal.isCoprime_iff_sup_eq.mpr he)
    simp [h, hu]

/-- Exact coprime-pair square expansion into divisor-restricted squares. -/
theorem coprime_square_eq_mobius (T : Finset Id) (hT : ∀ A ∈ T, A ≠ 0)
    (a : Id → ℂ) :
    (∑ p ∈ (T ×ˢ T).filter (fun p => IsCoprime p.1 p.2), a p.1 * star (a p.2)) =
      ∑ Q ∈ divisorPool T, (moebius Q : ℂ) *
        ((∑ A ∈ T.filter (fun A => Q ∣ A), a A) * star (∑ B ∈ T.filter (fun B => Q ∣ B), a B)) := by
  rw [Finset.sum_filter, Finset.sum_product]
  have hVal (A : Id) (hA : A ∈ T) (B : Id) :
      (if IsCoprime A B then a A * star (a B) else 0) =
        ∑ Q ∈ divisorPool T, if Q ∣ A ∧ Q ∣ B then (moebius Q : ℂ) * (a A * star (a B)) else 0 := by
    have h := coprime_mask T hA (hT A hA) (B := B)
    have h' := congrArg (fun t : ℂ => t * (a A * star (a B))) h
    rw [Finset.sum_mul, Finset.sum_filter] at h'
    simpa only [ite_mul, one_mul, zero_mul] using h'
  calc
    _ = ∑ A ∈ T, ∑ B ∈ T, ∑ Q ∈ divisorPool T,
        if Q ∣ A ∧ Q ∣ B then (moebius Q : ℂ) * (a A * star (a B)) else 0 := by
      exact Finset.sum_congr rfl (fun A hA => Finset.sum_congr rfl (fun B _ => hVal A hA B))
    _ = ∑ A ∈ T, ∑ Q ∈ divisorPool T, ∑ B ∈ T,
        if Q ∣ A ∧ Q ∣ B then (moebius Q : ℂ) * (a A * star (a B)) else 0 := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ Q ∈ divisorPool T, ∑ A ∈ T, ∑ B ∈ T,
        if Q ∣ A ∧ Q ∣ B then (moebius Q : ℂ) * (a A * star (a B)) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro Q _
      rw [star_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro A _
      by_cases ha : Q ∣ A
      · simp only [ha, true_and, ite_true, Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
      · simp [ha]

/-- For a fixed common divisor G and a second divisor Q of its residual
columns, reindex the restricted row as one sextic mask times a reduced row. -/
theorem residual_row_dilate (cols : Finset Id) (coef : Id → ℂ) (G Q : Id)
    (hG : G ≠ 0) (hQ : Q ≠ 0) (z : O) :
    (∑ A ∈ (residualCols cols G).filter (fun A => Q ∣ A),
        coef (G * A) * idealRowHom z (G * A)) =
      idealRowHom z (G * Q) * ∑ B ∈ residualCols cols (G * Q),
        coef ((G * Q) * B) * idealRowHom z B := by
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun B _ => Q * B) ?_ ?_ ?_ ?_
  · intro B hB
    exact Finset.mem_filter.mpr
      ⟨(mem_residualCols cols G _ hG).mpr (by
          rw [← mul_assoc]
          exact (mem_residualCols cols _ _ (mul_ne_zero hG hQ)).mp hB),
        dvd_mul_right _ _⟩
  · intro B _ V _ hBV
    exact mul_left_cancel₀ hQ hBV
  · intro A hA
    obtain ⟨hAr, B, hAeq⟩ := Finset.mem_filter.mp hA
    refine ⟨B, (mem_residualCols cols _ _ (mul_ne_zero hG hQ)).mpr ?_, hAeq.symm⟩
    rw [mul_assoc, ← hAeq]
    exact (mem_residualCols cols G _ hG).mp hAr
  · intro B _
    rw [show G * (Q * B) = (G * Q) * B from (mul_assoc G Q B).symm,
      map_mul (idealRowHom z) (G * Q) B]
    ring

def originalGcdDiagonal (cols : Finset Id) (coef : Id → ℂ) (G : Id) (z : O) : ℂ :=
  if G ∈ cols then (coef G * idealRowHom z G) * star (coef G * idealRowHom z G) else 0

/-- The original, potentially large, gcd fiber can be analyzed with the
direct detector before Poisson. The Möbius expansion exposes ordinary squares
over the smaller residual columns of H = G * Q. -/
theorem residual_offdiag_row_eq_mobius_squares
    (cols : Finset Id) (coef : Id → ℂ) (G : Id) (hG : G ≠ 0)
    (hcols : ∀ I ∈ cols, Supported I) (z : O) :
    (∑ p ∈ residualPairs cols G,
      (coef (G * p.1) * idealRowHom z (G * p.1)) *
        star (coef (G * p.2) * idealRowHom z (G * p.2))) =
    (∑ Q ∈ divisorPool (residualCols cols G), (moebius Q : ℂ) *
      let row := idealRowHom z (G * Q) *
        ∑ B ∈ residualCols cols (G * Q), coef ((G * Q) * B) * idealRowHom z B
      row * star row) - originalGcdDiagonal cols coef G z := by
  let T := residualCols cols G
  let a (A : Id) := coef (G * A) * idealRowHom z (G * A)
  have hT (A : Id) (hA : A ∈ T) : A ≠ 0 := by
    have hGA := hcols (G * A) ((mem_residualCols cols G A hG).mp hA)
    exact ((supported_mul_iff G A).mp hGA).2.1
  have hD : (∑ p ∈ T.diag.filter (fun p => IsCoprime p.1 p.2), a p.1 * star (a p.2)) =
      originalGcdDiagonal cols coef G z := by
    simp only [Finset.sum_filter, Finset.diag, Finset.sum_map]
    change (∑ A ∈ T, if IsCoprime A A then a A * star (a A) else 0) = _
    have hSelf (A : Id) : IsCoprime A A ↔ A = 1 := by
      rw [Ideal.isCoprime_iff_sup_eq, sup_idem, Ideal.one_eq_top]
    simp only [hSelf]
    simp only [Finset.sum_ite_eq', T, mem_residualCols cols G 1 hG, originalGcdDiagonal, a, mul_one]
  have hP : (∑ p ∈ (T ×ˢ T).filter (fun p => IsCoprime p.1 p.2), a p.1 * star (a p.2)) =
      originalGcdDiagonal cols coef G z +
        ∑ p ∈ residualPairs cols G, a p.1 * star (a p.2) := by
    rw [← Finset.diag_union_offDiag, Finset.filter_union,
      Finset.sum_union ((Finset.disjoint_diag_offDiag T).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hD]
    rfl
  have hf := coprime_square_eq_mobius T hT a
  rw [hP] at hf
  have he := eq_sub_of_add_eq (add_comm _ _ |>.trans hf)
  change (∑ p ∈ residualPairs cols G, a p.1 * star (a p.2)) = _
  rw [he]
  congr 1
  apply Finset.sum_congr rfl
  intro Q hQ
  obtain ⟨A, hA, hQdiv⟩ := Finset.mem_biUnion.mp hQ
  have hQ0 := ne_zero_of_dvd_ne_zero (hT A hA) ((mem_idealDivisors (hT A hA)).mp hQdiv)
  have hr := residual_row_dilate cols coef G Q hG hQ0 z
  change (∑ A ∈ T.filter (fun A => Q ∣ A), a A) = _ at hr
  rw [hr]

/-- A direct detector can bound each reduced square of a common-ideal
fiber. The only correction is the residual unit pair. -/
theorem residual_group_kernel_norm_le
    (cols : Finset Id) (coef : Id → ℂ) (rows : Finset O) (w : O → ℝ) (G : Id)
    (hG : G ≠ 0) (hcols : ∀ I ∈ cols, Supported I) (hw : ∀ z ∈ rows, 0 ≤ w z) :
    ‖∑ p ∈ residualPairs cols G, pairContribution rows w coef (G * p.1, G * p.2)‖ ≤
      (∑ Q ∈ divisorPool (residualCols cols G), ∑ z ∈ rows,
        w z * ‖∑ B ∈ residualCols cols (G * Q), coef ((G * Q) * B) * idealRowHom z B‖ ^ 2) +
      ∑ z ∈ rows, w z * (if G ∈ cols then ‖coef G‖ ^ 2 else 0) := by
  let T := residualPairs cols G
  let D := divisorPool (residualCols cols G)
  let row (Q : Id) (z : O) :=
    ∑ B ∈ residualCols cols (G * Q), coef ((G * Q) * B) * idealRowHom z B
  let b (Q : Id) (z : O) := idealRowHom z (G * Q) * row Q z
  let a (p : Id × Id) (z : O) := (coef (G * p.1) * idealRowHom z (G * p.1)) *
    star (coef (G * p.2) * idealRowHom z (G * p.2))
  have hSwap :
      (∑ p ∈ T, pairContribution rows w coef (G * p.1, G * p.2)) =
        ∑ z ∈ rows, (w z : ℂ) * ∑ p ∈ T, a p z := by
    simp only [pairContribution, kernel, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro p _
    simp only [a, star_mul]
    ring
  have hLocal (z : O) : ‖∑ p ∈ T, a p z‖ ≤
      (∑ Q ∈ D, ‖row Q z‖ ^ 2) + (if G ∈ cols then ‖coef G‖ ^ 2 else 0) := by
    have h := residual_offdiag_row_eq_mobius_squares cols coef G hG hcols z
    change (∑ p ∈ T, a p z) = (∑ Q ∈ D, (moebius Q : ℂ) * (b Q z * star (b Q z))) -
      originalGcdDiagonal cols coef G z at h
    rw [h]
    apply (norm_sub_le _ _).trans
    apply add_le_add
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => ?_)
      rw [norm_mul, norm_mul, norm_star, ← pow_two]
      apply (mul_le_of_le_one_left (sq_nonneg _) (QuadraticInitialBound.norm_ideal_moebius_le_one Q)).trans
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      dsimp only [b]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (idealRowHom_norm _ _)
    · by_cases hGmem : G ∈ cols
      · rw [originalGcdDiagonal, ite_eq_left hGmem, ite_eq_left hGmem, norm_mul, norm_star, ← pow_two]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (idealRowHom_norm _ _)
      · simp [originalGcdDiagonal, hGmem]
  rw [hSwap]
  calc
    _ ≤ ∑ z ∈ rows, ‖(w z : ℂ) * ∑ p ∈ T, a p z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ rows, w z * ((∑ Q ∈ D, ‖row Q z‖ ^ 2) + (if G ∈ cols then ‖coef G‖ ^ 2 else 0)) := by
      apply Finset.sum_le_sum
      intro z hz
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw z hz)]
      exact mul_le_mul_of_nonneg_left (hLocal z) (hw z hz)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := rows) (t := D)]

end

end GoldbachActualLargeGcdRegroup

#print axioms GoldbachActualLargeGcdRegroup.coprime_square_eq_mobius
#print axioms GoldbachActualLargeGcdRegroup.residual_row_dilate
#print axioms GoldbachActualLargeGcdRegroup.residual_offdiag_row_eq_mobius_squares
#print axioms GoldbachActualLargeGcdRegroup.residual_group_kernel_norm_le
