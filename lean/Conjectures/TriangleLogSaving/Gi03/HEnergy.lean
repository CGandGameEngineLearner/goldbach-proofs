import Conjectures.TriangleLogSaving.Gi03.HPlancherel
import Conjectures.TriangleLogSaving.Gi03.HCount

/- SPDX-License-Identifier: Apache-2.0
   Adapted from Goldbach Proofs, Goldbach.SingleNGallagherMajorArcGrh,
   at 133b0fd6fb. Modularized for GI03 and changed the input on zeros
   to unit interval estimates and compact finiteness. -/

namespace GIB.Harmonic
open MeasureTheory

theorem zeroLow_L2_bound (W : ℝ → ℝ) (hW : ∀ j : ℕ, ContDiff ℝ j W)
    (hsupp : Function.support W ⊆ Set.Icc (1 / 5 : ℝ) (4 / 5)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N Q : ℕ) [NeZero Q] (ψ : DirichletCharacter ℂ Q) (T Δ : ℝ),
      ψ.IsPrimitive →
      (∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction ψ s = 0 → s.re = 1 / 2) →
      1 ≤ N → 2 ≤ T → 0 ≤ Δ →
      IntervalIntegrable (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) MeasureTheory.volume (-Δ) Δ ∧
      intervalIntegral (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) (-Δ) Δ MeasureTheory.volume ≤
        C * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by
  classical
  obtain ⟨CH, hCH, hH⟩ := low_sum_L2_kernel_bound W hW hsupp
  obtain ⟨CP, hCP, hP⟩ := zero_pair_sum_bound
  refine ⟨CH * CP, mul_nonneg hCH hCP, ?_⟩
  intro N Q _ ψ T Δ hψ hRH hN hT hΔ
  obtain ⟨Z, hZ⟩ := GoldbachZeroCount.exists_nontrivial_character_zero_finset ψ T
  have hZline : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im| ≤ T := by
    intro z hz
    obtain ⟨h0, h1, him, hLz⟩ := (hZ z).mp hz
    exact ⟨hRH z h0 h1 hLz, him⟩
  have hzeq : ∀ z ∈ Z, (1 / 2 : ℂ) + (z.im : ℂ) * Complex.I = z := by
    intro z hz
    apply Complex.ext
    · simp [(hZline z hz).1]
    · simp
  have hinj : ∀ x ∈ Z, ∀ y ∈ Z, x.im = y.im → x = y := by
    intro x hx y hy hxy
    rw [← hzeq x hx, ← hzeq y hy, hxy]
  have hm : ∀ z ∈ Z,
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
        ((1 / 2 : ℂ) + (z.im : ℂ) * Complex.I) : ℝ) =
      (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) := by
    intro z hz
    rw [hzeq z hz]
  have hsum : ∀ β : ℝ, zeroLow ψ W N T β =
      Finset.sum (Z.image Complex.im) (fun γ =>
        (((analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) : ℂ) *
          LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)) := by
    intro β
    unfold zeroLow
    rw [tsum_eq_sum (s := Z), Finset.sum_image hinj]
    · apply Finset.sum_congr rfl
      intro z hz
      obtain ⟨h0, h1, him, hLz⟩ := (hZ z).mp hz
      have h2 : z.re ∈ Set.Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
      rw [ite_eq_left him, hm z hz, hzeq z hz]
      unfold GoldbachR581.dirichletCriticalZeroTerm
      rw [ite_eq_left h2, I_dirichletOrder_eq_natOrder ψ h1]
      push_cast
      rfl
    · intro z hz
      by_cases h1 : |z.im| ≤ T
      · rw [ite_eq_left h1]
        unfold GoldbachR581.dirichletCriticalZeroTerm
        by_cases h2 : z.re ∈ Set.Ioo (0 : ℝ) 1
        · have hLz : DirichletCharacter.LFunction ψ z ≠ 0 :=
            fun h => hz ((hZ z).mpr ⟨h2.1, h2.2, h1, h⟩)
          have hz1 : z ≠ 1 := by
            intro h
            have := h2.2
            rw [h] at this
            norm_num at this
          rw [ite_eq_left h2, I_dirichletOrder_eq_natOrder ψ h2.2,
            I_order_eq_zero_of_ne_zero ψ hz1 hLz]
          simp
        · rw [ite_eq_right h2]
      · rw [ite_eq_right h1]
  have hfun : (fun β : ℝ => ‖zeroLow ψ W N T β‖ ^ 2) =
      (fun β : ℝ => ‖Finset.sum (Z.image Complex.im) (fun γ =>
        (((analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) : ℂ) *
          LC W N β ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I))‖ ^ 2) := by
    funext β
    rw [hsum β]
  obtain ⟨hint, hbound⟩ := hH N (Z.image Complex.im)
    (fun γ => (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
      ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ)) Δ hN hΔ (fun _ _ => Nat.cast_nonneg _)
  rw [hfun]
  refine ⟨hint, hbound.trans ?_⟩
  have hpair : Finset.sum (Z.image Complex.im) (fun γ =>
      Finset.sum (Z.image Complex.im) (fun γ' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I) : ℝ) *
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ)
          ((1 / 2 : ℂ) + (γ' : ℂ) * Complex.I) : ℝ) * (4 / (4 + (γ - γ') ^ 2)))) =
      Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2)))) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z hz
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro z' hz'
    rw [hm z hz, hm z' hz']
  rw [hpair]
  calc CH * Finset.sum Z (fun z => Finset.sum Z (fun z' =>
        (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z : ℝ) *
          (analyticOrderNatAt (DirichletCharacter.LFunction ψ) z' : ℝ) *
            (4 / (4 + (z.im - z'.im) ^ 2))))
      ≤ CH * (CP * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (hP Q ψ T Z hψ hT hZline) hCH
    _ = CH * CP * T * (Real.log ((Q : ℝ) * T) + 1) ^ 2 := by ring

end GIB.Harmonic
