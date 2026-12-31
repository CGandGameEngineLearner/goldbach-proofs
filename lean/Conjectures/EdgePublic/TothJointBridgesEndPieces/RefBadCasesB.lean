import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.PathTraceCylinder
import Conjectures.EdgePublic.TothJointBridgesEndPieces.TwoParticleNash
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RealLoc
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadHelpers
import Conjectures.EdgePublic.TothJointBridgesEndPieces.RefBadCasesA

/-!
# Per-Tuple Reference Bad-Contact Case Bounds (Part B: Same-Mid & Diff-Mid, §16.5)

Proves `refMassAt_sameMid_single_le`, `refMassAt_diffMid_bulk_le`, and
`refMassAt_diffMid_nearEnd_le`.
-/

namespace TothJBE

open scoped Matrix Classical

noncomputable section

set_option maxHeartbeats 950000 in
/-- Bound 4 for same-track middle self-collisions, using double stochasticity
on the three segments before, between and after the two visits. -/
theorem refMassAt_sameMid_single_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β R_ball : ℝ} (hβ8 : 8 ≤ β) (hR1 : 1 ≤ R_ball)
    {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    (a₀ : ↥A₀) {l₁ l₂ m₁ m₂ : ℕ} (hl12 : l₁ < l₂) (hl2j : l₂ < j a₀)
    (hm_diff : m₂ = m₁ + (l₂ - l₁) * N) (hm2_le : m₂ ≤ j a₀ * N - 2 * r_h) :
    have hm1_step : 2 * d * m₁ ≤ midLen d N r_h (j a₀) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega)]
      exact Nat.mul_le_mul_left _ (by omega)
    have hm2_step : 2 * d * m₂ ≤ midLen d N r_h (j a₀) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₀).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm2_le
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step)
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step) ≤ R_ball) ≤
      (2 * (2 : ℝ) ^ ((d : ℝ) / 2)) ^ m * (6 * R_ball) ^ d *
        (4 * (4 : ℝ) ^ ((d : ℝ) / 2) * β ^ (-((d : ℝ) / 2)) *
          ((l₂ - l₁ : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) * ((j a₀ - (l₂ - l₁) : ℕ) : ℝ) ^ (-((d : ℝ) / 2)) *
          (j a₀ : ℝ) ^ ((d : ℝ) / 2)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-((d : ℝ) / 2)) := by
  intro hm1_step hm2_step
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let s : ℝ := (d : ℝ) / 2
  set l := l₂ - l₁
  have hl1 : 1 ≤ l := by omega
  have hlj : l < j a₀ := by omega
  have hja1 : 1 ≤ j a₀ := ((mem_lapTuples.mp hj).1 a₀).1
  have hjaN : j a₀ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₀).2
  have hinc : ∀ ωL ωR B,
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step)
         (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step) ≤ R_ball) →
      ∃ v ∈ ballT (0 : Tor d L) R_ball,
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v := by
    intro ωL ωR B ⟨hM, hrho⟩
    refine ⟨midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step -
      midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step, ?_, hM, by abel⟩
    rw [mem_ballT]; rwa [rhoT_sub_zero]
  refine (refMassAt_mono hβpos hN r_h A₀ j hinc).trans ?_
  refine (refMassAt_biUnion_le hβpos hN (ballT (0 : Tor d L) R_ball) r_h A₀ j _).trans ?_
  have hper_v : ∀ v ∈ ballT (0 : Tor d L) R_ball,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v) ≤
      (2 * (2 : ℝ) ^ s) ^ m *
        (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro v _
    have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v then
            midBitMass β r_h A₀ j B else 0) ≤
        (2 * (2 : ℝ) ^ s) ^ m *
          (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
      intro ωL ωR
      let g : (Fin (midLen d N r_h (j a₀)) → Bool) → ℝ := fun b₀ =>
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m₂) hm2_step =
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m₁) hm1_step + v ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (midLen d N r_h (j a₀)) le_rfl =
             vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) then 1 else 0
      have hrew : (∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v then
              midBitMass β r_h A₀ j B else 0) =
          ∑ B : MidBits d L N r_h A₀ j,
            if ∀ b : ↥A₀, b ≠ a₀ →
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then
              midBitMass β r_h A₀ j B * g (B a₀) else 0 := by
        apply Finset.sum_congr rfl; intro B _
        by_cases hrest : ∀ b : ↥A₀, b ≠ a₀ →
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)
        · rw [ite_eq_left hrest]; dsimp only [g]
          by_cases hc : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v ∧
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (midLen d N r_h (j a₀)) le_rfl =
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)
          · have hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B := fun b => by
              by_cases hba : b = a₀
              · subst hba; exact hc.2
              · exact hrest b hba
            rw [ite_eq_left ⟨hM, hc.1⟩, ite_eq_left hc, mul_one]
          · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
                  midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v) :=
              fun ⟨hM, he⟩ => hc ⟨he, hM a₀⟩
            rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
        · rw [ite_eq_right hrest, ite_eq_right]
          exact fun h => hrest (fun b _ => h.1 b)
      rw [hrew, sum_midBits_erase_one hL hd hN β hr1 (by omega) A₀ φ₀ j ωL ωR a₀ g]
      -- Expand `∑ b₀, singleMidMass * g b₀` by grouping over `w₁ := midWalk ... (2*d*m₁)`:
      have hg_eq : (∑ b₀ : Fin (midLen d N r_h (j a₀)) → Bool, singleMidMass β N b₀ * g b₀) =
          ∑ w₁ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁ (uEnd hL hd hN r_h ωL a₀.1) *
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * m₂ - 2 * d * m₁) (w₁ + v) w₁ *
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₀) - 2 * d * m₂)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v) := by
        have hpart : ∀ b₀ : Fin (midLen d N r_h (j a₀)) → Bool,
            singleMidMass β N b₀ * g b₀ = ∑ w₁ : Tor d L,
              if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m₁) hm1_step = w₁ ∧
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m₂) hm2_step = w₁ + v ∧
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (midLen d N r_h (j a₀)) le_rfl =
                   vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1) then singleMidMass β N b₀ else 0 := by
          intro b₀
          rw [Finset.sum_eq_single (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) b₀ (2 * d * m₁) hm1_step)
            (fun w₁ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
          simp only [g, eq_self, true_and, mul_ite, mul_one, mul_zero]
        simp_rw [hpart]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w₁ _
        exact sum_singleMidMass_two_mid_eq hL hd hN β r_h (Nat.mul_le_mul_left (2 * d) (show m₁ ≤ m₂ by omega)) hm2_step _ w₁ (w₁ + v) _
      rw [hg_eq]
      -- Middle segment has length `2 * d * (l * N)` (duration `l * β`):
      have hmid_len : 2 * d * m₂ - 2 * d * m₁ = 2 * d * (l * N) := by
        rw [← Nat.mul_sub_left_distrib, hm_diff, Nat.add_sub_cancel_left]
      have hmid_s : (midLayer hd hN r_h (2 * d * m₁)).val % (2 * d) = 0 := by
        dsimp only [midLayer]
        have : 2 * d * r_h + 2 * d * m₁ = 2 * d * (r_h + m₁) := by ring
        rw [this]; unfold numLayers
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N), Nat.mul_mod_right]
      have hmid_bd : ∀ w₁ : Tor d L,
          rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * m₂ - 2 * d * m₁) (w₁ + v) w₁ ≤
          2 * ((l : ℝ) * β) ^ (-s) := by
        intro w₁; rw [hmid_len]
        have hdur : ((l * N : ℕ) : ℝ) * (β / (N : ℝ)) = (l : ℝ) * β := by
          rw [Nat.cast_mul]; field_simp [hNpos.ne']
        have ht1 : 1 ≤ ((l * N : ℕ) : ℝ) * (β / (N : ℝ)) := by
          rw [hdur]; have : (1 : ℝ) ≤ (l : ℝ) := (by exact_mod_cast hl1); nlinarith
        have htm : ((l * N : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
          rw [hdur]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : l ≤ N_ent)) hβpos.le
        simpa only [hdur] using hKer _ hmid_s (l * N) ht1 htm (w₁ + v) w₁
      -- Outer segments sum to `m₁ + (j a₀ * N - 2*r_h - m₂) = (j a₀ - l) * N - 2*r_h`:
      set m₃ := j a₀ * N - 2 * r_h - m₂
      have hm3_len : midLen d N r_h (j a₀) - 2 * d * m₂ = 2 * d * m₃ := by
        rw [midLen_eq_rounds hja1 (by omega), ← Nat.mul_sub_left_distrib]
      have hsum_out : ((j a₀ - l : ℕ) : ℝ) * β / 2 ≤ ((m₁ : ℝ) + (m₃ : ℝ)) * (β / (N : ℝ)) := by
        have hadd : m₁ + m₃ = (j a₀ - l) * N - 2 * r_h := by
          have : (j a₀ - l) * N = j a₀ * N - l * N := Nat.sub_mul _ _ _
          dsimp only [m₃]; omega
        have h2rh_le : 2 * r_h ≤ (j a₀ - l) * N := by
          have : 1 ≤ j a₀ - l := (by omega); nlinarith
        have h1 : (m₁ : ℝ) + (m₃ : ℝ) = ((j a₀ - l : ℕ) : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by
          have : ((m₁ + m₃ : ℕ) : ℝ) = (((j a₀ - l) * N - 2 * r_h : ℕ) : ℝ) := by exact_mod_cast hadd
          rw [Nat.cast_add, Nat.cast_sub h2rh_le, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
          exact this
        have h2 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
        have h3 : (1 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j a₀ - l by omega)
        rw [h1]
        calc ((j a₀ - l : ℕ) : ℝ) * β / 2 = (((j a₀ - l : ℕ) : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by
              field_simp [hNpos.ne']
          _ ≤ (((j a₀ - l : ℕ) : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have hmax_out : ((j a₀ - l : ℕ) : ℝ) * β / 4 ≤ (m₁ : ℝ) * (β / (N : ℝ)) ∨
          ((j a₀ - l : ℕ) : ℝ) * β / 4 ≤ (m₃ : ℝ) * (β / (N : ℝ)) := by
        rw [add_mul] at hsum_out
        rcases le_total ((m₁ : ℝ) * (β / (N : ℝ))) ((m₃ : ℝ) * (β / (N : ℝ))) with h | h <;>
          [right; left] <;> linarith
      have hjlβ_pos : 0 < ((j a₀ - l : ℕ) : ℝ) * β := by
        have : (1 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) := (by exact_mod_cast (show 1 ≤ j a₀ - l by omega)); positivity
      have h4pow : (((j a₀ - l : ℕ) : ℝ) * β / 4) ^ (-s) = (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := by
        rw [Real.div_rpow hjlβ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
      have hneg_s : -s ≤ 0 := by dsimp only [s]; linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
      have houter_sum : (∑ w₁ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁ (uEnd hL hd hN r_h ωL a₀.1) *
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * m₂ - 2 * d * m₁) (w₁ + v) w₁ *
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₀) - 2 * d * m₂)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v)) ≤
          4 * (4 : ℝ) ^ s * ((l : ℝ) * β) ^ (-s) * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := by
        rcases hmax_out with h1 | h3
        · have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
            dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
            exact Nat.mul_mod_right _ _
          have ht1 : 1 ≤ (m₁ : ℝ) * (β / (N : ℝ)) := by
            have : (1 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j a₀ - l by omega)
            linarith [show (2 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) * β / 4 by nlinarith]
          have htm : (m₁ : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
            have : m₁ ≤ N_ent * N := le_trans (show m₁ ≤ j a₀ * N - 2 * r_h by omega) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
            have hR : (m₁ : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
            calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
              _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
          have hpre_bd : ∀ w₁ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁ (uEnd hL hd hN r_h ωL a₀.1) ≤
              2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := fun w₁ => by
            refine (hKer _ hs0 m₁ ht1 htm _ _).trans ?_
            have hp := Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg_s
            rw [h4pow] at hp
            calc 2 * ((m₁ : ℝ) * (β / (N : ℝ))) ^ (-s)
                ≤ 2 * ((4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) :=
                  mul_le_mul_of_nonneg_left hp (by norm_num)
              _ = _ := by ring
          calc _ ≤ ∑ w₁ : Tor d L,
                  (2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) *
                  (2 * ((l : ℝ) * β) ^ (-s)) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₀) - 2 * d * m₂)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v) := by
                apply Finset.sum_le_sum; intro w₁ _
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul (hpre_bd w₁) (hmid_bd w₁) (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity))
                  (rwSegMat_nonneg hd hN hβpos _ _ _ _)
            _ = (2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) * (2 * ((l : ℝ) * β) ^ (-s)) *
                  ∑ w₁ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂))
                    (midLen d N r_h (j a₀) - 2 * d * m₂)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v) := by rw [← Finset.mul_sum]
            _ = 4 * (4 : ℝ) ^ s * ((l : ℝ) * β) ^ (-s) * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := by
                let ev : Tor d L ≃ Tor d L := Equiv.addRight v
                have hes := ev.sum_comp (fun x => rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂))
                  (midLen d N r_h (j a₀) - 2 * d * m₂) (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) x)
                have happ : ∀ x, ev x = x + v := fun _ => rfl
                simp only [happ] at hes
                rw [hes, rwSegMat_row_sum hL hd β]; ring
        · have hs2 : (midLayer hd hN r_h (2 * d * m₂)).val % (2 * d) = 0 := by
            dsimp only [midLayer]
            have : 2 * d * r_h + 2 * d * m₂ = 2 * d * (r_h + m₂) := by ring
            rw [this]; unfold numLayers
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N), Nat.mul_mod_right]
          have ht3 : 1 ≤ (m₃ : ℝ) * (β / (N : ℝ)) := by
            have : (1 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j a₀ - l by omega)
            linarith [show (2 : ℝ) ≤ ((j a₀ - l : ℕ) : ℝ) * β / 4 by nlinarith]
          have htm : (m₃ : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
            have : m₃ ≤ N_ent * N := le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
            have hR : (m₃ : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
            calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
              _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
          have hsuf_bd : ∀ w₁ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₀) - 2 * d * m₂)
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v) ≤
              2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := fun w₁ => by
            rw [hm3_len]
            refine (hKer _ hs2 m₃ ht3 htm _ _).trans ?_
            have hp := Real.rpow_le_rpow_of_nonpos (by positivity) h3 hneg_s
            rw [h4pow] at hp
            calc 2 * ((m₃ : ℝ) * (β / (N : ℝ))) ^ (-s)
                ≤ 2 * ((4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) :=
                  mul_le_mul_of_nonneg_left hp (by norm_num)
              _ = _ := by ring
          calc _ ≤ ∑ w₁ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁ (uEnd hL hd hN r_h ωL a₀.1) *
                  (2 * ((l : ℝ) * β) ^ (-s)) *
                  (2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) := by
                apply Finset.sum_le_sum; intro w₁ _
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (hmid_bd w₁) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
                  (hsuf_bd w₁) (rwSegMat_nonneg hd hN hβpos _ _ _ _)
                  (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity))
            _ = (∑ w₁ : Tor d L, rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁
                    (uEnd hL hd hN r_h ωL a₀.1)) *
                  ((2 * ((l : ℝ) * β) ^ (-s)) * (2 * (4 : ℝ) ^ s * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s))) := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro w₁ _; ring
            _ = 4 * (4 : ℝ) ^ s * ((l : ℝ) * β) ^ (-s) * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s) := by
                rw [rwSegMat_col_sum hL hd β]; ring
      have hprod_le := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR (Finset.univ.erase a₀)
      have hja_pos : (0 : ℝ) < (j a₀ : ℝ) := Nat.cast_pos.mpr hja1
      have hcancel : (j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s) = 1 := by
        rw [← Real.rpow_add hja_pos, add_neg_cancel, Real.rpow_zero]
      have hsum_nn : 0 ≤ ∑ w₁ : Tor d L,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₁ (uEnd hL hd hN r_h ωL a₀.1) *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * m₂ - 2 * d * m₁) (w₁ + v) w₁ *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₀) - 2 * d * m₂)
            (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₀.1)) (w₁ + v) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)
          (rwSegMat_nonneg hd hN hβpos _ _ _ _)) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
      calc _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) *
                (4 * (4 : ℝ) ^ s * ((l : ℝ) * β) ^ (-s) * (((j a₀ - l : ℕ) : ℝ) * β) ^ (-s)) :=
              mul_le_mul hprod_le houter_sum hsum_nn (by positivity)
        _ = (2 * (2 : ℝ) ^ s) ^ m *
              (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
              (((j a₀ : ℝ) * β) ^ (-s) * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) := by
              rw [Real.mul_rpow (Nat.cast_nonneg l) hβpos.le,
                  Real.mul_rpow (Nat.cast_nonneg (j a₀ - l)) hβpos.le,
                  Real.mul_rpow (Nat.cast_nonneg (j a₀)) hβpos.le]
              calc _ = (2 * (2 : ℝ) ^ s) ^ m *
                    (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * 1) *
                    (β ^ (-s) * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) := by ring
                _ = (2 * (2 : ℝ) ^ s) ^ m *
                    (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) *
                      ((j a₀ : ℝ) ^ s * (j a₀ : ℝ) ^ (-s))) *
                    (β ^ (-s) * ∏ b ∈ Finset.univ.erase a₀, ((j b : ℝ) * β) ^ (-s)) := by rw [hcancel]
                _ = _ := by ring
        _ = _ := by rw [Finset.mul_prod_erase Finset.univ (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-s)) (Finset.mem_univ a₀)]
    unfold refMassAt
    have hpull : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
        edgeMass β ωL * edgeMass β ωR *
          ∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₂) hm2_step =
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₀.1) (B a₀) (2 * d * m₁) hm1_step + v then
              midBitMass β r_h A₀ j B else 0 := by
      intro ωL ωR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
    refine (Finset.sum_congr rfl (fun ωL _ => Finset.sum_congr rfl (fun ωR _ =>
      Eq.trans ?_ (hpull ωL ωR)))).le.trans ?_
    · apply Finset.sum_congr rfl; intro B _
      exact (ite_eq_ite _ _ _).mpr trivial
    calc _ ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
            ((2 * (2 : ℝ) ^ s) ^ m *
              (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
              ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
          Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
            mul_le_mul_of_nonneg_left (hinner ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β, mul_one, one_mul]
  refine (Finset.sum_le_sum hper_v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := ref_ball_card_le (0 : Tor d L) hR1
  calc _ ≤ (6 * R_ball) ^ d * ((2 * (2 : ℝ) ^ s) ^ m *
          (4 * (4 : ℝ) ^ s * β ^ (-s) * (l : ℝ) ^ (-s) * ((j a₀ - l : ℕ) : ℝ) ^ (-s) * (j a₀ : ℝ) ^ s) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
        mul_le_mul_of_nonneg_right hcard (by
          have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
            Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
          positivity)
    _ = _ := by ring

set_option maxHeartbeats 950000 in
/-- Bound 5 (Different-track bulk collision): if `a₁ ≠ a₂` and track `a₁` has both initial segment `m₁`
and suffix `M₁ - m₁` at least `r_h` rounds (duration `≥ h ≥ 1`), then the collision mass is
`≤ (2 * 2^s)^m * (6 * R_ball)^d * (4 * 4^s * h^(-s)) * W j`. -/
theorem refMassAt_diffMid_bulk_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β R_ball : ℝ} (hβ8 : 8 ≤ β) (hR1 : 1 ≤ R_ball)
    {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hh1 : 1 ≤ (r_h : ℝ) * (β / (N : ℝ)))
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    {a₁ a₂ : ↥A₀} (hne : a₁ ≠ a₂)
    {m₁ m₂ : ℕ} (hm1_le : m₁ ≤ j a₁ * N - 2 * r_h) (hm2_le : m₂ ≤ j a₂ * N - 2 * r_h)
    (hm1_pre : r_h ≤ m₁) (hm1_suf : r_h ≤ j a₁ * N - 2 * r_h - m₁) :
    have hst1 : 2 * d * m₁ ≤ midLen d N r_h (j a₁) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₁).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm1_le
    have hst2 : 2 * d * m₂ ≤ midLen d N r_h (j a₂) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₂).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm2_le
    let s : ℝ := (d : ℝ) / 2
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
  intro hst1 hst2 s h
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Condition on `B a₂` (fixing `x₂ := midWalk a₂ (2*d*m₂)`): sum `B a₁` via `sum_singleMidMass_one_mid_eq`,
  -- giving `≤ (6 * R_ball)^d * (4 * 4^s * h^(-s)) * (j a₁ * β)^(-s)` UNIFORMLY in `x₂`!
  -- Then summing over `B a₂` gives `rwSegMat (midLen (j a₂)) ≤ (2*2^s) * (j a₂ * β)^(-s)`!
  have htrack1 : ∀ (u₁ v₁ x₂ : Tor d L),
      (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
        if midWalk hL hd hN r_h u₁ b₁ (midLen d N r_h (j a₁)) le_rfl = v₁ ∧
           rhoT (midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1) x₂ ≤ R_ball then
          singleMidMass β N b₁ else 0) ≤
      (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s) := by
    intro u₁ v₁ x₂
    have hsplit : (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
          if midWalk hL hd hN r_h u₁ b₁ (midLen d N r_h (j a₁)) le_rfl = v₁ ∧
             rhoT (midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1) x₂ ≤ R_ball then
            singleMidMass β N b₁ else 0) =
        ∑ z ∈ ballT x₂ R_ball,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) z u₁ *
          rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁) v₁ z := by
      have hterm : ∀ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
          (if midWalk hL hd hN r_h u₁ b₁ (midLen d N r_h (j a₁)) le_rfl = v₁ ∧
              rhoT (midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1) x₂ ≤ R_ball then
            singleMidMass β N b₁ else 0) =
          ∑ z ∈ ballT x₂ R_ball,
            if midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1 = z ∧
               midWalk hL hd hN r_h u₁ b₁ (midLen d N r_h (j a₁)) le_rfl = v₁ then
              singleMidMass β N b₁ else 0 := by
        intro b₁
        by_cases hmem : midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1 ∈ ballT x₂ R_ball
        · rw [Finset.sum_eq_single (midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1)
            (fun z _ hne => by simp [Ne.symm hne]) (fun h => absurd hmem h)]
          rw [mem_ballT] at hmem; simp [hmem]
        · have hnot : ¬ rhoT (midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1) x₂ ≤ R_ball := fun hr =>
            hmem (mem_ballT.mpr hr)
          simp only [hnot, and_false, ite_false]
          symm; apply Finset.sum_eq_zero; intro z hz
          have hne : midWalk hL hd hN r_h u₁ b₁ (2 * d * m₁) hst1 ≠ z := fun he => hmem (he ▸ hz)
          simp [hne]
      simp_rw [hterm]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      exact sum_singleMidMass_one_mid_eq hL hd hN β r_h hst1 u₁ z v₁
    rw [hsplit]
    have hper_z : ∀ z ∈ ballT x₂ R_ball,
        rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) z u₁ *
        rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁) v₁ z ≤
        4 * (4 : ℝ) ^ s * h ^ (-s) * ((j a₁ : ℝ) * β) ^ (-s) := by
      intro z _
      have hs0 : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
        dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
        exact Nat.mul_mod_right _ _
      have hsm : (midLayer hd hN r_h (2 * d * m₁)).val % (2 * d) = 0 := by
        dsimp only [midLayer]
        have : 2 * d * r_h + 2 * d * m₁ = 2 * d * (r_h + m₁) := by ring
        rw [this]; unfold numLayers
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N), Nat.mul_mod_right]
      have hrem : midLen d N r_h (j a₁) - 2 * d * m₁ = 2 * d * (j a₁ * N - 2 * r_h - m₁) := by
        rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₁).1 (by omega), ← Nat.mul_sub_left_distrib]
      rw [hrem]
      set t₁ : ℝ := (m₁ : ℝ) * (β / (N : ℝ))
      set t₂ : ℝ := ((j a₁ * N - 2 * r_h - m₁ : ℕ) : ℝ) * (β / (N : ℝ))
      have hja1 : 1 ≤ j a₁ := ((mem_lapTuples.mp hj).1 a₁).1
      have hjaN : j a₁ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₁).2
      have hge1 : h ≤ t₁ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_pre) (by positivity)
      have hge2 : h ≤ t₂ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm1_suf) (by positivity)
      have ht1_le : t₁ ≤ (N_ent : ℝ) * β := by
        have : m₁ ≤ N_ent * N := le_trans hm1_le (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
        have hR : (m₁ : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
        calc t₁ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
      have ht2_le : t₂ ≤ (N_ent : ℝ) * β := by
        have : j a₁ * N - 2 * r_h - m₁ ≤ N_ent * N :=
          le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hjaN))
        have hR : ((j a₁ * N - 2 * r_h - m₁ : ℕ) : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
        calc t₂ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
      have hk1 := hKer _ hs0 m₁ (hh1.trans hge1) ht1_le z u₁
      have hk2 := hKer _ hsm (j a₁ * N - 2 * r_h - m₁) (hh1.trans hge2) ht2_le v₁ z
      have hmul := mul_le_mul hk1 hk2 (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity)
      have hsum_t : (j a₁ : ℝ) * β / 2 ≤ t₁ + t₂ := by
        have h1 : (m₁ : ℝ) + ((j a₁ * N - 2 * r_h - m₁ : ℕ) : ℝ) = ((j a₁ * N - 2 * r_h : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_sub_cancel' hm1_le
        have h2 : ((j a₁ * N - 2 * r_h : ℕ) : ℝ) = (j a₁ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ) := by
          rw [Nat.cast_sub (by nlinarith : 2 * r_h ≤ j a₁ * N), Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        have h3 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
        have h4 : (1 : ℝ) ≤ (j a₁ : ℝ) := by exact_mod_cast hja1
        calc (j a₁ : ℝ) * β / 2 = ((j a₁ : ℝ) * (N : ℝ) / 2) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
          _ ≤ ((j a₁ : ℝ) * (N : ℝ) - 2 * (r_h : ℝ)) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ = t₁ + t₂ := by rw [← h2, ← h1, add_mul]
      have hmax : (j a₁ : ℝ) * β / 4 ≤ t₁ ∨ (j a₁ : ℝ) * β / 4 ≤ t₂ := by
        rcases le_total t₁ t₂ with hle | hle <;> [right; left] <;> linarith
      have hjaβ_pos : 0 < (j a₁ : ℝ) * β := by have : (1 : ℝ) ≤ (j a₁ : ℝ) := (by exact_mod_cast hja1); positivity
      have h4pow : ((j a₁ : ℝ) * β / 4) ^ (-s) = (4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) := by
        rw [Real.div_rpow hjaβ_pos.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
      have hhpos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
      have hneg_s : -s ≤ 0 := by dsimp only [s]; linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity]
      refine hmul.trans ?_
      rcases hmax with h1 | h2
      · have hp1 : t₁ ^ (-s) ≤ (4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) := by
          rw [← h4pow]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h1 hneg_s
        have hp2 : t₂ ^ (-s) ≤ h ^ (-s) := Real.rpow_le_rpow_of_nonpos hhpos hge2 hneg_s
        have hpr := mul_le_mul hp1 hp2 (Real.rpow_nonneg (by positivity) _) (by positivity)
        calc 2 * t₁ ^ (-s) * (2 * t₂ ^ (-s)) = 4 * (t₁ ^ (-s) * t₂ ^ (-s)) := by ring
          _ ≤ 4 * ((4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) * h ^ (-s)) := mul_le_mul_of_nonneg_left hpr (by norm_num)
          _ = _ := by ring
      · have hp1 : t₁ ^ (-s) ≤ h ^ (-s) := Real.rpow_le_rpow_of_nonpos hhpos hge1 hneg_s
        have hp2 : t₂ ^ (-s) ≤ (4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) := by
          rw [← h4pow]; exact Real.rpow_le_rpow_of_nonpos (by positivity) h2 hneg_s
        have hpr := mul_le_mul hp1 hp2 (Real.rpow_nonneg (by positivity) _) (by positivity)
        calc 2 * t₁ ^ (-s) * (2 * t₂ ^ (-s)) = 4 * (t₁ ^ (-s) * t₂ ^ (-s)) := by ring
          _ ≤ 4 * (h ^ (-s) * ((4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s))) := mul_le_mul_of_nonneg_left hpr (by norm_num)
          _ = _ := by ring
    refine (Finset.sum_le_sum hper_z).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rw [mul_assoc ((6 * R_ball) ^ d)]
    exact mul_le_mul_of_nonneg_right (ref_ball_card_le x₂ hR1) (by positivity)
  -- Marginalize all tracks `b ≠ a₁` (with `a₂` summed out after `a₁`!):
  have hinner : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
             (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball then
          midBitMass β r_h A₀ j B else 0) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro ωL ωR
    let g : (Fin (midLen d N r_h (j a₁)) → Bool) → (Fin (midLen d N r_h (j a₂)) → Bool) → ℝ := fun b₁ b₂ =>
      if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
           vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) ∧
         midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
           vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) ∧
         rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1)
           (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2) ≤ R_ball then 1 else 0
    have hrew : (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
               (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball then
            midBitMass β r_h A₀ j B else 0) =
        ∑ B : MidBits d L N r_h A₀ j,
          if ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then
            midBitMass β r_h A₀ j B * g (B a₁) (B a₂) else 0 := by
      apply Finset.sum_congr rfl; intro B _
      by_cases hrest : ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
            vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)
      · rw [ite_eq_left hrest]; dsimp only [g]
        by_cases hc : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (midLen d N r_h (j a₁)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) ∧
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (midLen d N r_h (j a₂)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) ∧
            rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
              (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball
        · have hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B := fun b => by
            by_cases h1 : b = a₁; · subst h1; exact hc.1
            · by_cases h2 : b = a₂; · subst h2; exact hc.2.1
              · exact hrest b h1 h2
          rw [ite_eq_left ⟨hM, hc.2.2⟩, ite_eq_left hc, mul_one]
        · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
              rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
                (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball) :=
            fun ⟨hM, hr⟩ => hc ⟨hM a₁, hM a₂, hr⟩
          rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
      · rw [ite_eq_right hrest, ite_eq_right]
        exact fun h => hrest (fun b _ _ => h.1 b)
    rw [hrew, sum_midBits_erase_two hL hd hN β hr1 (by omega) A₀ φ₀ j ωL ωR hne g]
    have hsum12 : (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, ∑ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
          singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) ≤
        rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a₂))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) (uEnd hL hd hN r_h ωL a₂.1) *
        ((6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s)) := by
      rw [Finset.sum_comm]
      have hper_b2 : ∀ b₂ : Fin (midLen d N r_h (j a₂)) → Bool,
          (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool, singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) ≤
          (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) then singleMidMass β N b₂ else 0) *
          ((6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s)) := by
        intro b₂
        by_cases hm2 : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
            vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)
        · simp only [hm2, ite_true]
          have hpull : (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
                singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) =
              singleMidMass β N b₂ * ∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
                if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                     vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) ∧
                   rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1)
                     (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2) ≤ R_ball then
                  singleMidMass β N b₁ else 0 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b₁ _
            dsimp only [g]; simp only [hm2, true_and]; split_ifs <;> ring
          rw [hpull]
          exact mul_le_mul_of_nonneg_left (htrack1 _ _ _) (singleMidMass_nonneg hβpos hN b₂)
        · simp only [hm2, ite_false, zero_mul]
          have h0 : (∑ b₁ : Fin (midLen d N r_h (j a₁)) → Bool,
              singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂) = 0 := by
            apply Finset.sum_eq_zero; intro b₁ _; dsimp only [g]; simp [hm2]
          rw [h0]
      refine (Finset.sum_le_sum (fun b₂ _ => hper_b2 b₂)).trans ?_
      rw [← Finset.sum_mul, sum_singleMidMass_eq_rwSegMat hL hd hN β (by omega)]
    have hcomb_prod : (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
        rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a₂))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) (uEnd hL hd hN r_h ωL a₂.1) =
        ∏ b ∈ Finset.univ.erase a₁,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1) := by
      rw [mul_comm, ← Finset.mul_prod_erase (Finset.univ.erase a₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
    have hrest_nn : 0 ≤ ∏ b ∈ (Finset.univ.erase a₁).erase a₂,
        rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
          (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1) :=
      Finset.prod_nonneg (fun _ _ => rwSegMat_nonneg hd hN hβpos _ _ _ _)
    have hprod_le := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR (Finset.univ.erase a₁)
    calc _ ≤ (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j a₂))
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) (uEnd hL hd hN r_h ωL a₂.1) *
              ((6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s))) :=
          mul_le_mul_of_nonneg_left hsum12 hrest_nn
      _ = (∏ b ∈ Finset.univ.erase a₁,
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
            ((6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s)) := by
          rw [← mul_assoc, hcomb_prod]
      _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * ∏ b ∈ Finset.univ.erase a₁, ((j b : ℝ) * β) ^ (-s)) *
            ((6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) * ((j a₁ : ℝ) * β) ^ (-s)) :=
          mul_le_mul_of_nonneg_right hprod_le (by positivity)
      _ = (2 * (2 : ℝ) ^ s) ^ m * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) *
            (((j a₁ : ℝ) * β) ^ (-s) * ∏ b ∈ Finset.univ.erase a₁, ((j b : ℝ) * β) ^ (-s)) := by ring
      _ = _ := by rw [Finset.mul_prod_erase Finset.univ (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-s)) (Finset.mem_univ a₁)]
  unfold refMassAt
  have hpull : ∀ ωL ωR : EdgeCfg d L N hd,
      (∑ B : MidBits d L N r_h A₀ j,
        if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
           rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
             (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball then
          edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
      edgeMass β ωL * edgeMass β ωR *
        ∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
               (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball then
            midBitMass β r_h A₀ j B else 0 := by
    intro ωL ωR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
  refine (Finset.sum_congr rfl (fun ωL _ => Finset.sum_congr rfl (fun ωR _ =>
    Eq.trans ?_ (hpull ωL ωR)))).le.trans ?_
  · apply Finset.sum_congr rfl; intro B _
    exact (ite_eq_ite _ _ _).mpr trivial
  calc _ ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
          ((2 * (2 : ℝ) ^ s) ^ m * (6 * R_ball) ^ d * (4 * (4 : ℝ) ^ s * h ^ (-s)) *
            ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
        Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
          mul_le_mul_of_nonneg_left (hinner ωL ωR) (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
    _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β, mul_one, one_mul]

set_option maxHeartbeats 1750000 in
/-- Bound 6 (Different-track near-end collision): covers BOTH near-Band-L (`m₁ = m₂ < r_h`) and
near-Band-R (`M₁ - m₁ = M₂ - m₂ < r_h`, same `midLayer`) using `parity_convolve_two_particle_le`
and the two-particle Nash bound `h2p`. -/
theorem refMassAt_diffMid_nearEnd_le {d m L N : ℕ} [NeZero L]
    (hL : Even L) (hd : 0 < d) (hN : 0 < N)
    {β R_ball C_2p : ℝ} (hβ8 : 8 ≤ β) (hR1 : 1 ≤ R_ball) (hC2p : 0 < C_2p)
    {r_h N_ent : ℕ} (hr1 : 1 ≤ r_h) (h4rh : 4 * r_h ≤ N)
    (hKer : ∀ (s₀ : Fin (numLayers d N)), s₀.val % (2 * d) = 0 →
      ∀ (M : ℕ), 1 ≤ (M : ℝ) * (β / (N : ℝ)) → (M : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β →
      ∀ v u : Tor d L, rwSegMat (L := L) hd β s₀ (2 * d * M) v u ≤
        2 * ((M : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (h2p : ∀ (fwd : Bool) {u₁ u₂ : Tor d L}, u₁ ≠ u₂ → ∀ v : Tor d L,
      edgeProb (L := L) (N := N) (hd := hd) β (fun ωe =>
        (if fwd then uEnd hL hd hN r_h ωe u₁ - uEnd hL hd hN r_h ωe u₂
         else vEnd hL hd hN r_h hr1 (by omega) ωe u₁ - vEnd hL hd hN r_h hr1 (by omega) ωe u₂) = v) ≤
        C_2p * ((r_h : ℝ) * (β / (N : ℝ))) ^ (-((d : ℝ) / 2)))
    (A₀ : Finset (Tor d L)) (hAm : A₀.card ≤ m) (φ₀ : Tor d L → Tor d L)
    (hφ₀_inj : Set.InjOn φ₀ (A₀ : Set (Tor d L)))
    {j : ↥A₀ → ℕ} (hj : j ∈ lapTuples A₀ N_ent)
    {a₁ a₂ : ↥A₀} (hne : a₁ ≠ a₂)
    {m₁ m₂ : ℕ} (hm1_le : m₁ ≤ j a₁ * N - 2 * r_h) (hm2_le : m₂ ≤ j a₂ * N - 2 * r_h)
    (hnear : (m₁ = m₂ ∧ m₁ < r_h) ∨
             (j a₁ * N - 2 * r_h - m₁ = j a₂ * N - 2 * r_h - m₂ ∧
              j a₁ * N - 2 * r_h - m₁ < r_h ∧
              midLayer hd hN r_h (2 * d * m₁) = midLayer hd hN r_h (2 * d * m₂))) :
    have hst1 : 2 * d * m₁ ≤ midLen d N r_h (j a₁) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₁).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm1_le
    have hst2 : 2 * d * m₂ ≤ midLen d N r_h (j a₂) := by
      rw [midLen_eq_rounds ((mem_lapTuples.mp hj).1 a₂).1 (by omega)]
      exact Nat.mul_le_mul_left _ hm2_le
    let s : ℝ := (d : ℝ) / 2
    let h : ℝ := (r_h : ℝ) * (β / (N : ℝ))
    refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
          (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (6 * R_ball) ^ d *
        (4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p * h ^ (-s)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
  intro hst1 hst2 s h
  have hβpos : 0 < β := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hja1 : 1 ≤ j a₁ := ((mem_lapTuples.mp hj).1 a₁).1
  have hja2 : 1 ≤ j a₂ := ((mem_lapTuples.mp hj).1 a₂).1
  have hja1N : j a₁ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₁).2
  have hja2N : j a₂ ≤ N_ent := ((mem_lapTuples.mp hj).1 a₂).2
  -- Union bound over offset `v ∈ ballT 0 R_ball`:
  have hinc : ∀ ωL ωR B,
      (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
       rhoT (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1)
         (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2) ≤ R_ball) →
      ∃ v ∈ ballT (0 : Tor d L) R_ball,
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v := by
    intro ωL ωR B ⟨hM, hrho⟩
    refine ⟨midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 -
      midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2, ?_, hM, by abel⟩
    rw [mem_ballT]; rwa [rhoT_sub_zero]
  refine (refMassAt_mono hβpos hN r_h A₀ j hinc).trans ?_
  refine (refMassAt_biUnion_le hβpos hN (ballT (0 : Tor d L) R_ball) r_h A₀ j _).trans ?_
  have hper_v : ∀ v ∈ ballT (0 : Tor d L) R_ball,
      refMassAt β r_h A₀ j (fun ωL ωR B =>
        MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
        midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
          midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v) ≤
      (2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p * h ^ (-s)) *
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
    intro v _
    -- For fixed `(ωL, ωR)`, expand over `B` via `sum_midBits_erase_two` + `sum_singleMidMass_one_mid_eq`:
    have hexp_B : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v then
            midBitMass β r_h A₀ j B else 0) =
        (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
          rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
            (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
        ∑ w₂ : Tor d L,
          (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
           rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
             (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
          (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₂) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
           rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₂) - 2 * d * m₂)
             (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) := by
      intro ωL ωR
      let g : (Fin (midLen d N r_h (j a₁)) → Bool) → (Fin (midLen d N r_h (j a₂)) → Bool) → ℝ := fun b₁ b₂ =>
        if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
             vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
             vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) ∧
           midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1 =
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2 + v then 1 else 0
      have hrew : (∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v then
              midBitMass β r_h A₀ j B else 0) =
          ∑ B : MidBits d L N r_h A₀ j,
            if ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1) then
              midBitMass β r_h A₀ j B * g (B a₁) (B a₂) else 0 := by
        apply Finset.sum_congr rfl; intro B _
        by_cases hrest : ∀ b : ↥A₀, b ≠ a₁ → b ≠ a₂ →
            midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL b.1) (B b) (midLen d N r_h (j b)) le_rfl =
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)
        · rw [ite_eq_left hrest]; dsimp only [g]
          by_cases hc : midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (midLen d N r_h (j a₁)) le_rfl =
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) ∧
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (midLen d N r_h (j a₂)) le_rfl =
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) ∧
              midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v
          · have hM : MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B := fun b => by
              by_cases h1 : b = a₁; · subst h1; exact hc.1
              · by_cases h2 : b = a₂; · subst h2; exact hc.2.1
                · exact hrest b h1 h2
            rw [ite_eq_left ⟨hM, hc.2.2⟩, ite_eq_left hc, mul_one]
          · have hnot : ¬ (MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
                  midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v) :=
              fun ⟨hM, he⟩ => hc ⟨hM a₁, hM a₂, he⟩
            rw [ite_eq_right hnot, ite_eq_right hc, mul_zero]
        · rw [ite_eq_right hrest, ite_eq_right]
          exact fun h => hrest (fun b _ _ => h.1 b)
      rw [hrew, sum_midBits_erase_two hL hd hN β hr1 (by omega) A₀ φ₀ j ωL ωR hne g]
      congr 1
      have hpart : ∀ b₁ b₂,
          singleMidMass β N b₁ * singleMidMass β N b₂ * g b₁ b₂ =
          ∑ w₂ : Tor d L,
            (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1 = w₂ + v ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) then singleMidMass β N b₁ else 0) *
            (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2 = w₂ ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) then singleMidMass β N b₂ else 0) := by
        intro b₁ b₂
        rw [Finset.sum_eq_single (midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2)
          (fun w₂ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [g, eq_self, true_and]
        split_ifs <;> simp only [mul_zero, zero_mul, mul_one] <;> tauto
      simp_rw [hpart]
      rw [Finset.sum_comm]
      have hswap : (∑ b₂, ∑ b₁, ∑ w₂ : Tor d L,
            (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1 = w₂ + v ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) then singleMidMass β N b₁ else 0) *
            (if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2 = w₂ ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) then singleMidMass β N b₂ else 0)) =
          ∑ w₂ : Tor d L,
            (∑ b₁, if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (2 * d * m₁) hst1 = w₂ + v ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) b₁ (midLen d N r_h (j a₁)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) then singleMidMass β N b₁ else 0) *
            (∑ b₂, if midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (2 * d * m₂) hst2 = w₂ ∧
                midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) b₂ (midLen d N r_h (j a₂)) le_rfl =
                  vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) then singleMidMass β N b₂ else 0) := by
        simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin (midLen d N r_h (j a₁)) → Bool))]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro w₂ _
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hswap]
      apply Finset.sum_congr rfl; intro w₂ _
      rw [sum_singleMidMass_one_mid_eq hL hd hN β r_h hst1,
          sum_singleMidMass_one_mid_eq hL hd hN β r_h hst2]
    -- Helper: long segment of length `k * N - M_rem` with `M_rem ≤ 3 * r_h` has duration `≥ k * β / 4`:
    have hlong_bd : ∀ (k M_rem : ℕ), 1 ≤ k → k ≤ N_ent → M_rem ≤ 3 * r_h →
        ∀ (s_l : Fin (numLayers d N)), s_l.val % (2 * d) = 0 →
        ∀ y x : Tor d L, rwSegMat (L := L) hd β s_l (2 * d * (k * N - M_rem)) y x ≤
          2 * (4 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s) := by
      intro k M_rem hk1 hkN hMrem s_l hsl y x
      have hge_nat : M_rem ≤ k * N := by nlinarith
      have hge : (k : ℝ) * β / 4 ≤ ((k * N - M_rem : ℕ) : ℝ) * (β / (N : ℝ)) := by
        have h1 : ((k * N - M_rem : ℕ) : ℝ) = (k : ℝ) * (N : ℝ) - (M_rem : ℝ) := by
          rw [Nat.cast_sub hge_nat, Nat.cast_mul]
        have h2 : (4 * r_h : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4rh
        have h3 : (M_rem : ℝ) ≤ 3 * (r_h : ℝ) := by exact_mod_cast hMrem
        have h4 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [h1]
        calc (k : ℝ) * β / 4 = ((k : ℝ) * (N : ℝ) / 4) * (β / (N : ℝ)) := by field_simp [hNpos.ne']
          _ ≤ ((k : ℝ) * (N : ℝ) - (M_rem : ℝ)) * (β / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have ht1 : 1 ≤ ((k * N - M_rem : ℕ) : ℝ) * (β / (N : ℝ)) := by
        have h4 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        linarith [show (2 : ℝ) ≤ (k : ℝ) * β / 4 by nlinarith]
      have htm : ((k * N - M_rem : ℕ) : ℝ) * (β / (N : ℝ)) ≤ (N_ent : ℝ) * β := by
        have : k * N - M_rem ≤ N_ent * N := le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right N hkN)
        have hR : ((k * N - M_rem : ℕ) : ℝ) ≤ (N_ent : ℝ) * (N : ℝ) := by exact_mod_cast this
        calc _ ≤ ((N_ent : ℝ) * (N : ℝ)) * (β / (N : ℝ)) := mul_le_mul_of_nonneg_right hR (by positivity)
          _ = (N_ent : ℝ) * β := by field_simp [hNpos.ne']
      refine (hKer s_l hsl (k * N - M_rem) ht1 htm y x).trans ?_
      have hkβ : 0 < (k : ℝ) * β := by have : (1 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk1); positivity
      have h4p : ((k : ℝ) * β / 4) ^ (-s) = (4 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s) := by
        rw [Real.div_rpow hkβ.le (by norm_num : (0 : ℝ) ≤ 4), div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_neg, mul_comm]
      have hp := Real.rpow_le_rpow_of_nonpos (by positivity) hge (show -s ≤ 0 by
        dsimp only [s]; linarith [show (0 : ℝ) ≤ (d : ℝ) / 2 by positivity])
      rw [h4p] at hp
      calc 2 * (((k * N - M_rem : ℕ) : ℝ) * (β / (N : ℝ))) ^ (-s)
          ≤ 2 * ((4 : ℝ) ^ s * ((k : ℝ) * β) ^ (-s)) := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ = _ := by ring
    have h4_2s : (4 : ℝ) ^ s * (4 : ℝ) ^ s = (4 : ℝ) ^ (2 * s) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]; congr 1; ring
    have hprod_comb : ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s) *
          ∏ b ∈ (Finset.univ.erase a₁).erase a₂, ((j b : ℝ) * β) ^ (-s) =
        ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) := by
      rw [mul_assoc, Finset.mul_prod_erase (Finset.univ.erase a₁) (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-s))
        (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
        Finset.mul_prod_erase Finset.univ (fun b : ↥A₀ => ((j b : ℝ) * β) ^ (-s)) (Finset.mem_univ a₁)]
    unfold refMassAt
    have hpull : ∀ ωL ωR : EdgeCfg d L N hd,
        (∑ B : MidBits d L N r_h A₀ j,
          if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
             midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v then
            edgeMass β ωL * edgeMass β ωR * midBitMass β r_h A₀ j B else 0) =
        edgeMass β ωL * edgeMass β ωR *
          ∑ B : MidBits d L N r_h A₀ j,
            if MatchEnd hL hd hN r_h hr1 (by omega) A₀ φ₀ j ωL ωR B ∧
               midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₁.1) (B a₁) (2 * d * m₁) hst1 =
                 midWalk hL hd hN r_h (uEnd hL hd hN r_h ωL a₂.1) (B a₂) (2 * d * m₂) hst2 + v then
              midBitMass β r_h A₀ j B else 0 := by
      intro ωL ωR; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; split_ifs <;> ring
    refine (Finset.sum_congr rfl (fun ωL _ => Finset.sum_congr rfl (fun ωR _ =>
      Eq.trans ?_ (hpull ωL ωR)))).le.trans ?_
    · apply Finset.sum_congr rfl; intro B _
      exact (ite_eq_ite _ _ _).mpr trivial
    simp_rw [hexp_B]
    rcases hnear with ⟨hm_eq, hm1_lt⟩ | ⟨hrem_eq, hrem_lt, hlay_eq⟩
    · -- Near Band L (`m₁ = m₂ < r_h`): bound suffixes + rest, then apply `parity_convolve_two_particle_le` on `ωL`!
      subst hm_eq
      have hs1_mod : (midLayer hd hN r_h (2 * d * m₁)).val % (2 * d) = 0 := by
        dsimp only [midLayer]
        have : 2 * d * r_h + 2 * d * m₁ = 2 * d * (r_h + m₁) := by ring
        rw [this]; unfold numLayers
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right (2 * d) N), Nat.mul_mod_right]
      have hbd_ω : ∀ ωL ωR : EdgeCfg d L N hd,
          (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
          (∑ w₂ : Tor d L,
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₂) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂)) ≤
          ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
          ∑ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) := by
        intro ωL ωR
        have hpr := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR
          ((Finset.univ.erase a₁).erase a₂)
        have hsuf1 : ∀ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) ≤
            2 * (4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) := fun w₂ => by
          have hlen : midLen d N r_h (j a₁) - 2 * d * m₁ = 2 * d * (j a₁ * N - (2 * r_h + m₁)) := by
            rw [midLen_eq_rounds hja1 (by omega), ← Nat.mul_sub_left_distrib, Nat.sub_sub]
          rw [hlen]; exact hlong_bd (j a₁) (2 * r_h + m₁) hja1 hja1N (by omega) _ hs1_mod _ _
        have hsuf2 : ∀ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₂) - 2 * d * m₁)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂ ≤
            2 * (4 : ℝ) ^ s * ((j a₂ : ℝ) * β) ^ (-s) := fun w₂ => by
          have hlen : midLen d N r_h (j a₂) - 2 * d * m₁ = 2 * d * (j a₂ * N - (2 * r_h + m₁)) := by
            rw [midLen_eq_rounds hja2 (by omega), ← Nat.mul_sub_left_distrib, Nat.sub_sub]
          rw [hlen]; exact hlong_bd (j a₂) (2 * r_h + m₁) hja2 hja2N (by omega) _ hs1_mod _ _
        have hsum_le : (∑ w₂ : Tor d L,
              (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
                 (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
              (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₂) - 2 * d * m₁)
                 (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂)) ≤
            (4 * (4 : ℝ) ^ (2 * s) * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s)) *
            ∑ w₂ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro w₂ _
          refine le_trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (hsuf1 w₂) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_le_mul_of_nonneg_left (hsuf2 w₂) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _) (by positivity))) (le_of_eq ?_)
          rw [← h4_2s]; ring
        have hsum_nn : 0 ≤ ∑ w₂ : Tor d L,
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₂) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)
            (rwSegMat_nonneg hd hN hβpos _ _ _ _)) (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)
            (rwSegMat_nonneg hd hN hβpos _ _ _ _)))
        refine (mul_le_mul hpr hsum_le hsum_nn (by positivity)).trans_eq ?_
        rw [← hprod_comb]; ring
      -- Average over `ωL, ωR`: `ωR` sums to `1`, and `ωL` reduces to `parity_convolve_two_particle_le`:
      have havg_L : (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
            ∑ w₂ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
              rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1)) ≤
          (2 : ℝ) ^ d * (C_2p * h ^ (-s)) := by
        let pL : Tor d L → Tor d L → ℝ := fun u₁ u₂ =>
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωL =>
            uEnd hL hd hN r_h ωL a₁.1 = u₁ ∧ uEnd hL hd hN r_h ωL a₂.1 = u₂)
        have hgroup : (∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
              ∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1)) =
            ∑ u₁ : Tor d L, ∑ u₂ : Tor d L, pL u₁ u₂ *
              ∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) u₁ *
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ u₂ := by
          have hpt : ∀ ωL : EdgeCfg d L N hd,
              edgeMass β ωL * (∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
                rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1)) =
              ∑ u₁ : Tor d L, ∑ u₂ : Tor d L,
                (if uEnd hL hd hN r_h ωL a₁.1 = u₁ ∧ uEnd hL hd hN r_h ωL a₂.1 = u₂ then edgeMass β ωL else 0) *
                (∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) u₁ *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ u₂) := by
            intro ωL
            symm; rw [Finset.sum_eq_single (uEnd hL hd hN r_h ωL a₁.1)
              (fun u₁ _ hne1 => by apply Finset.sum_eq_zero; intro u₂ _; simp [Ne.symm hne1])
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single (uEnd hL hd hN r_h ωL a₂.1)
              (fun u₂ _ hne2 => by simp [Ne.symm hne2]) (fun h => absurd (Finset.mem_univ _) h)]
            simp
          simp_rw [hpt]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u₁ _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u₂ _
          rw [← Finset.sum_mul]; unfold pL edgeProb; congr 1
          apply Finset.sum_congr rfl; intro ωe _
          exact (ite_eq_ite _ _ _).mpr trivial
        rw [hgroup]
        refine parity_convolve_two_particle_le hL pL (fun _ _ => edgeProb_nonneg hβpos hN _)
          (by positivity) (fun d₀ => ?_)
          (fun y x => rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) y x)
          (fun y x => rwSegMat_nonneg hd hN hβpos _ _ y x)
          (fun x => rwSegMat_col_sum hL hd β _ _ x)
          (fun y => rwSegMat_row_sum hL hd β _ _ y)
          (fun y x z hz => rwSegMat_even_shift hL hd β _ _ y x z hz) v
        have hsum_d0 : ∑ u₁ : Tor d L, pL u₁ (u₁ - d₀) =
            edgeProb (L := L) (N := N) (hd := hd) β (fun ωL =>
              uEnd hL hd hN r_h ωL a₁.1 - uEnd hL hd hN r_h ωL a₂.1 = d₀) := by
          unfold pL edgeProb; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ωL _
          by_cases hd0 : uEnd hL hd hN r_h ωL a₁.1 - uEnd hL hd hN r_h ωL a₂.1 = d₀
          · simp only [hd0, ite_true]
            rw [Finset.sum_eq_single (uEnd hL hd hN r_h ωL a₁.1)
              (fun u₁ _ hne1 => by simp [Ne.symm hne1]) (fun h => absurd (Finset.mem_univ _) h)]
            have hu2 : uEnd hL hd hN r_h ωL a₂.1 = uEnd hL hd hN r_h ωL a₁.1 - d₀ := by
              rw [← hd0]; abel
            simp [hu2]
          · simp only [hd0, ite_false]
            apply Finset.sum_eq_zero; intro u₁ _
            have hnot : ¬ (uEnd hL hd hN r_h ωL a₁.1 = u₁ ∧ uEnd hL hd hN r_h ωL a₂.1 = u₁ - d₀) := by
              rintro ⟨h1, h2⟩; apply hd0; rw [h1, h2]; abel
            simp [hnot]
        rw [hsum_d0]
        have ha_ne : a₁.1 ≠ a₂.1 := fun h => hne (Subtype.ext h)
        simpa only [ite_true] using h2p true ha_ne d₀
      calc ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * _
          ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
              (((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
                ∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1)) :=
            Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
              mul_le_mul_of_nonneg_left (hbd_ω ωL ωR)
                (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
        _ = ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
              ∑ ωL : EdgeCfg d L N hd, edgeMass β ωL *
                ∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) w₂ (uEnd hL hd hN r_h ωL a₂.1) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ωL _
            rw [← Finset.sum_mul, ← Finset.mul_sum, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β]; ring
        _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
              ((2 : ℝ) ^ d * (C_2p * h ^ (-s))) :=
            mul_le_mul_of_nonneg_left havg_L (by
              have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
                Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
              positivity)
        _ = _ := by ring
    · -- Near Band R: symmetric! Bound prefixes + rest, then apply `parity_convolve_two_particle_le` on `ωR` with `Rᵀ`!
      set d_rem := j a₁ * N - 2 * r_h - m₁
      have hlen1 : midLen d N r_h (j a₁) - 2 * d * m₁ = 2 * d * d_rem := by
        rw [midLen_eq_rounds hja1 (by omega), ← Nat.mul_sub_left_distrib]
      have hlen2 : midLen d N r_h (j a₂) - 2 * d * m₂ = 2 * d * d_rem := by
        rw [midLen_eq_rounds hja2 (by omega), ← Nat.mul_sub_left_distrib, ← hrem_eq]
      have hs0_mod : (midLayer hd hN r_h 0).val % (2 * d) = 0 := by
        dsimp only [midLayer]; rw [Nat.add_zero, Nat.mod_eq_of_lt (show 2 * d * r_h < numLayers d N from Nat.mul_lt_mul_of_pos_left (show r_h < N by omega) (by positivity))]
        exact Nat.mul_mod_right _ _
      have hbd_ω : ∀ ωL ωR : EdgeCfg d L N hd,
          (∏ b ∈ (Finset.univ.erase a₁).erase a₂,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (midLen d N r_h (j b))
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ b.1)) (uEnd hL hd hN r_h ωL b.1)) *
          (∑ w₂ : Tor d L,
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₂) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₂) - 2 * d * m₂)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂)) ≤
          ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
          ∑ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
            rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
              (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂ := by
        intro ωL ωR
        have hpr := prod_rwSegMat_subset_le hL hd hN hβ8 hr1 h4rh hKer A₀ hAm φ₀ hj ωL ωR
          ((Finset.univ.erase a₁).erase a₂)
        have hpre1 : ∀ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) ≤
            2 * (4 : ℝ) ^ s * ((j a₁ : ℝ) * β) ^ (-s) := fun w₂ => by
          have hm1_eq : m₁ = j a₁ * N - (2 * r_h + d_rem) := by omega
          rw [hm1_eq]; exact hlong_bd (j a₁) (2 * r_h + d_rem) hja1 hja1N (by omega) _ hs0_mod _ _
        have hpre2 : ∀ w₂ : Tor d L,
            rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₂) w₂ (uEnd hL hd hN r_h ωL a₂.1) ≤
            2 * (4 : ℝ) ^ s * ((j a₂ : ℝ) * β) ^ (-s) := fun w₂ => by
          have hm2_eq : m₂ = j a₂ * N - (2 * r_h + d_rem) := by omega
          rw [hm2_eq]; exact hlong_bd (j a₂) (2 * r_h + d_rem) hja2 hja2N (by omega) _ hs0_mod _ _
        have hsum_le : (∑ w₂ : Tor d L,
              (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
                 (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
              (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₂) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
               rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₂) - 2 * d * m₂)
                 (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂)) ≤
            (4 * (4 : ℝ) ^ (2 * s) * ((j a₁ : ℝ) * β) ^ (-s) * ((j a₂ : ℝ) * β) ^ (-s)) *
            ∑ w₂ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂ := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum; intro w₂ _
          rw [hlen1, hlen2, ← hlay_eq]
          refine le_trans (mul_le_mul
            (mul_le_mul_of_nonneg_right (hpre1 w₂) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_le_mul_of_nonneg_right (hpre2 w₂) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _) (rwSegMat_nonneg hd hN hβpos _ _ _ _))
            (mul_nonneg (by positivity) (rwSegMat_nonneg hd hN hβpos _ _ _ _))) (le_of_eq ?_)
          rw [← h4_2s]; ring
        have hsum_nn : 0 ≤ ∑ w₂ : Tor d L,
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₁) (w₂ + v) (uEnd hL hd hN r_h ωL a₁.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (midLen d N r_h (j a₁) - 2 * d * m₁)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v)) *
            (rwSegMat (L := L) hd β (midLayer hd hN r_h 0) (2 * d * m₂) w₂ (uEnd hL hd hN r_h ωL a₂.1) *
             rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₂)) (midLen d N r_h (j a₂) - 2 * d * m₂)
               (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) :=
          Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)
            (rwSegMat_nonneg hd hN hβpos _ _ _ _)) (mul_nonneg (rwSegMat_nonneg hd hN hβpos _ _ _ _)
            (rwSegMat_nonneg hd hN hβpos _ _ _ _)))
        refine (mul_le_mul hpr hsum_le hsum_nn (by positivity)).trans_eq ?_
        rw [← hprod_comb]; ring
      have havg_R : (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
            ∑ w₂ : Tor d L,
              rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
              rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) ≤
          (2 : ℝ) ^ d * (C_2p * h ^ (-s)) := by
        let pR : Tor d L → Tor d L → ℝ := fun u₁ u₂ =>
          edgeProb (L := L) (N := N) (hd := hd) β (fun ωR =>
            vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) = u₁ ∧
            vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) = u₂)
        have hgroup : (∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
              ∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                  (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                  (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) =
            ∑ u₁ : Tor d L, ∑ u₂ : Tor d L, pR u₁ u₂ *
              ∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem) u₁ (w₂ + v) *
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem) u₂ w₂ := by
          have hpt : ∀ ωR : EdgeCfg d L N hd,
              edgeMass β ωR * (∑ w₂ : Tor d L,
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                  (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
                rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                  (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) =
              ∑ u₁ : Tor d L, ∑ u₂ : Tor d L,
                (if vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) = u₁ ∧
                    vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) = u₂ then edgeMass β ωR else 0) *
                (∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem) u₁ (w₂ + v) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem) u₂ w₂) := by
            intro ωR
            symm; rw [Finset.sum_eq_single (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1))
              (fun u₁ _ hne1 => by apply Finset.sum_eq_zero; intro u₂ _; simp [Ne.symm hne1])
              (fun h => absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_eq_single (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1))
              (fun u₂ _ hne2 => by simp [Ne.symm hne2]) (fun h => absurd (Finset.mem_univ _) h)]
            simp
          simp_rw [hpt]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro u₁ _
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u₂ _
          rw [← Finset.sum_mul]; unfold pR edgeProb; congr 1
          apply Finset.sum_congr rfl; intro ωe _
          exact (ite_eq_ite _ _ _).mpr trivial
        rw [hgroup]
        refine parity_convolve_two_particle_le hL pR (fun _ _ => edgeProb_nonneg hβpos hN _)
          (by positivity) (fun d₀ => ?_)
          (fun y x => rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem) x y)
          (fun y x => rwSegMat_nonneg hd hN hβpos _ _ x y)
          (fun x => rwSegMat_row_sum hL hd β _ _ x)
          (fun y => rwSegMat_col_sum hL hd β _ _ y)
          (fun y x z hz => rwSegMat_even_shift hL hd β _ _ x y z hz) v
        have hsum_d0 : ∑ u₁ : Tor d L, pR u₁ (u₁ - d₀) =
            edgeProb (L := L) (N := N) (hd := hd) β (fun ωR =>
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) -
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) = d₀) := by
          unfold pR edgeProb; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro ωR _
          by_cases hd0 : vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) -
              vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) = d₀
          · simp only [hd0, ite_true]
            rw [Finset.sum_eq_single (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1))
              (fun u₁ _ hne1 => by simp [Ne.symm hne1]) (fun h => absurd (Finset.mem_univ _) h)]
            have hu2 : vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) =
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) - d₀ := by rw [← hd0]; abel
            simp [hu2]
          · simp only [hd0, ite_false]
            apply Finset.sum_eq_zero; intro u₁ _
            have hnot : ¬ (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1) = u₁ ∧
                vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1) = u₁ - d₀) := by
              rintro ⟨h1, h2⟩; apply hd0; rw [h1, h2]; abel
            simp [hnot]
        rw [hsum_d0]
        have hφ_ne : φ₀ a₁.1 ≠ φ₀ a₂.1 := fun h => hne (Subtype.ext (hφ₀_inj a₁.2 a₂.2 h))
        simpa only [Bool.false_eq_true, ite_false] using h2p false hφ_ne d₀
      calc ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR * _
          ≤ ∑ ωL : EdgeCfg d L N hd, ∑ ωR : EdgeCfg d L N hd, edgeMass β ωL * edgeMass β ωR *
              (((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
                ∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂) :=
            Finset.sum_le_sum (fun ωL _ => Finset.sum_le_sum (fun ωR _ =>
              mul_le_mul_of_nonneg_left (hbd_ω ωL ωR)
                (mul_nonneg (edgeMass_nonneg hβpos hN ωL) (edgeMass_nonneg hβpos hN ωR))))
        _ = ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
              ∑ ωR : EdgeCfg d L N hd, edgeMass β ωR *
                ∑ w₂ : Tor d L,
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₁.1)) (w₂ + v) *
                  rwSegMat (L := L) hd β (midLayer hd hN r_h (2 * d * m₁)) (2 * d * d_rem)
                    (vEnd hL hd hN r_h hr1 (by omega) ωR (φ₀ a₂.1)) w₂ := by
            rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro ωR _
            rw [← Finset.sum_mul, ← Finset.sum_mul, sum_edgeMass_eq_one (d := d) (L := L) (N := N) (hd := hd) β]; ring
        _ ≤ ((2 * (2 : ℝ) ^ s) ^ m * (4 * (4 : ℝ) ^ (2 * s)) * ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) *
              ((2 : ℝ) ^ d * (C_2p * h ^ (-s))) :=
            mul_le_mul_of_nonneg_left havg_R (by
              have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
                Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
              positivity)
        _ = _ := by ring
  refine (Finset.sum_le_sum hper_v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := ref_ball_card_le (0 : Tor d L) hR1
  calc _ ≤ (6 * R_ball) ^ d * ((2 * (2 : ℝ) ^ s) ^ m *
          (4 * (4 : ℝ) ^ (2 * s) * (2 : ℝ) ^ d * C_2p * h ^ (-s)) *
          ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s)) :=
        mul_le_mul_of_nonneg_right hcard (by
          have : 0 ≤ ∏ b : ↥A₀, ((j b : ℝ) * β) ^ (-s) :=
            Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (by positivity) _)
          positivity)
    _ = _ := by ring

end
end TothJBE
