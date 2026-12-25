import Mathlib
import Conjectures.CenterManuscripts.SurfaceGrowthGap.CountWords
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.GrowC

/-! (O4) core: complex version of expVec_le_orb (the Calkin-Wilf exponent vector bounds the
orbit coordinates from below by powers of norm K / 2), and the polylog count of reduced words
whose orbit coordinates are bounded. -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength SIO SurfaceGrowthGap

lemma step_lb (K lin pi pj pk : ℂ) (k0 : ℝ) (hk : k0 = ‖K‖ / 2)
    (hs : ‖lin‖ + ‖pi‖ ≤ k0 * (‖pj‖ * ‖pk‖)) :
    k0 * (‖pj‖ * ‖pk‖) ≤ ‖K * pj * pk + lin - pi‖ := by
  have e : K * pj * pk = (K * pj * pk + lin - pi) - lin + pi := by ring
  have h1 : ‖K * pj * pk‖ ≤ ‖K * pj * pk + lin - pi‖ + ‖lin‖ + ‖pi‖ := by
    calc ‖K * pj * pk‖ = ‖(K * pj * pk + lin - pi) - lin + pi‖ := by rw [← e]
      _ ≤ ‖(K * pj * pk + lin - pi) - lin‖ + ‖pi‖ := norm_add_le _ _
      _ ≤ ‖K * pj * pk + lin - pi‖ + ‖lin‖ + ‖pi‖ := by
        linarith [norm_sub_le (K * pj * pk + lin - pi) lin]
  rw [norm_mul, norm_mul] at h1
  have h2 : ‖K‖ * ‖pj‖ * ‖pk‖ = 2 * (k0 * (‖pj‖ * ‖pk‖)) := by rw [hk]; ring
  linarith

lemma othSum_split (e : Fin 3 → ℕ) (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    othSum e i = e j + e k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [othSum] at hj hk hjk ⊢ <;> omega

lemma orb_pos {K a b c : ℂ} {s : Fin 3 → ℂ} (h : GrowHypC K a b c s) :
    ∀ (w : List (Fin 3)), Reduced w → ∀ l, 1 ≤ ‖act K a b c w s l‖
  | [], _ => h.pos
  | i :: w, hred => (growC h w i hred).1

theorem expVecC {K a b c : ℂ} {s : Fin 3 → ℂ} (h : GrowHypC K a b c s) :
    ∀ (w : List (Fin 3)), Reduced w → ∀ j : Fin 3,
      (‖K‖ / 2) ^ (expVec w j) ≤ ‖act K a b c w s j‖ := by
  set k0 := ‖K‖ / 2 with hk0
  have hbig := h.big
  have hk1 : 1 ≤ k0 := by
    have := h.pos 0; have := h.pos 1; have := h.pos 2
    linarith [norm_nonneg a, norm_nonneg b, norm_nonneg c]
  intro w
  induction w with
  | nil =>
    intro _ j
    show k0 ^ 0 ≤ ‖s j‖
    rw [pow_zero]; exact h.pos j
  | cons i w ih =>
    intro hred j
    have IH := ih (reduced_tail hred)
    have hpos := orb_pos h w (reduced_tail hred)
    by_cases hji : j = i
    · subst hji
      rw [expVec_cons_self, act_cons]
      obtain ⟨j', k', hj', hk', hjk, hall, hlin, hv⟩ := vieta_split K a b c j
      rw [hv]
      have hP1 : 1 ≤ ‖act K a b c w s j'‖ * ‖act K a b c w s k'‖ :=
        one_le_mul_of_one_le_of_one_le (hpos j') (hpos k')
      have hside : ‖linC a b c j‖ + ‖act K a b c w s j‖ ≤
          k0 * (‖act K a b c w s j'‖ * ‖act K a b c w s k'‖) := by
        cases w with
        | nil =>
          have h1 := s_le_sum s j
          have h2 : k0 ≤ k0 * (‖act K a b c [] s j'‖ * ‖act K a b c [] s k'‖) :=
            le_mul_of_one_le_right (by linarith) hP1
          have h3 : act K a b c [] s j = s j := rfl
          rw [h3]
          linarith
        | cons i' w'' =>
          have hii' : j ≠ i' := by
            have := hred 0 (by simp)
            simpa using this
          obtain ⟨-, hdom, -⟩ := growC h w'' i' (reduced_tail hred)
          have h1 := hdom j hii'
          have hpj : ‖act K a b c (i' :: w'') s j‖ ≤ ‖act K a b c (i' :: w'') s i'‖ := by
            have := norm_nonneg (act K a b c (i' :: w'') s j)
            nlinarith
          have hi'P : ‖act K a b c (i' :: w'') s i'‖ ≤
              ‖act K a b c (i' :: w'') s j'‖ * ‖act K a b c (i' :: w'') s k'‖ := by
            rcases hall i' with h0 | h0 | h0
            · exact absurd h0.symm hii'
            · rw [← h0]; exact le_mul_of_one_le_right (norm_nonneg _) (hpos k')
            · rw [← h0]; exact le_mul_of_one_le_left (norm_nonneg _) (hpos j')
          have hl : ‖linC a b c j‖ ≤ k0 - 1 := by
            have := h.pos 0; have := h.pos 1; have := h.pos 2
            linarith
          nlinarith
      have hstep := step_lb K (linC a b c j) (act K a b c w s j) (act K a b c w s j')
        (act K a b c w s k') k0 hk0 hside
      rw [othSum_split (expVec w) j j' k' hj' hk' hjk]
      have hk0n : 0 ≤ k0 := by linarith
      calc k0 ^ (1 + (expVec w j' + expVec w k')) =
            k0 * (k0 ^ expVec w j' * k0 ^ expVec w k') := by ring
        _ ≤ k0 * (‖act K a b c w s j'‖ * ‖act K a b c w s k'‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (IH j') (IH k') (by positivity) (norm_nonneg _)) hk0n
        _ ≤ _ := hstep
    · rw [expVec_cons_ne i j hji, act_cons]
      have : vieta K a b c i (act K a b c w s) j = act K a b c w s j := by simp [vieta, hji]
      rw [this]
      exact IH j

/-- Polylog count of reduced words with bounded orbit coordinates. -/
theorem words_count (L : ℕ)
    (S : Set (List (Fin 3))) (hS : ∀ w ∈ S, Reduced w ∧ ∀ j, expVec w j ≤ L) :
    S.Finite ∧ S.ncard ≤ (L + 1) ^ 3 := by
  classical
  let f : List (Fin 3) → (Fin 3 → Fin (L + 1)) := fun w j =>
    ⟨min (expVec w j) L, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hinj : Set.InjOn f S := by
    intro w1 h1 w2 h2 hf
    apply expVec_injective (hS w1 h1).1 (hS w2 h2).1
    funext j
    have := congrArg (fun g => (g j : ℕ)) hf
    simp only [f] at this
    rwa [min_eq_left ((hS w1 h1).2 j), min_eq_left ((hS w2 h2).2 j)] at this
  refine ⟨Set.Finite.of_finite_image (Set.toFinite _) hinj, ?_⟩
  have := Set.ncard_le_ncard_of_injOn f (t := Set.univ) (fun _ _ => Set.mem_univ _) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this
  exact this

end SurfaceImaginaryGrowth
