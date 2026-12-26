import Conjectures.Goldbach.SurplusAffineHingeSize.Wave

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH

def coeff (m : ℕ) (x : ℕ → ℝ) (e : Finset ℕ) :=
  amp m * ∏ p ∈ e, (1 - wave m (-x p))

set_option maxHeartbeats 2500000 in
lemma wave_sum (s : Finset ℕ) (x : ℕ → ℝ) (m : ℕ) :
    wave m (∑ p ∈ s, x p) = ∏ p ∈ s, wave m (x p) := by
  induction s using Finset.induction_on with
  | empty => simp [wave]
  | @insert p s hp ih => rw [sum_insert hp,prod_insert hp,wave_add,ih]

set_option maxHeartbeats 2500000 in
lemma coeff_wave (m : ℕ) (x : ℕ → ℝ) (e : Finset ℕ) (b : ℝ) :
    coeff m x e * wave m b = ∑ s ∈ e.powerset, (-1:ℂ)^s.card *
      (amp m * wave m (b - ∑ p ∈ s, x p)) := by
  unfold coeff
  simp only [sub_eq_add_neg,prod_one_add, mul_sum,sum_mul]
  refine sum_congr rfl fun s _ => ?_
  rw [Finset.prod_neg,← Finset.sum_neg_distrib,wave_add,wave_sum]
  ring

set_option maxHeartbeats 2500000 in
lemma series {e : Finset ℕ} {x : ℕ → ℝ} (hx : ∀ p ∈ e, 0 ≤ x p)
    (he : ∑ p ∈ e, x p ≤ 1) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    HasSum (fun m => (coeff m x e * wave m b).re) (cut x e b) := by
  simp_rw [coeff_wave, Complex.re_sum]
  unfold cut
  apply hasSum_sum
  intro s hs
  have hsub := mem_powerset.mp hs
  have h0 : 0 ≤ ∑ p ∈ s, x p := sum_nonneg fun p hp => hx p (hsub hp)
  have h1 : ∑ p ∈ s, x p ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hx p hp)).trans he
  have hz := wave_positive_part (show -1 ≤ b - ∑ p ∈ s, x p by linarith [hb.1])
    (by linarith [hb.2])
  simpa only [← Complex.ofReal_neg,← Complex.ofReal_one,← Complex.ofReal_pow,
    Complex.re_ofReal_mul] using hz.mul_left ((-1:ℝ)^s.card)
end SASH
