import Conjectures.TriangleLogSaving.Eg05.Rough

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {L X R Q q : ℕ} [NeZero L] {D : Finset ℕ}

namespace Rough
variable (h : Rough D X R)
include h

lemma series_far (t : ZMod L) (a : ℤ) (hq : 1 < q) (hu : q ≤ Q)
    (ha : IsCoprime (q:ℤ) a)
    (hap : |(q:ℤ)*t.val-a*L| * (Q:ℤ) ≤ (L:ℤ))
    (hQ : 2*(X/R^5) ≤ Q) (hQ' : Q*R^4 ≤ X) :
    (∑ b ∈ D, ‖series (X/b) t b‖)*(R:ℝ) ≤ 10*X := by
  have hg := h.card_short t a hq hu ha hap hQ
  have h₁ (b : ℕ) (hb : b ∈ D) : ‖series (X/b) t b‖ ≤
      (R:ℝ)^3 + if Approx.close t (R^3) b then (R:ℝ)^6 else 0 := by
    rw [series_norm]
    split_ifs with hh
    · exact (geom_triv ..).trans ((show (↑(X/b:ℕ):ℝ) ≤ (R:ℝ)^6
        by exact_mod_cast h.drift_low hb).trans (le_add_of_nonneg_left (by positivity)))
    · rw [add_zero,←Nat.cast_pow]
      exact geom_far t (pow_pos h.pos _) _ _ hh
  refine (mul_le_mul_of_nonneg_right (sum_le_sum h₁) (Nat.cast_nonneg R)).trans ?_
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hv : D.card*R^4 ≤ X :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h.pos (show 4 ≤ 5 by decide))).trans h.card
  have hw := (Nat.mul_le_mul_right (R^4) hg).trans
    ((Nat.mul_assoc 9 Q (R^4)).le.trans (Nat.mul_le_mul_left 9 hQ'))
  have hv' : (D.card:ℝ)*R^4 ≤ X := by exact_mod_cast hv
  have hw' : (↑(D.filter (Approx.close t (R^3))).card:ℝ)*R^3*R^4 ≤ 9*X :=
    by exact_mod_cast hw
  linarith only [hv',hw']

lemma far_sum (t : ZMod L) (a : ℤ) (hq : 1 < q) (hu : q ≤ Q)
    (ha : IsCoprime (q:ℤ) a)
    (hap : |(q:ℤ)*t.val-a*L| * (Q:ℤ) ≤ (L:ℤ))
    (hQ : 2*(X/R^5) ≤ Q) (hQ' : Q*R^4 ≤ X) :
    (∑ b ∈ D, ‖fluct X t b‖)*(R:ℝ) ≤ 13*X := by
  have h₀ := h.series_far t a hq hu ha hap hQ hQ'
  have h₁ (b : ℕ) (hb : b ∈ D) : ‖fluct X t b‖ ≤ ‖series (X/b) t b‖ + 3*(R:ℝ)^2 :=
    (norm_sub_le ..).trans (add_le_add_right (h.baseline t a hq hu ha hap (by omega) hQ' hb) _)
  apply (mul_le_mul_of_nonneg_right (sum_le_sum h₁) (Nat.cast_nonneg R)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hv : (D.card:ℝ)*R^3 ≤ X := by
    exact_mod_cast (Nat.mul_le_mul_left D.card (Nat.pow_le_pow_right h.pos
      (show 3 ≤ 5 by decide))).trans h.card
  linarith only [hv,h₀]

lemma near_sum (t : ZMod L) (v : ℤ) (he : (v:ZMod L) = t)
    (hh : |v| * (Q:ℤ) ≤ L) (hq : Q = X/R^5*R) :
    (∑ b ∈ D, ‖fluct X t b‖)*(R:ℝ) ≤ 13*X := by
  let B := X/R^5
  have hB : 0 < B := Nat.div_pos h.large (pow_pos h.pos _)
  have hi : D.card ≤ B := (Nat.le_div_iff_mul_le (pow_pos h.pos _)).mpr h.card
  have hu : Q ≤ X := by
    rw [hq]
    exact (Nat.mul_le_mul_left _ (Nat.le_pow (show 0 < 5 by decide))).trans (Nat.div_mul_le_self _ _)
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hB : (0:ℝ) < B)
  rw [mul_assoc, mul_comm (R:ℝ),← Nat.cast_mul,show B*R = Q from hq.symm,sum_mul]
  apply (sum_le_card_nsmul _ _ _ (fun b hb => fluct_near t v he hh X (h.bpos hb))).trans
  rw [nsmul_eq_mul,mul_comm (13*(X:ℝ))]
  have h₀ : (Q:ℝ) ≤ X := by exact_mod_cast hu
  exact mul_le_mul (by exact_mod_cast hi) (by linarith) (by positivity) (by positivity)

theorem cancel (t : ZMod L) : ‖∑ b ∈ D, fluct X t b‖*(R:ℝ) ≤ 13*X := by
  let Q := X/R^5*R
  have h₀ := Nat.div_pos h.large (pow_pos h.pos 5)
  have hp : 0 < Q := Nat.mul_pos h₀ h.pos
  obtain ⟨a,q,hq,hu,ha,hap⟩ := Approx.approximate t Q hp
  refine (mul_le_mul_of_nonneg_right (norm_sum_le ..) (Nat.cast_nonneg R)).trans ?_
  by_cases h1 : q = 1
  · subst q
    exact h.near_sum (Q:=Q) t ((t.val:ℤ)-a*L) (by simp) (by simpa using hap) rfl
  · have hQ : 2*(X/R^5) ≤ Q := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h.wide
    have hQ' : Q*R^4 ≤ X := by
      unfold Q
      rw [Nat.mul_assoc,←pow_succ']
      exact Nat.div_mul_le_self _ _
    exact h.far_sum t a (by omega) hu ha hap hQ hQ'

end Rough
end EG05.Fourier
end
