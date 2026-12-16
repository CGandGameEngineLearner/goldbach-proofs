import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.NumberTheory.Divisors
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open Finset

namespace Conjectures.Goldbach.Type2EffectiveModulusTransfer_aux

/-- Extend the sum over positive factorizations of each bounded integer
to the two independent factor ranges when the weights are nonnegative. -/
theorem sum_factorizations_le {R : ℕ} (F : ℕ → ℕ → ℝ) (hF : ∀ x y, 0 ≤ F x y) :
    (∑ r ∈ Icc 1 R, ∑ p ∈ r.divisorsAntidiagonal, F p.1 p.2) ≤
      ∑ x ∈ Icc 1 R, ∑ y ∈ Icc 1 R, F x y := by
  let I := Icc 1 R
  let S := (I ×ˢ I).filter (fun p => p.1 * p.2 ∈ I)
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ I := fun p hp => (mem_filter.mp hp).2
  have hfiber (r : ℕ) (hr : r ∈ I) :
      S.filter (fun p => p.1 * p.2 = r) = r.divisorsAntidiagonal := by
    ext p
    simp only [S, mem_filter, mem_product, Nat.mem_divisorsAntidiagonal]
    have hrpos : 0 < r := (mem_Icc.mp hr).1
    constructor
    · exact fun hp => ⟨hp.2, hrpos.ne'⟩
    · rintro ⟨heq, _⟩
      have hx : 0 < p.1 := by
        apply Nat.pos_of_ne_zero
        intro h
        rw [h, zero_mul] at heq
        exact hrpos.ne' heq.symm
      have hy : 0 < p.2 := by
        apply Nat.pos_of_ne_zero
        intro h
        rw [h, mul_zero] at heq
        exact hrpos.ne' heq.symm
      have hxr : p.1 ≤ r := Nat.le_of_dvd hrpos ⟨p.2, heq.symm⟩
      have hyr : p.2 ≤ r := Nat.le_of_dvd hrpos ⟨p.1, by rw [mul_comm]; exact heq.symm⟩
      exact ⟨⟨⟨mem_Icc.mpr ⟨hx, hxr.trans (mem_Icc.mp hr).2⟩,
        mem_Icc.mpr ⟨hy, hyr.trans (mem_Icc.mp hr).2⟩⟩, by rw [heq]; exact hr⟩, heq⟩
  calc
    _ = ∑ r ∈ I, ∑ p ∈ S.filter (fun p => p.1 * p.2 = r), F p.1 p.2 := by
      apply sum_congr rfl
      intro r hr
      rw [hfiber r hr]
    _ = ∑ p ∈ S, F p.1 p.2 := sum_fiberwise_of_maps_to hmaps _
    _ ≤ ∑ p ∈ I ×ˢ I, F p.1 p.2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hF p.1 p.2)
    _ = _ := sum_product _ _ _

end Conjectures.Goldbach.Type2EffectiveModulusTransfer_aux

namespace Conjectures.Goldbach

open Type2EffectiveModulusTransfer_aux

/-- Transfer a divisor-weighted discrepancy to its effective modulus.
The original modulus factors as s * g * k, where s indexes the error.
A submultiplicative weight leaves two harmonic factors after cancelling s. -/
theorem Type2EffectiveModulusTransfer (R : ℕ) (u v E : ℕ → ℝ)
    (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) (hE : ∀ m, 0 ≤ E m)
    (hmul : ∀ x y, u (x * y) ≤ u x * u y) :
    (∑ r ∈ Icc 1 R, ∑ st ∈ r.divisorsAntidiagonal,
      ∑ gk ∈ st.2.divisorsAntidiagonal,
        u r / (r : ℝ) * ((st.1 : ℝ) * v gk.1 * E st.1)) ≤
      ((∑ s ∈ Icc 1 R, u s * E s) * ∑ g ∈ Icc 1 R, u g * v g / (g : ℝ)) *
        ∑ k ∈ Icc 1 R, u k / (k : ℝ) := by
  let F (s t : ℕ) :=
    ∑ gk ∈ t.divisorsAntidiagonal, u (s * t) / ((s * t : ℕ) : ℝ) *
      ((s : ℝ) * v gk.1 * E s)
  let G (s g k : ℕ) :=
    u (s * (g * k)) / ((s * (g * k) : ℕ) : ℝ) * ((s : ℝ) * v g * E s)
  have hF (s t : ℕ) : 0 ≤ F s t := by
    apply sum_nonneg
    intro p _
    exact mul_nonneg (div_nonneg (hu _) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv _)) (hE _))
  have hG (s g k : ℕ) : 0 ≤ G s g k :=
    mul_nonneg (div_nonneg (hu _) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv _)) (hE _))
  calc
    _ = ∑ r ∈ Icc 1 R, ∑ st ∈ r.divisorsAntidiagonal, F st.1 st.2 := by
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro st hst
      simp only [F, (Nat.mem_divisorsAntidiagonal.mp hst).1]
    _ ≤ ∑ s ∈ Icc 1 R, ∑ t ∈ Icc 1 R, F s t := sum_factorizations_le F hF
    _ = ∑ s ∈ Icc 1 R, ∑ t ∈ Icc 1 R,
        ∑ gk ∈ t.divisorsAntidiagonal, G s gk.1 gk.2 := by
      apply sum_congr rfl
      intro s _
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro gk hgk
      simp only [G, (Nat.mem_divisorsAntidiagonal.mp hgk).1]
    _ ≤ ∑ s ∈ Icc 1 R, ∑ g ∈ Icc 1 R, ∑ k ∈ Icc 1 R, G s g k := by
      exact sum_le_sum (fun s _ => sum_factorizations_le (G s) (hG s))
    _ ≤ ∑ s ∈ Icc 1 R, ∑ g ∈ Icc 1 R, ∑ k ∈ Icc 1 R,
        (u s * E s) * (u g * v g / (g : ℝ)) * (u k / (k : ℝ)) := by
      apply sum_le_sum
      intro s hs
      apply sum_le_sum
      intro g hg
      apply sum_le_sum
      intro k hk
      have hspos : 0 < s := (mem_Icc.mp hs).1
      have hgpos : 0 < g := (mem_Icc.mp hg).1
      have hkpos : 0 < k := (mem_Icc.mp hk).1
      have hsu : 0 < (s : ℝ) := by exact_mod_cast hspos
      have hgu : 0 < (g : ℝ) := by exact_mod_cast hgpos
      have hku : 0 < (k : ℝ) := by exact_mod_cast hkpos
      have hweight : u (s * (g * k)) ≤ u s * (u g * u k) :=
        (hmul s (g * k)).trans (mul_le_mul_of_nonneg_left (hmul g k) (hu s))
      calc
        G s g k ≤ u s * (u g * u k) / ((s * (g * k) : ℕ) : ℝ) *
            ((s : ℝ) * v g * E s) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hweight (Nat.cast_nonneg _))
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hv _)) (hE _))
        _ = _ := by
          push_cast
          field_simp [hsu.ne', hgu.ne', hku.ne']
    _ = _ := by
      simp only [← mul_sum, ← sum_mul]

end Conjectures.Goldbach
