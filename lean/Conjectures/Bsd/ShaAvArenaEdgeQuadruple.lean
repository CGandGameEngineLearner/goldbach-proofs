import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2
import Conjectures.Bsd.ShaAvArenaEdgeSum
import Conjectures.Bsd.ShaAvArenaTagShift

open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvCoarseV1.SAV

theorem Conjectures.Bsd.ShaAvArenaEdgeQuadruple : (((∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g h : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV h → ∀ i, (e i * f i * g i * h i = -1 ∨ e i * f i * g i * h i = 0 ∨ e i * f i * g i * h i = 1) ∧ (e i * f i * g i * h i) ^ 2 = |e i * f i * g i * h i| ∧ (e i * f i * g i * h i ≠ 0 ↔ e i ≠ 0 ∧ f i ≠ 0 ∧ g i ≠ 0 ∧ h i ≠ 0)) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g h : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV h → ∀ i, (e i + f i + g i + h i) ^ 2 = |e i| + |f i| + |g i| + |h i| + 2 * (e i * f i + e i * g i + e i * h i + f i * g i + f i * h i + g i * h i) ∧ |e i + f i + g i + h i| ≤ 4 ∧ (e i + f i + g i + h i) ^ 2 ≤ 16) ∧ (∀ {u : Conjectures.Bsd.ShaAvCoarseV1.SAV.ParamV} {e f g h : Fin u.d → ℤ}, Conjectures.Bsd.ShaAvArenaV2.IsEdgeV e → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV f → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV g → Conjectures.Bsd.ShaAvArenaV2.IsEdgeV h → (∑ i, (e i * f i * g i * h i) ^ 2) = ∑ i, |e i * f i * g i * h i| ∧ |∑ i, e i * f i * g i * h i| ≤ (u.d : ℤ) ∧ (∃ k : ℤ, (∑ i, |e i * f i * g i * h i|) = (∑ i, e i * f i * g i * h i) + 2 * k) ∧ (∑ i, (e i + f i + g i + h i) ^ 2) = (∑ i, |e i|) + (∑ i, |f i|) + (∑ i, |g i|) + (∑ i, |h i|) + 2 * ∑ i, (e i * f i + e i * g i + e i * h i + f i * g i + f i * h i + g i * h i)))) := by
  have coord : ∀ {u : ParamV} {e : Fin u.d → ℤ}, IsEdgeV e →
      ∀ i, e i = -1 ∨ e i = 0 ∨ e i = 1 :=
    fun he => (Conjectures.Bsd.ShaAvArenaTagShift.2.2.2.2 he).2.1
  have closed {x y : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1)
      (hy : y = -1 ∨ y = 0 ∨ y = 1) : x*y = -1 ∨ x*y = 0 ∨ x*y = 1 := by
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num
  have prod : ∀ {u : ParamV} {e f g h : Fin u.d → ℤ}, IsEdgeV e → IsEdgeV f →
      IsEdgeV g → IsEdgeV h → ∀ i,
      e i * f i * g i * h i = -1 ∨ e i * f i * g i * h i = 0 ∨ e i * f i * g i * h i = 1 :=
    fun he hf hg hh i => closed (closed (closed (coord he i) (coord hf i)) (coord hg i)) (coord hh i)
  have sq {x : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1) : x ^ 2 = |x| := by
    rcases hx with rfl | rfl | rfl <;> norm_num
  have expand {x y z t : ℤ} (hx : x = -1 ∨ x = 0 ∨ x = 1)
      (hy : y = -1 ∨ y = 0 ∨ y = 1) (hz : z = -1 ∨ z = 0 ∨ z = 1)
      (ht : t = -1 ∨ t = 0 ∨ t = 1) :
      (x + y + z + t) ^ 2 = |x| + |y| + |z| + |t| +
        2 * (x*y+x*z+x*t+y*z+y*t+z*t) := by
    rw [← sq hx, ← sq hy, ← sq hz, ← sq ht]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro u e f g h he hf hg hh i
    have hp := prod he hf hg hh i
    exact ⟨hp, sq hp, by simp only [mul_ne_zero_iff, and_assoc]⟩
  · intro u e f g h he hf hg hh i
    have a := coord he i
    have b := coord hf i
    have c := coord hg i
    have d := coord hh i
    have hb : |e i + f i + g i + h i| ≤ 4 := by rw [abs_le]; omega
    refine ⟨expand a b c d, hb, ?_⟩
    obtain ⟨hl, hr⟩ := abs_le.mp hb
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
  · intro u e f g h he hf hg hh
    refine ⟨Finset.sum_congr rfl (fun i _ => sq (prod he hf hg hh i)), ?_, ?_, ?_⟩
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _i : Fin u.d, (1 : ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          rcases prod he hf hg hh i with hp | hp | hp <;> rw [hp] <;> norm_num
        _ = (u.d : ℤ) := by simp
    · have heven : Even ((∑ i, |e i * f i * g i * h i|) - ∑ i, e i * f i * g i * h i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.even_sum
        intro i _
        rcases prod he hf hg hh i with hp | hp | hp <;> rw [hp] <;> decide
      obtain ⟨k, hk⟩ := heven
      exact ⟨k, by linarith only [hk]⟩
    · simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => expand (coord he i) (coord hf i) (coord hg i) (coord hh i)
