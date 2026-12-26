import Conjectures.Collatz.DriftArcCoverage.Layers
import Conjectures.Collatz.DriftArcCoverage.Integral

noncomputable section
open Finset CollatzDriftPairs DWB MeasureTheory
namespace DAC

variable {S : Finset ℕ}

theorem layer_int (S : Finset ℕ) (j : ℕ) : IntervalIntegrable (layer S j) volume 0 1 := by
  simpa only [add_zero] using! read_int (shell S j) 0

theorem change_int (S : Finset ℕ) (b : ℝ) (j : ℕ) :
    IntervalIntegrable (changeAt S b j) volume 0 1 :=
  ((read_int (shell S j) b).sub (layer_int S j)).abs

private theorem layer_pos (hs : Good S) (j : ℕ) : ∀ x ∈ shell S j, 0 < x :=
  fun x hx => hs.1 x (mem_filter.mp hx).1

theorem layer_mass (hs : Good S) (j : ℕ) (c : ℝ) :
    (∫ a in (0:ℝ)..1, layer S j (a+c)) ≤ 6 / (r^j)^2 := by
  have hr := r_pos
  change (∫ a in (0:ℝ)..1, read (shell S j) (a+c)) ≤ _
  rw [read_mass _ _ (layer_pos hs j)]
  calc
    _ ≤ ∑ _ ∈ shell S j, 1 / ((2^j:ℕ):ℝ) := by
      refine sum_le_sum fun x hx => ?_
      have hY : 1 ≤ (2^j:ℕ) := Nat.one_le_pow _ _ (by decide)
      exact (slope_bounds hY (mem_filter.mp hx).2.2.1).2
    _ = ((shell S j).card:ℝ) * (1 / (r^j)^40) := by
      rw [sum_const, nsmul_eq_mul, r_scale]
      push_cast
      rfl
    _ ≤ 6 * (r^j)^38 * (1 / (r^j)^40) :=
      mul_le_mul_of_nonneg_right (shell_size hs j) (by positivity)
    _ = _ := by field_simp

theorem low_mass (hs : Good S) {b : ℝ} (hb : |b| ≤ 1/2)
    {m : ℕ} (hm : |b| * (r^m)^40 ≤ 1) (j : ℕ) (hj : j < m) :
    (∫ a in (0:ℝ)..1, below S b m j a) ≤ (12 / (r^m)^2) / (r^j)^2 := by
  let k := m-1-j
  have hr := r_pos
  have hk : (r^k)^38 * (r^j)^2 ≤ (r^m)^38 := by
    rw [← pow_mul r k, ← pow_mul r j, ← pow_add, ← pow_mul r m]
    exact pow_le_pow_right₀ one_lt_r.le (by unfold k; omega)
  refine (read_delta (shell S k) b (layer_pos hs k) hb).trans ?_
  calc
    _ ≤ 2 * (6 * (r^k)^38) * |b| := by gcongr; exact shell_size hs k
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_right hk (show 0 ≤ (r^m)^2 * |b| by positivity)
      linarith only [h1,hm]

theorem high_mass (hs : Good S) (b : ℝ) (m j : ℕ) :
    (∫ a in (0:ℝ)..1, above S b m j a) ≤ (12 / (r^m)^2) / (r^j)^2 := by
  let k := m+j
  have hi : IntervalIntegrable (fun a => layer S k (a+b)) volume 0 1 :=
    read_int (shell S k) b
  calc
    _ ≤ ∫ a in (0:ℝ)..1, layer S k (a+b) + layer S k a := by
      apply intervalIntegral.integral_mono zero_le_one (change_int S b k)
        (hi.add (layer_int S k))
      intro a
      have h0 : 0 ≤ layer S k a := read_nonneg _ _
      have h1 : 0 ≤ layer S k (a+b) := read_nonneg _ _
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ ≤ 6 / (r^k)^2 + 6 / (r^k)^2 := by
      rw [intervalIntegral.integral_add hi (layer_int S k)]
      exact add_le_add (layer_mass hs k b) (by simpa using layer_mass hs k 0)
    _ = _ := by
      unfold k
      rw [pow_add, mul_pow]
      ring

end DAC
end
