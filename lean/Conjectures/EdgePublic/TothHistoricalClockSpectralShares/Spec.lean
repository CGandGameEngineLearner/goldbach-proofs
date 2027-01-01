import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecShare

noncomputable section
namespace HC10
open MeasureTheory Filter Topology Sp

theorem spectral {b : ℕ} {a : Fin b → ℝ} {lam v : ℝ} {w : ℝ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (has : ∑ i, a i = 1) (hlam : 0 < lam) (hl : lam ≤ 1) (hv : 0 < v)
    (hw : ∀ x, 0 ≤ w x) (hi : IntegrableOn w (Set.Icc (0:ℝ) 2)) (hw1 : (∫ s in (0:ℝ)..2, w s) = 1)
    {m : ℕ → ℕ} {A : ℕ → Type} [∀ l, MeasurableSpace (A l)]
    (μ : ∀ l, Fin (m l) → Measure (A l)) [∀ l j, IsProbabilityMeasure (μ l j)]
    (u : ∀ l, Fin (m l) → ℝ) (c : ∀ l, Fin (m l) → Fin b) (D : ℕ → ℝ)
    (count : ∀ l, Fin (m l) → A l → ℕ) (idle : ∀ l, Fin (m l) → A l)
    (F : ∀ l, ℕ → Vec (m l) (A l) → ℝ)
    (hD : ∀ l, 0 < D l) (hd : Tendsto D atTop atTop) (hu : ∀ l j, 0 ≤ u l j)
    (hs : ∀ l, ∑ j, u l j = D l)
    (hF : ∀ l n, Measurable (F l n)) (hB : ∀ l n x, |F l n x| ≤ 1)
    (hidle : ∀ l j x, count l j x = 0 ↔ x = idle l j)
    (hcount : ∀ l j k, (μ l j {x | count l j x = k}).toReal =
      Real.exp (-u l j)*u l j^k/(k.factorial : ℝ))
    (hrms : Tendsto (fun l => rms (μ l) (F l 0)) atTop (𝓝 v))
    (hc : ∀ n : ℕ, Tendsto
      (fun l => ∫ x, (F l 0 x - ∫ y, F l 0 y ∂Measure.pi (μ l)) * F l n x ∂Measure.pi (μ l))
      atTop (𝓝 (v * ∫ s in (0:ℝ)..2, (1-lam*s)^n*w s)))
    (hg : ∀ t : Fin b → ℝ, (∀ i, 0 ≤ t i) → ∀ n : ℕ, Tendsto
      (fun l => ∫ x, |gen (μ l) (fun j => t (c l j)) (D l) (F l n) x -
        2*(∑ i, t i*a i)*(F l n x - F l (n+1) x)| ∂Measure.pi (μ l)) atTop (𝓝 0)) :
    Sp.done c (fun l => share (μ l) (F l 0)) D w a lam := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 (hrms.eventually (lt_mem_nhds (half_lt_self hv)))
  have hr (l) (h : L ≤ l) : 0 < rms (μ l) (F l 0) := (half_pos hv).trans (hL l h)
  have hfin (l) (h : L ≤ l) := finite_law (μ l) (u l) (c l) (D l) (count l) (idle l)
    (hD l) (hu l) (hF l 0) (hB l 0) (hidle l) (hcount l) (hr l h)
  apply Sp.conclude ha has hlam hw hi hw1 c _ D hD hd L
  · intro l
    simp [share]
  · intro l h
    constructor
    · intro B
      unfold share
      split
      · exact le_rfl
      · exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (hr l h).le
    · have h0 := (hfin l h).1 (fun _ => 0) (fun _ => le_rfl)
      rw [covar_nil (μ l) (hF l 0) (hB l 0), div_self (hr l h).ne'] at h0
      simpa using h0
  · intro k
    refine ⟨4^k*(2^2/(v/2))*2^k,fun l h => ?_⟩
    apply ((hfin l h).2 k).trans
    rw [← Finset.mul_sum, hs l, mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (by norm_num) (half_pos hv) (hL l h).le) (by positivity))
        (by positivity)) (pow_pos (hD l) k).le
  · intro t ht
    let r := 2 * ∑ i, t i * a i
    have hr' : 0 ≤ r := mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (ha i))
    have hlim := spectrum_limit μ F D (fun l j => t (c l j)) hlam hl hr' hw hi hD
      (fun _ _ => ht _) hF hB hc (hg t ht)
    have he (s : ℝ) : ∑ i, t i * (2*lam*s*a i) = r*(lam*s) := by
      unfold r
      rw [mul_assoc 2 (∑ i, t i*a i), Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hq := hlim.div hrms hv.ne'
    rw [mul_div_cancel_left₀ _ hv.ne'] at hq
    unfold Sp.test
    simp only [he, nc_t]
    exact hq.congr' ((eventually_ge_atTop L).mono fun l h => ((hfin l h).1 t ht).symm)

end HC10
end
