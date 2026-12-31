import Conjectures.TriangleLogSaving.Eg05.Frequency
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05.Fourier

variable {ι κ : Type*}

lemma cs_prod (S : Finset ι) (v w : ι → ℂ) :
    ‖∑ i ∈ S, v i * w i‖^2 ≤ (∑ i ∈ S, ‖v i‖^2) * ∑ i ∈ S, ‖w i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma cs (S : Finset ι) (v : ι → ℂ) :
    ‖∑ i ∈ S, v i‖^2 ≤ S.card * ∑ i ∈ S, ‖v i‖^2 := by
  simpa using cs_prod S (fun _ => 1) v

lemma cs_mixed (S : Finset ι) {f g : ι → ℝ} {v : ι → ℂ} {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (h : ∀ i ∈ S, r * ‖v i‖^2 ≤ c*(f i*g i)) :
    r * ‖∑ i ∈ S, v i‖^2 ≤ c*((∑ i ∈ S, f i)*(∑ i ∈ S, g i)) := by
  have h1 (i) (hi : i ∈ S) :
      Real.sqrt r * ‖v i‖ ≤ Real.sqrt c * (Real.sqrt (f i)*Real.sqrt (g i)) := by
    have he := Real.sqrt_le_sqrt (h _ hi)
    rwa [Real.sqrt_mul hr, Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul hc,
      Real.sqrt_mul (hf _ hi)] at he
  have h2 : Real.sqrt r * ‖∑ i ∈ S, v i‖ ≤
      Real.sqrt c * ∑ i ∈ S, Real.sqrt (f i)*Real.sqrt (g i) := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.sqrt_nonneg r)).trans ?_
    rw [mul_sum,mul_sum]
    exact sum_le_sum h1
  have h3 := pow_le_pow_left₀ (by positivity) h2 2
  rw [mul_pow,Real.sq_sqrt hr,mul_pow,Real.sq_sqrt hc] at h3
  refine h3.trans (mul_le_mul_of_nonneg_left ?_ hc)
  refine (sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (f i))
    (fun i => Real.sqrt (g i))).trans_eq ?_
  exact congrArg₂ (· * ·) (sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi))
    (sum_congr rfl fun i hi => Real.sq_sqrt (hg i hi))

variable [DecidableEq κ]

def collect (S : Finset ι) (a : ι → κ) (w : ι → ℂ) (k : κ) :=
  ∑ i ∈ S.filter (fun i => a i = k), w i

variable {S : Finset ι} {T : Finset κ} {a : ι → κ}

lemma collect_sum (h : ∀ i ∈ S, a i ∈ T) (w : ι → ℂ) (f : κ → ℂ) :
    ∑ k ∈ T, collect S a w k * f k = ∑ i ∈ S, w i * f (a i) := by
  rw [← sum_fiberwise_of_maps_to h (fun i => w i * f (a i))]
  exact sum_congr rfl fun k _ => by
    rw [collect,sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma collect_sum_left (h : ∀ i ∈ S, a i ∈ T) (w : ι → ℂ) (f : κ → ℂ) :
    ∑ k ∈ T, f k * collect S a w k = ∑ i ∈ S, f (a i) * w i := by
  simpa only [mul_comm] using collect_sum h w f

lemma collect_eq (hi : Set.InjOn a ↑S) (w : ι → ℂ) {i : ι} (h : i ∈ S) :
    collect S a w (a i) = w i := by
  unfold collect
  apply sum_eq_single_of_mem i (show i ∈ S.filter (fun j => a j = a i) from mem_filter.mpr ⟨h,rfl⟩)
  exact fun j hj he => (he (hi (mem_filter.mp hj).1 h (mem_filter.mp hj).2)).elim

lemma collect_zero (w : ι → ℂ) {k : κ} (hk : k ∉ S.image a) :
    collect S a w k = 0 := by
  apply sum_eq_zero
  intro i hi
  exact (hk (mem_image.mpr ⟨i,(mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)).elim

lemma collect_sq_le (h : ∀ i ∈ S, a i ∈ T) (w : ι → ℂ) (r : κ → ℝ)
    (hr : ∀ k ∈ T, ((S.filter fun i => a i = k).card : ℝ) ≤ r k) :
    ∑ k ∈ T, ‖collect S a w k‖^2 ≤ ∑ i ∈ S, r (a i)*‖w i‖^2 := by
  rw [← sum_fiberwise_of_maps_to h (fun i => r (a i)*‖w i‖^2)]
  apply sum_le_sum
  intro k hk
  refine (cs _ w).trans ?_
  refine (mul_le_mul_of_nonneg_right (hr _ hk) (by positivity)).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

lemma collect_sq (h : ∀ i ∈ S, a i ∈ T) (hi : Set.InjOn a ↑S) (w : ι → ℂ) :
    ∑ k ∈ T, ‖collect S a w k‖^2 = ∑ i ∈ S, ‖w i‖^2 := by
  have hS : S.image a ⊆ T := image_subset_iff.mpr h
  rw [← sum_subset hS (fun k _ hk => by rw [collect_zero w hk]; simp),sum_image hi]
  exact sum_congr rfl fun _ h => by rw [collect_eq hi _ h]

end EG05.Fourier
end
