import Descent178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)
def gauss (p : K[X]) (n : ℕ) (r : ℝ) := gaussNorm v r p / r^n

theorem gauss_cont (p : K[X]) (n : ℕ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (gauss v p n) (Set.Icc a b) := by
  have h : Continuous (fun r : ℝ => gaussNorm v r p) := by
    by_cases hs : p.support.Nonempty
    · simp only [gaussNorm,dite_eq_left hs]
      refine Continuous.finset_sup'_apply (f := fun i r => v (p.coeff i) * r ^ i) hs ?_
      intro i _
      fun_prop
    · simp only [gaussNorm,dite_eq_right hs]
      exact continuous_const
  exact h.continuousOn.div (continuous_id.pow n).continuousOn
    (fun _ hr => pow_ne_zero _ (lt_of_lt_of_le ha hr.1).ne')

theorem gauss_bound (p : K[X]) (n : ℕ) {a b r : ℝ} (ha : 0 < a)
    (hr : r ∈ Set.Icc a b) :
    gauss v p n r ≤ max (gauss v p n a) (gauss v p n b) := by
  have h := lt_of_lt_of_le ha hr.1
  have hb := lt_of_lt_of_le h hr.2
  obtain ⟨i,hi⟩ := exists_eq_gaussNorm v r p
  unfold gauss
  rw [hi,mul_div_assoc]
  rcases le_total n i with e|e
  · apply le_max_of_le_right
    apply le_trans _ (div_le_div_of_nonneg_right (le_gaussNorm v p hb.le i) (by positivity))
    rw [mul_div_assoc,div_eq_mul_inv,div_eq_mul_inv,← pow_sub₀ _ h.ne' e,← pow_sub₀ _ hb.ne' e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le hr.2 _) (v.nonneg _)
  · apply le_max_of_le_left
    apply le_trans _ (div_le_div_of_nonneg_right (le_gaussNorm v p ha.le i) (by positivity))
    rw [mul_div_assoc,← inv_div,← inv_div (a^n),div_eq_mul_inv,div_eq_mul_inv,← pow_sub₀ _ h.ne' e,← pow_sub₀ _ ha.ne' e]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos ha (n-i)) (pow_le_pow_left₀ ha.le hr.1 _) |> fun u => by simpa only [one_div] using u) (v.nonneg _)
#print axioms gauss_bound
#print axioms gauss_cont
