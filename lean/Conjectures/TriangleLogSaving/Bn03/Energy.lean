import Conjectures.TriangleLogSaving.Bn03.Gram

/-! Duality for the finite family of selected intervals. We square the
moments before dividing by their lengths, so a single scale suffices. -/
noncomputable section
namespace WindowBN
open VariationBI MeasureTheory

def raw (f : ℝ → ℂ) (l r : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∫ t in l n..r n, f t * wave n t

def closedWindow (X : ℕ) := Set.Icc (-(9/10)*(X:ℝ)) (9/10*(X:ℝ))

def allowed (l r : ℕ → ℝ) (n : ℕ) : Prop :=
  -(9/10)*(n:ℝ) ≤ l n ∧ l n ≤ r n ∧ r n ≤ 9/10*(n:ℝ)

private theorem moment_pair {X : ℕ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (closedWindow X))
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 X)
    {l r : ℕ → ℝ} (hl : ∀ n ∈ S, allowed l r n) (b : ℕ → ℂ) :
    Integrable (fun t => f t * packet S l r b t) (volume.restrict (window X)) ∧
    (∫ t in window X, f t * packet S l r b t) = ∑ n ∈ S, b n * raw f l r n := by
  let g (n : ℕ) (t : ℝ) := b n * (Set.Ioc (l n) (r n)).indicator (fun u => f u * wave n u) t
  have hi (n : ℕ) : Integrable (g n) (volume.restrict (window X)) := by
    have hc : ContinuousOn (fun t => f t * wave n t) (closedWindow X) :=
      hf.mul (Continuous.continuousOn (by unfold wave; fun_prop))
    unfold g
    refine Integrable.const_mul (Integrable.indicator ?_ measurableSet_Ioc) _
    exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have he : (fun t => f t * packet S l r b t) = fun t => ∑ n ∈ S, g n t := by
    funext t
    unfold packet g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by rw [Set.indicator_mul_right, mul_left_comm]
  rw [he]
  refine ⟨integrable_finsetSum S (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum S (fun n _ => hi n)]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨ha,hb,hc⟩ := hl n hn
  have hnx : (n:ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp (hS hn)).2
  have hsub : Set.Ioc (l n) (r n) ⊆ window X := Set.Ioc_subset_Ioc (by linarith) (by linarith)
  unfold g raw
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_self_of_subset_right hsub, intervalIntegral.integral_of_le hb]

theorem mean_window {X : ℕ} (hx : 0 < X) {M : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (closedWindow X)) (hf' : ∀ t ∈ closedWindow X, ‖f t‖ ≤ M)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 X)
    {l r : ℕ → ℝ} (hl : ∀ n ∈ S, allowed l r n) :
    (∑ n ∈ S, ‖raw f l r n‖^2) ≤ 16 * (X:ℝ)^2 * height X * M^2 := by
  let E := ∑ n ∈ S, ‖raw f l r n‖^2
  let b := fun n => star (raw f l r n)
  let g := packet S l r b
  let G := 8 * (X:ℝ) * height X
  have hh : 0 < height X := lt_of_lt_of_le zero_lt_one (height_ge_one (by positivity))
  have hG : 0 < G := by unfold G; positivity
  obtain ⟨hg,hb⟩ := gram_window hS l r b
  have hg' : (∫ t in window X, ‖g t‖^2) ≤ G * E := by
    simpa only [b, norm_star] using hb
  obtain ⟨hi,he⟩ := moment_pair hf hS hl b
  have hr : (∫ t in window X, (f t * g t).re) = E := by
    have h : (∫ t in window X, (f t * g t).re) = (∫ t in window X, f t * g t).re :=
      integral_re hi
    rw [h, he, Complex.re_sum]
    simp only [E, b, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hconst : Integrable (fun _ : ℝ => G^2*M^2) (volume.restrict (window X)) := by
    unfold window
    exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hleft : Integrable (fun t => (f t * g t).re) (volume.restrict (window X)) := hi.re
  have hineq : (∫ t in window X, (2*G)*(f t * g t).re) ≤
      ∫ t in window X, (G^2*M^2 + ‖g t‖^2) := by
    refine setIntegral_mono_on (hleft.const_mul _) (hconst.add hg) measurableSet_Ioc ?_
    intro t ht
    have ht' : t ∈ closedWindow X := Set.Ioc_subset_Icc_self ht
    have hu : (f t * g t).re ≤ M * ‖g t‖ :=
      (Complex.re_le_norm _).trans ((norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_right (hf' t ht') (norm_nonneg _)))
    linarith only [mul_le_mul_of_nonneg_left hu hG.le, sq_nonneg (G*M - ‖g t‖)]
  rw [integral_const_mul, hr, integral_add hconst hg, setIntegral_const, smul_eq_mul] at hineq
  have hvol : volume.real (window X) ≤ 2 * (X:ℝ) := by
    rw [window, Real.volume_real_Ioc]
    exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) X]) (by positivity)
  have hv := mul_le_mul_of_nonneg_right hvol (show 0 ≤ G^2*M^2 by positivity)
  have hE : G*E ≤ 2 * (X:ℝ)* (G^2*M^2) := by linarith only [hineq, hg', hv]
  apply le_of_mul_le_mul_left _ hG
  exact hE.trans (by unfold G; exact le_of_eq (by ring))

end WindowBN
end
