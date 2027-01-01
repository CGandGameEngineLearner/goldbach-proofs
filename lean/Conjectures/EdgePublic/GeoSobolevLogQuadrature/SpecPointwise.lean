import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecBands
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartWindow
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartEnergy
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Count

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory Finset

def CapPointwiseAt (C U : ℝ) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → S 2, CapScale.Opt 0 x →
    ∀ a : S 2, (∀ i, (x i).val ≠ -a.val) →
    let R := Real.sqrt n
    ∀ t : ℝ, 0 < t → t ≤ 1/8 → U ≤ R*t →
      |nu (coord a R ∘ x) R (window (R*t))| ≤ C * (R*t) ^ (-(1:ℝ)/16)

def CapPointwise : Prop := ∃ C : ℝ, 0 < C ∧ CapPointwiseAt C 1

theorem cap_energy (h : CapPointwise) : SpecCapEnergy := by
  obtain ⟨C,hc,hh⟩ := h
  refine ⟨C^2,by positivity,?_⟩
  intro n hn x ho t ht ht' hT
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  unfold GCV.energy
  suffices (∫ a, (GCV.fluct x (cap t) a)^2 ∂sigma 2) ≤
      ∫ _ : S 2, C^2 * (Real.sqrt n * t) ^ (-(1:ℝ)/8) ∂sigma 2 by
    simpa only [integral_const,probReal_univ,one_smul] using this
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const _)
  filter_upwards [avoids_poles x] with a ha
  rw [chart_fluct x ha hR he.symm ht ht']
  have hu := pow_le_pow_left₀ (abs_nonneg _) (hh n hn x ho a ha t ht ht' hT) 2
  rw [sq_abs,mul_pow,← Real.rpow_mul_natCast (mul_pos hR ht).le,
    show -(1:ℝ)/16 * ↑(2:ℕ) = -(1:ℝ)/8 by norm_num] at hu
  exact hu

lemma spec_cap_background {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/8) :
    0 ≤ GCV.mean (cap t) ∧ GCV.mean (cap t) ≤ t^2 := by
  refine ⟨GCV.mean_nonneg fun _ _ => bump_nonneg _,?_⟩
  have hu : 0 ≤ 1 - 2*t^2 := by nlinarith
  have hv : 1 - 2*t^2 ≤ 1 := by linarith [sq_nonneg t]
  have h : GCV.mean (cap t) ≤ GCV.mean (GCV.capK (1-2*t^2)) := by
    apply integral_mono_ae (spec_cap_test ht).it (GCV.test_cap _).it
    filter_upwards with u
    unfold GCV.capK
    split
    · exact bump_le_one _
    · rename_i h
      exact le_of_eq (spec_cap_zero ht (le_of_not_ge h))
  rw [spec_cap_mean hu hv] at h
  linarith

lemma spec_cap_particles {n : ℕ} (x : Fin n → S 2) (a : S 2)
    (ha : ∀ i, (x i).val ≠ -a.val) {R T : ℝ} (hR : 0 < R) (hT : 1 ≤ T) :
    let s := univ.filter fun i => ‖coord a R (x i)‖ ≤ 2*T
    (∀ i ∈ s, dist (x i) a * R ≤ 2*T) ∧
    (0 ≤ ∑ i, window T ((coord a R ∘ x) i)) ∧
    (∑ i, window T ((coord a R ∘ x) i)) ≤ s.card := by
  intro s
  have hp : 0 < T := by linarith
  refine ⟨?_,sum_nonneg fun _ _ => bump_nonneg _,?_⟩
  · intro i hi
    have he := chart_center a hR (coord a R (x i))
    rw [chart_coord a hR (ha i)] at he
    rw [he]
    exact (div_le_self (norm_nonneg _) (b_ge_one _ _)).trans (mem_filter.mp hi).2
  · have he : (∑ i, window T ((coord a R ∘ x) i)) =
        ∑ i ∈ s, window T ((coord a R ∘ x) i) := by
      symm
      apply sum_subset (subset_univ s)
      intro i hi h
      have hl : 2*T < ‖coord a R (x i)‖ :=
        lt_of_not_ge (fun hy => h (mem_filter.mpr ⟨hi,hy⟩))
      apply bump_eq_zero
      apply (le_div_iff₀ (by positivity : 0 < T^2)).mpr
      rw [Function.comp_apply]
      nlinarith
    rw [he]
    have hb : (∑ i ∈ s, window T ((coord a R ∘ x) i)) ≤ ∑ _i ∈ s, (1:ℝ) :=
      sum_le_sum fun _ _ => bump_le_one _
    simpa using hb

theorem cap_pointwise_of_large {C U : ℝ} (hc : 0 < C) (hu : 1 ≤ U)
    (h : CapPointwiseAt C U) : CapPointwise := by
  obtain ⟨D,hd,hD⟩ := cap_count
  have hu' : 0 < U := by linarith
  let A := (4*D+1)*U^2
  have ha : 0 < A := by unfold A; positivity
  let e := -(1:ℝ)/16
  have hue : 0 < U^e := by positivity
  refine ⟨C + A/U^e,by positivity,?_⟩
  intro n hn x ho z hz R t ht ht' hT
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  by_cases h₁ : U ≤ R*t
  · exact (h n hn x ho z hz t ht ht' h₁).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hl : (R*t)^2 ≤ U^2 := pow_le_pow_left₀ (by positivity) (le_of_not_ge h₁) 2
  obtain ⟨hs,hlo,hhi⟩ := spec_cap_particles x z hz hR hT
  have hb := hhi.trans (hD hn x ho z (2*(R*t)) (by linarith) _ hs)
  obtain ⟨hm,hm'⟩ := spec_cap_background ht ht'
  have hq := mul_le_mul_of_nonneg_left hm' (sq_nonneg R)
  have hval : |nu (coord z R ∘ x) R (window (R*t))| ≤ A := by
    rw [nu,chart_mean z hR ht ht']
    unfold A
    apply abs_sub_le_iff.mpr
    constructor
    · nlinarith only [hb,mul_nonneg (sq_nonneg R) hm,
        mul_le_mul_of_nonneg_left hl hd.le,sq_nonneg U]
    · nlinarith only [hq,hl,hlo,mul_nonneg hd.le (sq_nonneg U)]
  have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos hR ht) (le_of_not_ge h₁)
    (by norm_num [e] : e ≤ 0)
  calc
    _ ≤ A := hval
    _ = A/U^e * U^e := (div_mul_cancel₀ _ hue.ne').symm
    _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hc.le) hpow hue.le (by positivity)

theorem cap_pointwise_chart {C U : ℝ} (hc : 0 < C) (hu : 1 ≤ U)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ (a : S 2) (y : Fin n → ℂ),
      CapScale.Opt 0 (chart a (Real.sqrt n) ∘ y) → maximal (Real.sqrt n) y →
      ∀ T : ℝ, U ≤ T → T ≤ Real.sqrt n / 8 →
        |nu y (Real.sqrt n) (window T)| ≤ C * T ^ (-(1:ℝ)/16)) : CapPointwise := by
  apply cap_pointwise_of_large hc hu
  intro n hn x ho a ha R t ht ht' hT
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  refine h n hn a (coord a R ∘ x) ?_ (coord_maximal ho hR ha) (R*t) hT
    (by linarith [mul_le_mul_of_nonneg_left ht' hR.le])
  rwa [chart_coords hR ha]

theorem cap_pointwise_plane {C U : ℝ} (hc : 0 < C) (hu : 1 ≤ U)
    (h : ∀ (n : ℕ), 2 ≤ n → ∀ R : ℝ, 0 < R → (n:ℝ) = R^2 →
      ∀ y : Fin n → ℂ, maximal R y → ∀ T : ℝ, U ≤ T → T ≤ R/8 →
        |nu y R (window T)| ≤ C * T ^ (-(1:ℝ)/16)) : CapPointwise := by
  apply cap_pointwise_of_large hc hu
  intro n hn x ho a ha R t ht ht' hT
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 < R := Real.sqrt_pos.mpr hp
  exact h n hn R hR (Real.sq_sqrt hp.le).symm _ (coord_maximal ho hR ha) (R*t) hT
    (by linarith [mul_le_mul_of_nonneg_left ht' hR.le])

end GSQ
