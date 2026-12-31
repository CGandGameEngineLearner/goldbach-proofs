import Mathlib
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.SphereGeom
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.NewtonShell
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.MobiusHarnack
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.BoundaryInversion
import Conjectures.EdgePublic.GeoNewtonianCapEndpoint.RieszPosDef

noncomputable section

open Set Function Metric MeasureTheory Real Filter
open scoped Topology Pointwise ENNReal NNReal BigOperators

namespace Conjectures.EdgePublic.GeoNewtonianCapEndpoint

/-! ### Newtonian (`s = d - 1`) minimizers: energy, separation, L1 potential, and eq. (12) -/

/-- Micro-scale spacing `h(N) = N^(-1/d)`. -/
def hScale (d N : ℕ) : ℝ := (N : ℝ) ^ (-(1 : ℝ) / (d : ℝ))

lemma hScale_pos {d N : ℕ} (hN : 1 ≤ N) : 0 < hScale d N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

lemma hScale_le_one {d N : ℕ} (hN : 1 ≤ N) : hScale d N ≤ 1 := by
  unfold hScale
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg d))

lemma hScale_pow_d {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (hScale d N) ^ d = (N : ℝ)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdne : (d : ℝ) ≠ 0 := by positivity
  unfold hScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hexp : -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 := by field_simp [hdne]
  rw [hexp, Real.rpow_neg_one]

lemma hScale_rpow_neg_s {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (hScale d N) ^ (-((d : ℝ) - 1)) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hdne : (d : ℝ) ≠ 0 := by positivity
  unfold hScale
  rw [← Real.rpow_mul hNpos.le]
  congr 1; field_simp [hdne]

lemma inv_hScale_pow_sub_one {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) :
    (hScale d N)⁻¹ ^ (d - 1) = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hpos := hScale_pos (d := d) hN
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hpos.le,
    Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  exact hScale_rpow_neg_s hd hN

/-- Newtonian pair energy on `S^d`. -/
def newtonCost (d N : ℕ) (x : Fin N → Sphere d) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i = j then 0 else ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1))

/-- Global Newtonian minimizer among injective `N`-point configurations on `S^d`. -/
def IsNewtonMinimizer (d N : ℕ) (x : Fin N → Sphere d) : Prop :=
  Function.Injective x ∧ ∀ y : Fin N → Sphere d, Function.Injective y → newtonCost d N x ≤ newtonCost d N y

/-- Excluded potential (omitting point `i`). -/
def U_exc (d N : ℕ) (x : Fin N → Sphere d) (i : Fin N) (z : E d) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ‖z - (x j).1‖ ^ (-((d : ℝ) - 1))

/-- Full Newtonian potential of the configuration `x`. -/
def U_full (d N : ℕ) (x : Fin N → Sphere d) (z : E d) : ℝ :=
  ∑ j : Fin N, ‖z - (x j).1‖ ^ (-((d : ℝ) - 1))

lemma sum_U_exc_eq_cost (d N : ℕ) (x : Fin N → Sphere d) :
    ∑ i : Fin N, U_exc d N x i (x i).1 = newtonCost d N x := by
  unfold newtonCost U_exc
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [hne]

/-- Single-point replacement variational inequality for a Newtonian minimizer. -/
lemma minimizer_pot_le {d N : ℕ} {x : Fin N → Sphere d} (hx : IsNewtonMinimizer d N x)
    (i : Fin N) (w : Sphere d) (hw : ∀ j : Fin N, j ≠ i → w ≠ x j) :
    U_exc d N x i (x i).1 ≤ U_exc d N x i w.1 := by
  let y : Fin N → Sphere d := Function.update x i w
  have hy_inj : Function.Injective y := by
    intro a b hab
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
    · dsimp only [y] at hab
      rw [ha, Function.update_self, Function.update_of_ne hb] at hab
      exact absurd hab (hw b hb)
    · dsimp only [y] at hab
      rw [hb, Function.update_self, Function.update_of_ne ha] at hab
      exact absurd hab.symm (hw a ha)
    · dsimp only [y] at hab
      rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
      exact hx.1 hab
  have hcost := hx.2 y hy_inj
  -- Compute `newtonCost d N y - newtonCost d N x = 2 * (U_exc x i w - U_exc x i (x i))`
  have hdiff : newtonCost d N y - newtonCost d N x =
      2 * (U_exc d N x i w.1 - U_exc d N x i (x i).1) := by
    unfold newtonCost U_exc
    rw [← Finset.sum_sub_distrib]
    have hsplit : ∀ f : Fin N → ℝ, ∑ a : Fin N, f a = f i + ∑ a ∈ Finset.univ.erase i, f a :=
      fun f => (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
    rw [hsplit]
    have hi_term : (∑ j : Fin N, if i = j then 0 else ‖(y i).1 - (y j).1‖ ^ (-((d : ℝ) - 1))) -
        (∑ j : Fin N, if i = j then 0 else ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1))) =
        (∑ j ∈ Finset.univ.erase i, ‖w.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) -
        (∑ j ∈ Finset.univ.erase i, ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1))) := by
      congr 1
      · rw [hsplit]; simp only [ite_true, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [y, hne.symm, ite_false, Function.update_self, Function.update_of_ne hne]
      · rw [hsplit]; simp only [ite_true, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [hne.symm, ite_false]
    have hother : ∑ a ∈ Finset.univ.erase i,
        ((∑ j : Fin N, if a = j then 0 else ‖(y a).1 - (y j).1‖ ^ (-((d : ℝ) - 1))) -
         (∑ j : Fin N, if a = j then 0 else ‖(x a).1 - (x j).1‖ ^ (-((d : ℝ) - 1)))) =
        (∑ j ∈ Finset.univ.erase i, ‖w.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) -
        (∑ j ∈ Finset.univ.erase i, ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hne : a ≠ i := (Finset.mem_erase.mp ha).1
      rw [← Finset.sum_sub_distrib, hsplit]
      have htail : ∑ j ∈ Finset.univ.erase i,
          ((if a = j then (0 : ℝ) else ‖(y a).1 - (y j).1‖ ^ (-((d : ℝ) - 1))) -
           (if a = j then 0 else ‖(x a).1 - (x j).1‖ ^ (-((d : ℝ) - 1)))) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp only [y, Function.update_of_ne hne, Function.update_of_ne hjne, sub_self]
      rw [htail, add_zero]
      simp only [y, hne, ite_false, Function.update_self, Function.update_of_ne hne, norm_sub_rev (x a).1]
    rw [hi_term, hother]; ring
  linarith

/-- Every minimizer point satisfies `U_exc i (x i) ≤ N - 1`. -/
lemma minimizer_pot_le_N_sub_one {d N : ℕ} (hd : 2 ≤ d) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) (i : Fin N) :
    U_exc d N x i (x i).1 ≤ (N : ℝ) - 1 := by
  have : NullSingletonClass (σ d) := sigma_nullSingletonClass hd
  have hae : ∀ᵐ w ∂(σ d), U_exc d N x i (x i).1 ≤ U_exc d N x i w.1 := by
    have hnull : (σ d) ((Finset.univ.erase i).image x : Set (Sphere d)) = 0 :=
      Set.Finite.measure_zero (Finset.finite_toSet _) (σ d)
    have hmem : ∀ᵐ w ∂(σ d), w ∉ ((Finset.univ.erase i).image x : Set (Sphere d)) := by
      rw [ae_iff]
      convert hnull using 2
      ext w; simp
    filter_upwards [hmem] with w hw
    refine minimizer_pot_le hx i w fun j hj heq => hw ?_
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_erase]
    exact ⟨j, ⟨hj, Finset.mem_univ j⟩, heq.symm⟩
  have hint : Integrable (fun w : Sphere d => U_exc d N x i w.1) (σ d) :=
    integrable_finsetSum (Finset.univ.erase i) fun j _ =>
      (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
        (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])
  have hle := integral_mono_ae (integrable_const _) hint hae
  rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hle
  have hval : ∫ w : Sphere d, U_exc d N x i w.1 ∂(σ d) = (N : ℝ) - 1 := by
    unfold U_exc
    rw [integral_finsetSum (Finset.univ.erase i) fun j _ =>
      (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
        (Eventually.of_forall fun w => by dsimp only; rw [norm_sub_rev])]
    have heach : ∀ j ∈ Finset.univ.erase i,
        ∫ w : Sphere d, ‖w.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) = 1 := fun j _ => by
      have h1 := (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).2
      simpa only [norm_sub_rev] using h1
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hN1 : 1 ≤ N := Fin.pos i
    rw [Nat.cast_sub hN1, Nat.cast_one]
  linarith

lemma cost_le_N_mul_sub_one {d N : ℕ} (hd : 2 ≤ d) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) :
    newtonCost d N x ≤ (N : ℝ) * ((N : ℝ) - 1) := by
  rw [← sum_U_exc_eq_cost]
  calc ∑ i : Fin N, U_exc d N x i (x i).1
      ≤ ∑ _ : Fin N, ((N : ℝ) - 1) := Finset.sum_le_sum fun i _ => minimizer_pot_le_N_sub_one hd hx i
    _ = (N : ℝ) * ((N : ℝ) - 1) := by simp; ring

/-! ### Energy lower bound via inward smeared spheres and Riesz positive definiteness -/

/-- Explicit energy deficit constant `C_en d = 4^(d-1) + d`. -/
def C_en (d : ℕ) : ℝ := (4 : ℝ) ^ (d - 1) + (d : ℝ)

lemma C_en_pos (d : ℕ) : 0 < C_en d := by unfold C_en; positivity

/-- Universal Newtonian energy lower bound for ANY injective `N`-point configuration on `S^d` (`N ≥ 2`):
`newtonCost d N x ≥ N^2 - C_en d * N^(2 - 1/d)`. -/
theorem cost_ge_sq_sub {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hinj : Function.Injective x) :
    (N : ℝ) ^ 2 - C_en d * (N : ℝ) ^ (2 - 1 / (d : ℝ)) ≤ newtonCost d N x := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs_pos : 0 < (d : ℝ) - 1 := by linarith
  have : NullSingletonClass (σ d) := sigma_nullSingletonClass hd
  let ρ : ℝ := (1 / 2 : ℝ) * hScale d N
  have hρ_pos : 0 < ρ := mul_pos (by norm_num) (hScale_pos (by omega))
  have hρ_le : ρ ≤ 1 / 2 := by
    have := hScale_le_one (d := d) (N := N) (by omega); dsimp [ρ]; linarith
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let r0 : ℝ := ρ / 2
  have hr0_pos : 0 < r0 := half_pos hρ_pos
  let c : Fin N → E d := fun i => (1 - ρ) • (x i).1
  let mapSph : E d → ℝ → Sphere d → E d := fun ctr rad y => ctr + rad • y.1
  have hmap_meas : ∀ (ctr : E d) (rad : ℝ), Measurable (mapSph ctr rad) := fun ctr rad =>
    measurable_const.add (continuous_subtype_val.measurable.const_smul rad)
  have hmap_inj : ∀ (ctr : E d) {rad : ℝ}, rad ≠ 0 → Function.Injective (mapSph ctr rad) :=
    fun ctr rad hrad y1 y2 h => by
      dsimp [mapSph] at h
      have h1 : rad • y1.1 = rad • y2.1 := add_left_cancel h
      exact Subtype.ext (smul_right_injective (E d) hrad h1)
  let μi : Fin N → Measure (E d) := fun i => (σ d).map (mapSph (c i) r0)
  let μ : Measure (E d) := Measure.sum μi
  let ν0 : Measure (E d) := (σ d).map Subtype.val
  let ν : Measure (E d) := (N : ℝ≥0∞) • ν0
  -- Finiteness and `NullSingletonClass` for `μ` and `ν`
  have hμi_prob : ∀ i : Fin N, IsProbabilityMeasure (μi i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hmap_meas (c i) r0).aemeasurable).mpr inferInstance
  have hν0_prob : IsProbabilityMeasure ν0 :=
    (Measure.isProbabilityMeasure_map_iff continuous_subtype_val.measurable.aemeasurable).mpr inferInstance
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.natCast_lt_top N
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    simp only [ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.natCast_lt_top N
  have hμi_null : ∀ i : Fin N, NullSingletonClass (μi i) := fun i => ⟨fun z => by
    rw [Measure.map_apply (hmap_meas (c i) r0) (measurableSet_singleton z)]
    refine Set.Subsingleton.measure_zero ?_ (σ d)
    intro y1 hy1 y2 hy2
    exact hmap_inj (c i) hr0_pos.ne' (hy1.trans hy2.symm)⟩
  have hμ_null : NullSingletonClass μ := ⟨fun z => by
    rw [Measure.sum_apply _ (measurableSet_singleton z)]
    simp [fun i => (hμi_null i).measure_singleton z]⟩
  have hν_null : NullSingletonClass ν := ⟨fun z => by
    simp only [ν, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have h0 : ν0 {z} = 0 := by
      rw [Measure.map_apply continuous_subtype_val.measurable (measurableSet_singleton z)]
      refine Set.Subsingleton.measure_zero ?_ (σ d)
      intro y1 hy1 y2 hy2; exact Subtype.ext (hy1.trans hy2.symm)
    rw [h0, mul_zero]⟩
  -- Shell integral against `μi i` and against `ν`
  have hint_μi : ∀ (i : Fin N) (z : E d),
      Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) (μi i) ∧
      ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂(μi i) = (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) := by
    intro i z
    have hsh := newton_shell_sphere hd (c i) z hr0_pos
    have hmeas : AEStronglyMeasurable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) (μi i) :=
      (by fun_prop : Measurable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1)))).aestronglyMeasurable
    have hcomp : Integrable (fun y : Sphere d => ‖z - mapSph (c i) r0 y‖ ^ (-((d : ℝ) - 1))) (σ d) :=
      hsh.1.congr (Eventually.of_forall fun y => by dsimp only [mapSph]; rw [norm_sub_rev])
    refine ⟨(integrable_map_measure hmeas (hmap_meas (c i) r0).aemeasurable).mpr hcomp, ?_⟩
    rw [integral_map (hmap_meas (c i) r0).aemeasurable hmeas]
    have heq : ∫ y : Sphere d, ‖z - mapSph (c i) r0 y‖ ^ (-((d : ℝ) - 1)) ∂(σ d) =
        ∫ y : Sphere d, ‖(c i + r0 • y.1) - z‖ ^ (-((d : ℝ) - 1)) ∂(σ d) :=
      integral_congr_ae (Eventually.of_forall fun y => by dsimp only [mapSph]; rw [norm_sub_rev])
    rw [heq, hsh.2, norm_sub_rev (c i) z]
  have hint_ν : ∀ (z : E d), ‖z‖ ≤ 1 →
      Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) ν ∧
      ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂ν = (N : ℝ) := by
    intro z hz
    have hsh := newton_shell_inner hd hz
    have hmeas : AEStronglyMeasurable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) ν0 :=
      (by fun_prop : Measurable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1)))).aestronglyMeasurable
    have h0 : Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) ν0 :=
      (integrable_map_measure hmeas continuous_subtype_val.measurable.aemeasurable).mpr hsh.1
    refine ⟨h0.smul_measure (ENNReal.natCast_ne_top N), ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul,
      integral_map continuous_subtype_val.measurable.aemeasurable hmeas, hsh.2, mul_one]
  -- Support norm bounds: every `z` in support of `μ` or `ν` has `‖z‖ ≤ 1`
  have hμi_norm : ∀ i : Fin N, ∀ᵐ z ∂(μi i), ‖z‖ ≤ 1 := fun i => by
    rw [ae_map_iff (hmap_meas (c i) r0).aemeasurable (isClosed_le continuous_norm continuous_const).measurableSet]
    refine Eventually.of_forall fun y => ?_
    dsimp [mapSph, c]
    calc ‖(1 - ρ) • (x i).1 + r0 • y.1‖ ≤ ‖(1 - ρ) • (x i).1‖ + ‖r0 • y.1‖ := norm_add_le _ _
      _ = (1 - ρ) + r0 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos h1ρ_pos, abs_of_pos hr0_pos, norm_sphere_val (x i), norm_sphere_val y, mul_one, mul_one]
      _ ≤ 1 := by dsimp [r0]; linarith
  have hμ_norm : ∀ᵐ z ∂μ, ‖z‖ ≤ 1 := by
    rw [Measure.ae_sum_iff]; exact hμi_norm
  have hν_norm : ∀ᵐ z ∂ν, ‖z‖ ≤ 1 := by
    have h0 : ∀ᵐ z ∂ν0, ‖z‖ ≤ 1 := by
      rw [ae_map_iff continuous_subtype_val.measurable.aemeasurable
        (isClosed_le continuous_norm continuous_const).measurableSet]
      exact Eventually.of_forall fun y => by rw [norm_sphere_val y]
    exact Measure.ae_smul_measure h0 _
  -- Integrability and exact evaluation for `riesz_pos_def_measures_real`
  have hμ_sum_int : ∀ (z : E d), Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) μ ∧
      ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂μ = ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) := by
    intro z
    have hf : ∀ i : Fin N, Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) (μi i) :=
      fun i => (hint_μi i z).1
    have hsum_int : Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) μ :=
      integrable_sum_measure hf (hasSum_fintype _).summable
    refine ⟨hsum_int, ?_⟩
    rw [integral_sum_measure hsum_int, tsum_fintype]
    exact Finset.sum_congr rfl fun i _ => (hint_μi i z).2
  have hcont_pot : Continuous (fun z : E d => ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1))) :=
    continuous_finsetSum Finset.univ fun i _ =>
      Continuous.rpow_const (continuous_const.max (continuous_id.sub continuous_const).norm) fun _ =>
        Or.inl (lt_of_lt_of_le hr0_pos (le_max_left _ _)).ne'
  have hpot_bdd : ∀ z : E d, ‖∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1))‖ ≤
      (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) := fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_trans hr0_pos.le (le_max_left _ _)) _)]
    calc ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1))
        ≤ ∑ _ : Fin N, r0 ^ (-((d : ℝ) - 1)) := Finset.sum_le_sum fun i _ =>
          Real.rpow_le_rpow_of_nonpos hr0_pos (le_max_left _ _) (by linarith)
      _ = (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) := by simp
  have hμμ₂ : Integrable (fun z : E d => ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂μ) μ := by
    have heq : (fun z : E d => ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂μ) =
        fun z => ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) :=
      funext fun z => (hμ_sum_int z).2
    rw [heq]
    exact (integrable_const ((N : ℝ) * r0 ^ (-((d : ℝ) - 1)))).mono' hcont_pot.aestronglyMeasurable
      (Eventually.of_forall hpot_bdd)
  have hνμ₁ : ∀ᵐ z ∂μ, Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) ν :=
    hμ_norm.mono fun z hz => (hint_ν z hz).1
  have hνμ₂ : Integrable (fun z : E d => ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂ν) μ :=
    (integrable_const (N : ℝ)).congr (hμ_norm.mono fun z hz => ((hint_ν z hz).2).symm)
  have hνν₁ : ∀ᵐ z ∂ν, Integrable (fun y : E d => ‖z - y‖ ^ (-((d : ℝ) - 1))) ν :=
    hν_norm.mono fun z hz => (hint_ν z hz).1
  have hνν₂ : Integrable (fun z : E d => ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂ν) ν :=
    (integrable_const (N : ℝ)).congr (hν_norm.mono fun z hz => ((hint_ν z hz).2).symm)
  have hpd := RieszPosDef.riesz_pos_def_measures_real hs_pos μ ν
    (Eventually.of_forall fun z => (hμ_sum_int z).1) hμμ₂ hνμ₁ hνμ₂ hνν₁ hνν₂
  -- Evaluate the three double integrals!
  have hIνμ : ∫ z, ∫ y, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂ν ∂μ = (N : ℝ) ^ 2 := by
    rw [integral_congr_ae (hμ_norm.mono fun z hz => (hint_ν z hz).2),
      integral_const, smul_eq_mul, Measure.real, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp [sq]
  have hIνν : ∫ z, ∫ y, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂ν ∂ν = (N : ℝ) ^ 2 := by
    rw [integral_congr_ae (hν_norm.mono fun z hz => (hint_ν z hz).2),
      integral_const, smul_eq_mul, Measure.real]
    simp [ν, sq]
  have hIμμ : ∫ z, ∫ y, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂μ ∂μ ≤
      (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) + (1 - ρ) ^ (-((d : ℝ) - 1)) * newtonCost d N x := by
    have h1 : (fun z : E d => ∫ y : E d, ‖z - y‖ ^ (-((d : ℝ) - 1)) ∂μ) =
        fun z => ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) :=
      funext fun z => (hμ_sum_int z).2
    rw [h1, integral_sum_measure (by rw [← h1]; exact hμμ₂), tsum_fintype]
    have hstep : ∀ j : Fin N,
        ∫ z, ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j) ≤
          r0 ^ (-((d : ℝ) - 1)) +
          ∑ i : Fin N, if j = i then 0 else (1 - ρ) ^ (-((d : ℝ) - 1)) * ‖(x j).1 - (x i).1‖ ^ (-((d : ℝ) - 1)) := by
      intro j
      have hint_term : ∀ i : Fin N, Integrable (fun z : E d => (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1))) (μi j) :=
        fun i => (integrable_const (r0 ^ (-((d : ℝ) - 1)))).mono'
          (Continuous.rpow_const (continuous_const.max (continuous_id.sub continuous_const).norm) fun _ =>
            Or.inl (lt_of_lt_of_le hr0_pos (le_max_left _ _)).ne').aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_trans hr0_pos.le (le_max_left _ _)) _)]
            exact Real.rpow_le_rpow_of_nonpos hr0_pos (le_max_left _ _) (by linarith))
      rw [integral_finsetSum Finset.univ (fun i _ => hint_term i)]
      have hsplit : ∑ i : Fin N, ∫ z, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j) =
          (∫ z, (max r0 ‖z - c j‖) ^ (-((d : ℝ) - 1)) ∂(μi j)) +
          ∑ i ∈ Finset.univ.erase j, ∫ z, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j) :=
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)).symm
      rw [hsplit]
      have hdiag : ∫ z, (max r0 ‖z - c j‖) ^ (-((d : ℝ) - 1)) ∂(μi j) ≤ r0 ^ (-((d : ℝ) - 1)) := by
        have hle := integral_mono (hint_term j) (integrable_const (r0 ^ (-((d : ℝ) - 1)))) fun z =>
          Real.rpow_le_rpow_of_nonpos hr0_pos (le_max_left _ _) (by linarith)
        simpa only [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul] using hle
      have hoff : ∑ i ∈ Finset.univ.erase j, ∫ z, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j) ≤
          ∑ i : Fin N, if j = i then 0 else (1 - ρ) ^ (-((d : ℝ) - 1)) * ‖(x j).1 - (x i).1‖ ^ (-((d : ℝ) - 1)) := by
        have hrew_rhs : (∑ i : Fin N, if j = i then (0 : ℝ) else
            (1 - ρ) ^ (-((d : ℝ) - 1)) * ‖(x j).1 - (x i).1‖ ^ (-((d : ℝ) - 1))) =
            ∑ i ∈ Finset.univ.erase j, (1 - ρ) ^ (-((d : ℝ) - 1)) * ‖(x j).1 - (x i).1‖ ^ (-((d : ℝ) - 1)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1.symm]
        rw [hrew_rhs]
        refine Finset.sum_le_sum fun i hi => ?_
        have hmono : ∫ z, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j) ≤
            ∫ z, ‖c i - z‖ ^ (-((d : ℝ) - 1)) ∂(μi j) := by
          refine integral_mono_ae (hint_term i) (hint_μi j (c i)).1 ?_
          have hne : ∀ᵐ z ∂(μi j), z ≠ c i := by
            rw [ae_iff]; simp [(hμi_null j).measure_singleton (c i)]
          filter_upwards [hne] with z hz
          rw [norm_sub_rev (c i) z]
          exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) (le_max_right _ _) (by linarith)
        refine le_trans hmono ?_
        rw [(hint_μi j (c i)).2]
        have hne_ji : j ≠ i := (Finset.mem_erase.mp hi).1.symm
        have hxi : (x j).1 ≠ (x i).1 := fun h => hne_ji (hinj (Subtype.ext h))
        have hpos : 0 < ‖(x j).1 - (x i).1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxi)
        have hci_cj : ‖c i - c j‖ = (1 - ρ) * ‖(x j).1 - (x i).1‖ := by
          dsimp [c]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos h1ρ_pos, norm_sub_rev]
        have hle_max : (max r0 ‖c i - c j‖) ^ (-((d : ℝ) - 1)) ≤ ‖c i - c j‖ ^ (-((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_nonpos (by rw [hci_cj]; positivity) (le_max_right _ _) (by linarith)
        refine le_trans hle_max (le_of_eq ?_)
        rw [hci_cj, Real.mul_rpow h1ρ_pos.le hpos.le]
      linarith
    calc ∑ j : Fin N, ∫ z, ∑ i : Fin N, (max r0 ‖z - c i‖) ^ (-((d : ℝ) - 1)) ∂(μi j)
        ≤ ∑ j : Fin N, (r0 ^ (-((d : ℝ) - 1)) +
            ∑ i : Fin N, if j = i then 0 else (1 - ρ) ^ (-((d : ℝ) - 1)) * ‖(x j).1 - (x i).1‖ ^ (-((d : ℝ) - 1))) :=
          Finset.sum_le_sum fun j _ => hstep j
      _ = (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) + (1 - ρ) ^ (-((d : ℝ) - 1)) * newtonCost d N x := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1
          unfold newtonCost
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
  -- Combine `2 N^2 ≤ hIμμ + N^2`!
  rw [hIνμ, hIνν] at hpd
  have hmain : (N : ℝ) ^ 2 - (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) ≤
      (1 - ρ) ^ (-((d : ℝ) - 1)) * newtonCost d N x := by linarith
  have hmul := mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg h1ρ_pos.le ((d : ℝ) - 1))
  rw [← mul_assoc, ← Real.rpow_add h1ρ_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
  -- Bound `(1 - ρ)^(d - 1) ≥ 1 - (d - 1) * ρ` and `N * r0^(-(d-1)) = 4^(d-1) * N^(2 - 1/d)`
  have hbern : 1 - ((d : ℝ) - 1) * ρ ≤ (1 - ρ) ^ ((d : ℝ) - 1) := by
    have hnat : (1 - ρ) ^ ((d : ℝ) - 1) = (1 - ρ) ^ (d - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hnat]
    have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -ρ) (d - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hb
    have h1 : (1 : ℝ) + -ρ = 1 - ρ := by ring
    have h2 : (1 : ℝ) + ((d : ℝ) - 1) * -ρ = 1 - ((d : ℝ) - 1) * ρ := by ring
    rw [h1, h2] at hb; exact hb
  have hr0_val : (N : ℝ) * r0 ^ (-((d : ℝ) - 1)) = (4 : ℝ) ^ (d - 1) * (N : ℝ) ^ (2 - 1 / (d : ℝ)) := by
    have hr0_eq : r0 = (4 : ℝ)⁻¹ * hScale d N := by dsimp [r0, ρ]; ring
    have h4pow : (4 : ℝ) ^ ((d : ℝ) - 1) = (4 : ℝ) ^ (d - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [hr0_eq, Real.mul_rpow (by norm_num) (hScale_pos (by omega)).le,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv, h4pow,
      hScale_rpow_neg_s hd (by omega)]
    rw [mul_left_comm (N : ℝ), ← Real.rpow_one_add' hNpos.le (by
      have : (1 : ℝ) / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith)]
    congr 2; ring
  have hN2_rho : (N : ℝ) ^ 2 * ρ = (1 / 2 : ℝ) * (N : ℝ) ^ (2 - 1 / (d : ℝ)) := by
    dsimp [ρ, hScale]
    rw [mul_left_comm ((N : ℝ) ^ 2), ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hNpos]
    congr 2; push_cast; ring
  have h1ρ_le1 : (1 - ρ) ^ ((d : ℝ) - 1) ≤ 1 := Real.rpow_le_one h1ρ_pos.le (by linarith) hs_pos.le
  have hterm_sub : (N : ℝ) ^ 2 - C_en d * (N : ℝ) ^ (2 - 1 / (d : ℝ)) ≤
      (1 - ρ) ^ ((d : ℝ) - 1) * ((N : ℝ) ^ 2 - (N : ℝ) * r0 ^ (-((d : ℝ) - 1))) := by
    rw [mul_sub, hr0_val]
    have h1 : (1 - ((d : ℝ) - 1) * ρ) * (N : ℝ) ^ 2 ≤ (1 - ρ) ^ ((d : ℝ) - 1) * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hbern (sq_nonneg _)
    have h2 : (1 - ρ) ^ ((d : ℝ) - 1) * ((4 : ℝ) ^ (d - 1) * (N : ℝ) ^ (2 - 1 / (d : ℝ))) ≤
        (4 : ℝ) ^ (d - 1) * (N : ℝ) ^ (2 - 1 / (d : ℝ)) :=
      mul_le_of_le_one_left (by positivity) h1ρ_le1
    have h3 : ((d : ℝ) - 1) * ρ * (N : ℝ) ^ 2 ≤ (d : ℝ) * (N : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      rw [mul_assoc, mul_comm ρ, hN2_rho]
      have hnn : 0 ≤ (N : ℝ) ^ (2 - 1 / (d : ℝ)) := Real.rpow_nonneg hNpos.le _
      nlinarith
    unfold C_en
    linarith
  exact le_trans hterm_sub hmul

/-! ### Global potential lower bounds, well-separation, and smeared upper bound -/

/-- Potential lower bound on `S^d \ range x`: `U_full w ≥ N - C_en d * N^(1 - 1/d)`. -/
theorem pot_lower_bound_sphere {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) (w : Sphere d) (hw : ∀ j : Fin N, w ≠ x j) :
    (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ U_full d N x w.1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcost := cost_ge_sq_sub hd hN hx.1
  rw [← sum_U_exc_eq_cost] at hcost
  -- Pigeonhole: there exists `i0` with `U_exc i0 (x i0) ≥ N - C_en d * N^(1 - 1/d)`
  have hex : ∃ i0 : Fin N, (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ U_exc d N x i0 (x i0).1 := by
    by_contra hno
    have hall : ∀ i : Fin N, U_exc d N x i (x i).1 < (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
      fun i => lt_of_not_ge fun h => hno ⟨i, h⟩
    have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ => hall i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub] at hsum
    have hNpow : (N : ℝ) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) = (N : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      rw [← Real.rpow_one_add' hNpos.le (by
        have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have : 1 / (d : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith)]
      congr 1; ring
    have hmul : (N : ℝ) * (C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) = C_en d * (N : ℝ) ^ (2 - 1 / (d : ℝ)) := by
      rw [← mul_left_comm, hNpow]
    rw [← sq, hmul] at hsum
    linarith
  rcases hex with ⟨i0, hi0⟩
  have hvar := minimizer_pot_le hx i0 w (fun j _ => hw j)
  have hle_full : U_exc d N x i0 w.1 ≤ U_full d N x w.1 := by
    unfold U_exc U_full
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    linarith [Real.rpow_nonneg (norm_nonneg (w.1 - (x i0).1)) (-((d : ℝ) - 1))]
  linarith

/-- Potential lower bound on the open unit ball `‖a‖ < 1`. -/
theorem pot_lower_bound_ball {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) {a : E d} (ha : ‖a‖ < 1) :
    (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ U_full d N x a := by
  have : NullSingletonClass (σ d) := sigma_nullSingletonClass hd
  let m : ℝ := (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))
  have hrep : U_full d N x a = ∫ y : Sphere d, poissonK d a y.1 * U_full d N x y.1 ∂(σ d) := by
    unfold U_full
    have hsum : ∀ y : Sphere d, poissonK d a y.1 * (∑ j : Fin N, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) =
        ∑ j : Fin N, poissonK d a y.1 * ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) := fun _ => Finset.mul_sum _ _ _
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ fun j _ =>
      (poisson_newton_kernel hd ha (by rw [norm_sphere_val (x j)])).1]
    exact Finset.sum_congr rfl fun j _ =>
      ((poisson_newton_kernel hd ha (by rw [norm_sphere_val (x j)])).2).symm
  have hm_rep : m = ∫ y : Sphere d, poissonK d a y.1 * m ∂(σ d) := by
    rw [integral_mul_const, poisson_integral_eq_one hd ha, one_mul]
  have hint_rhs : Integrable (fun y : Sphere d => poissonK d a y.1 * U_full d N x y.1) (σ d) := by
    have hsum : (fun y : Sphere d => poissonK d a y.1 * U_full d N x y.1) =
        fun y => ∑ j : Fin N, poissonK d a y.1 * ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) := by
      funext y; exact Finset.mul_sum _ _ _
    rw [hsum]
    exact integrable_finsetSum Finset.univ fun j _ =>
      (poisson_newton_kernel hd ha (by rw [norm_sphere_val (x j)])).1
  have hint_lhs : Integrable (fun y : Sphere d => poissonK d a y.1 * m) (σ d) :=
    ((continuous_poissonK_right ha).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae : ∀ᵐ y ∂(σ d), poissonK d a y.1 * m ≤ poissonK d a y.1 * U_full d N x y.1 := by
    have hnull : (σ d) (Finset.univ.image x : Set (Sphere d)) = 0 :=
      Set.Finite.measure_zero (Finset.finite_toSet _) (σ d)
    have hmem : ∀ᵐ y ∂(σ d), y ∉ (Finset.univ.image x : Set (Sphere d)) := by
      rw [ae_iff]
      convert hnull using 2
      ext y; simp
    filter_upwards [hmem] with y hy
    have hp_nn : 0 ≤ poissonK d a y.1 :=
      div_nonneg (by nlinarith [norm_nonneg a]) (pow_nonneg (norm_nonneg _) _)
    refine mul_le_mul_of_nonneg_left (pot_lower_bound_sphere hd hN hx y fun j hj => hy ?_) hp_nn
    simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
    exact ⟨j, hj.symm⟩
  change m ≤ U_full d N x a
  rw [hrep, hm_rep]
  exact integral_mono_ae hint_lhs hint_rhs hae

/-- Kelvin inversion identity for a sphere point `y ∈ S^d`: `‖z - y‖ = ‖z‖ * ‖(‖z‖^2)⁻¹ • z - y‖`. -/
lemma kelvin_norm_eq {d : ℕ} {z : E d} (hz : z ≠ 0) (y : Sphere d) :
    ‖z - y.1‖ = ‖z‖ * ‖(‖z‖ ^ 2)⁻¹ • z - y.1‖ := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : ‖z - y.1‖ ^ 2 = (‖z‖ * ‖(‖z‖ ^ 2)⁻¹ • z - y.1‖) ^ 2 := by
    rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      abs_inv, abs_of_pos (sq_pos_of_pos hzpos), norm_sphere_val y, inner_smul_left]
    simp only [conj_trivial]
    field_simp [hzpos.ne']; ring
  nlinarith [norm_nonneg (z - y.1), mul_nonneg hzpos.le (norm_nonneg ((‖z‖ ^ 2)⁻¹ • z - y.1))]

/-- Global potential lower bound for ANY `z` with `‖z‖ ≤ 1 + c0 * hScale d N` (and `z ∉ range x`). -/
theorem pot_lower_bound_ext {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) {c0 : ℝ} (hc0 : 0 ≤ c0)
    {z : E d} (hz_norm : ‖z‖ ≤ 1 + c0 * hScale d N) (hz_av : ∀ j : Fin N, z ≠ (x j).1) :
    (N : ℝ) - (C_en d + ((d : ℝ) - 1) * c0) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ U_full d N x z := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg hNpos.le _
  by_cases hlt : ‖z‖ < 1
  · have h := pot_lower_bound_ball hd hN hx hlt
    have hextra : 0 ≤ ((d : ℝ) - 1) * c0 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have : 0 ≤ (d : ℝ) - 1 := by linarith
      positivity
    linarith
  · by_cases heq : ‖z‖ = 1
    · let w : Sphere d := ⟨z, by simp [Sphere, heq]⟩
      have h := pot_lower_bound_sphere hd hN hx w (fun j h => hz_av j (congrArg Subtype.val h))
      have hextra : 0 ≤ ((d : ℝ) - 1) * c0 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        have : 0 ≤ (d : ℝ) - 1 := by linarith
        positivity
      linarith
    · have hgt : 1 < ‖z‖ := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      let zstar : E d := (‖z‖ ^ 2)⁻¹ • z
      have hzstar_norm : ‖zstar‖ = ‖z‖⁻¹ := by
        dsimp [zstar]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sq_pos_of_pos (by linarith))]
        field_simp [show ‖z‖ ≠ 0 by linarith]
      have hzstar_lt : ‖zstar‖ < 1 := by rw [hzstar_norm]; exact inv_lt_one_of_one_lt₀ hgt
      have hkel : U_full d N x z = ‖z‖ ^ (-((d : ℝ) - 1)) * U_full d N x zstar := by
        unfold U_full
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [kelvin_norm_eq hz0 (x j), Real.mul_rpow (by linarith) (norm_nonneg _)]
      have hball := pot_lower_bound_ball hd hN hx hzstar_lt
      have hfactor_le1 : ‖z‖ ^ (-((d : ℝ) - 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hgt.le (by linarith)
      have hfactor_ge : 1 - ((d : ℝ) - 1) * c0 * hScale d N ≤ ‖z‖ ^ (-((d : ℝ) - 1)) := by
        let x0 : ℝ := c0 * hScale d N
        have hx0_nn : 0 ≤ x0 := mul_nonneg hc0 (hScale_pos (by omega)).le
        have h1 : (1 + x0) ^ (-((d : ℝ) - 1)) ≤ ‖z‖ ^ (-((d : ℝ) - 1)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hz_norm (by linarith)
        refine le_trans ?_ h1
        by_cases hx1 : x0 ≤ 1
        · have hinv : 1 - x0 ≤ (1 + x0)⁻¹ := by
            rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 + x0)]
            nlinarith [sq_nonneg x0]
          have hpow : (1 - x0) ^ (d - 1) ≤ (1 + x0) ^ (-((d : ℝ) - 1)) := by
            have hrew : (1 + x0) ^ (-((d : ℝ) - 1)) = ((1 + x0)⁻¹) ^ (d - 1) := by
              have hnat : (1 + x0) ^ ((d : ℝ) - 1) = (1 + x0) ^ (d - 1) := by
                rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
              rw [Real.rpow_neg (by linarith), hnat, inv_pow]
            rw [hrew]
            exact pow_le_pow_left₀ (by linarith) hinv (d - 1)
          have hbern : 1 - ((d : ℝ) - 1) * x0 ≤ (1 - x0) ^ (d - 1) := by
            have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -x0) (d - 1)
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hb
            have h1 : (1 : ℝ) + -x0 = 1 - x0 := by ring
            have h2 : (1 : ℝ) + ((d : ℝ) - 1) * -x0 = 1 - ((d : ℝ) - 1) * x0 := by ring
            rw [h1, h2] at hb; exact hb
          have hgoal : 1 - ((d : ℝ) - 1) * c0 * hScale d N = 1 - ((d : ℝ) - 1) * x0 := by dsimp [x0]; ring
          rw [hgoal]
          exact le_trans hbern hpow
        · have hneg : 1 - ((d : ℝ) - 1) * x0 ≤ 0 := by nlinarith
          have hgoal : 1 - ((d : ℝ) - 1) * c0 * hScale d N = 1 - ((d : ℝ) - 1) * x0 := by dsimp [x0]; ring
          rw [hgoal]
          exact le_trans hneg (Real.rpow_nonneg (by linarith) _)
      have hNpow_eq : (N : ℝ) * hScale d N = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        unfold hScale
        have hexp_ne : 1 + -(1 : ℝ) / (d : ℝ) ≠ 0 := by
          have h1 : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two hd_cast
          have h2 : -(1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) := neg_div _ _
          linarith
        rw [← Real.rpow_one_add' hNpos.le hexp_ne]
        congr 1; ring
      by_cases hpos_m : 0 ≤ (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))
      · rw [hkel]
        calc (N : ℝ) - (C_en d + ((d : ℝ) - 1) * c0) * (N : ℝ) ^ (1 - 1 / (d : ℝ))
            ≤ (1 - ((d : ℝ) - 1) * c0 * hScale d N) * ((N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) := by
              have hnn : 0 ≤ ((d : ℝ) - 1) * c0 * hScale d N * (C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) := by
                have := C_en_pos d; have := hScale_pos (d := d) (N := N) (by omega)
                have : 0 ≤ (d : ℝ) - 1 := by linarith
                positivity
              have hm : ((d : ℝ) - 1) * c0 * hScale d N * (N : ℝ) =
                  ((d : ℝ) - 1) * c0 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
                rw [mul_assoc, mul_comm (hScale d N), hNpow_eq]
              nlinarith
          _ ≤ ‖z‖ ^ (-((d : ℝ) - 1)) * ((N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) :=
              mul_le_mul_of_nonneg_right hfactor_ge hpos_m
          _ ≤ ‖z‖ ^ (-((d : ℝ) - 1)) * U_full d N x zstar :=
              mul_le_mul_of_nonneg_left hball (Real.rpow_nonneg (by linarith) _)
      · have hneg_lhs : (N : ℝ) - (C_en d + ((d : ℝ) - 1) * c0) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 0 := by
          have hnn : 0 ≤ ((d : ℝ) - 1) * c0 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
            mul_nonneg (mul_nonneg (by linarith) hc0) hNpow_nn
          linarith
        exact le_trans hneg_lhs (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)

/-- Separation constant `c_sep d` for Newtonian minimizers on `S^d`. -/
def c_sep (d : ℕ) : ℝ :=
  (((d : ℝ) - 1) / 2 + C_en d + 2 * (2 : ℝ) ^ (d - 1)) ^ (-(1 : ℝ) / ((d : ℝ) - 1))

lemma c_sep_pos {d : ℕ} (hd : 2 ≤ d) : 0 < c_sep d := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < C_en d := C_en_pos d
  have h2 : 0 ≤ ((d : ℝ) - 1) / 2 := by linarith
  unfold c_sep
  exact Real.rpow_pos_of_pos (by positivity) _

lemma c_sep_lt_one {d : ℕ} (hd : 2 ≤ d) : c_sep d < 1 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold c_sep
  have hbase : 1 < ((d : ℝ) - 1) / 2 + C_en d + 2 * (2 : ℝ) ^ (d - 1) := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := one_le_pow₀ (by norm_num)
    have : 0 < C_en d := C_en_pos d
    linarith
  have hexp : -(1 : ℝ) / ((d : ℝ) - 1) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  exact Real.rpow_lt_one_of_one_lt_of_neg hbase hexp

/-- Universal well-separation of Newtonian minimizers on `S^d` (`d ≥ 2`, ALL `N ≥ 2`):
`‖x_i - x_j‖ ≥ c_sep d * hScale d N`. -/
theorem minimizer_separation {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) {i j : Fin N} (hij : i ≠ j) :
    c_sep d * hScale d N ≤ ‖(x i).1 - (x j).1‖ := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hs_pos : 0 < (d : ℝ) - 1 := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let r : ℝ := (1 / 2 : ℝ) * hScale d N
  have hr_pos : 0 < r := mul_pos (by norm_num) (hScale_pos (by omega))
  have hr_le : r ≤ 1 / 2 := by
    have := hScale_le_one (d := d) (N := N) (by omega); dsimp [r]; linarith
  let a : E d := (1 - r) • (x i).1
  have ha_norm : ‖a‖ = 1 - r := by
    dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), norm_sphere_val (x i), mul_one]
  have ha_lt : ‖a‖ < 1 := by rw [ha_norm]; linarith
  have hax_i : ‖a - (x i).1‖ = r := by
    dsimp [a]
    have : (1 - r) • (x i).1 - (x i).1 = (-r) • (x i).1 := by module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr_pos, norm_sphere_val (x i), mul_one]
  have hdist_sq : ∀ k : Fin N, ‖a - (x k).1‖ ^ 2 = (1 - r) * ‖(x i).1 - (x k).1‖ ^ 2 + r ^ 2 := by
    intro k
    dsimp [a]
    rw [norm_sub_sq_real, norm_sub_sq_sphere (x i) (x k), norm_smul, Real.norm_eq_abs, mul_pow,
      abs_of_pos (by linarith), norm_sphere_val (x i), norm_sphere_val (x k), one_pow, mul_one,
      inner_smul_left]
    simp only [conj_trivial]; ring
  have hterm_nn : ∀ k ∈ Finset.univ.erase i,
      0 ≤ ‖(x i).1 - (x k).1‖ ^ (-((d : ℝ) - 1)) -
        (1 - r) ^ (((d : ℝ) - 1) / 2) * ‖a - (x k).1‖ ^ (-((d : ℝ) - 1)) := by
    intro k hk
    have hne : i ≠ k := (Finset.mem_erase.mp hk).1.symm
    have hpos_ik : 0 < ‖(x i).1 - (x k).1‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (hx.1 (Subtype.ext h))))
    have hge : (1 - r) * ‖(x i).1 - (x k).1‖ ^ 2 ≤ ‖a - (x k).1‖ ^ 2 := by
      rw [hdist_sq k]; nlinarith [sq_nonneg r]
    have hpow := Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (sq_pos_of_pos hpos_ik)) hge
      (show -(((d : ℝ) - 1) / 2) ≤ 0 by linarith)
    have hlhs_r : (‖a - (x k).1‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) = ‖a - (x k).1‖ ^ (-((d : ℝ) - 1)) := by
      rw [← Real.rpow_natCast ‖a - (x k).1‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hrhs_r : ((1 - r) * ‖(x i).1 - (x k).1‖ ^ 2) ^ (-(((d : ℝ) - 1) / 2)) =
        (1 - r) ^ (-(((d : ℝ) - 1) / 2)) * ‖(x i).1 - (x k).1‖ ^ (-((d : ℝ) - 1)) := by
      rw [Real.mul_rpow (by linarith) (sq_nonneg _), ← Real.rpow_natCast ‖(x i).1 - (x k).1‖ 2,
        ← Real.rpow_mul hpos_ik.le]
      congr 2; push_cast; ring
    rw [hlhs_r, hrhs_r] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith : 0 ≤ 1 - r) (((d : ℝ) - 1) / 2))
    rw [← mul_assoc, ← Real.rpow_add (by linarith : 0 < 1 - r), add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    linarith
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsingle := Finset.single_le_sum hterm_nn hj_mem
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsingle
  have hUfull_a : U_full d N x a = r ^ (-((d : ℝ) - 1)) + ∑ k ∈ Finset.univ.erase i, ‖a - (x k).1‖ ^ (-((d : ℝ) - 1)) := by
    unfold U_full
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hax_i]
  have hUexc_le : U_exc d N x i (x i).1 ≤ (N : ℝ) := by linarith [minimizer_pot_le_N_sub_one hd hx i]
  have hUfull_ge : (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ U_full d N x a :=
    pot_lower_bound_ball hd hN hx ha_lt
  have haj_ge : r ≤ ‖a - (x j).1‖ := by
    have hsq : r ^ 2 ≤ ‖a - (x j).1‖ ^ 2 := by rw [hdist_sq j]; nlinarith [sq_nonneg ‖(x i).1 - (x j).1‖]
    nlinarith [norm_nonneg (a - (x j).1)]
  have haj_le : ‖a - (x j).1‖ ^ (-((d : ℝ) - 1)) ≤ r ^ (-((d : ℝ) - 1)) :=
    Real.rpow_le_rpow_of_nonpos hr_pos haj_ge (by linarith)
  have h1r_le1 : (1 - r) ^ (((d : ℝ) - 1) / 2) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have h1r_nn : 0 ≤ (1 - r) ^ (((d : ℝ) - 1) / 2) := Real.rpow_nonneg (by linarith) _
  have h1r_ge : 1 - ((d : ℝ) - 1) * r ≤ (1 - r) ^ (((d : ℝ) - 1) / 2) := by
    have hpow_ge : (1 - r) ^ ((d : ℝ) - 1) ≤ (1 - r) ^ (((d : ℝ) - 1) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    have hnat : (1 - r) ^ ((d : ℝ) - 1) = (1 - r) ^ (d - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    have hbern : 1 - ((d : ℝ) - 1) * r ≤ (1 - r) ^ (d - 1) := by
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -r) (d - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hb
      have h1 : (1 : ℝ) + -r = 1 - r := by ring
      have h2 : (1 : ℝ) + ((d : ℝ) - 1) * -r = 1 - ((d : ℝ) - 1) * r := by ring
      rw [h1, h2] at hb; exact hb
    linarith
  have hN_h : (N : ℝ) * hScale d N = (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    unfold hScale
    have hexp_ne : 1 + -(1 : ℝ) / (d : ℝ) ≠ 0 := by
      have h1 : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two hd_cast
      have h2 : -(1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) := neg_div _ _
      linarith
    rw [← Real.rpow_one_add' hNpos.le hexp_ne]
    congr 1; ring
  have hr_pow : r ^ (-((d : ℝ) - 1)) = (2 : ℝ) ^ (d - 1) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hreq : r = (2 : ℝ)⁻¹ * hScale d N := by dsimp [r]; ring
    rw [hreq, Real.mul_rpow (by norm_num) (hScale_pos (by omega)).le,
      Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
      hScale_rpow_neg_s hd (by omega)]
    congr 1
    rw [← Real.rpow_natCast (2 : ℝ) (d - 1), Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hstep1 : ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1)) ≤
      (N : ℝ) - (1 - r) ^ (((d : ℝ) - 1) / 2) * ((N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) +
        2 * r ^ (-((d : ℝ) - 1)) := by
    have hsum_ge : (N : ℝ) - C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - r ^ (-((d : ℝ) - 1)) ≤
        ∑ k ∈ Finset.univ.erase i, ‖a - (x k).1‖ ^ (-((d : ℝ) - 1)) := by linarith
    have hm1 := mul_le_mul_of_nonneg_left hsum_ge h1r_nn
    have hm2 : (1 - r) ^ (((d : ℝ) - 1) / 2) * ‖a - (x j).1‖ ^ (-((d : ℝ) - 1)) ≤ r ^ (-((d : ℝ) - 1)) :=
      le_trans (mul_le_mul_of_nonneg_left haj_le h1r_nn)
        (mul_le_of_le_one_left (Real.rpow_nonneg hr_pos.le _) h1r_le1)
    have hm3 : (1 - r) ^ (((d : ℝ) - 1) / 2) * r ^ (-((d : ℝ) - 1)) ≤ r ^ (-((d : ℝ) - 1)) :=
      mul_le_of_le_one_left (Real.rpow_nonneg hr_pos.le _) h1r_le1
    have hUexc_eq : ∑ k ∈ Finset.univ.erase i, ‖(x i).1 - (x k).1‖ ^ (-((d : ℝ) - 1)) = U_exc d N x i (x i).1 := rfl
    rw [hUexc_eq] at hsingle
    linarith
  have hstep2 : ‖(x i).1 - (x j).1‖ ^ (-((d : ℝ) - 1)) ≤
      (((d : ℝ) - 1) / 2 + C_en d + 2 * (2 : ℝ) ^ (d - 1)) * (hScale d N) ^ (-((d : ℝ) - 1)) := by
    have h1 : (1 - (1 - r) ^ (((d : ℝ) - 1) / 2)) * (N : ℝ) ≤ (((d : ℝ) - 1) / 2) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      have ha : 1 - (1 - r) ^ (((d : ℝ) - 1) / 2) ≤ ((d : ℝ) - 1) * r := by linarith
      calc (1 - (1 - r) ^ (((d : ℝ) - 1) / 2)) * (N : ℝ)
          ≤ ((d : ℝ) - 1) * r * (N : ℝ) := mul_le_mul_of_nonneg_right ha hNpos.le
        _ = (((d : ℝ) - 1) / 2) * ((N : ℝ) * hScale d N) := by dsimp [r]; ring
        _ = (((d : ℝ) - 1) / 2) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by rw [hN_h]
    have h2 : (1 - r) ^ (((d : ℝ) - 1) / 2) * (C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ))) ≤
        C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
      mul_le_of_le_one_left (mul_nonneg (C_en_pos d).le (Real.rpow_nonneg hNpos.le _)) h1r_le1
    rw [hScale_rpow_neg_s hd (by omega)]
    rw [hr_pow] at hstep1
    linarith
  have hbase_pos : 0 < ((d : ℝ) - 1) / 2 + C_en d + 2 * (2 : ℝ) ^ (d - 1) := by
    have := C_en_pos d; positivity
  have hrhs_eq : (((d : ℝ) - 1) / 2 + C_en d + 2 * (2 : ℝ) ^ (d - 1)) * (hScale d N) ^ (-((d : ℝ) - 1)) =
      (c_sep d * hScale d N) ^ (-((d : ℝ) - 1)) := by
    rw [Real.mul_rpow (c_sep_pos hd).le (hScale_pos (by omega)).le]
    congr 1
    unfold c_sep
    rw [← Real.rpow_mul hbase_pos.le]
    have hexp : -(1 : ℝ) / ((d : ℝ) - 1) * -((d : ℝ) - 1) = 1 := by field_simp [hs_pos.ne']
    rw [hexp, Real.rpow_one]
  rw [hrhs_eq] at hstep2
  have hpos_ij : 0 < ‖(x i).1 - (x j).1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hx.1 (Subtype.ext h))))
  have hfinal := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hpos_ij _) hstep2
    (show -(1 : ℝ) / ((d : ℝ) - 1) ≤ 0 by exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hs_pos.le)
  rw [← Real.rpow_mul hpos_ij.le, ← Real.rpow_mul (mul_pos (c_sep_pos hd) (hScale_pos (by omega))).le] at hfinal
  have hexp : -((d : ℝ) - 1) * (-(1 : ℝ) / ((d : ℝ) - 1)) = 1 := by field_simp [hs_pos.ne']
  rw [hexp, Real.rpow_one, Real.rpow_one] at hfinal
  exact hfinal

/-- Smearing radius `δ_smear d N = (1/4) c_sep d * hScale d N`. -/
def δ_smear (d N : ℕ) : ℝ := (1 / 4 : ℝ) * c_sep d * hScale d N

lemma δ_smear_pos {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) : 0 < δ_smear d N :=
  mul_pos (mul_pos (by norm_num) (c_sep_pos hd)) (hScale_pos hN)

lemma δ_smear_le_quarter {d N : ℕ} (hd : 2 ≤ d) (hN : 1 ≤ N) : δ_smear d N ≤ 1 / 4 := by
  unfold δ_smear
  have h1 := (c_sep_lt_one hd).le
  have h2 := hScale_le_one (d := d) hN
  have h1p := (c_sep_pos hd).le
  have h2p := (hScale_pos (d := d) hN).le
  nlinarith

/-- Uniform constant for the smeared Newtonian potential upper bound. -/
def C_smear (d : ℕ) : ℝ :=
  let C1 := C_en d + ((d : ℝ) - 1) * ((3 / 4 : ℝ) * c_sep d)
  let C2 := C1 + ((3 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1))
  ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) + ((1 + 1 / 3 : ℝ) / (1 - 1 / 3 : ℝ) ^ d) * C2

lemma C_smear_pos {d : ℕ} (hd : 2 ≤ d) : 0 < C_smear d := by
  unfold C_smear
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 0 < C_en d := C_en_pos d
  have h2 : 0 < c_sep d := c_sep_pos hd
  have h3 : 0 ≤ (d : ℝ) - 1 := by linarith
  have h4 : 0 < ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) := Real.rpow_pos_of_pos (by positivity) _
  have h5 : 0 < ((3 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) := Real.rpow_pos_of_pos (by positivity) _
  have h6 : 0 < (1 + 1 / 3 : ℝ) / (1 - 1 / 3 : ℝ) ^ d := by positivity
  nlinarith [mul_pos h6 (show 0 < C_en d + ((d : ℝ) - 1) * ((3 / 4 : ℝ) * c_sep d) +
    ((3 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) by positivity)]

/-- Global smeared potential upper bound for Newtonian minimizers on `S^d`. -/
theorem smeared_pot_upper_bound {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {x : Fin N → Sphere d}
    (hx : IsNewtonMinimizer d N x) :
    ∀ z : E d,
      ∑ j : Fin N, (max (δ_smear d N) ‖z - (x j).1‖) ^ (-((d : ℝ) - 1)) ≤
        (N : ℝ) + C_smear d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ_pos : 0 < δ_smear d N := δ_smear_pos hd (by omega)
  have hsep4 : ∀ i j : Fin N, i ≠ j → 4 * δ_smear d N ≤ ‖(x i).1 - (x j).1‖ := fun i j hij => by
    have := minimizer_separation hd hN hx hij
    unfold δ_smear; linarith
  have hsep2 : ∀ i j : Fin N, i ≠ j → 2 * δ_smear d N < ‖(x i).1 - (x j).1‖ := fun i j hij => by
    linarith [hsep4 i j hij]
  let pts : Fin N → E d := fun j => (x j).1
  refine max_principle_smeared_newton hd (by omega) pts hδ_pos hsep2 ?_
  intro i y
  let R : ℝ := 3 * δ_smear d N
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let C1 : ℝ := C_en d + ((d : ℝ) - 1) * ((3 / 4 : ℝ) * c_sep d)
  let C2 : ℝ := C1 + ((3 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1))
  let m : ℝ := (N : ℝ) - C2 * (N : ℝ) ^ (1 - 1 / (d : ℝ))
  have hR_pow : R ^ (-((d : ℝ) - 1)) = ((3 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hReq : R = ((3 / 4 : ℝ) * c_sep d) * hScale d N := by dsimp [R, δ_smear]; ring
    rw [hReq, Real.mul_rpow (by have := c_sep_pos hd; positivity) (hScale_pos (by omega)).le,
      hScale_rpow_neg_s hd (by omega)]
  have hδ_pow : (δ_smear d N) ^ (-((d : ℝ) - 1)) =
      ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    unfold δ_smear
    rw [Real.mul_rpow (by have := c_sep_pos hd; positivity) (hScale_pos (by omega)).le,
      hScale_rpow_neg_s hd (by omega)]
  have hfar : ∀ j ∈ Finset.univ.erase i, R ≤ ‖pts j - pts i‖ := fun j hj => by
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    dsimp [pts, R]; linarith [hsep4 j i hne]
  have hlow : ∀ w : Sphere d, m ≤ ∑ j ∈ Finset.univ.erase i, ‖(pts i + R • w.1) - pts j‖ ^ (-((d : ℝ) - 1)) := by
    intro w
    let z : E d := pts i + R • w.1
    have hz_norm : ‖z‖ ≤ 1 + ((3 / 4 : ℝ) * c_sep d) * hScale d N := by
      calc ‖pts i + R • w.1‖ ≤ ‖pts i‖ + ‖R • w.1‖ := norm_add_le _ _
        _ = 1 + R := by
            rw [norm_sphere_val (x i), norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos,
              norm_sphere_val w, mul_one]
        _ = 1 + ((3 / 4 : ℝ) * c_sep d) * hScale d N := by dsimp [R, δ_smear]; ring
    have hz_av : ∀ j : Fin N, z ≠ (x j).1 := fun j heq => by
      by_cases hji : j = i
      · subst hji
        have : R • w.1 = 0 := by
          have : pts j + R • w.1 = pts j := heq
          simpa using add_left_cancel (show pts j + R • w.1 = pts j + 0 by simpa using this)
        have := congrArg norm this
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sphere_val w, mul_one, norm_zero] at this
        linarith
      · have hdist : ‖pts j - pts i‖ = R := by
          have hsub : pts j - pts i = R • w.1 := by
            have heq' : pts i + R • w.1 = pts j := heq
            rw [← heq']; abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sphere_val w, mul_one]
        linarith [hsep4 j i hji]
    have hfull := pot_lower_bound_ext hd hN hx (by have := c_sep_pos hd; positivity) hz_norm hz_av
    have hsplit : U_full d N x z = R ^ (-((d : ℝ) - 1)) +
        ∑ j ∈ Finset.univ.erase i, ‖z - pts j‖ ^ (-((d : ℝ) - 1)) := by
      unfold U_full
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      have hsub : z - (x i).1 = R • w.1 := by dsimp [z, pts]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos, norm_sphere_val w, mul_one]
    dsimp [m, C2, C1]
    rw [hsplit, hR_pow] at hfull
    linarith
  let w0 : E d := pts i + δ_smear d N • y.1
  have hw0_dist : ‖w0 - pts i‖ ≤ (1 / 3 : ℝ) * R := by
    have hsub : w0 - pts i = δ_smear d N • y.1 := by dsimp [w0]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, norm_sphere_val y, mul_one]
    dsimp [R]; linarith
  have hharn := harnack_newton_sum hd (Finset.univ.erase i) pts (pts i) hR_pos hfar hlow
    (x := w0) (r := 1 / 3) (by norm_num) (by norm_num) hw0_dist
  have hctr_le : (∑ j ∈ Finset.univ.erase i, ‖pts i - pts j‖ ^ (-((d : ℝ) - 1))) - m ≤
      C2 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hU := minimizer_pot_le_N_sub_one hd hx i
    change U_exc d N x i (x i).1 - m ≤ _
    dsimp [m]; linarith
  have hfac_nn : 0 ≤ (1 + 1 / 3 : ℝ) / (1 - 1 / 3 : ℝ) ^ d := by positivity
  have hw0_exc : ∑ j ∈ Finset.univ.erase i, ‖w0 - pts j‖ ^ (-((d : ℝ) - 1)) ≤
      (N : ℝ) + ((1 + 1 / 3 : ℝ) / (1 - 1 / 3 : ℝ) ^ d) * C2 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hctr_le hfac_nn
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hC2_nn : 0 ≤ C2 := by
      have := C_en_pos d; have := c_sep_pos hd; have : 0 ≤ (d : ℝ) - 1 := by linarith
      dsimp [C2, C1]; positivity
    have hml : m ≤ (N : ℝ) := by dsimp [m]; nlinarith
    linarith
  -- Relate `smeared` sum at `w0 = pts i + δ • y` to `δ^(-(d-1)) + U_exc i w0`!
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_term : (max (δ_smear d N) ‖w0 - pts i‖) ^ (-((d : ℝ) - 1)) = (δ_smear d N) ^ (-((d : ℝ) - 1)) := by
    have hsub : w0 - pts i = δ_smear d N • y.1 := by dsimp [w0]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, norm_sphere_val y, mul_one, max_self]
  have hoff_eq : ∑ j ∈ Finset.univ.erase i, (max (δ_smear d N) ‖w0 - pts j‖) ^ (-((d : ℝ) - 1)) =
      ∑ j ∈ Finset.univ.erase i, ‖w0 - pts j‖ ^ (-((d : ℝ) - 1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ i := (Finset.mem_erase.mp hj).1
    have hge : δ_smear d N ≤ ‖w0 - pts j‖ := by
      have htri : ‖pts i - pts j‖ ≤ ‖w0 - pts i‖ + ‖w0 - pts j‖ := by
        have := norm_add_le (pts i - w0) (w0 - pts j)
        rw [sub_add_sub_cancel, norm_sub_rev (pts i) w0] at this; exact this
      have hwi : ‖w0 - pts i‖ = δ_smear d N := by
        have hsub : w0 - pts i = δ_smear d N • y.1 := by dsimp [w0]; abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, norm_sphere_val y, mul_one]
      linarith [hsep4 i j hne.symm]
    rw [max_eq_right hge]
  change (max (δ_smear d N) ‖w0 - pts i‖) ^ (-((d : ℝ) - 1)) +
      ∑ j ∈ Finset.univ.erase i, (max (δ_smear d N) ‖w0 - pts j‖) ^ (-((d : ℝ) - 1)) ≤ _
  rw [hi_term, hoff_eq, hδ_pow]
  unfold C_smear
  dsimp only [C2, C1] at hw0_exc
  linarith

/-! ### Packing bound, local L1 potential bound, and coarse smooth count bound (eq. 12) -/

/-- Packing bound: any cap of chord radius `r > 0` contains at most `C_pack d * (1 + (r / h)^d)` points. -/
theorem cap_point_count_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_pack : ℝ, 0 < C_pack ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (z : Sphere d) {r : ℝ}, 0 < r →
          ((Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ r).card : ℝ) ≤
            C_pack * (1 + (r / hScale d N) ^ d) := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let c0 : ℝ := (1 / 2 : ℝ) ^ (((d : ℝ) - 2) / 2)
  have hc0_pos : 0 < c0 := by dsimp [c0]; positivity
  let C_pack : ℝ := max 1 (c0⁻¹ * (2 : ℝ) ^ d * ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d)
  have hCpack_pos : 0 < C_pack := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_pack, hCpack_pos, fun {N} hN {x} hx z {r} hr => ?_⟩
  let δ : ℝ := δ_smear d N
  have hδ_pos : 0 < δ := δ_smear_pos hd (by omega)
  have hδ_le : δ ≤ 1 / 4 := δ_smear_le_quarter hd (by omega)
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ r
  by_cases hbig : 2 ≤ r + δ
  · have hr1 : 1 ≤ r := by linarith
    have hcard : (S.card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show S.card ≤ N by simpa using Finset.card_le_univ S)
    have hN_eq : (N : ℝ) = (1 / hScale d N) ^ d := by
      rw [one_div, inv_pow, hScale_pow_d (by omega) (by omega), inv_inv]
    have hle_pow : (1 / hScale d N) ^ d ≤ (r / hScale d N) ^ d :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hr1 hh_pos.le) d
    have hC1 : 1 ≤ C_pack := le_max_left _ _
    have hnn : 0 ≤ (r / hScale d N) ^ d := pow_nonneg (div_nonneg hr.le hh_pos.le) d
    nlinarith
  · have hrδ2 : r + δ ≤ 2 := le_of_not_ge hbig
    have hδ_sqrt2 : δ ≤ Real.sqrt 2 := le_trans hδ_le (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
    let B : Fin N → Set (Sphere d) := fun j => {y : Sphere d | ‖y.1 - (x j).1‖ < δ}
    have hB_meas : ∀ j : Fin N, MeasurableSet (B j) := fun j =>
      isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
    have hB_disj : Set.PairwiseDisjoint (S : Set (Fin N)) B := fun i _ j _ hij => by
      change Disjoint (B i) (B j)
      rw [Set.disjoint_left]
      intro y hyi hyj
      have hsep := minimizer_separation hd hN hx hij
      have htri : ‖(x i).1 - (x j).1‖ ≤ ‖y.1 - (x i).1‖ + ‖y.1 - (x j).1‖ := by
        have := norm_add_le ((x i).1 - y.1) (y.1 - (x j).1)
        rw [sub_add_sub_cancel, norm_sub_rev (x i).1 y.1] at this; exact this
      have hyi' : ‖y.1 - (x i).1‖ < δ := hyi
      have hyj' : ‖y.1 - (x j).1‖ < δ := hyj
      have h4 : 4 * δ ≤ ‖(x i).1 - (x j).1‖ := by dsimp [δ, δ_smear]; linarith
      linarith
    have hsub : (⋃ j ∈ S, B j) ⊆ {y : Sphere d | ‖y.1 - z.1‖ ≤ r + δ} := by
      intro y hy
      simp only [mem_iUnion, exists_prop] at hy
      rcases hy with ⟨j, hjS, hyj⟩
      have hjr : ‖(x j).1 - z.1‖ ≤ r := (Finset.mem_filter.mp hjS).2
      have hyj' : ‖y.1 - (x j).1‖ < δ := hyj
      have htri : ‖y.1 - z.1‖ ≤ ‖y.1 - (x j).1‖ + ‖(x j).1 - z.1‖ := by
        have := norm_add_le (y.1 - (x j).1) ((x j).1 - z.1)
        rwa [sub_add_sub_cancel] at this
      show ‖y.1 - z.1‖ ≤ r + δ
      linarith
    have hmeas_sum : (∑ j ∈ S, (σ d) (B j)) ≤ (σ d) {y : Sphere d | ‖y.1 - z.1‖ ≤ r + δ} := by
      rw [← measure_biUnion_finset hB_disj (fun j _ => hB_meas j)]
      exact measure_mono hsub
    have hreal_sum : (∑ j ∈ S, (σ d).real (B j)) ≤ (σ d).real {y : Sphere d | ‖y.1 - z.1‖ ≤ r + δ} := by
      have h1 := ENNReal.toReal_mono (measure_ne_top (σ d) _) hmeas_sum
      rw [ENNReal.toReal_sum (fun j _ => measure_ne_top (σ d) _)] at h1
      exact h1
    have hlow_each : ∀ j ∈ S, c0 / ((d : ℝ) * capA d 2) * δ ^ d ≤ (σ d).real (B j) := fun j _ => by
      dsimp [B]
      rw [σ_openCap hd (x j) hδ_pos.le (by linarith)]
      have hge := capA_ge_on_sqrt2 hd hδ_pos.le hδ_sqrt2
      have hdiv := div_le_div_of_nonneg_right hge (capA_two_pos hd).le
      simpa only [c0, div_mul_eq_mul_div, div_div] using hdiv
    have hup_tot : (σ d).real {y : Sphere d | ‖y.1 - z.1‖ ≤ r + δ} ≤ (r + δ) ^ d / ((d : ℝ) * capA d 2) := by
      rw [σ_closedCap hd z (by linarith) hrδ2]
      have hle := div_le_div_of_nonneg_right (capA_le_div hd (by linarith) hrδ2) (capA_two_pos hd).le
      simpa only [div_div] using hle
    have hcard_mul : (S.card : ℝ) * (c0 / ((d : ℝ) * capA d 2) * δ ^ d) ≤ (r + δ) ^ d / ((d : ℝ) * capA d 2) := by
      calc (S.card : ℝ) * (c0 / ((d : ℝ) * capA d 2) * δ ^ d)
          = ∑ _ ∈ S, (c0 / ((d : ℝ) * capA d 2) * δ ^ d) := by simp
        _ ≤ ∑ j ∈ S, (σ d).real (B j) := Finset.sum_le_sum hlow_each
        _ ≤ (r + δ) ^ d / ((d : ℝ) * capA d 2) := le_trans hreal_sum hup_tot
    have hden_pos : 0 < (d : ℝ) * capA d 2 := mul_pos (by positivity) (capA_two_pos hd)
    have hcard_le : (S.card : ℝ) ≤ c0⁻¹ * (r / δ + 1) ^ d := by
      have h1 : (S.card : ℝ) * (c0 * δ ^ d) ≤ (r + δ) ^ d := by
        have hm := mul_le_mul_of_nonneg_right hcard_mul hden_pos.le
        have hl : (S.card : ℝ) * (c0 / ((d : ℝ) * capA d 2) * δ ^ d) * ((d : ℝ) * capA d 2) =
            (S.card : ℝ) * (c0 * δ ^ d) := by
          have hd_ne : (d : ℝ) ≠ 0 := by positivity
          have hcap_ne : capA d 2 ≠ 0 := (capA_two_pos hd).ne'
          field_simp [hd_ne, hcap_ne]
        have hr' : (r + δ) ^ d / ((d : ℝ) * capA d 2) * ((d : ℝ) * capA d 2) = (r + δ) ^ d :=
          div_mul_cancel₀ _ hden_pos.ne'
        linarith
      have h2 : (r + δ) ^ d / δ ^ d = (r / δ + 1) ^ d := by
        rw [← div_pow]; congr 1; field_simp [hδ_pos.ne']
      rw [← h2, ← div_eq_inv_mul, le_div_iff₀ hc0_pos, le_div_iff₀ (pow_pos hδ_pos d)]
      linarith [show (S.card : ℝ) * c0 * δ ^ d = (S.card : ℝ) * (c0 * δ ^ d) by ring]
    have hpow_sum : (r / δ + 1) ^ d ≤ (2 : ℝ) ^ d * (1 + (r / δ) ^ d) := by
      by_cases hle1 : r / δ ≤ 1
      · calc (r / δ + 1) ^ d ≤ (2 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ ≤ (2 : ℝ) ^ d * (1 + (r / δ) ^ d) := by
              have : 0 ≤ (r / δ) ^ d := pow_nonneg (by positivity) d
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
      · have h1le : 1 ≤ r / δ := le_of_not_ge hle1
        calc (r / δ + 1) ^ d ≤ (2 * (r / δ)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
          _ = (2 : ℝ) ^ d * (r / δ) ^ d := mul_pow 2 (r / δ) d
          _ ≤ (2 : ℝ) ^ d * (1 + (r / δ) ^ d) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d]
    have hscale : 1 + (r / δ) ^ d ≤ ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (1 + (r / hScale d N) ^ d) := by
      have hc_le : (1 / 4 : ℝ) * c_sep d ≤ 1 := by linarith [c_sep_lt_one hd]
      have hc_pos : 0 < (1 / 4 : ℝ) * c_sep d := mul_pos (by norm_num) (c_sep_pos hd)
      have hinv_ge1 : 1 ≤ ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d :=
        one_le_pow₀ ((one_le_inv₀ hc_pos).mpr hc_le)
      have hdiv_eq : (r / δ) ^ d = ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (r / hScale d N) ^ d := by
        rw [← mul_pow]; congr 1; dsimp [δ, δ_smear]; field_simp [hc_pos.ne', hh_pos.ne']
      rw [hdiv_eq, mul_add, mul_one]; linarith
    have hC2 : c0⁻¹ * (2 : ℝ) ^ d * ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d ≤ C_pack := le_max_right _ _
    have hpos_rhs : 0 ≤ 1 + (r / hScale d N) ^ d := by positivity
    calc (S.card : ℝ) ≤ c0⁻¹ * (r / δ + 1) ^ d := hcard_le
      _ ≤ c0⁻¹ * ((2 : ℝ) ^ d * (1 + (r / δ) ^ d)) := mul_le_mul_of_nonneg_left hpow_sum (inv_nonneg.mpr hc0_pos.le)
      _ ≤ c0⁻¹ * ((2 : ℝ) ^ d * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (1 + (r / hScale d N) ^ d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hscale (by positivity)) (inv_nonneg.mpr hc0_pos.le)
      _ = (c0⁻¹ * (2 : ℝ) ^ d * ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d) * (1 + (r / hScale d N) ^ d) := by ring
      _ ≤ C_pack * (1 + (r / hScale d N) ^ d) := mul_le_mul_of_nonneg_right hC2 hpos_rhs

/-- Local integral of a single Newtonian singularity over a spherical cap of chord radius `r`. -/
private lemma integral_newton_cap_le {d : ℕ} (hd : 2 ≤ d) (z : Sphere d) {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) :
    ∫ y in {y : Sphere d | ‖y.1 - z.1‖ ≤ r}, ‖y.1 - z.1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) ≤ r / capA d 2 := by
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  let B : Set (Sphere d) := {y : Sphere d | ‖y.1 - z.1‖ ≤ r}
  have hB_meas : MeasurableSet B :=
    isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
  have hnn : ∀ y : Sphere d, 0 ≤ ‖y.1 - z.1‖ ^ (-((d : ℝ) - 1)) := fun _ =>
    Real.rpow_nonneg (norm_nonneg _) _
  have hmeas : Measurable (fun y : Sphere d => ‖y.1 - z.1‖ ^ (-((d : ℝ) - 1))) := by fun_prop
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hmeas.aestronglyMeasurable]
  have hlin_ind : ∫⁻ y in B, ENNReal.ofReal (‖y.1 - z.1‖ ^ (-((d : ℝ) - 1))) ∂(σ d) =
      ∫⁻ y : Sphere d, (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) - 1)))) ‖y.1 - z.1‖ ∂(σ d) := by
    rw [← lintegral_indicator hB_meas]
    refine lintegral_congr fun y => ?_
    by_cases hy : ‖y.1 - z.1‖ ≤ r <;> simp [B, Set.indicator, hy]
  rw [hlin_ind, lintegral_zonal_dist hd z
    (h := (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) - 1)))))
    ((ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Iic)]
  have hinner_le : ∫⁻ t in Ioo (0 : ℝ) 2,
      (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) - 1)))) t *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤ ENNReal.ofReal r := by
    have hdom : ∀ t ∈ Ioo (0 : ℝ) 2,
        (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) - 1)))) t *
          ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
        (Iic r).indicator (fun _ => (1 : ℝ≥0∞)) t := by
      intro t ht
      by_cases htr : t ≤ r
      · simp only [Set.indicator, mem_Iic, htr, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.1.le _), ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcancel : t ^ (-((d : ℝ) - 1)) * t ^ (d - 1) = 1 := by
          rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_add ht.1, Nat.cast_sub (by omega : 1 ≤ d)]; simp
        have hfac : (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) ≤ 1 :=
          Real.rpow_le_one (by nlinarith [ht.1, ht.2]) (by nlinarith [sq_nonneg t]) (by linarith)
        rw [← mul_assoc, hcancel, one_mul]; exact hfac
      · simp only [Set.indicator, mem_Iic, htr, ↓reduceIte, zero_mul, le_rfl]
    refine le_trans (setLIntegral_mono' measurableSet_Ioo hdom) ?_
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      setLIntegral_one]
    have hsub : Iic r ∩ Ioo (0 : ℝ) 2 ⊆ Ioc 0 r := fun t ⟨h1, h2⟩ => ⟨h2.1, h1⟩
    exact le_trans (measure_mono hsub) (by rw [Real.volume_Ioc, sub_zero])
  have hprod_le : (ENNReal.ofReal (capA d 2))⁻¹ *
      ∫⁻ t in Ioo (0 : ℝ) 2, (Iic r).indicator (fun t => ENNReal.ofReal (t ^ (-((d : ℝ) - 1)))) t *
        ENNReal.ofReal (t ^ (d - 1) * (1 - t ^ 2 / 4) ^ (((d : ℝ) - 2) / 2)) ≤
      ENNReal.ofReal (r / capA d 2) := by
    refine le_trans (mul_le_mul_right hinner_le _) ?_
    rw [← ENNReal.ofReal_inv_of_pos hcap_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hcap_pos.le),
      div_eq_inv_mul]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod_le
  rwa [ENNReal.toReal_ofReal (div_nonneg hr0 hcap_pos.le)] at hto

/-- Local `L^1` bound on the potential fluctuation `F(y) = U_full(y) - N` over ANY cap `B_S(z, r)` (`r > 0`). -/
theorem local_L1_F_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_L1 : ℝ, 0 < C_L1 ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (z : Sphere d) {r : ℝ}, 0 < r →
          ∫ y in {y : Sphere d | ‖y.1 - z.1‖ ≤ r}, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
            C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d + r) := by
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  have hden_pos : 0 < (d : ℝ) * capA d 2 := mul_pos (by positivity) hcap_pos
  let C_sm : ℝ := (C_smear d + 2 * C_en d) / ((d : ℝ) * capA d 2)
  let C_sing : ℝ := C_pack * ((1 / 4 : ℝ) * c_sep d) * (1 + (2 : ℝ) ^ d) / capA d 2 +
    C_pack * ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) * (2 : ℝ) ^ d / capA d 2
  let C_L1 : ℝ := max (C_sm + C_sing + 2 / capA d 2) ((C_smear d + 2 * C_en d) + 2 / capA d 2 + C_sing)
  have hCL1_pos : 0 < C_L1 := by
    have : 0 < C_smear d := C_smear_pos hd
    have : 0 < C_en d := C_en_pos d
    have : 0 < c_sep d := c_sep_pos hd
    have : 0 < C_sm := by dsimp [C_sm]; positivity
    have : 0 < C_sing := by dsimp [C_sing]; positivity
    dsimp [C_L1]
    exact lt_of_lt_of_le (by positivity) (le_max_left _ _)
  -- First prove for `0 < r ≤ 2`, then extend trivially to all `0 < r`!
  have hmain : ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
      ∀ (z : Sphere d) {r : ℝ}, 0 < r → r ≤ 2 →
        ∫ y in {y : Sphere d | ‖y.1 - z.1‖ ≤ r}, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
          C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d + r) := by
    intro N hN x hx z r hr hr2
    have : NullSingletonClass (σ d) := sigma_nullSingletonClass hd
    let δ : ℝ := δ_smear d N
    have hδ_pos : 0 < δ := δ_smear_pos hd (by omega)
    have hδ_le : δ ≤ 1 / 4 := δ_smear_le_quarter hd (by omega)
    have hh_pos : 0 < hScale d N := hScale_pos (by omega)
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    let B : Set (Sphere d) := {y : Sphere d | ‖y.1 - z.1‖ ≤ r}
    have hB_meas : MeasurableSet B :=
      isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
    let Uδ : Sphere d → ℝ := fun y => ∑ j : Fin N, (max δ ‖y.1 - (x j).1‖) ^ (-((d : ℝ) - 1))
    let gj : Fin N → Sphere d → ℝ := fun j y =>
      ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) - (max δ ‖y.1 - (x j).1‖) ^ (-((d : ℝ) - 1))
    let S_near : Finset (Fin N) := Finset.univ.filter fun j : Fin N => ‖(x j).1 - z.1‖ ≤ r + δ
    have hUfull_int : Integrable (fun y : Sphere d => U_full d N x y.1) (σ d) :=
      integrable_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])
    have hF_int : Integrable (fun y : Sphere d => |U_full d N x y.1 - (N : ℝ)|) (σ d) :=
      (hUfull_int.sub (integrable_const (N : ℝ))).abs
    have hgj_int : ∀ j : Fin N, Integrable (gj j) (σ d) := fun j => by
      have h1 : Integrable (fun y : Sphere d => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])
      have h2 : Integrable (fun y : Sphere d => (max δ ‖y.1 - (x j).1‖) ^ (-((d : ℝ) - 1))) (σ d) :=
        (Continuous.rpow_const (continuous_const.max (continuous_subtype_val.sub continuous_const).norm) fun _ =>
          Or.inl (lt_of_lt_of_le hδ_pos (le_max_left _ _)).ne').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact h1.sub h2
    -- Pointwise a.e. bound on `B`: `|U_full y - N| ≤ (C_smear + 2 C_en) N^(1-1/d) + ∑_{j ∈ S_near} gj j y`
    have hae_B : ∀ᵐ y ∂((σ d).restrict B),
        |U_full d N x y.1 - (N : ℝ)| ≤
          (C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) + ∑ j ∈ S_near, gj j y := by
      have hnull : (σ d) (Finset.univ.image x : Set (Sphere d)) = 0 :=
        Set.Finite.measure_zero (Finset.finite_toSet _) (σ d)
      have hmem_av : ∀ᵐ y ∂((σ d).restrict B), y ∉ (Finset.univ.image x : Set (Sphere d)) := by
        refine ae_restrict_of_ae ?_
        rw [ae_iff]
        convert hnull using 2
        ext y; simp
      filter_upwards [ae_restrict_mem hB_meas, hmem_av] with y hyB hy_av
      have hlow := pot_lower_bound_sphere hd hN hx y fun j hj => hy_av (by
        simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_univ, true_and]
        exact ⟨j, hj.symm⟩)
      have hup := smeared_pot_upper_bound hd hN hx y.1
      have hdiff : U_full d N x y.1 - Uδ y = ∑ j ∈ S_near, gj j y := by
        unfold U_full
        dsimp [Uδ]
        rw [← Finset.sum_sub_distrib]
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not => ?_
        have hgt : r + δ < ‖(x j).1 - z.1‖ := lt_of_not_ge (fun h => hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
        have hyB' : ‖y.1 - z.1‖ ≤ r := hyB
        have htri : ‖(x j).1 - z.1‖ ≤ ‖y.1 - (x j).1‖ + ‖y.1 - z.1‖ := by
          have := norm_add_le ((x j).1 - y.1) (y.1 - z.1)
          rw [sub_add_sub_cancel, norm_sub_rev (x j).1 y.1] at this; exact this
        have hdist_ge : δ ≤ ‖y.1 - (x j).1‖ := by linarith
        dsimp [gj]; rw [max_eq_right hdist_ge, sub_self]
      have hCen_nn : 0 ≤ C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := mul_nonneg (C_en_pos d).le hNpow_nn
      have habs : |U_full d N x y.1 - (N : ℝ)| ≤ (U_full d N x y.1 - (N : ℝ)) + 2 * C_en d * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        rw [abs_le]; constructor <;> linarith
      change Uδ y ≤ _ at hup
      linarith
    have hrhs_int : IntegrableOn (fun y : Sphere d =>
        (C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) + ∑ j ∈ S_near, gj j y) B (σ d) :=
      (integrable_const _).integrableOn.add (integrable_finsetSum S_near fun j _ => (hgj_int j).integrableOn)
    have hsplit_int : ∫ y in B, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
        ((C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ))) * (σ d).real B +
        ∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) := by
      refine le_trans (integral_mono_ae hF_int.integrableOn hrhs_int hae_B) ?_
      rw [integral_add (integrable_const _).integrableOn
        (integrable_finsetSum S_near fun j _ => (hgj_int j).integrableOn),
        integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        integral_finsetSum S_near fun j _ => (hgj_int j).integrableOn]
      rw [mul_comm]; rfl
    have hB_vol : (σ d).real B ≤ r ^ d / ((d : ℝ) * capA d 2) := by
      dsimp [B]; rw [σ_closedCap hd z hr.le hr2]
      have hle := div_le_div_of_nonneg_right (capA_le_div hd hr.le hr2) hcap_pos.le
      simpa only [div_div] using hle
    have hterm_sm : ((C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ))) * (σ d).real B ≤
        C_sm * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) := by
      have hnn : 0 ≤ (C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        have := C_smear_pos hd; have := C_en_pos d; positivity
      calc _ ≤ ((C_smear d + 2 * C_en d) * (N : ℝ) ^ (1 - 1 / (d : ℝ))) * (r ^ d / ((d : ℝ) * capA d 2)) :=
            mul_le_mul_of_nonneg_left hB_vol hnn
        _ = C_sm * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) := by dsimp [C_sm]; ring
    -- Bound `∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d)` in two cases: `δ ≤ r` vs `r < δ`!
    have hterm_sing : ∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) ≤
        C_sing * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) + (2 / capA d 2) * r := by
      by_cases hδr : δ ≤ r
      · -- Case `δ ≤ r`: each `∫_B gj j ≤ δ / capA d 2`, and `S_near.card ≤ C_pack * (1 + (2 r / h)^d)`!
        have heach : ∀ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) ≤ δ / capA d 2 := fun j _ => by
          let Bj : Set (Sphere d) := {y : Sphere d | ‖y.1 - (x j).1‖ ≤ δ}
          have hBj_meas : MeasurableSet Bj :=
            isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
          have hgj_nn : ∀ᵐ y ∂(σ d), 0 ≤ gj j y := by
            filter_upwards [ae_dist_mem_Ioo hd (x j)] with y hy
            dsimp [gj]
            have hle := Real.rpow_le_rpow_of_nonpos hy.1 (le_max_right δ ‖y.1 - (x j).1‖)
              (show -((d : ℝ) - 1) ≤ 0 by linarith)
            linarith
          have hgj_le_ind : ∀ᵐ y ∂(σ d), gj j y ≤ Bj.indicator (fun y => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) y := by
            filter_upwards [ae_dist_mem_Ioo hd (x j)] with y _
            by_cases hy : ‖y.1 - (x j).1‖ ≤ δ
            · simp only [Set.indicator, Bj, mem_ofPred_eq, hy, ↓reduceIte, gj]
              linarith [Real.rpow_nonneg (le_trans hδ_pos.le (le_max_left δ ‖y.1 - (x j).1‖)) (-((d : ℝ) - 1))]
            · have hgt : δ ≤ ‖y.1 - (x j).1‖ := le_of_not_ge hy
              simp only [Set.indicator, Bj, mem_ofPred_eq, hy, ↓reduceIte, gj, max_eq_right hgt, sub_self, le_rfl]
          have h1 : ∫ y in B, gj j y ∂(σ d) ≤ ∫ y : Sphere d, gj j y ∂(σ d) :=
            setIntegral_le_integral (hgj_int j) hgj_nn
          have hint_ind : Integrable (Bj.indicator fun y : Sphere d => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
            ((newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
              (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).indicator hBj_meas
          have h2 : ∫ y : Sphere d, gj j y ∂(σ d) ≤ ∫ y in Bj, ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) ∂(σ d) := by
            rw [← integral_indicator hBj_meas]
            exact integral_mono_ae (hgj_int j) hint_ind hgj_le_ind
          exact le_trans (le_trans h1 h2) (integral_newton_cap_le hd (x j) hδ_pos.le (by linarith))
        have hsum_le : ∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) ≤ (S_near.card : ℝ) * (δ / capA d 2) := by
          calc ∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d)
              ≤ ∑ _ ∈ S_near, (δ / capA d 2) := Finset.sum_le_sum heach
            _ = (S_near.card : ℝ) * (δ / capA d 2) := by simp
        have hcard := hpack hN hx z (by linarith : 0 < r + δ)
        have h1_le : 1 ≤ (r / δ) ^ d := one_le_pow₀ ((one_le_div hδ_pos).mpr hδr)
        have hrδ_le : ((r + δ) / hScale d N) ^ d ≤ (2 : ℝ) ^ d * (r / hScale d N) ^ d := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (div_nonneg (by linarith) hh_pos.le)
            (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) hh_pos.le) d
        have hc_pos : 0 < (1 / 4 : ℝ) * c_sep d := mul_pos (by norm_num) (c_sep_pos hd)
        have h1_bound : (1 : ℝ) ≤ ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (r / hScale d N) ^ d := by
          have heq : (r / δ) ^ d = ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (r / hScale d N) ^ d := by
            rw [← mul_pow]; congr 1; dsimp [δ, δ_smear]; field_simp [hc_pos.ne', hh_pos.ne']
          linarith
        have hhr_eq : (r / hScale d N) ^ d * hScale d N = (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d := by
          rw [div_pow, div_mul_eq_mul_div, ← inv_hScale_pow_sub_one hd (by omega), inv_pow]
          have hpow : (hScale d N) ^ d = (hScale d N) ^ (d - 1) * hScale d N := by
            rw [← pow_succ, show d - 1 + 1 = d by omega]
          rw [hpow]
          field_simp [hh_pos.ne']
        have hcard_mul : (S_near.card : ℝ) * (δ / capA d 2) ≤ C_sing * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) := by
          have hcard2 : (S_near.card : ℝ) ≤
              C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * (r / hScale d N) ^ d := by
            calc (S_near.card : ℝ) ≤ C_pack * (1 + ((r + δ) / hScale d N) ^ d) := hcard
              _ ≤ C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * (r / hScale d N) ^ d +
                    (2 : ℝ) ^ d * (r / hScale d N) ^ d) :=
                  mul_le_mul_of_nonneg_left (add_le_add h1_bound hrδ_le) hCpack_pos.le
              _ = C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * (r / hScale d N) ^ d := by ring
          have hprod : (S_near.card : ℝ) * (δ / capA d 2) ≤
              C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * ((1 / 4 : ℝ) * c_sep d) / capA d 2 *
                ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) := by
            calc (S_near.card : ℝ) * (δ / capA d 2)
                ≤ (C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * (r / hScale d N) ^ d) *
                    (((1 / 4 : ℝ) * c_sep d) * hScale d N / capA d 2) :=
                  mul_le_mul_of_nonneg_right hcard2 (div_nonneg hδ_pos.le hcap_pos.le)
              _ = C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * ((1 / 4 : ℝ) * c_sep d) / capA d 2 *
                    ((r / hScale d N) ^ d * hScale d N) := by ring
              _ = _ := by rw [hhr_eq]
          refine le_trans hprod (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hNpow_nn (pow_nonneg hr.le d)))
          have hpow_inv : ((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d * ((1 / 4 : ℝ) * c_sep d) =
              ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) := by
            rw [inv_pow, ← Real.rpow_natCast _ d, ← Real.rpow_neg hc_pos.le,
              ← Real.rpow_add_one hc_pos.ne']
            congr 1; ring
          have hle_c : C_pack * (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * ((1 / 4 : ℝ) * c_sep d) / capA d 2 ≤ C_sing := by
            have h1 : (((1 / 4 : ℝ) * c_sep d)⁻¹ ^ d + (2 : ℝ) ^ d) * ((1 / 4 : ℝ) * c_sep d) =
                ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) + (2 : ℝ) ^ d * ((1 / 4 : ℝ) * c_sep d) := by
              rw [add_mul, hpow_inv]
            rw [mul_assoc C_pack, h1]
            dsimp [C_sing]
            have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have hnn1 : 0 ≤ C_pack * ((1 / 4 : ℝ) * c_sep d) / capA d 2 := by positivity
            have hnn2 : 0 ≤ C_pack * ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) / capA d 2 := by
              have : 0 ≤ ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) := Real.rpow_nonneg hc_pos.le _
              positivity
            have hrewrite : C_pack * (((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) +
                  (2 : ℝ) ^ d * ((1 / 4 : ℝ) * c_sep d)) / capA d 2 =
                C_pack * ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) / capA d 2 +
                (2 : ℝ) ^ d * (C_pack * ((1 / 4 : ℝ) * c_sep d) / capA d 2) := by ring
            rw [hrewrite]
            have hrhs_r : C_pack * ((1 / 4 : ℝ) * c_sep d) * (1 + (2 : ℝ) ^ d) / capA d 2 +
                C_pack * ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) * (2 : ℝ) ^ d / capA d 2 =
                (2 : ℝ) ^ d * (C_pack * ((1 / 4 : ℝ) * c_sep d) ^ (-((d : ℝ) - 1)) / capA d 2) +
                (1 + (2 : ℝ) ^ d) * (C_pack * ((1 / 4 : ℝ) * c_sep d) / capA d 2) := by ring
            rw [hrhs_r]
            nlinarith
          exact hle_c
        linarith [show (0 : ℝ) ≤ (2 / capA d 2) * r by positivity]
      · -- Case `r < δ`: `S_near` has AT MOST ONE element!
        have hr_lt_δ : r < δ := lt_of_not_ge hδr
        have hsubsing : (S_near : Set (Fin N)).Subsingleton := by
          intro i hi j hj
          by_contra hij
          have hi' : ‖(x i).1 - z.1‖ ≤ r + δ := (Finset.mem_filter.mp hi).2
          have hj' : ‖(x j).1 - z.1‖ ≤ r + δ := (Finset.mem_filter.mp hj).2
          have hsep := minimizer_separation hd hN hx hij
          have htri : ‖(x i).1 - (x j).1‖ ≤ ‖(x i).1 - z.1‖ + ‖(x j).1 - z.1‖ := by
            have := norm_add_le ((x i).1 - z.1) (z.1 - (x j).1)
            rw [sub_add_sub_cancel, norm_sub_rev z.1 (x j).1] at this; exact this
          have h4 : 4 * δ ≤ ‖(x i).1 - (x j).1‖ := by dsimp [δ, δ_smear]; linarith
          linarith
        have hcard1 : S_near.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => hsubsing hi hj
        have hbound_one : ∀ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) ≤ (2 / capA d 2) * r := fun j _ => by
          let B1 : Set (Sphere d) := {y : Sphere d | ‖y.1 - (x j).1‖ ≤ r}
          have hB1_meas : MeasurableSet B1 :=
            isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
          have hdom : ∀ᵐ y ∂((σ d).restrict B),
              gj j y ≤ B1.indicator (fun y => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) y + r ^ (-((d : ℝ) - 1)) := by
            refine Eventually.of_forall fun y => ?_
            have hgj_le : gj j y ≤ ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1)) := by
              dsimp [gj]; linarith [Real.rpow_nonneg (le_trans hδ_pos.le (le_max_left δ ‖y.1 - (x j).1‖)) (-((d : ℝ) - 1))]
            by_cases hy1 : ‖y.1 - (x j).1‖ ≤ r
            · simp only [Set.indicator, B1, mem_ofPred_eq, hy1, ↓reduceIte]
              linarith [Real.rpow_nonneg hr.le (-((d : ℝ) - 1))]
            · have hgt : r ≤ ‖y.1 - (x j).1‖ := le_of_not_ge hy1
              simp only [Set.indicator, B1, mem_ofPred_eq, hy1, ↓reduceIte, zero_add]
              exact le_trans hgj_le (Real.rpow_le_rpow_of_nonpos hr hgt (by linarith))
          have hint1 : Integrable (B1.indicator fun y : Sphere d => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) (σ d) :=
            ((newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
              (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).indicator hB1_meas
          have hstep := integral_mono_ae (hgj_int j).integrableOn
            (hint1.integrableOn.add (integrable_const _).integrableOn) hdom
          dsimp only [Pi.add_apply] at hstep
          rw [integral_add hint1.integrableOn (integrable_const _).integrableOn,
            integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hstep
          have hI1 : ∫ y in B, B1.indicator (fun y => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) y ∂(σ d) ≤ r / capA d 2 := by
            have hnn_ind : ∀ᵐ y ∂(σ d), 0 ≤ B1.indicator (fun y : Sphere d => ‖y.1 - (x j).1‖ ^ (-((d : ℝ) - 1))) y :=
              Eventually.of_forall fun y => by
                by_cases h : y ∈ B1 <;> simp [Set.indicator, h, Real.rpow_nonneg]
            refine le_trans (setIntegral_le_integral hint1 hnn_ind) ?_
            rw [integral_indicator hB1_meas]
            exact integral_newton_cap_le hd (x j) hr.le hr2
          have hI2 : ((σ d) B).toReal * r ^ (-((d : ℝ) - 1)) ≤ r / capA d 2 := by
            have hvol : ((σ d) B).toReal ≤ r ^ d / ((d : ℝ) * capA d 2) := hB_vol
            have hr_pow_eq : r ^ d * r ^ (-((d : ℝ) - 1)) = r := by
              rw [← Real.rpow_natCast r d, ← Real.rpow_add hr]; simp
            calc ((σ d) B).toReal * r ^ (-((d : ℝ) - 1))
                ≤ (r ^ d / ((d : ℝ) * capA d 2)) * r ^ (-((d : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right hvol (Real.rpow_nonneg hr.le _)
              _ = (r ^ d * r ^ (-((d : ℝ) - 1))) / ((d : ℝ) * capA d 2) := by ring
              _ = r / ((d : ℝ) * capA d 2) := by rw [hr_pow_eq]
              _ ≤ r / capA d 2 := by
                  refine div_le_div_of_nonneg_left hr.le hcap_pos ?_
                  nlinarith
          have h2r : r / capA d 2 + r / capA d 2 = (2 / capA d 2) * r := by ring
          linarith
        have hsum_le : ∑ j ∈ S_near, ∫ y in B, gj j y ∂(σ d) ≤ (2 / capA d 2) * r := by
          have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
          rcases Finset.card_le_one_iff_subset_singleton.mp hcard1 with ⟨j0, hj0⟩
          by_cases hmem : j0 ∈ S_near
          · have hEq : S_near = {j0} := Finset.Subset.antisymm hj0 (Finset.singleton_subset_iff.mpr hmem)
            rw [hEq, Finset.sum_singleton]; exact hbound_one j0 hmem
          · have hEq : S_near = ∅ := Finset.eq_empty_of_forall_notMem fun j hj =>
              hmem (Finset.mem_singleton.mp (hj0 hj) ▸ hj)
            rw [hEq, Finset.sum_empty]; positivity
        have hC_sing_nn : 0 ≤ C_sing * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d) := by
          have := c_sep_pos hd
          have hcs : 0 ≤ C_sing := by dsimp [C_sing]; positivity
          exact mul_nonneg hcs (mul_nonneg hNpow_nn (pow_nonneg hr.le d))
        linarith
    have hle1 : C_sm + C_sing ≤ C_L1 := by
      have : 0 ≤ 2 / capA d 2 := by positivity
      exact le_trans (by linarith) (le_max_left _ _)
    have hle2 : 2 / capA d 2 ≤ C_L1 := by
      have : 0 < C_smear d := C_smear_pos hd
      have : 0 < C_en d := C_en_pos d
      have : 0 < c_sep d := c_sep_pos hd
      have : 0 ≤ C_sm := by dsimp [C_sm]; positivity
      have : 0 ≤ C_sing := by dsimp [C_sing]; positivity
      exact le_trans (by linarith) (le_max_left _ _)
    have hnn1 : 0 ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) * r ^ d := mul_nonneg hNpow_nn (pow_nonneg hr.le d)
    nlinarith
  refine ⟨C_L1, hCL1_pos, fun {N} hN {x} hx z {r} hr => ?_⟩
  by_cases hr2 : r ≤ 2
  · exact hmain hN hx z hr hr2
  · have h2r : 2 ≤ r := le_of_not_ge hr2
    have hset_eq : {y : Sphere d | ‖y.1 - z.1‖ ≤ r} = {y : Sphere d | ‖y.1 - z.1‖ ≤ 2} := by
      ext y
      have hdist2 : ‖y.1 - z.1‖ ≤ 2 := by
        calc ‖y.1 - z.1‖ ≤ ‖y.1‖ + ‖z.1‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_sphere_val y, norm_sphere_val z]; norm_num
      simp only [mem_ofPred_eq, hdist2, iff_true]
      linarith
    rw [hset_eq]
    have h2 := hmain hN hx z (by norm_num) le_rfl
    have hpow : (2 : ℝ) ^ d ≤ r ^ d := pow_le_pow_left₀ (by norm_num) h2r d
    have hNpow_nn : 0 ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    refine le_trans h2 (mul_le_mul_of_nonneg_left ?_ hCL1_pos.le)
    nlinarith

/-- Coarse smooth count bound (eq. 12): for any `C^2` `r`-scale test `φ` supported in `B(z0, r)`,
`|∑ φ(x_j) - N ∫ φ dσ| ≤ C_12 * B * (1 + r / hScale d N)^(d - 1)`. -/
theorem coarse_smooth_count_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_12 : ℝ, 0 < C_12 ∧
      ∀ {N : ℕ}, 2 ≤ N → ∀ {x : Fin N → Sphere d}, IsNewtonMinimizer d N x →
        ∀ (z0 : Sphere d) {r B : ℝ}, 0 < r → r ≤ 1 / 4 → 0 ≤ B →
          ∀ {φ : E d → ℝ}, ContDiff ℝ 2 φ →
            (∀ ζ : Sphere d, r < ‖ζ.1 - z0.1‖ → φ ζ.1 = 0) →
            (∀ u : E d, |φ u| ≤ B) →
            (∀ u : E d, ‖fderiv ℝ φ u‖ ≤ B * r⁻¹) →
            (∀ u : E d, ‖iteratedFDeriv ℝ 2 φ u‖ ≤ B * r ^ (-2 : ℝ)) →
            |(∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)| ≤
              C_12 * B * (1 + r / hScale d N) ^ (d - 1) := by
  obtain ⟨C_pack, hCpack_pos, hpack⟩ := cap_point_count_le hd
  obtain ⟨C_L1, hCL1_pos, hL1⟩ := local_L1_F_bound hd
  have hd_cast : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hcap_pos : 0 < capA d 2 := capA_two_pos hd
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  let C_g : ℝ := 1 + 12 / (((d : ℝ) - 1) * capA d 2)
  have hCg_pos : 0 < C_g := by dsimp [C_g]; positivity
  let C_out : ℝ := (4 / ((d : ℝ) - 1)) / ((d : ℝ) * capA d 2)
  have hCout_pos : 0 < C_out := by dsimp [C_out]; positivity
  let C_12 : ℝ := max (2 * C_pack + 1 / ((d : ℝ) * capA d 2))
    (C_g * (2 * C_L1 * (2 : ℝ) ^ d) + 2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d)))
  have hC12_pos : 0 < C_12 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_12, hC12_pos, fun {N} hN {x} hx z0 {r B} hr hr14 hB {φ} hφ hsupp h0 h1 h2 => ?_⟩
  have hh_pos : 0 < hScale d N := hScale_pos (by omega)
  have hpow1_ge : 1 ≤ (1 + r / hScale d N) ^ (d - 1) :=
    one_le_pow₀ (by have : 0 ≤ r / hScale d N := div_nonneg hr.le hh_pos.le; linarith)
  by_cases hsmall : r < hScale d N
  · -- Small scale `r < h`: direct packing + volume bound!
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => ‖(x j).1 - z0.1‖ ≤ r
    have hsum_eq : ∑ j : Fin N, φ (x j).1 = ∑ j ∈ S, φ (x j).1 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
      exact hsupp (x j) (lt_of_not_ge fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    have hsum_abs : |∑ j : Fin N, φ (x j).1| ≤ (S.card : ℝ) * B := by
      rw [hsum_eq]
      calc |∑ j ∈ S, φ (x j).1| ≤ ∑ j ∈ S, |φ (x j).1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ S, B := Finset.sum_le_sum fun j _ => h0 (x j).1
        _ = (S.card : ℝ) * B := by simp
    have hcard_le : (S.card : ℝ) ≤ 2 * C_pack := by
      have hc := hpack hN hx z0 hr
      have hrh : (r / hScale d N) ^ d ≤ 1 := pow_le_one₀ (div_nonneg hr.le hh_pos.le) ((div_le_one hh_pos).mpr hsmall.le)
      nlinarith
    have hint_abs : |(N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)| ≤ B / ((d : ℝ) * capA d 2) := by
      let B0 : Set (Sphere d) := {y : Sphere d | ‖y.1 - z0.1‖ ≤ r}
      have hB0_meas : MeasurableSet B0 :=
        isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
      have hφ_ind : (fun y : Sphere d => φ y.1) = B0.indicator (fun y : Sphere d => φ y.1) := by
        funext y
        by_cases hy : ‖y.1 - z0.1‖ ≤ r
        · simp [B0, Set.indicator, hy]
        · simp [B0, Set.indicator, hy, hsupp y (lt_of_not_ge hy)]
      have hint_le : |∫ y : Sphere d, φ y.1 ∂(σ d)| ≤ B * (σ d).real B0 := by
        rw [hφ_ind, integral_indicator hB0_meas, ← Real.norm_eq_abs]
        have hle := norm_integral_le_of_norm_le_const (μ := (σ d).restrict B0)
          (C := B) (f := fun y : Sphere d => φ y.1)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact h0 y.1)
        simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using hle
      have hvol : (σ d).real B0 ≤ r ^ d / ((d : ℝ) * capA d 2) := by
        dsimp [B0]; rw [σ_closedCap hd z0 hr.le (by linarith)]
        have hle := div_le_div_of_nonneg_right (capA_le_div hd hr.le (by linarith)) hcap_pos.le
        simpa only [div_div] using hle
      have hN_rd : (N : ℝ) * r ^ d ≤ 1 := by
        have h1 : r ^ d ≤ (hScale d N) ^ d := pow_le_pow_left₀ hr.le hsmall.le d
        rw [hScale_pow_d (by omega) (by omega)] at h1
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
        calc (N : ℝ) * r ^ d ≤ (N : ℝ) * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h1 hNpos.le
          _ = 1 := mul_inv_cancel₀ hNpos.ne'
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      calc (N : ℝ) * |∫ y : Sphere d, φ y.1 ∂(σ d)|
          ≤ (N : ℝ) * (B * (r ^ d / ((d : ℝ) * capA d 2))) :=
            mul_le_mul_of_nonneg_left (le_trans hint_le (mul_le_mul_of_nonneg_left hvol hB)) (Nat.cast_nonneg N)
        _ = ((N : ℝ) * r ^ d) * (B / ((d : ℝ) * capA d 2)) := by ring
        _ ≤ 1 * (B / ((d : ℝ) * capA d 2)) := mul_le_mul_of_nonneg_right hN_rd (by positivity)
        _ = B / ((d : ℝ) * capA d 2) := one_mul _
    have htri : |(∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)| ≤
        (2 * C_pack + 1 / ((d : ℝ) * capA d 2)) * B := by
      have hsub := abs_sub (∑ j : Fin N, φ (x j).1) ((N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d))
      have h1 : (S.card : ℝ) * B ≤ (2 * C_pack) * B := mul_le_mul_of_nonneg_right hcard_le hB
      linarith [show B / ((d : ℝ) * capA d 2) = 1 / ((d : ℝ) * capA d 2) * B by ring]
    have hC_ge : 2 * C_pack + 1 / ((d : ℝ) * capA d 2) ≤ C_12 := le_max_left _ _
    calc |(∑ j : Fin N, φ (x j).1) - (N : ℝ) * ∫ y : Sphere d, φ y.1 ∂(σ d)|
        ≤ (2 * C_pack + 1 / ((d : ℝ) * capA d 2)) * B := htri
      _ ≤ C_12 * B := mul_le_mul_of_nonneg_right hC_ge hB
      _ ≤ C_12 * B * (1 + r / hScale d N) ^ (d - 1) := by nlinarith [mul_nonneg hC12_pos.le hB]
  · -- Large scale `hScale d N ≤ r`: apply `newton_boundary_inversion` + near/dyadic far split!
    have hhr : hScale d N ≤ r := le_of_not_gt hsmall
    have hinv := newton_boundary_inversion hd hφ x
    rw [hinv]
    have hF_abs_int : Integrable (fun y : Sphere d => |U_full d N x y.1 - (N : ℝ)|) (σ d) :=
      ((integrable_finsetSum Finset.univ fun j _ =>
        (newton_shell_inner hd (x := (x j).1) (by rw [norm_sphere_val (x j)])).1.congr
          (Eventually.of_forall fun y => by dsimp only; rw [norm_sub_rev])).sub
        (integrable_const (N : ℝ))).abs
    have hG_bdd : ∀ y : Sphere d, |G_op d φ y| ≤ C_g * B * r⁻¹ :=
      G_op_near_bound hd hφ hr (by linarith) hB h0 h1 h2
    have hL1_ge : ∀ {ρ : ℝ}, hScale d N ≤ ρ →
        ∫ y in {y : Sphere d | ‖y.1 - z0.1‖ ≤ ρ}, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
          2 * C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * ρ ^ d) := fun {ρ} hρ => by
      have hρ_pos : 0 < ρ := lt_of_lt_of_le hh_pos hρ
      have hl := hL1 hN hx z0 hρ_pos
      have hρ_le : ρ ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) * ρ ^ d := by
        rw [← inv_hScale_pow_sub_one hd (by omega), inv_pow]
        have h1 : (hScale d N) ^ (d - 1) ≤ ρ ^ (d - 1) := pow_le_pow_left₀ hh_pos.le hρ (d - 1)
        have hpow : ρ ^ d = ρ ^ (d - 1) * ρ := by conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        rw [hpow, ← mul_assoc]
        have hge1 : 1 ≤ ((hScale d N) ^ (d - 1))⁻¹ * ρ ^ (d - 1) := by
          rw [← div_eq_inv_mul, one_le_div (pow_pos hh_pos _)]; exact h1
        nlinarith
      nlinarith [hl, hCL1_pos]
    -- Dyadic decomposition with `K = Nat.ceil (1 / r) + 1` (so `2^K * (2 r) ≥ 2`!)
    let K : ℕ := Nat.ceil (1 / r) + 1
    let B0 : Set (Sphere d) := {y : Sphere d | ‖y.1 - z0.1‖ ≤ 2 * r}
    let A : ℕ → Set (Sphere d) := fun m =>
      {y : Sphere d | (2 : ℝ) ^ m * (2 * r) < ‖y.1 - z0.1‖ ∧ ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ (m + 1) * (2 * r)}
    have hB0_meas : MeasurableSet B0 :=
      isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
    have hA_meas : ∀ m : ℕ, MeasurableSet (A m) := fun m =>
      (isOpen_lt continuous_const (continuous_subtype_val.sub continuous_const).norm).measurableSet.inter
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).measurableSet
    -- Pointwise domination of `|(U_full y - N) * G_op φ y|` by sum of indicators over `B0` and `A m` (`m < K`)!
    have hcover : ∀ y : Sphere d, y ∈ B0 ∨ ∃ m ∈ Finset.range K, y ∈ A m := by
      intro y
      by_cases hy0 : ‖y.1 - z0.1‖ ≤ 2 * r
      · exact Or.inl hy0
      · right
        have hgt0 : 2 * r < ‖y.1 - z0.1‖ := lt_of_not_ge hy0
        have h2K : 2 ≤ (2 : ℝ) ^ K * (2 * r) := by
          have h1 : (K : ℝ) ≤ (2 : ℝ) ^ K := by
            have : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
            exact_mod_cast this
          have h2 : 1 / r ≤ (K : ℝ) := by
            have := Nat.le_ceil (1 / r); dsimp [K]; push_cast; linarith
          have h3 : 1 / r ≤ (2 : ℝ) ^ K := le_trans h2 h1
          have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * r by positivity)
          have h5 : 1 / r * (2 * r) = 2 := by field_simp [hr.ne']
          linarith
        have hdist2 : ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ K * (2 * r) := by
          have : ‖y.1 - z0.1‖ ≤ 2 := by
            calc ‖y.1 - z0.1‖ ≤ ‖y.1‖ + ‖z0.1‖ := norm_sub_le _ _
              _ = 2 := by rw [norm_sphere_val y, norm_sphere_val z0]; norm_num
          linarith
        -- Smallest `m` with `‖y - z0‖ ≤ 2^(m+1) * (2 r)`
        have hex : ∃ n : ℕ, ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ n * (2 * r) := ⟨K, hdist2⟩
        let n0 : ℕ := Nat.find hex
        have hn0_le : ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ n0 * (2 * r) := Nat.find_spec hex
        have hn0_leK : n0 ≤ K := Nat.find_min' hex hdist2
        have hn0_pos : 1 ≤ n0 := by
          by_contra h0
          have hn0_0 : n0 = 0 := by omega
          rw [hn0_0, pow_zero, one_mul] at hn0_le
          linarith
        refine ⟨n0 - 1, Finset.mem_range.mpr (by omega), ?_, ?_⟩
        · have hmin := Nat.find_min hex (show n0 - 1 < n0 by omega)
          exact lt_of_not_ge hmin
        · rwa [show n0 - 1 + 1 = n0 by omega]
    have hpt_dom : ∀ y : Sphere d,
        |(U_full d N x y.1 - (N : ℝ)) * G_op d φ y| ≤
          B0.indicator (fun y => (C_g * B * r⁻¹) * |U_full d N x y.1 - (N : ℝ)|) y +
          ∑ m ∈ Finset.range K, (A m).indicator (fun y =>
            (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y := by
      intro y
      have hG_out : ∀ m : ℕ, y ∈ A m → |G_op d φ y| ≤ C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1) := by
        intro m hm
        have hδm : 0 < (2 : ℝ) ^ m * r := by positivity
        have hsupp_y : ∀ ζ : Sphere d, ‖y.1 - ζ.1‖ < (2 : ℝ) ^ m * r → φ ζ.1 = 0 := fun ζ hζ => by
          refine hsupp ζ ?_
          have htri : ‖y.1 - z0.1‖ ≤ ‖y.1 - ζ.1‖ + ‖ζ.1 - z0.1‖ := by
            have := norm_add_le (y.1 - ζ.1) (ζ.1 - z0.1); rwa [sub_add_sub_cancel] at this
          have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hm1 : (2 : ℝ) ^ m * (2 * r) < ‖y.1 - z0.1‖ := hm.1
          nlinarith
        rw [G_op_eq_outside hd hφ.continuous hδm hsupp_y, abs_mul, abs_neg,
          abs_of_pos (div_pos (by norm_num) hd1_pos)]
        let Br : Set (Sphere d) := {ζ : Sphere d | ‖ζ.1 - z0.1‖ ≤ r}
        have hBr_meas : MeasurableSet Br :=
          isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const |>.measurableSet
        have hfun_eq : (fun ζ : Sphere d => φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1)) =
            Br.indicator (fun ζ : Sphere d => φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1)) := by
          funext ζ
          by_cases hζ : ‖ζ.1 - z0.1‖ ≤ r
          · simp [Br, Set.indicator, hζ]
          · simp [Br, Set.indicator, hζ, hsupp ζ (lt_of_not_ge hζ)]
        rw [hfun_eq, integral_indicator hBr_meas, ← Real.norm_eq_abs]
        have hbound_int : ‖∫ ζ in Br, φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)‖ ≤
            (B / ((2 : ℝ) ^ m * r) ^ (d + 1)) * (σ d).real Br := by
          have hle := norm_integral_le_of_norm_le_const (μ := (σ d).restrict Br)
            (C := B / ((2 : ℝ) ^ m * r) ^ (d + 1))
            (f := fun ζ : Sphere d => φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1))
            (by
              filter_upwards [ae_restrict_mem hBr_meas] with ζ hζ
              have hζ' : ‖ζ.1 - z0.1‖ ≤ r := hζ
              have hdist : (2 : ℝ) ^ m * r ≤ ‖y.1 - ζ.1‖ := by
                have htri : ‖y.1 - z0.1‖ ≤ ‖y.1 - ζ.1‖ + ‖ζ.1 - z0.1‖ := by
                  have := norm_add_le (y.1 - ζ.1) (ζ.1 - z0.1); rwa [sub_add_sub_cancel] at this
                have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
                have hm1 : (2 : ℝ) ^ m * (2 * r) < ‖y.1 - z0.1‖ := hm.1
                nlinarith
              rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              exact div_le_div₀ hB (h0 ζ.1) (pow_pos hδm _) (pow_le_pow_left₀ hδm.le hdist _))
          simpa only [Measure.real, Measure.restrict_apply_univ, mul_comm] using hle
        have hvol_Br : (σ d).real Br ≤ r ^ d / ((d : ℝ) * capA d 2) := by
          dsimp [Br]; rw [σ_closedCap hd z0 hr.le (by linarith)]
          have hle := div_le_div_of_nonneg_right (capA_le_div hd hr.le (by linarith)) hcap_pos.le
          simpa only [div_div] using hle
        calc (4 / ((d : ℝ) - 1)) * ‖∫ ζ in Br, φ ζ.1 / ‖y.1 - ζ.1‖ ^ (d + 1) ∂(σ d)‖
            ≤ (4 / ((d : ℝ) - 1)) * ((B / ((2 : ℝ) ^ m * r) ^ (d + 1)) * (r ^ d / ((d : ℝ) * capA d 2))) :=
              mul_le_mul_of_nonneg_left (le_trans hbound_int (mul_le_mul_of_nonneg_left hvol_Br (by positivity)))
                (div_nonneg (by norm_num) hd1_pos.le)
          _ = C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1) := by dsimp [C_out]; ring
      have hterm0_nn : 0 ≤ B0.indicator (fun y => (C_g * B * r⁻¹) * |U_full d N x y.1 - (N : ℝ)|) y := by
        by_cases h : y ∈ B0 <;> simp [Set.indicator, h]; positivity
      have hsum_nn : 0 ≤ ∑ m ∈ Finset.range K, (A m).indicator (fun y =>
          (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y :=
        Finset.sum_nonneg fun m _ => by
          by_cases h : y ∈ A m <;> simp [Set.indicator, h]; positivity
      rcases hcover y with hy0 | ⟨m, hmK, hym⟩
      · rw [abs_mul, mul_comm |U_full d N x y.1 - (N : ℝ)|]
        have h1 : |G_op d φ y| * |U_full d N x y.1 - (N : ℝ)| ≤ (C_g * B * r⁻¹) * |U_full d N x y.1 - (N : ℝ)| :=
          mul_le_mul_of_nonneg_right (hG_bdd y) (abs_nonneg _)
        simpa only [Set.indicator, hy0, ↓reduceIte] using le_trans h1 (le_add_of_nonneg_right hsum_nn)
      · rw [abs_mul, mul_comm |U_full d N x y.1 - (N : ℝ)|]
        have h1 : |G_op d φ y| * |U_full d N x y.1 - (N : ℝ)| ≤
            (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)| :=
          mul_le_mul_of_nonneg_right (hG_out m hym) (abs_nonneg _)
        have hsingle : (A m).indicator (fun y =>
            (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y ≤
            ∑ m' ∈ Finset.range K, (A m').indicator (fun y =>
              (C_out * B * r ^ d / ((2 : ℝ) ^ m' * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y :=
          Finset.single_le_sum
            (f := fun m' => (A m').indicator (fun y =>
              (C_out * B * r ^ d / ((2 : ℝ) ^ m' * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y)
            (fun m' _ => by
              by_cases h : y ∈ A m'
              · rw [Set.indicator_of_mem h]; positivity
              · rw [Set.indicator_of_notMem h])
            hmK
        rw [Set.indicator_of_mem hym] at hsingle
        linarith
    have hint_dom : Integrable (fun y : Sphere d =>
        B0.indicator (fun y => (C_g * B * r⁻¹) * |U_full d N x y.1 - (N : ℝ)|) y +
        ∑ m ∈ Finset.range K, (A m).indicator (fun y =>
          (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y) (σ d) :=
      ((hF_abs_int.const_mul _).indicator hB0_meas).add
        (integrable_finsetSum (Finset.range K) fun m _ => ((hF_abs_int.const_mul _).indicator (hA_meas m)))
    by_cases hG_int_prod : Integrable (fun y : Sphere d => (U_full d N x y.1 - (N : ℝ)) * G_op d φ y) (σ d)
    · have habs_le : |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * G_op d φ y ∂(σ d)| ≤
          ∫ y : Sphere d,
            (B0.indicator (fun y => (C_g * B * r⁻¹) * |U_full d N x y.1 - (N : ℝ)|) y +
             ∑ m ∈ Finset.range K, (A m).indicator (fun y =>
               (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y) ∂(σ d) := by
        rw [← Real.norm_eq_abs]
        refine le_trans (norm_integral_le_integral_norm _) ?_
        exact integral_mono hG_int_prod.norm hint_dom fun y => by rw [Real.norm_eq_abs]; exact hpt_dom y
      rw [integral_add ((hF_abs_int.const_mul _).indicator hB0_meas)
        (integrable_finsetSum (Finset.range K) fun m _ => ((hF_abs_int.const_mul _).indicator (hA_meas m))),
        integral_indicator hB0_meas, integral_const_mul,
        integral_finsetSum (Finset.range K) fun m _ => ((hF_abs_int.const_mul _).indicator (hA_meas m))] at habs_le
      -- Bound the near term `B0`
      have hnear_term : (C_g * B * r⁻¹) * ∫ y in B0, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
          (C_g * (2 * C_L1 * (2 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) := by
        have h1 := hL1_ge (ρ := 2 * r) (by linarith)
        have hpow_eq : r⁻¹ * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * r) ^ d) =
            (2 : ℝ) ^ d * (r / hScale d N) ^ (d - 1) := by
          rw [mul_pow, ← inv_hScale_pow_sub_one hd (by omega), inv_pow, div_pow]
          have hr_pow : r ^ d = r ^ (d - 1) * r := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          rw [hr_pow]; field_simp [hr.ne', hh_pos.ne']
        calc (C_g * B * r⁻¹) * ∫ y in B0, |U_full d N x y.1 - (N : ℝ)| ∂(σ d)
            ≤ (C_g * B * r⁻¹) * (2 * C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * r) ^ d)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = C_g * (2 * C_L1) * B * (r⁻¹ * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * (2 * r) ^ d)) := by ring
          _ = C_g * (2 * C_L1) * B * ((2 : ℝ) ^ d * (r / hScale d N) ^ (d - 1)) := by rw [hpow_eq]
          _ = (C_g * (2 * C_L1 * (2 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) := by ring
      -- Bound each annulus `A m`
      have hann_term : ∀ m ∈ Finset.range K,
          ∫ y : Sphere d, (A m).indicator (fun y =>
            (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y ∂(σ d) ≤
          (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) * (1 / 2 : ℝ) ^ m := fun m _ => by
        rw [integral_indicator (hA_meas m), integral_const_mul]
        have hAm_sub : A m ⊆ {y : Sphere d | ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ (m + 1) * (2 * r)} := fun y hy => hy.2
        have hmono_int : ∫ y in A m, |U_full d N x y.1 - (N : ℝ)| ∂(σ d) ≤
            ∫ y in {y : Sphere d | ‖y.1 - z0.1‖ ≤ (2 : ℝ) ^ (m + 1) * (2 * r)},
              |U_full d N x y.1 - (N : ℝ)| ∂(σ d) :=
          setIntegral_mono_set hF_abs_int.integrableOn (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall hAm_sub)
        have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
        have hL1m := hL1_ge (ρ := (2 : ℝ) ^ (m + 1) * (2 * r)) (by nlinarith)
        have hpow_alg : (r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) *
            ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * ((2 : ℝ) ^ (m + 1) * (2 * r)) ^ d) =
            (4 : ℝ) ^ d * (r / hScale d N) ^ (d - 1) * (1 / 2 : ℝ) ^ m := by
          rw [← inv_hScale_pow_sub_one hd (by omega), inv_pow, div_pow]
          have h1 : ((2 : ℝ) ^ (m + 1) * (2 * r)) ^ d = (4 : ℝ) ^ d * ((2 : ℝ) ^ m) ^ d * r ^ d := by
            have : (2 : ℝ) ^ (m + 1) * (2 * r) = 4 * (2 : ℝ) ^ m * r := by rw [pow_succ]; ring
            rw [this, mul_pow, mul_pow]
          have h2 : ((2 : ℝ) ^ m * r) ^ (d + 1) = ((2 : ℝ) ^ m) ^ d * (2 : ℝ) ^ m * (r ^ d * r) := by
            rw [mul_pow, pow_succ, pow_succ]
          have hr_pow : r ^ d = r ^ (d - 1) * r := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
          have h2md_ne : ((2 : ℝ) ^ m) ^ d ≠ 0 := by positivity
          rw [h1, h2, one_div, inv_pow, hr_pow]
          field_simp [hr.ne', hh_pos.ne', h2m_ne, h2md_ne]
        calc (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * ∫ y in A m, |U_full d N x y.1 - (N : ℝ)| ∂(σ d)
            ≤ (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) *
                (2 * C_L1 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * ((2 : ℝ) ^ (m + 1) * (2 * r)) ^ d)) :=
              mul_le_mul_of_nonneg_left (le_trans hmono_int hL1m) (by positivity)
          _ = C_out * (2 * C_L1) * B * ((r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) *
                ((N : ℝ) ^ (1 - 1 / (d : ℝ)) * ((2 : ℝ) ^ (m + 1) * (2 * r)) ^ d)) := by ring
          _ = C_out * (2 * C_L1) * B * ((4 : ℝ) ^ d * (r / hScale d N) ^ (d - 1) * (1 / 2 : ℝ) ^ m) := by
              rw [hpow_alg]
          _ = (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) * (1 / 2 : ℝ) ^ m := by ring
      have hgeom : ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
        have hrew : ((1 / 2 : ℝ) ^ K - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ K) := by ring
        linarith
      have hsum_ann : ∑ m ∈ Finset.range K, ∫ y : Sphere d, (A m).indicator (fun y =>
          (C_out * B * r ^ d / ((2 : ℝ) ^ m * r) ^ (d + 1)) * |U_full d N x y.1 - (N : ℝ)|) y ∂(σ d) ≤
          2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) := by
        calc _ ≤ ∑ m ∈ Finset.range K,
              ((C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) * (1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum hann_term
          _ = ((C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1)) *
              ∑ m ∈ Finset.range K, (1 / 2 : ℝ) ^ m := (Finset.mul_sum _ _ _).symm
          _ ≤ ((C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1)) * 2 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) := by ring
      have hrh_le : (r / hScale d N) ^ (d - 1) ≤ (1 + r / hScale d N) ^ (d - 1) :=
        pow_le_pow_left₀ (div_nonneg hr.le hh_pos.le) (by linarith) (d - 1)
      have hC_ge : C_g * (2 * C_L1 * (2 : ℝ) ^ d) + 2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) ≤ C_12 :=
        le_max_right _ _
      have hBpow_nn : 0 ≤ B * (r / hScale d N) ^ (d - 1) := mul_nonneg hB (pow_nonneg (div_nonneg hr.le hh_pos.le) _)
      change |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * G_op d φ y ∂(σ d)| ≤ _
      calc |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * G_op d φ y ∂(σ d)|
          ≤ (C_g * (2 * C_L1 * (2 : ℝ) ^ d) + 2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d))) *
              (B * (r / hScale d N) ^ (d - 1)) := by
              have hrew : (C_g * (2 * C_L1 * (2 : ℝ) ^ d) + 2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d))) *
                  (B * (r / hScale d N) ^ (d - 1)) =
                  C_g * (2 * C_L1 * (2 : ℝ) ^ d) * B * (r / hScale d N) ^ (d - 1) +
                  2 * (C_out * (2 * C_L1 * (4 : ℝ) ^ d)) * B * (r / hScale d N) ^ (d - 1) := by ring
              linarith
        _ ≤ C_12 * (B * (r / hScale d N) ^ (d - 1)) := mul_le_mul_of_nonneg_right hC_ge hBpow_nn
        _ = C_12 * B * (r / hScale d N) ^ (d - 1) := by ring
        _ ≤ C_12 * B * (1 + r / hScale d N) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hrh_le (mul_nonneg hC12_pos.le hB)
    · change |∫ y : Sphere d, (U_full d N x y.1 - (N : ℝ)) * G_op d φ y ∂(σ d)| ≤ _
      rw [integral_undef hG_int_prod, abs_zero]
      exact mul_nonneg (mul_nonneg hC12_pos.le hB) (pow_nonneg (by positivity) _)

end Conjectures.EdgePublic.GeoNewtonianCapEndpoint

