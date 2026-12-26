import Conjectures.TriangleLogSaving.Fb11.BridgeParseval

noncomputable section
namespace FB11.Short
open MeasureTheory Finset

lemma local_delta {a b s t : ℝ} {u v : ℝ → ℝ}
    (hab : a ≤ b) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hc : Continuous v) (hd : ∀ x, HasDerivAt u (v x) x) :
    u t - (∫ x in a..b, |v x|) ≤ u s := by
  have hsub : Set.uIoc s t ⊆ Set.uIoc a b := by
    apply Set.uIoc_subset_uIoc_of_uIcc_subset_uIcc
    rw [Set.uIcc_of_le hab]
    exact Set.uIcc_subset_Icc hs ht
  have hft : (∫ x in s..t, v x) = u t - u s :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _)
  have habs : |u t - u s| ≤ |(∫ x in s..t, |v x|)| := by
    rw [← hft]
    simpa only [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_abs_integral_norm (f := v) (a := s) (b := t)
        (μ := volume))
  have hb := intervalIntegral.abs_integral_mono_interval (μ := volume)
    (f := fun x => |v x|) hsub
    (ae_of_all _ fun x => abs_nonneg (v x)) (hc.abs.intervalIntegrable a b)
  have hp : 0 ≤ ∫ x in a..b, |v x| :=
    intervalIntegral.integral_nonneg_of_forall hab fun _ => abs_nonneg _
  rw [abs_of_nonneg hp] at hb
  exact sub_le_comm.mp ((le_abs_self _).trans (habs.trans hb))

lemma local_sup {a b t H : ℝ} {u v : ℝ → ℝ}
    (hH : 0 < H) (hab : b - a = H⁻¹) (ht : t ∈ Set.Icc a b)
    (hu : Continuous u) (hv : Continuous v) (hd : ∀ x, HasDerivAt u (v x) x) :
    u t ≤ H * (∫ x in a..b, u x) + ∫ x in a..b, |v x| := by
  have hle : a ≤ b := ht.1.trans ht.2
  let y := u t - ∫ x in a..b, |v x|
  have hu' : (∫ _x in a..b, y) ≤ ∫ x in a..b, u x :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hu.intervalIntegrable _ _) fun _ hs => local_delta hle hs ht hv hd
  rw [intervalIntegral.integral_const, smul_eq_mul, hab, inv_mul_le_iff₀ hH] at hu'
  exact sub_le_iff_le_add.mp hu'

lemma sqvar_le {H : ℝ} (hH : 0 < H) (z w : ℂ) :
    |2 * inner ℝ z w| ≤ H * ‖z‖^2 + H⁻¹ * ‖w‖^2 := by
  rw [abs_mul, abs_of_pos zero_lt_two]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z w) zero_lt_two.le).trans ?_
  apply (mul_le_mul_iff_right₀ hH).mp
  rw [mul_add, ← mul_assoc H H⁻¹, mul_inv_cancel₀ hH.ne', one_mul]
  linarith only [sq_nonneg (H * ‖z‖ - ‖w‖)]

lemma integrate_var {H : ℝ} (hH : 0 < H) (U V : ℝ → ℂ)
    (hU : Continuous U) (hV : Continuous V)
    (hu : (∫ x in (0:ℝ)..1, ‖U x‖^2) ≤ H)
    (hv : (∫ x in (0:ℝ)..1, ‖V x‖^2) ≤ 64 * H^3) :
    (∫ x in (0:ℝ)..1, |2 * inner ℝ (U x) (V x)|) ≤ 65 * H^2 := by
  have hap : Continuous (fun x => |2 * inner ℝ (U x) (V x)|) :=
    (continuous_const.mul (hU.inner hV)).abs
  have h1 : Continuous (fun x => H * ‖U x‖^2) :=
    continuous_const.mul (hU.norm.pow 2)
  have h2 : Continuous (fun x => H⁻¹ * ‖V x‖^2) :=
    continuous_const.mul (hV.norm.pow 2)
  calc
    _ ≤ ∫ x in (0:ℝ)..1, H * ‖U x‖^2 + H⁻¹ * ‖V x‖^2 := by
      exact intervalIntegral.integral_mono_on zero_le_one
        (hap.intervalIntegrable _ _) ((h1.add h2).intervalIntegrable _ _)
        fun x _ => sqvar_le hH (U x) (V x)
    _ = H * (∫ x in (0:ℝ)..1, ‖U x‖^2) +
        H⁻¹ * (∫ x in (0:ℝ)..1, ‖V x‖^2) := by
      rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ H * H + H⁻¹ * (64 * H^3) :=
      by exact add_le_add (mul_le_mul_of_nonneg_left hu hH.le)
          (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = _ := by field_simp; ring

end FB11.Short
end

noncomputable section
namespace FB11
open Finset MeasureTheory

theorem T_abs (h : ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ Finset.range h, |c j| ≤ 1)
    (t : ℝ) : ‖T h c t‖ ≤ h := by
  unfold T
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range h, (1:ℝ) := by
      refine sum_le_sum fun j hj => ?_
      rw [norm_mul, bridge_e_unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact hc j hj
    _ = h := by simp

namespace Short

def diffCoeff (c : ℕ → ℝ) (j : ℕ) : ℂ :=
  (c j:ℂ) * (((2 * Real.pi * (-(j:ℝ)) : ℝ) : ℂ) * Complex.I)

def diffT (h : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ range h, diffCoeff c j * e (-(j:ℝ)*t)

lemma term_deriv (c : ℕ → ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (c j : ℂ) * e (-(j:ℝ)*x))
      (diffCoeff c j * e (-(j:ℝ)*t)) t := by
  have hu : HasDerivAt (fun x : ℝ => 2 * Real.pi * (-(j:ℝ)*x))
      (2 * Real.pi * (-(j:ℝ))) t := by
    simpa only [mul_one, id_eq] using
      (((hasDerivAt_id' t).const_mul (-(j:ℝ))).const_mul (2 * Real.pi))
  have hv := ((hu.ofReal_comp.mul_const Complex.I).cexp).const_mul (c j:ℂ)
  unfold diffCoeff e
  rw [mul_assoc ((c j):ℂ), mul_comm (_ * Complex.I) (Complex.exp _)]
  exact hv

lemma has_deriv (h : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (T h c) (diffT h c t) t := by
  exact HasDerivAt.fun_sum
    (A := fun j (x : ℝ) => (c j : ℂ) * e (-(j:ℝ)*x))
    (A' := fun j => diffCoeff c j * e (-(j:ℝ)*t))
    (u := range h) fun j _ => term_deriv c j t

lemma cont_T (h : ℕ) (c : ℕ → ℝ) : Continuous (T h c) :=
  continuous_iff_continuousAt.mpr fun t => (has_deriv h c t).continuousAt

lemma cont_diffT (h : ℕ) (c : ℕ → ℝ) : Continuous (diffT h c) := by
  unfold diffT
  refine continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul
    (bridge_e_continuous.comp (continuous_const.mul continuous_id'))

lemma T_energy (h : ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ range h, |c j| ≤ 1) :
    (∫ t in (0:ℝ)..1, ‖T h c t‖ ^ 2) ≤ h := by
  rw [show T h c = fun t => ∑ j ∈ range h,
    (c j : ℂ) * e (-(j:ℝ)*t) from rfl, bridge_parseval_neg]
  calc
    _ ≤ ∑ _j ∈ range h, (1:ℝ)^2 := by
      refine sum_le_sum fun j hj => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hc j hj) _
    _ = h := by simp

lemma diffCoeff_le {h j : ℕ} (c : ℕ → ℝ) (hc : ∀ j ∈ range h, |c j| ≤ 1)
    (hj : j ∈ range h) : ‖diffCoeff c j‖ ≤ 8*h := by
  have hj' : (j:ℝ) ≤ h := by exact_mod_cast (mem_range.mp hj).le
  rw [diffCoeff, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (show 0 ≤ 2 * Real.pi by positivity), abs_neg, Nat.abs_cast]
  calc
    _ ≤ 1 * (8 * (h:ℝ)) := by
      gcongr
      · exact hc j hj
      · linarith only [Real.pi_lt_four]
    _ = _ := one_mul _

lemma diffT_energy (h : ℕ) (c : ℕ → ℝ) (hc : ∀ j ∈ range h, |c j| ≤ 1) :
    (∫ t in (0:ℝ)..1, ‖diffT h c t‖ ^ 2) ≤ 64 * (h:ℝ)^3 := by
  unfold diffT
  rw [bridge_parseval_neg]
  calc
    _ ≤ ∑ _j ∈ range h, (8 * (h:ℝ))^2 := by
      refine sum_le_sum fun j hj => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) (diffCoeff_le c hc hj) _
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring

lemma mesh_gap {h : ℕ} (i : ℕ) :
    mesh h (i+1) - mesh h i = (h:ℝ)⁻¹ := by
  rw [mesh, mesh, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_div]

lemma mesh_total {h : ℕ} (hh : 1 ≤ h) (u : ℝ → ℝ) (hu : Continuous u) :
    (∑ i ∈ range h, ∫ x in mesh h i..mesh h (i+1), u x) =
      ∫ x in (0:ℝ)..1, u x := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast show h ≠ 0 by omega
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := mesh h)
    (fun _ _ => hu.intervalIntegrable _ _)]
  simp only [mesh, Nat.cast_zero, zero_div, div_self hn]

lemma blocks {h : ℕ} (hh : 1 ≤ h) (U V : ℝ → ℂ) (hU : Continuous U) (hV : Continuous V)
    (hd : ∀ x, HasDerivAt U (V x) x)
    (hu : (∫ x in (0:ℝ)..1, ‖U x‖^2) ≤ h)
    (hv : (∫ x in (0:ℝ)..1, ‖V x‖^2) ≤ 64 * (h:ℝ)^3) :
    ∃ S : ℕ → ℝ, (∀ i ∈ range h, 0 ≤ S i ∧
      ∀ t ∈ Set.Icc (mesh h i) (mesh h (i+1)), ‖U t‖^2 ≤ S i) ∧
      (∑ i ∈ range h, S i) ≤ 66 * (h:ℝ)^2 := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast hh
  let u := fun t => ‖U t‖^2
  let v := fun t => 2 * inner ℝ (U t) (V t)
  have hcu : Continuous u := hU.norm.pow 2
  have hcv : Continuous v := continuous_const.mul (hU.inner hV)
  have hdu : ∀ t, HasDerivAt u (v t) t := fun t => (hd t).norm_sq
  let S := fun i => (h:ℝ) * (∫ t in mesh h i..mesh h (i+1), u t) +
      ∫ t in mesh h i..mesh h (i+1), |v t|
  refine ⟨S, ?_, ?_⟩
  · intro i _
    have hab : mesh h i ≤ mesh h (i+1) := by
      rw [← sub_nonneg, mesh_gap]; positivity
    refine ⟨?_, fun t ht => local_sup hp (mesh_gap (h := h) i) ht hcu hcv hdu⟩
    exact add_nonneg
      (mul_nonneg hp.le (intervalIntegral.integral_nonneg_of_forall hab fun _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg_of_forall hab fun _ => abs_nonneg _)
  · have hv' : (∫ x in (0:ℝ)..1, |v x|) ≤ 65 * (h:ℝ)^2 := integrate_var hp U V hU hV hu hv
    dsimp only [S]
    rw [sum_add_distrib, ← mul_sum, mesh_total hh u hcu, mesh_total hh _ hcv.abs]
    change (h:ℝ) * (∫ x in (0:ℝ)..1, ‖U x‖^2) +
      (∫ x in (0:ℝ)..1, |v x|) ≤ 66 * (h:ℝ)^2
    linarith only [mul_le_mul_of_nonneg_left hu hp.le, hv']

end Short

theorem T_blocks : ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ), 1 ≤ h →
    ∀ c : ℕ → ℝ, (∀ j ∈ Finset.range h, |c j| ≤ 1) →
      ∃ S : ℕ → ℝ, (∀ i ∈ Finset.range h, 0 ≤ S i ∧
        ∀ t ∈ Set.Icc (mesh h i) (mesh h (i+1)), ‖T h c t‖^2 ≤ S i) ∧
        (∑ i ∈ Finset.range h, S i) ≤ C * (h:ℝ)^2 := by
  refine ⟨66, by norm_num, ?_⟩
  intro h hh c hc
  exact Short.blocks hh _ _ (Short.cont_T h c) (Short.cont_diffT h c) (Short.has_deriv h c)
    (Short.T_energy h c hc) (Short.diffT_energy h c hc)

end FB11
end
