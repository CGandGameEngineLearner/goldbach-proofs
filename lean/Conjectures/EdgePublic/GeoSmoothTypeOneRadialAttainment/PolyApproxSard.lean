import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness

/-!
  Self-contained analytic tools for JT3 (V01/paper.md):
  1. 2D Bernstein `C^1` polynomial approximation on a closed square (`exists_poly_C1_approx_complex`).
  2. Zero set of a nonzero real polynomial in 2 variables has Lebesgue measure zero
     (`volume_zero_set_poly2`).
  3. 2D Lipschitz-grid Sard lemma (`volume_crit_values_zero`): for `g : ℝ × ℝ → ℝ` of class `C^2`,
     `volume (g '' {p ∈ closedBall 0 R | fderiv ℝ g p = 0}) = 0`.
  4. 1D Fourier Wirtinger / isoperimetric inequality for a `C^1` periodic curve `γ` of period `L`
     (`signed_area_le_sq_length`).
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real Complex
open scoped BigOperators Classical ENNReal InnerProductSpace

/-! ### 1. 2D Bernstein `C^1` polynomial approximation -/

private def bernB (m j : ℕ) (u : ℝ) : ℝ :=
  (m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)

private lemma bernB_nonneg {m j : ℕ} {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : 0 ≤ bernB m j u := by
  unfold bernB; positivity

private lemma bernB_sum (m : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (m + 1), bernB m j u = 1 := by
  have h := add_pow u (1 - u) m
  rw [add_sub_cancel, one_pow] at h
  rw [h]; refine Finset.sum_congr rfl fun j _ => by unfold bernB; ring

private lemma bernB_mean (m : ℕ) (u : ℝ) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * bernB m j u = (m : ℝ) * u := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    calc ∑ j ∈ Finset.range (m + 1), ((j + 1 : ℕ) : ℝ) * bernB (m + 1) (j + 1) u
        = ∑ j ∈ Finset.range (m + 1), ((m + 1 : ℕ) : ℝ) * u * bernB m j u := by
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold bernB
          have hc : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
            have hnat : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
              have h1 := Nat.add_one_mul_choose_eq m j; linarith
            exact_mod_cast hnat
          rw [pow_succ', Nat.succ_sub_succ]
          calc ((j + 1 : ℕ) : ℝ) * (((m + 1).choose (j + 1) : ℝ) * (u * u ^ j) * (1 - u) ^ (m - j))
              = (((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * u * u ^ j * (1 - u) ^ (m - j) := by ring
            _ = ((m + 1 : ℕ) : ℝ) * u * ((m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)) := by rw [hc]; ring
      _ = ((m + 1 : ℕ) : ℝ) * u * ∑ j ∈ Finset.range (m + 1), bernB m j u := by rw [Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * u := by rw [bernB_sum, mul_one]

private lemma bernB_var {m : ℕ} (hm : 0 < m) (u : ℝ) :
    ∑ j ∈ Finset.range (m + 1), ((j : ℝ) / m - u) ^ 2 * bernB m j u = u * (1 - u) / m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h2 : ∑ j ∈ Finset.range (m + 1), (j : ℝ) * ((j : ℝ) - 1) * bernB m j u = (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 := by
    cases m with
    | zero => omega
    | succ m =>
      cases m with
      | zero => simp [Finset.sum_range_succ]
      | succ m =>
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one, mul_zero]
        have hsum_eq : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 1 - 1) * bernB (m + 1 + 1) (j + 1 + 1) u =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * u ^ 2 * ∑ j ∈ Finset.range (m + 1), bernB m j u := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          unfold bernB
          have hc1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
          have hc2 := Nat.add_one_mul_choose_eq m j
          have hc : ((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
              ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
            have hnat : (m + 2).choose (j + 2) * (j + 2) * (j + 1) = (m + 2) * (m + 1) * m.choose j := by
              calc (m + 2).choose (j + 2) * (j + 2) * (j + 1)
                  = ((m + 2) * (m + 1).choose (j + 1)) * (j + 1) := by rw [← hc1]
                _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
                _ = (m + 2) * ((m + 1) * m.choose j) := by rw [← hc2]
                _ = _ := by ring
            exact_mod_cast hnat
          rw [show j + 1 + 1 = j + 2 from rfl, show m + 1 + 1 = m + 2 from rfl,
            show u ^ (j + 2) = u ^ 2 * u ^ j by rw [pow_add, mul_comm], Nat.succ_sub_succ, Nat.succ_sub_succ]
          have hcast1 : ((j : ℝ) + 1 + 1) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
          have hcast2 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast1, hcast2]
          calc ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * (((m + 2).choose (j + 2) : ℝ) * (u ^ 2 * u ^ j) * (1 - u) ^ (m - j))
              = (((m + 2).choose (j + 2) : ℝ) * ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * u ^ 2 * u ^ j * (1 - u) ^ (m - j) := by ring
            _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * u ^ 2 * ((m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)) := by rw [hc]; ring
        have hzero_term : ((0 : ℝ) + 1) * ((0 : ℝ) + 1 - 1) * bernB (m + 1 + 1) (0 + 1) u = 0 := by ring
        rw [hzero_term, add_zero, hsum_eq, bernB_sum, mul_one]; push_cast; ring
  have hsq : ∑ j ∈ Finset.range (m + 1), (j : ℝ) ^ 2 * bernB m j u = (m : ℝ) * ((m : ℝ) - 1) * u ^ 2 + (m : ℝ) * u := by
    have : (fun j : ℕ => (j : ℝ) ^ 2 * bernB m j u) =
        fun j : ℕ => (j : ℝ) * ((j : ℝ) - 1) * bernB m j u + (j : ℝ) * bernB m j u := funext fun j => by ring
    rw [this, Finset.sum_add_distrib, h2, bernB_mean]
  have hexp : (fun j : ℕ => ((j : ℝ) / m - u) ^ 2 * bernB m j u) =
      fun j : ℕ => (1 / (m : ℝ) ^ 2) * ((j : ℝ) ^ 2 * bernB m j u) -
        (2 * u / (m : ℝ)) * ((j : ℝ) * bernB m j u) + u ^ 2 * bernB m j u := funext fun j => by
    field_simp [hm_ne]; ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hsq, bernB_mean, bernB_sum]
  field_simp [hm_ne]; ring

private lemma bernB_hasDerivAt (m j : ℕ) (u : ℝ) :
    HasDerivAt (bernB m j)
      ((m : ℝ) * ((if 1 ≤ j then bernB (m - 1) (j - 1) u else 0) -
        (if j < m then bernB (m - 1) j u else 0))) u := by
  cases m with
  | zero =>
    have hj : j = 0 ∨ 1 ≤ j := by omega
    rcases hj with rfl | h1
    · simpa using (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [bernB])
    · simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp [bernB, Nat.choose_eq_zero_of_lt (by omega : 0 < j)])
  | succ m =>
    have h1 : HasDerivAt (fun t : ℝ => t ^ j) ((j : ℝ) * u ^ (j - 1)) u := by simpa using hasDerivAt_pow j u
    have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (m + 1 - j))
        (-((m + 1 - j : ℕ) : ℝ) * (1 - u) ^ (m + 1 - j - 1)) u := by
      have hi : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
      exact ((hasDerivAt_pow (m + 1 - j) (1 - u)).comp u hi).congr_deriv (by ring)
    refine ((h1.const_mul ((m + 1).choose j : ℝ)).mul h2).congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    have ht1 : ((m + 1).choose j : ℝ) * (j : ℝ) * u ^ (j - 1) * (1 - u) ^ (m + 1 - j) =
        ((m + 1 : ℕ) : ℝ) * (if 1 ≤ j then bernB m (j - 1) u else 0) := by
      cases j with
      | zero => simp
      | succ j =>
        simp only [Nat.le_add_left, ite_true, Nat.succ_sub_succ, Nat.sub_zero, bernB]
        have hc : ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          exact_mod_cast (by have := Nat.add_one_mul_choose_eq m j; linarith : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j)
        rw [hc]; ring
    have ht2 : ((m + 1).choose j : ℝ) * u ^ j * (((m + 1 - j : ℕ) : ℝ) * (1 - u) ^ (m + 1 - j - 1)) =
        ((m + 1 : ℕ) : ℝ) * (if j < m + 1 then bernB m j u else 0) := by
      by_cases hj : j < m + 1
      · rw [ite_eq_left hj, show m + 1 - j - 1 = m - j by omega]
        unfold bernB
        have hc : ((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) := by
          have hnat : (m + 1).choose j * (m + 1 - j) = (m + 1) * m.choose j := by
            have := Nat.choose_succ_right_eq (m + 1) j
            have h1' : (m + 1).choose j * (m + 1 - j) = (m + 1).choose (j + 1) * (j + 1) := by linarith
            have h2' := Nat.add_one_mul_choose_eq m j
            linarith
          exact_mod_cast hnat
        calc ((m + 1).choose j : ℝ) * u ^ j * (((m + 1 - j : ℕ) : ℝ) * (1 - u) ^ (m - j))
            = (((m + 1).choose j : ℝ) * ((m + 1 - j : ℕ) : ℝ)) * u ^ j * (1 - u) ^ (m - j) := by ring
          _ = ((m + 1 : ℕ) : ℝ) * ((m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)) := by rw [hc]; ring
      · rw [ite_eq_right hj, show m + 1 - j = 0 by omega]; simp
    have : ((m + 1).choose j : ℝ) * ((j : ℝ) * u ^ (j - 1)) * (1 - u) ^ (m + 1 - j) +
        ((m + 1).choose j : ℝ) * u ^ j * (-((m + 1 - j : ℕ) : ℝ) * (1 - u) ^ (m + 1 - j - 1)) =
        ((m + 1).choose j : ℝ) * (j : ℝ) * u ^ (j - 1) * (1 - u) ^ (m + 1 - j) -
        ((m + 1).choose j : ℝ) * u ^ j * (((m + 1 - j : ℕ) : ℝ) * (1 - u) ^ (m + 1 - j - 1)) := by ring
    rw [this, ht1, ht2]; ring

/-- 2D Bernstein polynomial of degree `(m, m)` on `[0, 1]^2`. -/
private def bern2 (m : ℕ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
    φ ((j : ℝ) / m, (k : ℝ) / m) * bernB m j p.1 * bernB m k p.2

private lemma bern2_deriv_x {m : ℕ} (hm : 0 < m) (φ : ℝ × ℝ → ℝ) (u v : ℝ) :
    HasDerivAt (fun x : ℝ => bern2 m φ (x, v))
      ((m : ℝ) * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
        (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) *
          bernB (m - 1) j u * bernB m k v) u := by
  cases m with
  | zero => omega
  | succ m =>
    unfold bern2
    have hd : HasDerivAt
        (fun x : ℝ => ∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (m + 2),
          φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * bernB (m + 1) j x * bernB (m + 1) k v)
        (∑ j ∈ Finset.range (m + 2), ∑ k ∈ Finset.range (m + 2),
          φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) *
            (((m + 1 : ℕ) : ℝ) * ((if 1 ≤ j then bernB m (j - 1) u else 0) -
              (if j < m + 1 then bernB m j u else 0))) * bernB (m + 1) k v) u := by
      refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k _ => ?_
      exact (((bernB_hasDerivAt (m + 1) j u).const_mul _).mul_const _)
    refine hd.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∑ j ∈ Finset.range (m + 2),
        φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * (if 1 ≤ j then bernB m (j - 1) u else 0) =
        ∑ j ∈ Finset.range (m + 1), φ (((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * bernB m j u := by
      rw [Finset.sum_range_succ']; simp
    have h2 : ∑ j ∈ Finset.range (m + 2),
        φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * (if j < m + 1 then bernB m j u else 0) =
        ∑ j ∈ Finset.range (m + 1), φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * bernB m j u := by
      rw [Finset.sum_range_succ]; simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.mp hj)]
    calc ∑ j ∈ Finset.range (m + 2), φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) *
            (((m + 1 : ℕ) : ℝ) * ((if 1 ≤ j then bernB m (j - 1) u else 0) -
              (if j < m + 1 then bernB m j u else 0))) * bernB (m + 1) k v
        = ((m + 1 : ℕ) : ℝ) * ((∑ j ∈ Finset.range (m + 2), φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * (if 1 ≤ j then bernB m (j - 1) u else 0)) -
            (∑ j ∈ Finset.range (m + 2), φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) * (if j < m + 1 then bernB m j u else 0))) * bernB (m + 1) k v := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ((m + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range (m + 1),
            (φ (((j + 1 : ℕ) : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ)) - φ ((j : ℝ) / (m + 1 : ℕ), (k : ℝ) / (m + 1 : ℕ))) * bernB m j u * bernB (m + 1) k v) := by
          rw [h1, h2, ← Finset.sum_sub_distrib, mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring

private lemma bern2_deriv_y {m : ℕ} (hm : 0 < m) (φ : ℝ × ℝ → ℝ) (u v : ℝ) :
    HasDerivAt (fun y : ℝ => bern2 m φ (u, y))
      ((m : ℝ) * ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range m,
        (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) *
          bernB m j u * bernB (m - 1) k v) v := by
  have heq : (fun y : ℝ => bern2 m φ (u, y)) = fun y => bern2 m (fun p => φ (p.2, p.1)) (v, u) |> fun _ =>
      ∑ k ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
        φ ((j : ℝ) / m, (k : ℝ) / m) * bernB m k y * bernB m j u := funext fun y => by
    unfold bern2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have := bern2_deriv_x hm (fun p => φ (p.2, p.1)) v u
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun y => by
    unfold bern2; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)).congr_deriv ?_
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma bern2_uniform_approx {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |bern2 m φ (u, v) - φ (u, v)| < ε ∧
      |deriv (fun x => bern2 m φ (x, v)) u - deriv (fun x => φ (x, v)) u| < ε ∧
      |deriv (fun y => bern2 m φ (u, y)) v - deriv (fun y => φ (u, y)) v| < ε := by
  let S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_cpt : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let dxφ : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
  let dyφ : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
  have hdx_c : Continuous dxφ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdy_c : Continuous dyφ := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_eq : ∀ p : ℝ × ℝ, HasDerivAt (fun x => φ (x, p.2)) (dxφ p) p.1 := fun p => by
    have hln : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 hln
  have hdy_eq : ∀ p : ℝ × ℝ, HasDerivAt (fun y => φ (p.1, y)) (dyφ p) p.2 := fun p => by
    have hln : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hφ.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 hln
  obtain ⟨B0, hB0⟩ := hS_cpt.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨Bx, hBx⟩ := hS_cpt.exists_bound_of_continuousOn hdx_c.continuousOn
  obtain ⟨By, hBy⟩ := hS_cpt.exists_bound_of_continuousOn hdy_c.continuousOn
  let B : ℝ := max (max B0 Bx) (max By 0) + 1
  have hB_pos : 0 < B := by positivity
  have huc0 := hS_cpt.uniformContinuousOn_of_continuous hφ.continuous.continuousOn
  have hucx := hS_cpt.uniformContinuousOn_of_continuous hdx_c.continuousOn
  have hucy := hS_cpt.uniformContinuousOn_of_continuous hdy_c.continuousOn
  obtain ⟨δ0, hδ0, huc0'⟩ := Metric.uniformContinuousOn_iff.mp huc0 (ε / 2) (half_pos hε)
  obtain ⟨δx, hδx, hucx'⟩ := Metric.uniformContinuousOn_iff.mp hucx (ε / 2) (half_pos hε)
  obtain ⟨δy, hδy, hucy'⟩ := Metric.uniformContinuousOn_iff.mp hucy (ε / 2) (half_pos hε)
  let δ : ℝ := min δ0 (min δx δy)
  have hδ_pos : 0 < δ := lt_min hδ0 (lt_min hδx hδy)
  obtain ⟨m, hm_gt⟩ := exists_nat_gt (max (2 / δ) (max (16 * B / (ε * δ ^ 2)) 2))
  have hm_pos : 0 < m := by
    have : (2 : ℝ) < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
    exact_mod_cast (by linarith : (0 : ℝ) < m)
  have hm_ge2 : 2 ≤ m := by
    have : (2 : ℝ) < m := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hm_gt
    exact_mod_cast this.le
  have hm1_pos : 0 < m - 1 := by omega
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm1_r : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm1_pos
  have h1m_lt : 1 / (m : ℝ) < δ / 2 := by
    have hgt : 2 / δ < (m : ℝ) := lt_of_le_of_lt (le_max_left _ _) hm_gt
    rw [div_lt_iff₀ hδ_pos] at hgt; rw [div_lt_div_iff₀ hm_r two_pos]; linarith
  have hvar_bd : ∀ (r : ℕ) (_hr : 0 < r) (w : ℝ), w ∈ Icc (0 : ℝ) 1 →
      ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / r - w) ^ 2 * bernB r j w ≤ 1 / (4 * r) := fun r hr w hw => by
    rw [bernB_var hr w]
    have : w * (1 - w) ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
    rw [show 1 / (4 * (r : ℝ)) = (1 / 4) / r by ring]; gcongr
  have hcheb : ∀ (r : ℕ) (_hr : 0 < r) (w : ℝ), w ∈ Icc (0 : ℝ) 1 →
      (m : ℝ) / 2 ≤ (r : ℝ) →
      ∑ j ∈ Finset.range (r + 1), (if δ / 2 ≤ |(j : ℝ) / r - w| then bernB r j w else 0) < ε / (8 * B) := by
    intro r hr w hw hrm
    have h1 : ∑ j ∈ Finset.range (r + 1), (if δ / 2 ≤ |(j : ℝ) / r - w| then bernB r j w else 0) ≤
        (4 / δ ^ 2) * ∑ j ∈ Finset.range (r + 1), ((j : ℝ) / r - w) ^ 2 * bernB r j w := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      have hb := bernB_nonneg (m := r) (j := j) hw.1 hw.2
      split_ifs with h
      · have hsq : (δ / 2) ^ 2 ≤ ((j : ℝ) / r - w) ^ 2 := by nlinarith [abs_nonneg ((j : ℝ) / r - w), sq_abs ((j : ℝ) / r - w)]
        have : 1 ≤ (4 / δ ^ 2) * ((j : ℝ) / r - w) ^ 2 := by
          rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hδ_pos)]; linarith
        nlinarith
      · positivity
    have h2 : (4 / δ ^ 2) * (1 / (4 * (r : ℝ))) ≤ 2 / ((m : ℝ) * δ ^ 2) := by
      rw [show (4 / δ ^ 2) * (1 / (4 * (r : ℝ))) = 1 / ((r : ℝ) * δ ^ 2) by field_simp [hδ_pos.ne', (Nat.cast_pos.mpr hr).ne']]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hδ_pos]
    have h3 : 2 / ((m : ℝ) * δ ^ 2) < ε / (8 * B) := by
      have hgt : 16 * B / (ε * δ ^ 2) < (m : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hm_gt
      rw [div_lt_iff₀ (by positivity)] at hgt
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    exact lt_of_le_of_lt (h1.trans ((mul_le_mul_of_nonneg_left (hvar_bd r hr w hw) (by positivity)).trans h2)) h3
  have h1d_cheb : ∀ (r₁ r₂ : ℕ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (u v : ℝ),
      u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → (m : ℝ) / 2 ≤ (r₁ : ℝ) → (m : ℝ) / 2 ≤ (r₂ : ℝ) →
      ∀ (F : ℕ → ℕ → ℝ), (∀ j ≤ r₁, ∀ k ≤ r₂, |F j k| ≤ 2 * B) →
      (∀ j ≤ r₁, ∀ k ≤ r₂, |(j : ℝ) / r₁ - u| < δ / 2 → |(k : ℝ) / r₂ - v| < δ / 2 → |F j k| < ε / 2) →
      |∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1), F j k * bernB r₁ j u * bernB r₂ k v| < ε := by
    intro r₁ r₂ hr₁ hr₂ u v hu hv h1m h2m F hF_bd hF_sm
    calc |∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1), F j k * bernB r₁ j u * bernB r₂ k v|
        ≤ ∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1), |F j k| * bernB r₁ j u * bernB r₂ k v := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg (bernB_nonneg hu.1 hu.2), abs_of_nonneg (bernB_nonneg hv.1 hv.2)]
      _ ≤ ∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1),
            (ε / 2 + 2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) +
              2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0)) * bernB r₁ j u * bernB r₂ k v := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          have hj' : j ≤ r₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hk' : k ≤ r₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hbb := mul_nonneg (bernB_nonneg (m := r₁) (j := j) hu.1 hu.2) (bernB_nonneg (m := r₂) (j := k) hv.1 hv.2)
          have hcoef : |F j k| ≤ ε / 2 + 2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) +
              2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0) := by
            by_cases hju : |(j : ℝ) / r₁ - u| < δ / 2
            · by_cases hkv : |(k : ℝ) / r₂ - v| < δ / 2
              · simp [not_le_of_gt hju, not_le_of_gt hkv]; exact (hF_sm j hj' k hk' hju hkv).le
              · simp [not_le_of_gt hju, le_of_not_gt hkv]; linarith [hF_bd j hj' k hk']
            · rw [ite_eq_left (le_of_not_gt hju)]; split_ifs <;> linarith [hF_bd j hj' k hk']
          nlinarith
      _ = ε / 2 + 2 * B * (∑ j ∈ Finset.range (r₁ + 1), if δ / 2 ≤ |(j : ℝ) / r₁ - u| then bernB r₁ j u else 0) +
            2 * B * (∑ k ∈ Finset.range (r₂ + 1), if δ / 2 ≤ |(k : ℝ) / r₂ - v| then bernB r₂ k v else 0) := by
          have hs1 : ∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1), (ε / 2) * bernB r₁ j u * bernB r₂ k v = ε / 2 := by
            simp_rw [← Finset.mul_sum, bernB_sum, mul_one]; rw [← Finset.mul_sum, bernB_sum, mul_one]
          have hs2 : ∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1),
              2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) * bernB r₁ j u * bernB r₂ k v =
              2 * B * ∑ j ∈ Finset.range (r₁ + 1), if δ / 2 ≤ |(j : ℝ) / r₁ - u| then bernB r₁ j u else 0 := by
            have hin : ∀ j : ℕ, (∑ k ∈ Finset.range (r₂ + 1),
                2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) * bernB r₁ j u * bernB r₂ k v) =
                2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then bernB r₁ j u else 0) := fun j => by
              rw [← Finset.mul_sum, bernB_sum, mul_one]; split_ifs <;> ring
            simp_rw [hin]; rw [Finset.mul_sum]
          have hs3 : ∑ j ∈ Finset.range (r₁ + 1), ∑ k ∈ Finset.range (r₂ + 1),
              2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0) * bernB r₁ j u * bernB r₂ k v =
              2 * B * ∑ k ∈ Finset.range (r₂ + 1), if δ / 2 ≤ |(k : ℝ) / r₂ - v| then bernB r₂ k v else 0 := by
            rw [Finset.sum_comm]
            have hin : ∀ k : ℕ, (∑ j ∈ Finset.range (r₁ + 1),
                2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0) * bernB r₁ j u * bernB r₂ k v) =
                2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then bernB r₂ k v else 0) := fun k => by
              rw [show (fun j : ℕ => 2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0) * bernB r₁ j u * bernB r₂ k v) =
                fun j : ℕ => (2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then bernB r₂ k v else 0)) * bernB r₁ j u from funext fun j => by split_ifs <;> ring,
                ← Finset.mul_sum, bernB_sum, mul_one]
            simp_rw [hin]; rw [Finset.mul_sum]
          have hrew : ∀ j k : ℕ, (ε / 2 + 2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) +
              2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0)) * bernB r₁ j u * bernB r₂ k v =
              ε / 2 * bernB r₁ j u * bernB r₂ k v +
              2 * B * (if δ / 2 ≤ |(j : ℝ) / r₁ - u| then 1 else 0) * bernB r₁ j u * bernB r₂ k v +
              2 * B * (if δ / 2 ≤ |(k : ℝ) / r₂ - v| then 1 else 0) * bernB r₁ j u * bernB r₂ k v := fun _ _ => by ring
          simp_rw [hrew, Finset.sum_add_distrib, hs1, hs2, hs3]
      _ < ε / 2 + 2 * B * (ε / (8 * B)) + 2 * B * (ε / (8 * B)) := by
          have c1 := hcheb r₁ hr₁ u hu h1m; have c2 := hcheb r₂ hr₂ v hv h2m
          linarith [mul_lt_mul_of_pos_left c1 (by positivity : 0 < 2 * B),
            mul_lt_mul_of_pos_left c2 (by positivity : 0 < 2 * B)]
      _ = ε := by field_simp [hB_pos.ne']; ring
  refine ⟨m, hm_pos, fun u hu v hv => ?_⟩
  have hm_half : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
    rw [Nat.cast_sub hm_pos]; push_cast; linarith
  have hm_half' : (m : ℝ) / 2 ≤ (m : ℝ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Value approximation
    have heq : bern2 m φ (u, v) - φ (u, v) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
          (φ ((j : ℝ) / m, (k : ℝ) / m) - φ (u, v)) * bernB m j u * bernB m k v := by
      unfold bern2
      have hs : φ (u, v) = ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), φ (u, v) * bernB m j u * bernB m k v := by
        simp_rw [← Finset.mul_sum, bernB_sum, mul_one]; rw [← Finset.mul_sum, bernB_sum, mul_one]
      conv_lhs => rhs; rw [hs]
      simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    refine h1d_cheb m m hm_pos hm_pos u v hu hv hm_half' hm_half' _ ?_ ?_
    · intro j hj k hk
      have hjm : (j : ℝ) / (m : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg j) hm_r.le, div_le_one_of_le₀ (Nat.cast_le.mpr hj) hm_r.le⟩
      have hkm : (k : ℝ) / (m : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg k) hm_r.le, div_le_one_of_le₀ (Nat.cast_le.mpr hk) hm_r.le⟩
      have h1 := (hB0 ((j : ℝ) / (m : ℝ), (k : ℝ) / (m : ℝ)) ⟨hjm, hkm⟩).trans
        (le_trans (le_max_left B0 Bx) (le_max_left (max B0 Bx) (max By 0)))
      have h2 := (hB0 (u, v) ⟨hu, hv⟩).trans
        (le_trans (le_max_left B0 Bx) (le_max_left (max B0 Bx) (max By 0)))
      rw [Real.norm_eq_abs] at h1 h2; exact (abs_sub _ _).trans (by dsimp [B]; linarith)
    · intro j hj k hk hju hkv
      have hd : dist ((j : ℝ) / m, (k : ℝ) / m) (u, v) < δ0 := by
        rw [Prod.dist_eq, max_lt_iff]
        have := min_le_left δ0 (min δx δy)
        exact ⟨by rw [Real.dist_eq]; linarith, by rw [Real.dist_eq]; linarith⟩
      simpa [Real.dist_eq] using huc0' _ ⟨⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm_r.le⟩,
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hm_r.le⟩⟩ (u, v) ⟨hu, hv⟩ hd
  · -- `∂_x` approximation
    rw [(bern2_deriv_x hm_pos φ u v).deriv, (hdx_eq (u, v)).deriv]
    have heq : (m : ℝ) * ∑ j ∈ Finset.range m, ∑ k ∈ Finset.range (m + 1),
        (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) * bernB (m - 1) j u * bernB m k v - dxφ (u, v) =
        ∑ j ∈ Finset.range ((m - 1) + 1), ∑ k ∈ Finset.range (m + 1),
          ((m : ℝ) * (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) - dxφ (u, v)) *
            bernB (m - 1) j u * bernB m k v := by
      have hs : dxφ (u, v) = ∑ j ∈ Finset.range ((m - 1) + 1), ∑ k ∈ Finset.range (m + 1), dxφ (u, v) * bernB (m - 1) j u * bernB m k v := by
        simp_rw [← Finset.mul_sum, bernB_sum, mul_one]; rw [← Finset.mul_sum, bernB_sum, mul_one]
      rw [Nat.sub_add_cancel hm_pos] at hs ⊢
      conv_lhs => rhs; rw [hs]
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hmvt_x : ∀ j < m, ∀ k ≤ m, ∃ ξ ∈ Icc ((j : ℝ) / m) (((j + 1 : ℕ) : ℝ) / m),
        (m : ℝ) * (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) = dxφ (ξ, (k : ℝ) / m) := by
      intro j hj k hk
      have hlt : (j : ℝ) / m < ((j + 1 : ℕ) : ℝ) / m := by push_cast; gcongr; linarith
      obtain ⟨ξ, hξ, hce⟩ := exists_hasDerivAt_eq_slope (fun x => φ (x, (k : ℝ) / m)) (fun x => dxφ (x, (k : ℝ) / m)) hlt
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
        (fun x _ => hdx_eq (x, (k : ℝ) / m))
      refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
      have hdiff : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / m := by push_cast; field_simp [hm_r.ne']; ring
      rw [hdiff, show (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) / (1 / (m : ℝ)) =
        (m : ℝ) * (φ (((j + 1 : ℕ) : ℝ) / m, (k : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) by field_simp [hm_r.ne']] at hce; linarith
    refine h1d_cheb (m - 1) m hm1_pos hm_pos u v hu hv hm_half hm_half' _ ?_ ?_
    · intro j hj k hk
      have hjm : j < m := by omega
      obtain ⟨ξ, hξ, hξe⟩ := hmvt_x j hjm k hk
      rw [hξe]
      have hξm : ξ ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hξ.1, hξ.2.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : j + 1 ≤ m)) hm_r.le)⟩
      have hkm : (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hm_r.le⟩
      have h1 := (hBx (ξ, (k : ℝ) / m) ⟨hξm, hkm⟩).trans
        (le_trans (le_max_right B0 Bx) (le_max_left (max B0 Bx) (max By 0)))
      have h2 := (hBx (u, v) ⟨hu, hv⟩).trans
        (le_trans (le_max_right B0 Bx) (le_max_left (max B0 Bx) (max By 0)))
      rw [Real.norm_eq_abs] at h1 h2; exact (abs_sub _ _).trans (by dsimp [B]; linarith)
    · intro j hj k hk hju hkv
      have hjm : j < m := by omega
      obtain ⟨ξ, hξ, hξe⟩ := hmvt_x j hjm k hk
      rw [hξe]
      have hξm : ξ ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hξ.1, hξ.2.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : j + 1 ≤ m)) hm_r.le)⟩
      have hkm : (k : ℝ) / m ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) hm_r.le⟩
      have hξ_close : |ξ - u| < δx := by
        have h1 : |ξ - (j : ℝ) / (m - 1 : ℕ)| ≤ 1 / (m : ℝ) := by
          have hj_le : (j : ℝ) / m ≤ (j : ℝ) / (m - 1 : ℕ) := div_le_div_of_nonneg_left (Nat.cast_nonneg j) hm1_r (by rw [Nat.cast_sub hm_pos]; push_cast; linarith)
          have hgap : (j : ℝ) / (m - 1 : ℕ) - (j : ℝ) / m ≤ 1 / (m : ℝ) := by
            have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
              linarith
            have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; push_cast; ring
            rw [hcast_m1]
            have hsub_eq : (j : ℝ) / ((m : ℝ) - 1) - (j : ℝ) / m = (j : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
              field_simp [hm_r.ne', hm1_ne]; ring
            have hj_le' : (j : ℝ) ≤ (m : ℝ) - 1 := by
              rw [← hcast_m1]; exact Nat.cast_le.mpr (by omega : j ≤ m - 1)
            rw [hsub_eq, div_le_div_iff₀ (by
              have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
              nlinarith only [hm_r, this]) hm_r]
            nlinarith only [hj_le', hm_r]
          have hup : ((j + 1 : ℕ) : ℝ) / m - (j : ℝ) / m = 1 / (m : ℝ) := by push_cast; field_simp [hm_r.ne']; ring
          exact abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
        have h2 := abs_sub_le ξ ((j : ℝ) / (m - 1 : ℕ)) u
        have : δ ≤ δx := le_trans (min_le_right _ _) (min_le_left _ _)
        linarith
      have hd : dist (ξ, (k : ℝ) / m) (u, v) < δx := by
        rw [Prod.dist_eq, max_lt_iff]
        have : δ ≤ δx := le_trans (min_le_right _ _) (min_le_left _ _)
        exact ⟨by rwa [Real.dist_eq], by rw [Real.dist_eq]; linarith⟩
      simpa [Real.dist_eq] using hucx' _ ⟨hξm, hkm⟩ (u, v) ⟨hu, hv⟩ hd
  · -- `∂_y` approximation (symmetric!)
    rw [(bern2_deriv_y hm_pos φ u v).deriv, (hdy_eq (u, v)).deriv]
    have heq : (m : ℝ) * ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range m,
        (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) * bernB m j u * bernB (m - 1) k v - dyφ (u, v) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range ((m - 1) + 1),
          ((m : ℝ) * (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) - dyφ (u, v)) *
            bernB m j u * bernB (m - 1) k v := by
      have hs : dyφ (u, v) = ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range ((m - 1) + 1), dyφ (u, v) * bernB m j u * bernB (m - 1) k v := by
        simp_rw [← Finset.mul_sum, bernB_sum, mul_one]; rw [← Finset.mul_sum, bernB_sum, mul_one]
      rw [Nat.sub_add_cancel hm_pos] at hs ⊢
      conv_lhs => rhs; rw [hs]
      rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [heq]
    have hmvt_y : ∀ j ≤ m, ∀ k < m, ∃ η ∈ Icc ((k : ℝ) / m) (((k + 1 : ℕ) : ℝ) / m),
        (m : ℝ) * (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) = dyφ ((j : ℝ) / m, η) := by
      intro j hj k hk
      have hlt : (k : ℝ) / m < ((k + 1 : ℕ) : ℝ) / m := by push_cast; gcongr; linarith
      obtain ⟨η, hη, hce⟩ := exists_hasDerivAt_eq_slope (fun y => φ ((j : ℝ) / m, y)) (fun y => dyφ ((j : ℝ) / m, y)) hlt
        (hφ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y _ => hdy_eq ((j : ℝ) / m, y))
      refine ⟨η, Ioo_subset_Icc_self hη, ?_⟩
      have hdiff : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / m := by push_cast; field_simp [hm_r.ne']; ring
      rw [hdiff, show (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) / (1 / (m : ℝ)) =
        (m : ℝ) * (φ ((j : ℝ) / m, ((k + 1 : ℕ) : ℝ) / m) - φ ((j : ℝ) / m, (k : ℝ) / m)) by field_simp [hm_r.ne']] at hce; linarith
    refine h1d_cheb m (m - 1) hm_pos hm1_pos u v hu hv hm_half' hm_half _ ?_ ?_
    · intro j hj k hk
      have hkm : k < m := by omega
      obtain ⟨η, hη, hηe⟩ := hmvt_y j hj k hkm
      rw [hηe]
      have hjm : (j : ℝ) / m ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm_r.le⟩
      have hηm : η ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hη.1, hη.2.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : k + 1 ≤ m)) hm_r.le)⟩
      have h1 := (hBy ((j : ℝ) / m, η) ⟨hjm, hηm⟩).trans
        (le_trans (le_max_left By 0) (le_max_right (max B0 Bx) (max By 0)))
      have h2 := (hBy (u, v) ⟨hu, hv⟩).trans
        (le_trans (le_max_left By 0) (le_max_right (max B0 Bx) (max By 0)))
      rw [Real.norm_eq_abs] at h1 h2; exact (abs_sub _ _).trans (by dsimp [B]; linarith)
    · intro j hj k hk hju hkv
      have hkm : k < m := by omega
      obtain ⟨η, hη, hηe⟩ := hmvt_y j hj k hkm
      rw [hηe]
      have hjm : (j : ℝ) / m ∈ Icc (0 : ℝ) 1 := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hj) hm_r.le⟩
      have hηm : η ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) hη.1, hη.2.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : k + 1 ≤ m)) hm_r.le)⟩
      have hη_close : |η - v| < δy := by
        have h1 : |η - (k : ℝ) / (m - 1 : ℕ)| ≤ 1 / (m : ℝ) := by
          have hk_le : (k : ℝ) / m ≤ (k : ℝ) / (m - 1 : ℕ) := div_le_div_of_nonneg_left (Nat.cast_nonneg k) hm1_r (by rw [Nat.cast_sub hm_pos]; push_cast; linarith)
          have hgap : (k : ℝ) / (m - 1 : ℕ) - (k : ℝ) / m ≤ 1 / (m : ℝ) := by
            have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
              have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
              linarith
            have hcast_m1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm_pos]; push_cast; ring
            rw [hcast_m1]
            have hsub_eq : (k : ℝ) / ((m : ℝ) - 1) - (k : ℝ) / m = (k : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
              field_simp [hm_r.ne', hm1_ne]; ring
            have hk_le' : (k : ℝ) ≤ (m : ℝ) - 1 := by
              rw [← hcast_m1]; exact Nat.cast_le.mpr (by omega : k ≤ m - 1)
            rw [hsub_eq, div_le_div_iff₀ (by
              have : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
              nlinarith only [hm_r, this]) hm_r]
            nlinarith only [hk_le', hm_r]
          have hup : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / (m : ℝ) := by push_cast; field_simp [hm_r.ne']; ring
          exact abs_le.mpr ⟨by linarith [hη.1], by linarith [hη.2]⟩
        have h2 := abs_sub_le η ((k : ℝ) / (m - 1 : ℕ)) v
        have : δ ≤ δy := le_trans (min_le_right _ _) (min_le_right _ _)
        linarith
      have hd : dist ((j : ℝ) / m, η) (u, v) < δy := by
        rw [Prod.dist_eq, max_lt_iff]
        have : δ ≤ δy := le_trans (min_le_right _ _) (min_le_right _ _)
        exact ⟨by rw [Real.dist_eq]; linarith, by rwa [Real.dist_eq]⟩
      simpa [Real.dist_eq] using hucy' _ ⟨hjm, hηm⟩ (u, v) ⟨hu, hv⟩ hd

/-! ### 2. Bivariate real polynomials and measure-zero zero sets -/

/-- Evaluation of a bivariate real polynomial `p ∈ ℝ[x][y]` at `(x, y)`. -/
def poly2Eval (p : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) : ℝ :=
  (p.map (Polynomial.evalRingHom z.1)).eval z.2

@[simp] lemma poly2Eval_zero (z : ℝ × ℝ) : poly2Eval 0 z = 0 := by
  simp [poly2Eval]

@[simp] lemma poly2Eval_C (q : Polynomial ℝ) (z : ℝ × ℝ) :
    poly2Eval (Polynomial.C q) z = q.eval z.1 := by
  simp [poly2Eval]

@[simp] lemma poly2Eval_X (z : ℝ × ℝ) : poly2Eval Polynomial.X z = z.2 := by
  simp [poly2Eval]

@[simp] lemma poly2Eval_add (p q : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) :
    poly2Eval (p + q) z = poly2Eval p z + poly2Eval q z := by
  simp [poly2Eval, Polynomial.map_add, Polynomial.eval_add]

@[simp] lemma poly2Eval_mul (p q : Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) :
    poly2Eval (p * q) z = poly2Eval p z * poly2Eval q z := by
  simp [poly2Eval, Polynomial.map_mul, Polynomial.eval_mul]

@[simp] lemma poly2Eval_pow (p : Polynomial (Polynomial ℝ)) (n : ℕ) (z : ℝ × ℝ) :
    poly2Eval (p ^ n) z = poly2Eval p z ^ n := by
  simp [poly2Eval, Polynomial.map_pow, Polynomial.eval_pow]

lemma poly2Eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℝ)) (z : ℝ × ℝ) :
    poly2Eval (∑ i ∈ s, f i) z = ∑ i ∈ s, poly2Eval (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma contDiff_poly_eval (q : Polynomial ℝ) : ContDiff ℝ ⊤ (fun x : ℝ => q.eval x) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    have : (fun x : ℝ => (p + r).eval x) = fun x => p.eval x + r.eval x := funext fun x => Polynomial.eval_add
    rw [this]; exact hp.add hr
  | monomial n c =>
    have : (fun x : ℝ => (Polynomial.monomial n c).eval x) = fun x => c * x ^ n :=
      funext fun x => Polynomial.eval_monomial
    rw [this]; exact contDiff_const.mul (contDiff_id.pow n)

lemma contDiff_poly2Eval (p : Polynomial (Polynomial ℝ)) :
    ContDiff ℝ ⊤ (poly2Eval p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : poly2Eval (p + q) = fun z => poly2Eval p z + poly2Eval q z := funext (poly2Eval_add p q)
    rw [this]; exact hp.add hq
  | monomial n q =>
    have heq : poly2Eval (Polynomial.monomial n q) = fun z => q.eval z.1 * z.2 ^ n := funext fun z => by
      rw [poly2Eval, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl
    rw [heq]
    exact ((contDiff_poly_eval q).comp contDiff_fst).mul (contDiff_snd.pow n)

/-- Partial derivative in the first variable (`x`) of a bivariate polynomial `p ∈ ℝ[x][y]`. -/
def poly2DerivX (p : Polynomial (Polynomial ℝ)) : Polynomial (Polynomial ℝ) :=
  ∑ n ∈ p.support, Polynomial.monomial n (p.coeff n).derivative

lemma poly2DerivX_coeff (p : Polynomial (Polynomial ℝ)) (k : ℕ) :
    (poly2DerivX p).coeff k = (p.coeff k).derivative := by
  unfold poly2DerivX
  have hsum : ∀ s : Finset ℕ, (∑ n ∈ s, Polynomial.monomial n (p.coeff n).derivative).coeff k =
      ∑ n ∈ s, (Polynomial.monomial n (p.coeff n).derivative).coeff k := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single_of_mem k hk (fun n _ hne => by
      change Finsupp.single n (p.coeff n).derivative k = 0
      exact Finsupp.single_eq_of_ne hne.symm), Polynomial.coeff_monomial_same]
  · rw [Finset.sum_eq_zero fun n hn => by
      change Finsupp.single n (p.coeff n).derivative k = 0
      exact Finsupp.single_eq_of_ne (fun h : k = n => hk (h ▸ hn))]
    simp [Polynomial.notMem_support_iff.mp hk]

lemma poly2DerivX_add (p q : Polynomial (Polynomial ℝ)) :
    poly2DerivX (p + q) = poly2DerivX p + poly2DerivX q := by
  apply Polynomial.ext; intro k; simp [poly2DerivX_coeff]

lemma poly2DerivX_monomial (n : ℕ) (q : Polynomial ℝ) :
    poly2DerivX (Polynomial.monomial n q) = Polynomial.monomial n q.derivative := by
  apply Polynomial.ext; intro k
  rw [poly2DerivX_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  by_cases h : n = k
  · subst h; simp
  · simp [h]

lemma poly2DerivX_C (q : Polynomial ℝ) :
    poly2DerivX (Polynomial.C q) = Polynomial.C q.derivative := by
  rw [← Polynomial.monomial_zero_left, ← Polynomial.monomial_zero_left, poly2DerivX_monomial]

lemma poly2DerivX_derivative_comm (p : Polynomial (Polynomial ℝ)) :
    poly2DerivX p.derivative = (poly2DerivX p).derivative := by
  apply Polynomial.ext; intro k
  rw [poly2DerivX_coeff, Polynomial.coeff_derivative, Polynomial.coeff_derivative, poly2DerivX_coeff,
    Polynomial.derivative_mul]
  have h0 : (Polynomial.derivative ((k : Polynomial ℝ) + 1)) = 0 := by
    rw [show ((k : Polynomial ℝ) + 1) = Polynomial.C ((k : ℝ) + 1) by simp [Polynomial.C_eq_natCast],
      Polynomial.derivative_C]
  rw [h0, mul_zero, add_zero]

lemma poly2Eval_hasDerivAt_x (p : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => poly2Eval p (t, y)) (poly2Eval (poly2DerivX p) (x, y)) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun t : ℝ => poly2Eval (p + q) (t, y)) = fun t => poly2Eval p (t, y) + poly2Eval q (t, y) :=
      funext fun t => poly2Eval_add p q (t, y)
    rw [heq, poly2DerivX_add, poly2Eval_add]
    exact hp.add hq
  | monomial n q =>
    have heq : (fun t : ℝ => poly2Eval (Polynomial.monomial n q) (t, y)) = fun t => q.eval t * y ^ n :=
      funext fun t => by rw [poly2Eval, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl
    have heq' : poly2Eval (poly2DerivX (Polynomial.monomial n q)) (x, y) = q.derivative.eval x * y ^ n := by
      rw [poly2DerivX_monomial, poly2Eval, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl
    rw [heq, heq']
    exact q.hasDerivAt x |>.mul_const (y ^ n)

lemma poly2Eval_hasDerivAt_y (p : Polynomial (Polynomial ℝ)) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => poly2Eval p (x, t)) (poly2Eval p.derivative (x, y)) y := by
  have heq : (fun t : ℝ => poly2Eval p (x, t)) = fun t => (p.map (Polynomial.evalRingHom x)).eval t := rfl
  have heq' : poly2Eval p.derivative (x, y) = (p.map (Polynomial.evalRingHom x)).derivative.eval y := by
    rw [poly2Eval, Polynomial.derivative_map]
  rw [heq, heq']
  exact (p.map (Polynomial.evalRingHom x)).hasDerivAt y

/-- If `poly2Eval p` is nonconstant, then at least one first-derivative polynomial is nonzero. -/
lemma poly2_nonconst_deriv_ne_zero (p : Polynomial (Polynomial ℝ))
    (hnc : ∃ z₁ z₂ : ℝ × ℝ, poly2Eval p z₁ ≠ poly2Eval p z₂) :
    poly2DerivX p ≠ 0 ∨ p.derivative ≠ 0 := by
  by_contra hall; push Not at hall
  rcases hall with ⟨hx0, hy0⟩
  have hdeg0 : p.natDegree = 0 := by
    by_contra hne
    have hlc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h; subst h; exact hne rfl)
    have hcoeff := congr_arg (fun q : Polynomial (Polynomial ℝ) => q.coeff (p.natDegree - 1)) hy0
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show p.natDegree - 1 + 1 = p.natDegree by omega] at hcoeff
    have hcast : ((p.natDegree : ℕ) : Polynomial ℝ) ≠ 0 := by
      intro h0
      have := congr_arg (Polynomial.eval (0 : ℝ)) h0
      simp only [Polynomial.eval_natCast, Polynomial.eval_zero, Nat.cast_eq_zero] at this
      exact hne this
    have : p.coeff p.natDegree * (p.natDegree : Polynomial ℝ) = 0 := by
      have : ((p.natDegree - 1 : ℕ) : Polynomial ℝ) + 1 = (p.natDegree : Polynomial ℝ) := by
        exact_mod_cast (by omega : (p.natDegree - 1) + 1 = p.natDegree)
      rwa [this] at hcoeff
    exact (mul_eq_zero.mp this).elim hlc hcast
  let q : Polynomial ℝ := p.coeff 0
  have hp_eq : p = Polynomial.C q := by
    ext k; cases k with
    | zero => simp [q]
    | succ k => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < k + 1)]
  rw [hp_eq, poly2DerivX_C] at hx0
  have hqd : q.derivative = 0 := by
    have := congr_arg (fun r : Polynomial (Polynomial ℝ) => r.coeff 0) hx0
    simpa using this
  have hqdeg0 : q.natDegree = 0 := by
    by_contra hne
    have hlc : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (by
      intro h; rw [h, Polynomial.natDegree_zero] at hne; exact hne rfl)
    have hcoeff := congr_arg (fun r : Polynomial ℝ => r.coeff (q.natDegree - 1)) hqd
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show q.natDegree - 1 + 1 = q.natDegree by omega] at hcoeff
    have : q.coeff q.natDegree * (q.natDegree : ℝ) = 0 := by
      have hcast : ((q.natDegree - 1 : ℕ) : ℝ) + 1 = (q.natDegree : ℝ) := by
        exact_mod_cast (by omega : (q.natDegree - 1) + 1 = q.natDegree)
      rwa [hcast] at hcoeff
    exact (mul_eq_zero.mp this).elim hlc (Nat.cast_ne_zero.mpr hne)
  have hq_eq : q = Polynomial.C (q.coeff 0) := by
    ext k; cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 1)]
  obtain ⟨z₁, z₂, hne⟩ := hnc
  apply hne; rw [hp_eq, hq_eq]; simp [poly2Eval]

/-- Zero set of a nonzero bivariate real polynomial has 2D Lebesgue measure 0. -/
lemma volume_zero_set_poly2 (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0) :
    volume {z : ℝ × ℝ | poly2Eval p z = 0} = 0 := by
  have hS : MeasurableSet {z : ℝ × ℝ | poly2Eval p z = 0} :=
    (isClosed_eq (contDiff_poly2Eval p).continuous continuous_const).measurableSet
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_apply hS]
  have hlead_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hfin_bad : {x : ℝ | p.leadingCoeff.eval x = 0}.Finite :=
    (p.leadingCoeff.roots.toFinset.finite_toSet).subset fun x hx => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hlead_ne, Polynomial.IsRoot]; exact hx
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hS).aemeasurable).mpr ?_
  filter_upwards [show ∀ᵐ x : ℝ, p.leadingCoeff.eval x ≠ 0 by
    rw [ae_iff]; push Not; exact hfin_bad.measure_zero _] with x hx
  let qx : Polynomial ℝ := p.map (Polynomial.evalRingHom x)
  have hqx_ne : qx ≠ 0 := by
    intro h0
    have := congr_arg (fun r : Polynomial ℝ => r.coeff p.natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at this
    exact hx this
  have hfin_y : {y : ℝ | qx.eval y = 0}.Finite :=
    (qx.roots.toFinset.finite_toSet).subset fun y hy => by
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqx_ne, Polynomial.IsRoot]; exact hy
  exact hfin_y.measure_zero volume

lemma volume_zero_set_poly2_complex (p : Polynomial (Polynomial ℝ)) (hp : p ≠ 0) :
    volume {z : ℂ | poly2Eval p (z.re, z.im) = 0} = 0 := by
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hpre : {z : ℂ | poly2Eval p (z.re, z.im) = 0} =
      Complex.measurableEquivRealProd ⁻¹' {z : ℝ × ℝ | poly2Eval p z = 0} := by
    ext z; simp [Complex.measurableEquivRealProd]
  rw [hpre, hmp.measure_preimage
    ((isClosed_eq (contDiff_poly2Eval p).continuous continuous_const).measurableSet.nullMeasurableSet)]
  exact volume_zero_set_poly2 p hp

/-- Build a `Polynomial (Polynomial ℝ)` representing `∑ j, ∑ k, c j k * bernB m j ((x + L)/(2L)) * bernB m k ((y + L)/(2L))`. -/
private def bernPoly2 (m : ℕ) (L : ℝ) (φ : ℝ × ℝ → ℝ) : Polynomial (Polynomial ℝ) :=
  let u : Polynomial ℝ := (Polynomial.X + Polynomial.C L) * Polynomial.C (2 * L)⁻¹
  let b1 : ℕ → Polynomial ℝ := fun j =>
    Polynomial.C (m.choose j : ℝ) * u ^ j * (1 - u) ^ (m - j)
  let b2 : ℕ → Polynomial (Polynomial ℝ) := fun k =>
    let v : Polynomial (Polynomial ℝ) := (Polynomial.X + Polynomial.C (Polynomial.C L)) *
      Polynomial.C (Polynomial.C (2 * L)⁻¹)
    Polynomial.C (Polynomial.C (m.choose k : ℝ)) * v ^ k * (1 - v) ^ (m - k)
  ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (Polynomial.C (φ ((j : ℝ) / m, (k : ℝ) / m))) * Polynomial.C (b1 j) * b2 k

private lemma poly2Eval_bernPoly2 (m : ℕ) (L : ℝ) (φ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    poly2Eval (bernPoly2 m L φ) z =
      bern2 m φ ((z.1 + L) / (2 * L), (z.2 + L) / (2 * L)) := by
  unfold bernPoly2 bern2 bernB
  rw [poly2Eval_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poly2Eval_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [poly2Eval_mul, poly2Eval_C, poly2Eval_pow, poly2Eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, poly2Eval, Polynomial.map_sub, Polynomial.map_one,
    Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X,
    Polynomial.coe_evalRingHom, div_eq_mul_inv]

/-- 2D Bernstein `C^1` polynomial approximation of a `C^∞` complex field on `closedBall 0 R`. -/
private lemma hasDerivAt_rescaled_re_im {U : ℂ → ℂ} (hU : ContDiff ℝ 1 U)
    {L : ℝ} {p d : ℂ} {γ : ℝ → ℂ} {u : ℝ}
    (hγ : HasDerivAt γ ((2 * L : ℝ) • d) u) (hγu : γ u = p) :
    HasDerivAt (fun x => (U (γ x)).re) ((fderiv ℝ U p d).re * (2 * L)) u ∧
    HasDerivAt (fun x => (U (γ x)).im) ((fderiv ℝ U p d).im * (2 * L)) u := by
  have hUd : HasFDerivAt U (fderiv ℝ U p) (γ u) := by
    rw [hγu]; exact (hU.differentiable one_ne_zero).differentiableAt.hasFDerivAt
  have hUc : HasDerivAt (fun x => U (γ x)) (fderiv ℝ U p d * ((2 * L : ℝ) : ℂ)) u :=
    (hUd.comp_hasDerivAt u hγ).congr_deriv (by
      rw [(fderiv ℝ U p).map_smul (2 * L) d, Complex.real_smul, mul_comm])
  refine ⟨?_, ?_⟩
  · exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hUc).congr_deriv (by
      change (fderiv ℝ U p d * ((2 * L : ℝ) : ℂ)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
  · exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hUc).congr_deriv (by
      change (fderiv ℝ U p d * ((2 * L : ℝ) : ℂ)).im = _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add])

private lemma hasDerivAt_rescaled_line {g p : ℝ → ℝ} {L t v : ℝ}
    (hg : DifferentiableAt ℝ g v) (hv : (t + L) / (2 * L) = v)
    (hlin : HasDerivAt (fun x : ℝ => (x + L) / (2 * L)) (1 / (2 * L)) t)
    (hp : ∀ x : ℝ, p x = g ((x + L) / (2 * L))) :
    HasDerivAt p (deriv g v * (1 / (2 * L))) t := by
  have hg' : HasDerivAt g (deriv g v) ((t + L) / (2 * L)) := by rw [hv]; exact hg.hasDerivAt
  rw [show p = fun x => g ((x + L) / (2 * L)) from funext hp]
  exact hg'.comp t hlin

private lemma hasDerivAt_complex_pair {L : ℝ} {fr fi : ℝ → ℝ} {dr di t : ℝ}
    (hfr : HasDerivAt fr (dr * (1 / (2 * L))) t)
    (hfi : HasDerivAt fi (di * (1 / (2 * L))) t) :
    HasDerivAt (fun x : ℝ => (⟨fr x, fi x⟩ : ℂ)) ⟨dr / (2 * L), di / (2 * L)⟩ t := by
  have heq : (fun x : ℝ => (⟨fr x, fi x⟩ : ℂ)) =
      fun x => (fr x : ℂ) + (fi x : ℂ) * Complex.I :=
    funext fun x => Complex.ext (by simp) (by simp)
  rw [heq]
  refine ((hfr.ofReal_comp).add ((hfi.ofReal_comp).mul_const Complex.I)).congr_deriv ?_
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]; ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]; ring

lemma exists_poly_C1_approx_complex {U : ℂ → ℂ} (hU : ContDiff ℝ (WithTop.some (⊤ : WithTop ℕ)) U)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ (pRe pIm : Polynomial (Polynomial ℝ)),
      let P : ℂ → ℂ := fun z => ⟨poly2Eval pRe (z.re, z.im), poly2Eval pIm (z.re, z.im)⟩
      ContDiff ℝ ⊤ P ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R,
        ‖P z - U z‖ < ε ∧
        ‖deriv (fun x : ℝ => P ⟨x, z.im⟩) z.re - deriv (fun x : ℝ => U ⟨x, z.im⟩) z.re‖ < ε ∧
        ‖deriv (fun y : ℝ => P ⟨z.re, y⟩) z.im - deriv (fun y : ℝ => U ⟨z.re, y⟩) z.im‖ < ε := by
  let L : ℝ := R + 1
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by linarith
  let scale : ℝ × ℝ → ℝ × ℝ := fun p => (-L + 2 * L * p.1, -L + 2 * L * p.2)
  have hscale_cd : ContDiff ℝ 1 scale :=
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd)))
  let φRe : ℝ × ℝ → ℝ := fun p => (U ⟨(scale p).1, (scale p).2⟩).re
  let φIm : ℝ × ℝ → ℝ := fun p => (U ⟨(scale p).1, (scale p).2⟩).im
  have htoC : ContDiff ℝ ⊤ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff
  have hU1 : ContDiff ℝ 1 U := hU.of_le (WithTop.coe_le_coe.mpr le_top)
  have hφRe : ContDiff ℝ 1 φRe := Complex.reCLM.contDiff.comp (hU1.comp ((htoC.of_le le_top).comp hscale_cd))
  have hφIm : ContDiff ℝ 1 φIm := Complex.imCLM.contDiff.comp (hU1.comp ((htoC.of_le le_top).comp hscale_cd))
  let δ : ℝ := min (ε / 2) (ε * L)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨m1, hm1, h1⟩ := bern2_uniform_approx hφRe hδ
  obtain ⟨m2, hm2, h2⟩ := bern2_uniform_approx hφIm hδ
  -- Take a single `m`? Wait, `bernPoly2` allows independent `m1, m2`!
  refine ⟨bernPoly2 m1 L φRe, bernPoly2 m2 L φIm, ?_, ?_⟩
  · have hr := (contDiff_poly2Eval (bernPoly2 m1 L φRe)).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)
    have hi := (contDiff_poly2Eval (bernPoly2 m2 L φIm)).comp (Complex.reCLM.contDiff.prodMk Complex.imCLM.contDiff)
    have heq : (fun z : ℂ => (⟨poly2Eval (bernPoly2 m1 L φRe) (z.re, z.im),
        poly2Eval (bernPoly2 m2 L φIm) (z.re, z.im)⟩ : ℂ)) =
        fun z => (poly2Eval (bernPoly2 m1 L φRe) (z.re, z.im) : ℂ) +
          (poly2Eval (bernPoly2 m2 L φIm) (z.re, z.im) : ℂ) * Complex.I := funext fun z => by
      apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp hr).add ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)
  · intro z hz
    have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hre_bd : |z.re| ≤ L := (Complex.abs_re_le_norm z).trans (by linarith)
    have him_bd : |z.im| ≤ L := (Complex.abs_im_le_norm z).trans (by linarith)
    let u : ℝ := (z.re + L) / (2 * L)
    let v : ℝ := (z.im + L) / (2 * L)
    have hu : u ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [(abs_le.mp hre_bd).1]) h2L.le,
      (div_le_one h2L).mpr (by linarith [(abs_le.mp hre_bd).2])⟩
    have hv : v ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [(abs_le.mp him_bd).1]) h2L.le,
      (div_le_one h2L).mpr (by linarith [(abs_le.mp him_bd).2])⟩
    have hsu : -L + 2 * L * u = z.re := by dsimp [u]; field_simp [h2L.ne']; ring
    have hsv : -L + 2 * L * v = z.im := by dsimp [v]; field_simp [h2L.ne']; ring
    have hφRe_val : φRe (u, v) = (U z).re := by dsimp [φRe, scale]; rw [hsu, hsv]
    have hφIm_val : φIm (u, v) = (U z).im := by dsimp [φIm, scale]; rw [hsu, hsv]
    obtain ⟨hRe0, hRex, hRey⟩ := h1 u hu v hv
    obtain ⟨hIm0, hImx, hImy⟩ := h2 u hu v hv
    have hP_re : ∀ w : ℂ, poly2Eval (bernPoly2 m1 L φRe) (w.re, w.im) =
        bern2 m1 φRe ((w.re + L) / (2 * L), (w.im + L) / (2 * L)) := fun w => poly2Eval_bernPoly2 m1 L φRe (w.re, w.im)
    have hP_im : ∀ w : ℂ, poly2Eval (bernPoly2 m2 L φIm) (w.re, w.im) =
        bern2 m2 φIm ((w.re + L) / (2 * L), (w.im + L) / (2 * L)) := fun w => poly2Eval_bernPoly2 m2 L φIm (w.re, w.im)
    have hnorm_le : ∀ w : ℂ, ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im
    refine ⟨?_, ?_, ?_⟩
    · have hre_d : |bern2 m1 φRe (u, v) - (U z).re| < ε / 2 :=
        lt_of_lt_of_le (by rwa [hφRe_val] at hRe0) (min_le_left _ _)
      have him_d : |bern2 m2 φIm (u, v) - (U z).im| < ε / 2 :=
        lt_of_lt_of_le (by rwa [hφIm_val] at hIm0) (min_le_left _ _)
      have h := hnorm_le (⟨poly2Eval (bernPoly2 m1 L φRe) (z.re, z.im),
          poly2Eval (bernPoly2 m2 L φIm) (z.re, z.im)⟩ - U z)
      have hre_eq : (⟨poly2Eval (bernPoly2 m1 L φRe) (z.re, z.im),
          poly2Eval (bernPoly2 m2 L φIm) (z.re, z.im)⟩ - U z).re = bern2 m1 φRe (u, v) - (U z).re := by
        simp only [Complex.sub_re, hP_re]; rfl
      have him_eq : (⟨poly2Eval (bernPoly2 m1 L φRe) (z.re, z.im),
          poly2Eval (bernPoly2 m2 L φIm) (z.re, z.im)⟩ - U z).im = bern2 m2 φIm (u, v) - (U z).im := by
        simp only [Complex.sub_im, hP_im]; rfl
      rw [hre_eq, him_eq] at h
      linarith only [h, hre_d, him_d]
    · have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x + L) / (2 * L)) (1 / (2 * L)) t := fun t => by
        simpa using ((hasDerivAt_id t).add_const L).div_const (2 * L)
      have hsc : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -L + 2 * L * x) (2 * L) t := fun t => by
        simpa using ((hasDerivAt_id t).const_mul (2 * L)).const_add (-L)
      have herr : ∀ a b : ℝ, |a - b * (2 * L)| < δ → |a / (2 * L) - b| < ε / 2 := fun a b h => by
        have heq_f : a / (2 * L) - b = (a - b * (2 * L)) / (2 * L) := by
          rw [sub_div, mul_div_cancel_right₀ _ h2L.ne']
        rw [heq_f, abs_div, abs_of_pos h2L]
        exact (div_lt_iff₀ h2L).mpr (by have hmin : δ ≤ ε * L := min_le_right _ _; linarith only [h, hmin])
      have hReP_d : HasDerivAt (fun x : ℝ => poly2Eval (bernPoly2 m1 L φRe) (x, z.im))
          (deriv (fun x => bern2 m1 φRe (x, v)) u * (1 / (2 * L))) z.re :=
        hasDerivAt_rescaled_line (bern2_deriv_x hm1 φRe u v).differentiableAt rfl (hlin z.re) fun x => hP_re ⟨x, z.im⟩
      have hImP_d : HasDerivAt (fun x : ℝ => poly2Eval (bernPoly2 m2 L φIm) (x, z.im))
          (deriv (fun x => bern2 m2 φIm (x, v)) u * (1 / (2 * L))) z.re :=
        hasDerivAt_rescaled_line (bern2_deriv_x hm2 φIm u v).differentiableAt rfl (hlin z.re) fun x => hP_im ⟨x, z.im⟩
      have hP_d : HasDerivAt (fun x : ℝ => (⟨poly2Eval (bernPoly2 m1 L φRe) (x, z.im),
            poly2Eval (bernPoly2 m2 L φIm) (x, z.im)⟩ : ℂ))
          ⟨deriv (fun x => bern2 m1 φRe (x, v)) u / (2 * L),
           deriv (fun x => bern2 m2 φIm (x, v)) u / (2 * L)⟩ z.re :=
        hasDerivAt_complex_pair hReP_d hImP_d
      have hU_d : HasFDerivAt U (fderiv ℝ U z) z :=
        (hU1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have hline_x : HasDerivAt (fun x : ℝ => (⟨x, z.im⟩ : ℂ)) (1 : ℂ) z.re :=
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt z.re
          ((hasDerivAt_id z.re).prodMk (hasDerivAt_const z.re z.im))).congr_deriv (by
            apply Complex.ext <;> simp)
      have hU_line : HasDerivAt (fun x : ℝ => U ⟨x, z.im⟩) (fderiv ℝ U z 1) z.re :=
        hU_d.comp_hasDerivAt z.re hline_x
      have hline_sc : HasDerivAt (fun x : ℝ => (⟨-L + 2 * L * x, z.im⟩ : ℂ)) ((2 * L : ℝ) • (1 : ℂ)) u :=
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt u
          ((hsc u).prodMk (hasDerivAt_const u z.im))).congr_deriv (by
            apply Complex.ext <;> simp [Complex.real_smul])
      have ⟨hRe_raw, hIm_raw⟩ := hasDerivAt_rescaled_re_im hU1 hline_sc (Complex.ext hsu rfl)
      have hReU_d : HasDerivAt (fun x => φRe (x, v)) ((fderiv ℝ U z 1).re * (2 * L)) u := by
        have hfun : (fun x => φRe (x, v)) = fun x => (U ⟨-L + 2 * L * x, z.im⟩).re :=
          funext fun x => by dsimp [φRe, scale]; rw [hsv]
        rw [hfun]; exact hRe_raw
      have hImU_d : HasDerivAt (fun x => φIm (x, v)) ((fderiv ℝ U z 1).im * (2 * L)) u := by
        have hfun : (fun x => φIm (x, v)) = fun x => (U ⟨-L + 2 * L * x, z.im⟩).im :=
          funext fun x => by dsimp [φIm, scale]; rw [hsv]
        rw [hfun]; exact hIm_raw
      rw [hP_d.deriv, hU_line.deriv]
      have hre_e : |deriv (fun x => bern2 m1 φRe (x, v)) u / (2 * L) - (fderiv ℝ U z 1).re| < ε / 2 := by
        rw [hReU_d.deriv] at hRex; exact herr _ _ hRex
      have him_e : |deriv (fun x => bern2 m2 φIm (x, v)) u / (2 * L) - (fderiv ℝ U z 1).im| < ε / 2 := by
        rw [hImU_d.deriv] at hImx; exact herr _ _ hImx
      have hnb := hnorm_le (⟨deriv (fun x => bern2 m1 φRe (x, v)) u / (2 * L),
          deriv (fun x => bern2 m2 φIm (x, v)) u / (2 * L)⟩ - fderiv ℝ U z 1)
      simp only [Complex.sub_re, Complex.sub_im] at hnb
      linarith only [hnb, hre_e, him_e]
    · have hlin : ∀ t : ℝ, HasDerivAt (fun y : ℝ => (y + L) / (2 * L)) (1 / (2 * L)) t := fun t => by
        simpa using ((hasDerivAt_id t).add_const L).div_const (2 * L)
      have hsc : ∀ t : ℝ, HasDerivAt (fun y : ℝ => -L + 2 * L * y) (2 * L) t := fun t => by
        simpa using ((hasDerivAt_id t).const_mul (2 * L)).const_add (-L)
      have herr : ∀ a b : ℝ, |a - b * (2 * L)| < δ → |a / (2 * L) - b| < ε / 2 := fun a b h => by
        have heq_f : a / (2 * L) - b = (a - b * (2 * L)) / (2 * L) := by
          rw [sub_div, mul_div_cancel_right₀ _ h2L.ne']
        rw [heq_f, abs_div, abs_of_pos h2L]
        exact (div_lt_iff₀ h2L).mpr (by have hmin : δ ≤ ε * L := min_le_right _ _; linarith only [h, hmin])
      have hReP_d : HasDerivAt (fun y : ℝ => poly2Eval (bernPoly2 m1 L φRe) (z.re, y))
          (deriv (fun y => bern2 m1 φRe (u, y)) v * (1 / (2 * L))) z.im :=
        hasDerivAt_rescaled_line (bern2_deriv_y hm1 φRe u v).differentiableAt rfl (hlin z.im) fun y => hP_re ⟨z.re, y⟩
      have hImP_d : HasDerivAt (fun y : ℝ => poly2Eval (bernPoly2 m2 L φIm) (z.re, y))
          (deriv (fun y => bern2 m2 φIm (u, y)) v * (1 / (2 * L))) z.im :=
        hasDerivAt_rescaled_line (bern2_deriv_y hm2 φIm u v).differentiableAt rfl (hlin z.im) fun y => hP_im ⟨z.re, y⟩
      have hP_d : HasDerivAt (fun y : ℝ => (⟨poly2Eval (bernPoly2 m1 L φRe) (z.re, y),
            poly2Eval (bernPoly2 m2 L φIm) (z.re, y)⟩ : ℂ))
          ⟨deriv (fun y => bern2 m1 φRe (u, y)) v / (2 * L),
           deriv (fun y => bern2 m2 φIm (u, y)) v / (2 * L)⟩ z.im :=
        hasDerivAt_complex_pair hReP_d hImP_d
      have hU_d : HasFDerivAt U (fderiv ℝ U z) z :=
        (hU1.differentiable one_ne_zero).differentiableAt.hasFDerivAt
      have hline_y : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im :=
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt z.im
          ((hasDerivAt_const z.im z.re).prodMk (hasDerivAt_id z.im))).congr_deriv (by
            apply Complex.ext <;> simp)
      have hU_line : HasDerivAt (fun y : ℝ => U ⟨z.re, y⟩) (fderiv ℝ U z Complex.I) z.im :=
        hU_d.comp_hasDerivAt z.im hline_y
      have hline_sc : HasDerivAt (fun y : ℝ => (⟨z.re, -L + 2 * L * y⟩ : ℂ)) ((2 * L : ℝ) • Complex.I) v :=
        (Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt v
          ((hasDerivAt_const v z.re).prodMk (hsc v))).congr_deriv (by
            apply Complex.ext <;> simp [Complex.real_smul])
      have ⟨hRe_raw, hIm_raw⟩ := hasDerivAt_rescaled_re_im (p := z) hU1 hline_sc (Complex.ext rfl hsv)
      have hReU_d : HasDerivAt (fun y => φRe (u, y)) ((fderiv ℝ U z Complex.I).re * (2 * L)) v := by
        have hfun : (fun y => φRe (u, y)) = fun y => (U ⟨z.re, -L + 2 * L * y⟩).re :=
          funext fun y => by dsimp [φRe, scale]; rw [hsu]
        rw [hfun]; exact hRe_raw
      have hImU_d : HasDerivAt (fun y => φIm (u, y)) ((fderiv ℝ U z Complex.I).im * (2 * L)) v := by
        have hfun : (fun y => φIm (u, y)) = fun y => (U ⟨z.re, -L + 2 * L * y⟩).im :=
          funext fun y => by dsimp [φIm, scale]; rw [hsu]
        rw [hfun]; exact hIm_raw
      rw [hP_d.deriv, hU_line.deriv]
      have hre_e : |deriv (fun y => bern2 m1 φRe (u, y)) v / (2 * L) - (fderiv ℝ U z Complex.I).re| < ε / 2 := by
        rw [hReU_d.deriv] at hRey; exact herr _ _ hRey
      have him_e : |deriv (fun y => bern2 m2 φIm (u, y)) v / (2 * L) - (fderiv ℝ U z Complex.I).im| < ε / 2 := by
        rw [hImU_d.deriv] at hImy; exact herr _ _ hImy
      have hnb := hnorm_le (⟨deriv (fun y => bern2 m1 φRe (u, y)) v / (2 * L),
          deriv (fun y => bern2 m2 φIm (u, y)) v / (2 * L)⟩ - fderiv ℝ U z Complex.I)
      simp only [Complex.sub_re, Complex.sub_im] at hnb
      linarith only [hnb, hre_e, him_e]

/-! ### 3. Elementary 2D Sard lemma for `C^3` functions -/

/-- 1D Sard lemma on a compact interval `[a, b]` for a function that is `C^1` at every point of `[a, b]`. -/
private lemma volume_crit_values_1d {h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 h t) :
    volume (h '' {t ∈ Icc a b | deriv h t = 0}) = 0 := by
  by_cases heq : a = b
  · subst heq
    have hss : ({t ∈ Icc a a | deriv h t = 0}).Subsingleton := fun x hx y hy =>
      le_antisymm (hx.1.2.trans hy.1.1) (hy.1.2.trans hx.1.1)
    exact (hss.image h).finite.measure_zero _
  have hab' : a < b := lt_of_le_of_ne hab heq
  have hle_eps : ∀ ε > 0, volume (h '' {t ∈ Icc a b | deriv h t = 0}) ≤ ENNReal.ofReal (2 * ε * (b - a)) := by
    intro ε hε
    have hd_cont : ContinuousOn (deriv h) (Icc a b) := fun t ht => by
      have h1 : ContinuousAt (fun s => fderiv ℝ h s 1) t :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt.comp
          ((hh t ht).fderiv_right (m := 0) (by norm_num)).continuousAt
      exact h1.continuousWithinAt
    have huc : UniformContinuousOn (deriv h) (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hd_cont
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    have hN_pos : 0 < N := by
      by_contra h0; push Not at h0; interval_cases N; simp at hN; linarith [div_pos (sub_pos.mpr hab') hδ]
    have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let len : ℝ := (b - a) / N
    have hlen_pos : 0 < len := div_pos (sub_pos.mpr hab') hNr
    have hlen_lt : len < δ := by dsimp [len]; rwa [div_lt_iff₀ hNr, mul_comm, ← div_lt_iff₀ hδ]
    let subI : Fin N → Set ℝ := fun i => Icc (a + (i : ℝ) * len) (a + ((i : ℝ) + 1) * len)
    have hcov : Icc a b ⊆ ⋃ i : Fin N, subI i := by
      intro t ht
      have h0 : 0 ≤ (t - a) / len := div_nonneg (by linarith [ht.1]) hlen_pos.le
      let k := min (N - 1) ⌊(t - a) / len⌋₊
      have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN_pos one_pos)
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_lt⟩, ?_, ?_⟩
      · have hfl : (k : ℝ) ≤ (t - a) / len := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le h0)
        linarith [(le_div_iff₀ hlen_pos).mp hfl]
      · by_cases hm : ⌊(t - a) / len⌋₊ ≤ N - 1
        · have hk_eq : k = ⌊(t - a) / len⌋₊ := min_eq_right hm
          have hfl : (t - a) / len < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
          linarith [(div_lt_iff₀ hlen_pos).mp hfl]
        · have hk_eq : k = N - 1 := min_eq_left (by omega)
          have hadd : (k : ℝ) + 1 = N := by rw [hk_eq, Nat.cast_sub hN_pos]; push_cast; ring
          rw [hadd]; dsimp [len]; rw [mul_div_cancel₀ _ hNr.ne']; linarith [ht.2]
    calc volume (h '' {t ∈ Icc a b | deriv h t = 0})
        ≤ volume (⋃ i : Fin N, h '' (subI i ∩ {t ∈ Icc a b | deriv h t = 0})) := by
          refine measure_mono ?_; rintro _ ⟨t, ht, rfl⟩
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ht.1)
          exact Set.mem_iUnion.mpr ⟨i, t, ⟨hi, ht⟩, rfl⟩
      _ ≤ ∑ i : Fin N, volume (h '' (subI i ∩ {t ∈ Icc a b | deriv h t = 0})) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (2 * ε * len) := Finset.sum_le_sum fun i _ => by
          by_cases hne : (subI i ∩ {t ∈ Icc a b | deriv h t = 0}).Nonempty
          · obtain ⟨t₀, ht₀_sub, ht₀_I, ht₀_d⟩ := hne
            have hsub : h '' (subI i ∩ {t ∈ Icc a b | deriv h t = 0}) ⊆
                Icc (h t₀ - ε * len) (h t₀ + ε * len) := by
              rintro _ ⟨t, ⟨ht_sub, ht_I, _⟩, rfl⟩
              have hd_bd : ∀ s ∈ subI i ∩ Icc a b, ‖deriv h s‖ ≤ ε := fun s ⟨hs_sub, hs_I⟩ => by
                have hdist : dist s t₀ < δ := by
                  rw [Real.dist_eq]
                  have : |s - t₀| ≤ len := abs_le.mpr ⟨by linarith [hs_sub.1, ht₀_sub.2], by linarith [hs_sub.2, ht₀_sub.1]⟩
                  linarith
                have h := hδ_prop s hs_I t₀ ht₀_I hdist
                rw [ht₀_d, Real.dist_eq, sub_zero] at h; rw [Real.norm_eq_abs]; exact h.le
              have hconv : Convex ℝ (subI i ∩ Icc a b) := (convex_Icc _ _).inter (convex_Icc _ _)
              have hmv := hconv.norm_image_sub_le_of_norm_deriv_le (f := h)
                (fun s (hs : s ∈ subI i ∩ Icc a b) => (hh s hs.2).differentiableAt one_ne_zero)
                hd_bd ⟨ht₀_sub, ht₀_I⟩ ⟨ht_sub, ht_I⟩
              have hst : ‖t - t₀‖ ≤ len := by
                rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [ht_sub.1, ht₀_sub.2], by linarith [ht_sub.2, ht₀_sub.1]⟩
              rw [Real.norm_eq_abs] at hmv
              have hab := abs_le.mp (hmv.trans (mul_le_mul_of_nonneg_left hst hε.le))
              exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
            refine (measure_mono hsub).trans ?_
            rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
          · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]; exact zero_le
      _ = ENNReal.ofReal (2 * ε * (b - a)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; dsimp [len]; field_simp [hNr.ne']
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)) * (b - a))) atTop (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (by
      have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using (h0.const_mul 2).mul_const (b - a))
  exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k => hle_eps _ (by positivity))) zero_le

/-- 2D Sard lemma: critical values of any `C^3` function `g : ℝ × ℝ → ℝ` on a closed ball have 1D measure 0. -/
lemma volume_crit_values_zero {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 3 g) {R : ℝ} (hR : 0 < R) :
    volume (g '' {p ∈ Metric.closedBall (0 : ℝ × ℝ) R | fderiv ℝ g p = 0}) = 0 := by
  let K : Set (ℝ × ℝ) := Metric.closedBall (0 : ℝ × ℝ) R
  have hK_cpt : IsCompact K := isCompact_closedBall _ _
  let Z : Set (ℝ × ℝ) := {p ∈ K | fderiv ℝ g p = 0}
  let Z1 : Set (ℝ × ℝ) := {p ∈ Z | fderiv ℝ (fderiv ℝ g) p = 0}
  let Z2 : Set (ℝ × ℝ) := {p ∈ Z | fderiv ℝ (fderiv ℝ g) p ≠ 0}
  have hZ_sub : Z ⊆ Z1 ∪ Z2 := fun p hp => by
    by_cases h : fderiv ℝ (fderiv ℝ g) p = 0
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  -- Part 1: `volume (g '' Z1) = 0` via `N × N` grid with `O(h^3)` oscillation (using scalar `C^1` second partials!)
  have hZ1_zero : volume (g '' Z1) = 0 := by
    have hD1_cd : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
    let gxx : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p (1, 0)
    let gxy : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p (0, 1)
    let gyx : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) p (1, 0)
    let gyy : ℝ × ℝ → ℝ := fun p => fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) p (0, 1)
    have hgx_cd : ContDiff ℝ 2 (fun q => fderiv ℝ g q (1, 0)) := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hD1_cd
    have hgy_cd : ContDiff ℝ 2 (fun q => fderiv ℝ g q (0, 1)) := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hD1_cd
    have hgxx_cd : ContDiff ℝ 1 gxx := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hgx_cd.fderiv_right (by norm_num))
    have hgxy_cd : ContDiff ℝ 1 gxy := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hgx_cd.fderiv_right (by norm_num))
    have hgyx_cd : ContDiff ℝ 1 gyx := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hgy_cd.fderiv_right (by norm_num))
    have hgyy_cd : ContDiff ℝ 1 gyy := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hgy_cd.fderiv_right (by norm_num))
    obtain ⟨M1, hM1⟩ := hK_cpt.exists_bound_of_continuousOn (hgxx_cd.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M2, hM2⟩ := hK_cpt.exists_bound_of_continuousOn (hgxy_cd.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M3, hM3⟩ := hK_cpt.exists_bound_of_continuousOn (hgyx_cd.continuous_fderiv one_ne_zero).continuousOn
    obtain ⟨M4, hM4⟩ := hK_cpt.exists_bound_of_continuousOn (hgyy_cd.continuous_fderiv one_ne_zero).continuousOn
    let M0 : ℝ := max (max M1 M2) (max M3 M4)
    let M' : ℝ := 4 * max M0 0
    have hM'_nn : 0 ≤ M' := mul_nonneg (by norm_num) (le_max_right M0 0)
    have hM_bd1 : ∀ p ∈ K, ‖fderiv ℝ gxx p‖ ≤ M' / 4 := fun p hp => by
      have h := (hM1 p hp).trans (le_trans (le_trans (le_max_left M1 M2) (le_max_left (max M1 M2) (max M3 M4))) (le_max_left M0 0))
      dsimp [M']; linarith
    have hM_bd2 : ∀ p ∈ K, ‖fderiv ℝ gxy p‖ ≤ M' / 4 := fun p hp => by
      have h := (hM2 p hp).trans (le_trans (le_trans (le_max_right M1 M2) (le_max_left (max M1 M2) (max M3 M4))) (le_max_left M0 0))
      dsimp [M']; linarith
    have hM_bd3 : ∀ p ∈ K, ‖fderiv ℝ gyx p‖ ≤ M' / 4 := fun p hp => by
      have h := (hM3 p hp).trans (le_trans (le_trans (le_max_left M3 M4) (le_max_right (max M1 M2) (max M3 M4))) (le_max_left M0 0))
      dsimp [M']; linarith
    have hM_bd4 : ∀ p ∈ K, ‖fderiv ℝ gyy p‖ ≤ M' / 4 := fun p hp => by
      have h := (hM4 p hp).trans (le_trans (le_trans (le_max_right M3 M4) (le_max_right (max M1 M2) (max M3 M4))) (le_max_left M0 0))
      dsimp [M']; linarith
    have hfx_eq : ∀ p : ℝ × ℝ, ∀ u : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ g q (1, 0)) p u = fderiv ℝ (fderiv ℝ g) p u (1, 0) := fun p u => by
      have hd := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p ((hD1_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt)
      rw [show (fun q => fderiv ℝ g q (1, 0)) = (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ g from rfl, hd.fderiv]; rfl
    have hfy_eq : ∀ p : ℝ × ℝ, ∀ u : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ g q (0, 1)) p u = fderiv ℝ (fderiv ℝ g) p u (0, 1) := fun p u => by
      have hd := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p ((hD1_cd.differentiable (by norm_num)).differentiableAt.hasFDerivAt)
      rw [show (fun q => fderiv ℝ g q (0, 1)) = (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ g from rfl, hd.fderiv]; rfl
    have hle_N : ∀ N : ℕ, 0 < N → volume (g '' Z1) ≤ ENNReal.ofReal (16 * M' * R ^ 3 / N) := by
      intro N hN
      have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
      let h : ℝ := 2 * R / N
      have hh_pos : 0 < h := by positivity
      let box : Fin N × Fin N → Set (ℝ × ℝ) := fun ⟨i, j⟩ =>
        Icc (-R + (i : ℝ) * h) (-R + ((i : ℝ) + 1) * h) ×ˢ
        Icc (-R + (j : ℝ) * h) (-R + ((j : ℝ) + 1) * h)
      have hcov : K ⊆ ⋃ ij : Fin N × Fin N, box ij := by
        intro p hp
        have hpn : ‖p‖ ≤ R := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hp
        have hx : p.1 ∈ Icc (-R) R := abs_le.mp ((norm_fst_le p).trans hpn)
        have hy : p.2 ∈ Icc (-R) R := abs_le.mp ((norm_snd_le p).trans hpn)
        have hidx : ∀ t ∈ Icc (-R) R, ∃ i : Fin N, t ∈ Icc (-R + (i : ℝ) * h) (-R + ((i : ℝ) + 1) * h) := by
          intro t ht
          have h0 : 0 ≤ (t + R) / h := div_nonneg (by linarith [ht.1]) hh_pos.le
          let k := min (N - 1) ⌊(t + R) / h⌋₊
          refine ⟨⟨k, lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN one_pos)⟩, ?_, ?_⟩
          · have hfl : (k : ℝ) ≤ (t + R) / h :=
              (Nat.cast_le (α := ℝ) |>.mpr (min_le_right (N - 1) ⌊(t + R) / h⌋₊)).trans (Nat.floor_le h0)
            linarith [(le_div_iff₀ hh_pos).mp hfl]
          · by_cases hm : ⌊(t + R) / h⌋₊ ≤ N - 1
            · have hk_eq : k = ⌊(t + R) / h⌋₊ := min_eq_right hm
              have hfl : (t + R) / h < (k : ℝ) + 1 := by rw [hk_eq]; exact Nat.lt_floor_add_one _
              linarith [(div_lt_iff₀ hh_pos).mp hfl]
            · have hk_eq : k = N - 1 := min_eq_left (by omega)
              have hadd : (k : ℝ) + 1 = N := by rw [hk_eq, Nat.cast_sub hN]; push_cast; ring
              rw [hadd]; dsimp [h]; rw [mul_div_cancel₀ _ hNr.ne']; linarith [ht.2]
        obtain ⟨i, hi⟩ := hidx p.1 hx
        obtain ⟨j, hj⟩ := hidx p.2 hy
        exact Set.mem_iUnion.mpr ⟨⟨i, j⟩, hi, hj⟩
      have hpiece : ∀ ij : Fin N × Fin N, volume (g '' (box ij ∩ Z1)) ≤ ENNReal.ofReal (2 * M' * h ^ 3) := by
        intro ij
        by_cases hne : (box ij ∩ Z1).Nonempty
        · obtain ⟨p₀, hp₀_b, ⟨⟨hp₀_K, hp₀_d1⟩, hp₀_d2⟩⟩ := hne
          have hconv : Convex ℝ (box ij ∩ K) := ((convex_Icc _ _).prod (convex_Icc _ _)).inter (convex_closedBall _ _)
          have hdiam : ∀ p ∈ box ij, ‖p - p₀‖ ≤ h := fun p hp => by
            rw [Prod.norm_def]; refine max_le ?_ ?_
            · change |p.1 - p₀.1| ≤ h; exact abs_le.mpr ⟨by linarith [hp.1.1, hp₀_b.1.2], by linarith [hp.1.2, hp₀_b.1.1]⟩
            · change |p.2 - p₀.2| ≤ h; exact abs_le.mpr ⟨by linarith [hp.2.1, hp₀_b.2.2], by linarith [hp.2.2, hp₀_b.2.1]⟩
          have hd2_s : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ 1 φ → (∀ p ∈ K, ‖fderiv ℝ φ p‖ ≤ M' / 4) →
              φ p₀ = 0 → ∀ p ∈ box ij ∩ K, |φ p| ≤ (M' / 4) * h := fun hφ hMb hφ0 p ⟨hp_b, hp_K⟩ => by
            have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
              (fun q _ => (hφ.differentiable one_ne_zero).differentiableAt)
              (fun q (hq : q ∈ box ij ∩ K) => hMb q hq.2) ⟨hp₀_b, hp₀_K⟩ ⟨hp_b, hp_K⟩
            rw [hφ0, sub_zero, Real.norm_eq_abs] at hmv
            exact hmv.trans (mul_le_mul_of_nonneg_left (hdiam p hp_b) (by linarith))
          have hd2_bd : ∀ p ∈ box ij ∩ K, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ M' * h := fun p hp => by
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
            refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
            have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
            have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp) (by simp)
            have hlin : fderiv ℝ (fderiv ℝ g) p v w =
                w.1 * (v.1 * gxx p + v.2 * gxy p) + w.2 * (v.1 * gyx p + v.2 * gyy p) := by
              conv_lhs => rw [hv, hw]
              simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
              rw [← hfx_eq, ← hfx_eq, ← hfy_eq, ← hfy_eq]
            rw [hlin]
            have h1 := hd2_s hgxx_cd hM_bd1 (by dsimp [gxx]; rw [hfx_eq, hp₀_d2]; rfl) p hp
            have h2 := hd2_s hgxy_cd hM_bd2 (by dsimp [gxy]; rw [hfx_eq, hp₀_d2]; rfl) p hp
            have h3 := hd2_s hgyx_cd hM_bd3 (by dsimp [gyx]; rw [hfy_eq, hp₀_d2]; rfl) p hp
            have h4 := hd2_s hgyy_cd hM_bd4 (by dsimp [gyy]; rw [hfy_eq, hp₀_d2]; rfl) p hp
            have hv1 : |v.1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le v
            have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
            have hw1 : |w.1| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_fst_le w
            have hw2 : |w.2| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_snd_le w
            rw [Real.norm_eq_abs]
            calc |w.1 * (v.1 * gxx p + v.2 * gxy p) + w.2 * (v.1 * gyx p + v.2 * gyy p)|
                ≤ |w.1| * |v.1| * |gxx p| + |w.1| * |v.2| * |gxy p| + |w.2| * |v.1| * |gyx p| + |w.2| * |v.2| * |gyy p| := by
                  have t1 := abs_add_le (w.1 * (v.1 * gxx p + v.2 * gxy p)) (w.2 * (v.1 * gyx p + v.2 * gyy p))
                  have t2 := abs_add_le (v.1 * gxx p) (v.2 * gxy p)
                  have t3 := abs_add_le (v.1 * gyx p) (v.2 * gyy p)
                  rw [abs_mul, abs_mul] at t1; rw [abs_mul, abs_mul] at t2; rw [abs_mul, abs_mul] at t3
                  nlinarith [abs_nonneg w.1, abs_nonneg w.2]
              _ ≤ ‖w‖ * ‖v‖ * (M' / 4 * h) + ‖w‖ * ‖v‖ * (M' / 4 * h) + ‖w‖ * ‖v‖ * (M' / 4 * h) + ‖w‖ * ‖v‖ * (M' / 4 * h) := by
                  gcongr
              _ = M' * h * ‖v‖ * ‖w‖ := by ring
          have hd1_bd : ∀ p ∈ box ij ∩ K, ‖fderiv ℝ g p‖ ≤ M' * h ^ 2 := fun p ⟨hp_b, hp_K⟩ => by
            have hD1 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
            have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
              (fun q _ => (hD1.differentiable (by norm_num)).differentiableAt)
              hd2_bd ⟨hp₀_b, hp₀_K⟩ ⟨hp_b, hp_K⟩
            rw [hp₀_d1, sub_zero] at hmv
            calc ‖fderiv ℝ g p‖ ≤ M' * h * ‖p - p₀‖ := hmv
              _ ≤ M' * h * h := mul_le_mul_of_nonneg_left (hdiam p hp_b) (by positivity)
              _ = M' * h ^ 2 := by ring
          have hsub : g '' (box ij ∩ Z1) ⊆ Icc (g p₀ - M' * h ^ 3) (g p₀ + M' * h ^ 3) := by
            rintro _ ⟨p, ⟨hp_b, ⟨⟨hp_K, _⟩, _⟩⟩, rfl⟩
            have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le
              (fun q _ => (hg.differentiable (by norm_num)).differentiableAt)
              hd1_bd ⟨hp₀_b, hp₀_K⟩ ⟨hp_b, hp_K⟩
            rw [Real.norm_eq_abs] at hmv
            have hab := abs_le.mp (hmv.trans (by
              calc M' * h ^ 2 * ‖p - p₀‖ ≤ M' * h ^ 2 * h := mul_le_mul_of_nonneg_left (hdiam p hp_b) (by positivity)
                _ = M' * h ^ 3 := by ring))
            exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
          refine (measure_mono hsub).trans ?_
          rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]; exact zero_le
      calc volume (g '' Z1)
          ≤ volume (⋃ ij : Fin N × Fin N, g '' (box ij ∩ Z1)) := by
            refine measure_mono ?_; rintro _ ⟨p, hp, rfl⟩
            obtain ⟨ij, hij⟩ := Set.mem_iUnion.mp (hcov hp.1.1)
            exact Set.mem_iUnion.mpr ⟨ij, p, ⟨hij, hp⟩, rfl⟩
        _ ≤ ∑ ij : Fin N × Fin N, volume (g '' (box ij ∩ Z1)) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ij : Fin N × Fin N, ENNReal.ofReal (2 * M' * h ^ 3) := Finset.sum_le_sum fun ij _ => hpiece ij
        _ = ENNReal.ofReal (16 * M' * R ^ 3 / N) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; dsimp [h]; field_simp [hNr.ne']; ring
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (16 * M' * R ^ 3 / (k + 1 : ℕ))) atTop (nhds 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [div_eq_mul_inv] using h0.const_mul (16 * M' * R ^ 3)
    exact le_antisymm (ge_of_tendsto htend (Eventually.of_forall fun k => hle_N (k + 1) (Nat.succ_pos k))) zero_le
  -- Part 2: `volume (g '' Z2) = 0` via IFT on `f ∈ {∂_x g, ∂_y g}` + `volume_crit_values_1d`!
  have hZ2_zero : volume (g '' Z2) = 0 := by
    have hD1 : ContDiff ℝ 2 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
    let gx : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (1, 0)
    let gy : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (0, 1)
    have hgx_cd : ContDiff ℝ 2 gx := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hD1
    have hgy_cd : ContDiff ℝ 2 gy := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hD1
    -- For every `p₀ ∈ Z2`, there is a neighborhood `V` of `p₀` with `volume (g '' (V ∩ Z2)) = 0`!
    have hloc : ∀ p₀ ∈ Z2, ∃ V ∈ nhds p₀, volume (g '' (V ∩ Z2)) = 0 := by
      intro p₀ hp₀_Z2
      have hp₀_d1 : fderiv ℝ g p₀ = 0 := hp₀_Z2.1.2
      have hp₀_d2 : fderiv ℝ (fderiv ℝ g) p₀ ≠ 0 := hp₀_Z2.2
      -- At least one of `fderiv gx p₀ (1,0), fderiv gx p₀ (0,1), fderiv gy p₀ (1,0), fderiv gy p₀ (0,1)` is nonzero
      have hex : fderiv ℝ gx p₀ (1, 0) ≠ 0 ∨ fderiv ℝ gx p₀ (0, 1) ≠ 0 ∨
          fderiv ℝ gy p₀ (1, 0) ≠ 0 ∨ fderiv ℝ gy p₀ (0, 1) ≠ 0 := by
        by_contra hall; push Not at hall
        rcases hall with ⟨h1, h2, h3, h4⟩
        apply hp₀_d2; refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
        have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
        have hfx : ∀ u : ℝ × ℝ, fderiv ℝ gx p₀ u = fderiv ℝ (fderiv ℝ g) p₀ u (1, 0) := fun u => by
          have := (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp p₀
            ((hD1.differentiable (by norm_num)).differentiableAt.hasFDerivAt)
          rw [show gx = (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderiv ℝ g from rfl, this.fderiv]; rfl
        have hfy : ∀ u : ℝ × ℝ, fderiv ℝ gy p₀ u = fderiv ℝ (fderiv ℝ g) p₀ u (0, 1) := fun u => by
          have := (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp p₀
            ((hD1.differentiable (by norm_num)).differentiableAt.hasFDerivAt)
          rw [show gy = (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘ fderiv ℝ g from rfl, this.fderiv]; rfl
        rw [hv, hw]; simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [← hfx, ← hfx, ← hfy, ← hfy, h1, h2, h3, h4]; simp
      -- Helper for a `C^2` function `f` vanishing on `Z` with `fderiv f p₀ (1, 0) ≠ 0`
      have hcase_x : ∀ {g' f : ℝ × ℝ → ℝ} {q₀ : ℝ × ℝ} {S : Set (ℝ × ℝ)},
          ContDiff ℝ 3 g' → ContDiff ℝ 2 f → (∀ p ∈ S, f p = 0 ∧ fderiv ℝ g' p = 0) →
          q₀ ∈ S → fderiv ℝ f q₀ (1, 0) ≠ 0 →
          ∃ V ∈ nhds q₀, volume (g' '' (V ∩ S)) = 0 := by
        intro g' f q₀ S hg' hf hfz hq₀ hfx
        let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (f p, p.2)
        have hΦ_cd : ContDiff ℝ 2 Φ := hf.prodMk contDiff_snd
        let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (fderiv ℝ f q₀).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
        have hΦ_hd : HasStrictFDerivAt Φ L q₀ := by
          have hf_s : HasStrictFDerivAt f (fderiv ℝ f q₀) q₀ :=
            ((hf.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt).hasStrictFDerivAt
              ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt) one_ne_zero
          have hs_s : HasStrictFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) q₀ :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
          exact hf_s.prodMk hs_s
        have hL_inj : Function.Injective L := by
          intro v w hvw
          have h2 : v.2 = w.2 := (Prod.mk.inj hvw).2
          have h1 : fderiv ℝ f q₀ (v - w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (Prod.mk.inj hvw).1
          have hvw_eq : v - w = (v.1 - w.1) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [h2]
          rw [hvw_eq, map_smul, smul_eq_zero] at h1
          exact Prod.ext (sub_eq_zero.mp (h1.resolve_right hfx)) h2
        let eL : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
          (LinearEquiv.ofBijective L.toLinearMap
            ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩)
        have hΦ_he : HasStrictFDerivAt Φ (eL : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) q₀ := hΦ_hd
        let φ := hΦ_he.toOpenPartialHomeomorph Φ
        have hq₀_src : q₀ ∈ φ.source := hΦ_he.mem_toOpenPartialHomeomorph_source
        have hφ_q₀ : φ q₀ = (0, q₀.2) := by
          change (f q₀, q₀.2) = (0, q₀.2); rw [(hfz q₀ hq₀).1]
        have h0y_tgt : (0, q₀.2) ∈ φ.target := hφ_q₀ ▸ φ.map_source hq₀_src
        have hopen_inv : IsOpen {p : ℝ × ℝ | fderiv ℝ f p (1, 0) ≠ 0} :=
          isOpen_ne.preimage ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
            (hf.continuous_fderiv (by norm_num)))
        have hV0_open : IsOpen (φ.source ∩ {p : ℝ × ℝ | fderiv ℝ f p (1, 0) ≠ 0}) :=
          φ.open_source.inter hopen_inv
        have hq₀_V0 : q₀ ∈ φ.source ∩ {p : ℝ × ℝ | fderiv ℝ f p (1, 0) ≠ 0} := ⟨hq₀_src, hfx⟩
        have hW_open : IsOpen (φ.target ∩ φ.symm ⁻¹' {p : ℝ × ℝ | fderiv ℝ f p (1, 0) ≠ 0}) :=
          φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hopen_inv
        have h0y_W : (0, q₀.2) ∈ φ.target ∩ φ.symm ⁻¹' {p : ℝ × ℝ | fderiv ℝ f p (1, 0) ≠ 0} :=
          ⟨h0y_tgt, by change fderiv ℝ f (φ.symm (0, q₀.2)) (1, 0) ≠ 0; rw [← hφ_q₀, φ.left_inv hq₀_src]; exact hfx⟩
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hW_open (0, q₀.2) h0y_W
        let δ' : ℝ := δ / 2
        have hδ'_pos : 0 < δ' := half_pos hδ_pos
        let γ : ℝ → ℝ × ℝ := fun y => φ.symm (0, y)
        let h : ℝ → ℝ := fun y => g' (γ y)
        have hsymm_cd : ∀ y ∈ Icc (q₀.2 - δ') (q₀.2 + δ'), ContDiffAt ℝ 1 φ.symm (0, y) := by
          intro y hy
          have hmem : ((0 : ℝ), y) ∈ Metric.ball ((0 : ℝ), q₀.2) δ := by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            refine ⟨by simp [hδ_pos], ?_⟩
            change dist y q₀.2 < δ
            rw [Real.dist_eq]
            have habs : |y - q₀.2| ≤ δ' := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            dsimp [δ'] at habs; linarith
          have ⟨hyt, hynz⟩ := hδ_sub hmem
          let p := φ.symm (0, y)
          have hp_src : p ∈ φ.source := φ.map_target hyt
          let Lp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (fderiv ℝ f p).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
          have hLp_inj : Function.Injective Lp := by
            intro v w hvw
            have h2 : v.2 = w.2 := (Prod.mk.inj hvw).2
            have h1 : fderiv ℝ f p (v - w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr (Prod.mk.inj hvw).1
            have hvw_eq : v - w = (v.1 - w.1) • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [h2]
            rw [hvw_eq, map_smul, smul_eq_zero] at h1
            exact Prod.ext (sub_eq_zero.mp (h1.resolve_right hynz)) h2
          let eLp : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := LinearEquiv.toContinuousLinearEquiv
            (LinearEquiv.ofBijective Lp.toLinearMap
              ⟨hLp_inj, LinearMap.injective_iff_surjective.mp hLp_inj⟩)
          have hΦp_cd : ContDiffAt ℝ 1 Φ p := (hΦ_cd.of_le (by norm_num)).contDiffAt
          have hΦp_hd : HasFDerivAt Φ (eLp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
            ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).prodMk
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := p))
          have hΦp_str : HasStrictFDerivAt Φ (eLp : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p :=
            hΦp_cd.hasStrictFDerivAt hΦp_hd one_ne_zero
          have hinv : ContDiffAt ℝ 1 (hΦp_str.localInverse Φ eLp p) (0, y) := by
            have h1 := hΦp_cd.to_localInverse (f' := eLp) hΦp_hd one_ne_zero
            rwa [show Φ p = (0, y) from φ.right_inv hyt] at h1
          have hsymm_eq : φ.symm =ᶠ[nhds (0, y)] hΦp_str.localInverse Φ eLp p := by
            have hev_left : ∀ᶠ q : ℝ × ℝ in nhds (0, y),
                hΦp_str.localInverse Φ eLp p (Φ (φ.symm q)) = φ.symm q :=
              (φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hyt)).eventually
                hΦp_str.eventually_left_inverse
            filter_upwards [φ.open_target.mem_nhds hyt, hev_left] with q hq hl
            rw [← hl, show Φ (φ.symm q) = q from φ.right_inv hq]
          exact hinv.congr_of_eventuallyEq hsymm_eq
        have hh_cd : ∀ y ∈ Icc (q₀.2 - δ') (q₀.2 + δ'), ContDiffAt ℝ 1 h y := fun y hy =>
          ((hg'.of_le (by norm_num)).contDiffAt).comp y
            ((hsymm_cd y hy).comp y ((contDiff_const.prodMk contDiff_id).contDiffAt))
        let V : Set (ℝ × ℝ) := φ.source ∩ φ ⁻¹' Metric.ball (0, q₀.2) δ'
        have hV_nhds : V ∈ nhds q₀ :=
          (φ.continuousOn.isOpen_inter_preimage φ.open_source Metric.isOpen_ball).mem_nhds
            ⟨hq₀_src, by rw [Set.mem_preimage, hφ_q₀]; exact Metric.mem_ball_self hδ'_pos⟩
        refine ⟨V, hV_nhds, measure_mono_null ?_ (volume_crit_values_1d (by linarith) hh_cd)⟩
        rintro _ ⟨p, ⟨⟨hp_src, hp_ball⟩, hp_S⟩, rfl⟩
        have hp_y : p.2 ∈ Icc (q₀.2 - δ') (q₀.2 + δ') := by
          rw [Set.mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp_ball
          have h2 : |p.2 - q₀.2| < δ' := by
            have := hp_ball.2
            change dist (f p, p.2).2 q₀.2 < δ' at this
            rwa [Real.dist_eq] at this
          have habs := abs_le.mp h2.le
          exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
        have hγ_eq : γ p.2 = p := by
          have : (0, p.2) = φ p := by change (0, p.2) = (f p, p.2); rw [(hfz p hp_S).1]
          dsimp [γ]; rw [this, φ.left_inv hp_src]
        refine ⟨p.2, ⟨hp_y, ?_⟩, by dsimp [h]; rw [hγ_eq]⟩
        have hγ_d : DifferentiableAt ℝ γ p.2 :=
          ((hsymm_cd p.2 hp_y).comp p.2 ((contDiff_const.prodMk contDiff_id).contDiffAt)).differentiableAt one_ne_zero
        have hg_d : HasFDerivAt g' (0 : (ℝ × ℝ) →L[ℝ] ℝ) (γ p.2) := by
          rw [hγ_eq, ← (hfz p hp_S).2]; exact (hg'.differentiable (by norm_num)).differentiableAt.hasFDerivAt
        change deriv (g' ∘ γ) p.2 = 0
        simpa using (hg_d.comp_hasDerivAt p.2 hγ_d.hasDerivAt).deriv
      have hswap_d : ∀ (f : ℝ × ℝ → ℝ) (v : ℝ × ℝ), ContDiff ℝ 2 f →
          fderiv ℝ (f ∘ Prod.swap) p₀.swap v.swap = fderiv ℝ f p₀ v := fun f v hf => by
        have h1 := ((hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp p₀.swap
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
        change fderiv ℝ (f ∘ ⇑(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)) p₀.swap v.swap = fderiv ℝ f p₀ v
        rw [h1.fderiv]; rfl
      have hcase_y : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ 2 f → (∀ p ∈ Z2, f p = 0 ∧ fderiv ℝ g p = 0) →
          fderiv ℝ f p₀ (0, 1) ≠ 0 → ∃ V ∈ nhds p₀, volume (g '' (V ∩ Z2)) = 0 := by
        intro f hf hfz hfy
        have hS' : ∀ p ∈ Prod.swap ⁻¹' Z2, (f ∘ Prod.swap) p = 0 ∧ fderiv ℝ (g ∘ Prod.swap) p = 0 := fun p hp => by
          refine ⟨(hfz p.swap hp).1, ?_⟩
          have h1 := ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp p
            (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
          change fderiv ℝ (g ∘ ⇑(ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)) p = 0
          have hp' : fderiv ℝ g ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) p) = 0 := (hfz p.swap hp).2
          rw [h1.fderiv, hp']; refine ContinuousLinearMap.ext fun v => by simp
        have hfx' : fderiv ℝ (f ∘ Prod.swap) p₀.swap (1, 0) ≠ 0 := by
          have h := hswap_d f (0, 1) hf; rw [show ((0 : ℝ), (1 : ℝ)).swap = (1, 0) from rfl] at h
          rw [h]; exact hfy
        obtain ⟨W, hW, hvol⟩ := hcase_x
          (hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff)
          (hf.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff)
          hS' hp₀_Z2 hfx'
        refine ⟨Prod.swap ⁻¹' W, continuous_swap.continuousAt.preimage_mem_nhds hW, ?_⟩
        refine measure_mono_null ?_ hvol
        rintro _ ⟨p, ⟨hpW, hpZ⟩, rfl⟩
        exact ⟨p.swap, ⟨hpW, by simpa using hpZ⟩, by simp⟩
      have hgx_z : ∀ p ∈ Z2, gx p = 0 ∧ fderiv ℝ g p = 0 := fun p ⟨⟨_, hd⟩, _⟩ => ⟨by dsimp [gx]; rw [hd]; rfl, hd⟩
      have hgy_z : ∀ p ∈ Z2, gy p = 0 ∧ fderiv ℝ g p = 0 := fun p ⟨⟨_, hd⟩, _⟩ => ⟨by dsimp [gy]; rw [hd]; rfl, hd⟩
      rcases hex with h1 | h2 | h3 | h4
      · exact hcase_x hg hgx_cd hgx_z hp₀_Z2 h1
      · exact hcase_y hgx_cd hgx_z h2
      · exact hcase_x hg hgy_cd hgy_z hp₀_Z2 h3
      · exact hcase_y hgy_cd hgy_z h4
    -- Exhaust `Z2` by compact sets `Km = {p ∈ Z | 1/(m+1) ≤ |gxx p| + |gxy p| + |gyx p| + |gyy p|}`!
    let M2 : ℝ × ℝ → ℝ := fun p =>
      |fderiv ℝ gx p (1, 0)| + |fderiv ℝ gx p (0, 1)| + |fderiv ℝ gy p (1, 0)| + |fderiv ℝ gy p (0, 1)|
    let Km : ℕ → Set (ℝ × ℝ) := fun m => {p ∈ Z | 1 / ((m : ℝ) + 1) ≤ M2 p}
    have h10_all : ∀ p u : ℝ × ℝ, fderiv ℝ (fderiv ℝ g) p u (1, 0) = fderiv ℝ gx p u := fun p u => by
      have hd := ((hD1.differentiable (by norm_num)).differentiableAt (x := p)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)
      have heq := hd.fderiv
      have := congr_arg (fun L => L u) heq
      simpa [gx] using this.symm
    have h01_all : ∀ p u : ℝ × ℝ, fderiv ℝ (fderiv ℝ g) p u (0, 1) = fderiv ℝ gy p u := fun p u => by
      have hd := ((hD1.differentiable (by norm_num)).differentiableAt (x := p)).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)
      have heq := hd.fderiv
      have := congr_arg (fun L => L u) heq
      simpa [gy] using this.symm
    have hZ2_eq : Z2 = ⋃ m : ℕ, Km m := by
      ext p; constructor
      · intro ⟨hpZ, hpne⟩
        have hne4 : fderiv ℝ gx p (1, 0) ≠ 0 ∨ fderiv ℝ gx p (0, 1) ≠ 0 ∨
            fderiv ℝ gy p (1, 0) ≠ 0 ∨ fderiv ℝ gy p (0, 1) ≠ 0 := by
          by_contra hall; push Not at hall; apply hpne
          refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
          have hv_eq : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          have hw_eq : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
          rw [hw_eq, map_add, map_smul, map_smul, h10_all p v, h01_all p v, hv_eq, map_add, map_add,
            map_smul, map_smul, map_smul, map_smul, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]
          simp
        have hpos : 0 < M2 p := by
          dsimp [M2]
          rcases hne4 with h | h | h | h <;>
            linarith [abs_pos.mpr h, abs_nonneg (fderiv ℝ gx p (1, 0)), abs_nonneg (fderiv ℝ gx p (0, 1)),
              abs_nonneg (fderiv ℝ gy p (1, 0)), abs_nonneg (fderiv ℝ gy p (0, 1))]
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
        exact Set.mem_iUnion.mpr ⟨m, hpZ, hm.le⟩
      · rintro hp; obtain ⟨m, hpZ, hle⟩ := Set.mem_iUnion.mp hp
        have hpos : 0 < M2 p := lt_of_lt_of_le (by positivity) hle
        refine ⟨hpZ, fun hz => ?_⟩
        have hgx0 : fderiv ℝ gx p = 0 := ContinuousLinearMap.ext fun u => by rw [← h10_all p u, hz]; rfl
        have hgy0 : fderiv ℝ gy p = 0 := ContinuousLinearMap.ext fun u => by rw [← h01_all p u, hz]; rfl
        dsimp [M2] at hpos; rw [hgx0, hgy0] at hpos; simp at hpos
    have hKm_zero : ∀ m : ℕ, volume (g '' Km m) = 0 := fun m => by
      have hD1_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
      have hgx_dcont : Continuous (fderiv ℝ gx) := hgx_cd.continuous_fderiv (by norm_num)
      have hgy_dcont : Continuous (fderiv ℝ gy) := hgy_cd.continuous_fderiv (by norm_num)
      have hM2_cont : Continuous M2 :=
        ((((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hgx_dcont).abs.add
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hgx_dcont).abs).add
          ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp hgy_dcont).abs).add
          ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp hgy_dcont).abs
      have hKm_cpt : IsCompact (Km m) :=
        hK_cpt.of_isClosed_subset
          ((Metric.isClosed_closedBall.inter (isClosed_eq hD1_cont continuous_const)).inter
            (isClosed_le continuous_const hM2_cont))
          fun p hp => hp.1.1
      have hloc' : ∀ p : ℝ × ℝ, ∃ V : Set (ℝ × ℝ), p ∈ Km m → V ∈ nhds p ∧ volume (g '' (V ∩ Z2)) = 0 := fun p => by
        by_cases hp : p ∈ Km m
        · obtain ⟨V, hV1, hV2⟩ := hloc p (by rw [hZ2_eq]; exact Set.mem_iUnion.mpr ⟨m, hp⟩)
          exact ⟨V, fun _ => ⟨hV1, hV2⟩⟩
        · exact ⟨univ, fun h => absurd h hp⟩
      choose V hV using hloc'
      obtain ⟨t, ht⟩ := hKm_cpt.elim_nhds_subcover V (fun p hp => (hV p hp).1)
      have hcov : g '' Km m ⊆ ⋃ p ∈ t, g '' (V p ∩ Z2) := by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨p, hpt, hqV⟩ := Set.mem_iUnion₂.mp (ht.2 hq)
        exact Set.mem_iUnion₂.mpr ⟨p, hpt, q, ⟨hqV, by rw [hZ2_eq]; exact Set.mem_iUnion.mpr ⟨m, hq⟩⟩, rfl⟩
      exact measure_mono_null hcov (measure_biUnion_null_iff t.countable_toSet |>.mpr fun p hp => (hV p (ht.1 p hp)).2)
    rw [hZ2_eq, Set.image_iUnion]
    exact measure_iUnion_null hKm_zero
  exact measure_mono_null (by rw [← Set.image_union]; exact Set.image_mono hZ_sub)
    (measure_union_null hZ1_zero hZ2_zero)

/-! ### 4. 1D Fourier Wirtinger / isoperimetric inequality -/

/-- For a `C^1` `L`-periodic curve `γ : ℝ → ℂ` (`L > 0`), its signed area satisfies
    `4π |(1/2) ∫_0^L Im(conj(γ t) * γ' t) dt| ≤ L * ∫_0^L ‖γ' t‖^2 dt`. -/
lemma signed_area_le_sq_length {L : ℝ} (hL : 0 < L) {γ : ℝ → ℂ}
    (hγ : ContDiff ℝ 1 γ) (hper : ∀ t, γ (t + L) = γ t) :
    4 * Real.pi * |(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..L, (starRingEnd ℂ (γ t) * deriv γ t).im| ≤
      L * ∫ t in (0 : ℝ)..L, ‖deriv γ t‖ ^ 2 := by
  haveI : Fact (0 < L) := ⟨hL⟩
  have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hγ'_per : ∀ t, deriv γ (t + L) = deriv γ t := fun t => by
    have h1 : HasDerivAt (fun s => γ (s + L)) (deriv γ (t + L)) t := by
      have hg_d : HasDerivAt γ (deriv γ (t + L)) (t + L) := (hγ.differentiable one_ne_zero).differentiableAt.hasDerivAt
      have hadd : HasDerivAt (fun s : ℝ => s + L) 1 t := (hasDerivAt_id t).add_const L
      exact (hg_d.scomp t hadd).congr_deriv (one_smul _ _)
    have h2 : (fun s => γ (s + L)) = γ := funext hper
    rw [h2] at h1; exact h1.deriv.symm
  -- Lift `γ` and `deriv γ` to `Lp ℂ 2 haarAddCircle`
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ.continuous.continuousOn (s := Icc 0 L))
  obtain ⟨Bg, hBg⟩ := isCompact_Icc.exists_bound_of_continuousOn (hγ'_cont.continuousOn (s := Icc 0 L))
  haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hf_l2 : MemLp γ 2 (volume.restrict (Ioc 0 L)) :=
    MemLp.of_bound hγ.continuous.aestronglyMeasurable Bf
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hBf t (Ioc_subset_Icc_self ht))
  have hg_l2 : MemLp (deriv γ) 2 (volume.restrict (Ioc 0 L)) :=
    MemLp.of_bound hγ'_cont.aestronglyMeasurable Bg
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hBg t (Ioc_subset_Icc_self ht))
  have hhaar_eq : (AddCircle.haarAddCircle : Measure (AddCircle L)) = (ENNReal.ofReal L)⁻¹ • volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hL).ne' ENNReal.ofReal_ne_top, one_smul]
  have hF_mem : MemLp (AddCircle.liftIoc L 0 γ) 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
    have h1 : MemLp (AddCircle.liftIoc L 0 γ) 2 volume :=
      (by simpa [zero_add] using hf_l2 : MemLp γ 2 (volume.restrict (Ioc 0 (0 + L)))).memLp_liftIoc
    rw [hhaar_eq]
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hL).ne')
  have hG_mem : MemLp (AddCircle.liftIoc L 0 (deriv γ)) 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
    have h1 : MemLp (AddCircle.liftIoc L 0 (deriv γ)) 2 volume :=
      (by simpa [zero_add] using hg_l2 : MemLp (deriv γ) 2 (volume.restrict (Ioc 0 (0 + L)))).memLp_liftIoc
    rw [hhaar_eq]
    exact h1.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hL).ne')
  let F_l2 : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := hF_mem.toLp _
  let G_l2 : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := hG_mem.toLp _
  -- Integration by parts: `fourierCoeff G_l2 k = (2π i k / L) * fourierCoeff F_l2 k`!
  have hcoeff_rel : ∀ k : ℤ, fourierCoeff G_l2 k =
      (2 * Real.pi * Complex.I * k / L) * fourierCoeff F_l2 k := by
    intro k
    have hL' : (0 : ℝ) < 0 + L := by linarith
    have hF_eq : fourierCoeff F_l2 k = fourierCoeffOn hL' γ k := by
      have h1 := congr_fun (fourierCoeff_congr_ae (f := (F_l2 : AddCircle L → ℂ)) (g := AddCircle.liftIoc L 0 γ) hF_mem.coeFn_toLp) k
      rw [h1]
      exact fourierCoeff_liftIoc_eq (a := 0) (T := L) γ k
    have hG_eq : fourierCoeff G_l2 k = fourierCoeffOn hL' (deriv γ) k := by
      have h1 := congr_fun (fourierCoeff_congr_ae (f := (G_l2 : AddCircle L → ℂ)) (g := AddCircle.liftIoc L 0 (deriv γ)) hG_mem.coeFn_toLp) k
      rw [h1]
      exact fourierCoeff_liftIoc_eq (a := 0) (T := L) (deriv γ) k
    rw [hF_eq, hG_eq, fourierCoeffOn_eq_integral _ k hL', fourierCoeffOn_eq_integral _ k hL']
    simp only [zero_add, sub_zero, smul_eq_mul]
    let e : ℝ → ℂ := fun t => Complex.exp (-2 * Real.pi * Complex.I * k * t / L)
    have he_d : ∀ t : ℝ, HasDerivAt e ((-2 * Real.pi * Complex.I * k / L) * e t) t := fun t => by
      have hi : HasDerivAt (fun s : ℝ => -2 * Real.pi * Complex.I * k * (s : ℂ) / L)
          (-2 * Real.pi * Complex.I * k / L) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp.const_mul (-2 * Real.pi * Complex.I * k)).div_const (L : ℂ)
      exact (Complex.hasDerivAt_exp _).comp t hi |>.congr_deriv (by ring)
    have hfeq : ∀ t : ℝ, (fourier (T := 0 + L - 0) (-k) (t : AddCircle (0 + L - 0))) = e t := fun t => by
      rw [fourier_coe_apply]; dsimp [e]; congr 1; simp only [zero_add, sub_zero]; push_cast; ring
    have he_per : e L = e 0 := by
      dsimp [e]; rw [mul_zero, zero_div, Complex.exp_zero]
      have : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (L : ℂ) / (L : ℂ) = (-k : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [Complex.ofReal_ne_zero.mpr hL.ne']; push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (u := e) (v := γ) (u' := fun t => (-2 * Real.pi * Complex.I * k / L) * e t) (v' := deriv γ)
      (a := 0) (b := L)
      (fun t _ => he_d t) (fun t _ => (hγ.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).div_const _))).intervalIntegrable _ _)
      (hγ'_cont.intervalIntegrable _ _)
    have hbdry : e L * γ L - e 0 * γ 0 = 0 := by rw [he_per, show γ L = γ 0 by simpa using hper 0, sub_self]
    rw [hbdry, zero_sub] at hibp
    have hpull : (∫ t in (0 : ℝ)..L, (-2 * Real.pi * Complex.I * k / L) * e t * γ t) =
        (-2 * Real.pi * Complex.I * k / L) * ∫ t in (0 : ℝ)..L, e t * γ t := by
      simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
    rw [Complex.real_smul, Complex.real_smul]
    have hstep1 : (∫ x in (0 : ℝ)..L, (fourier (T := 0 + L - 0) (-k)) (x : AddCircle (0 + L - 0)) * deriv γ x) =
        ∫ x in (0 : ℝ)..L, e x * deriv γ x :=
      intervalIntegral.integral_congr fun x _ => congr_arg (· * deriv γ x) (hfeq x)
    have hstep2 : (∫ x in (0 : ℝ)..L, (fourier (T := 0 + L - 0) (-k)) (x : AddCircle (0 + L - 0)) * γ x) =
        ∫ x in (0 : ℝ)..L, e x * γ x :=
      intervalIntegral.integral_congr fun x _ => congr_arg (· * γ x) (hfeq x)
    rw [hstep1, hstep2, hibp, hpull]; push_cast; ring
  -- Parseval inner product via `HilbertBasis.hasSum_inner_mul_inner`!
  have hinner_has := fourierBasis.hasSum_inner_mul_inner F_l2 G_l2
  have hterm : ∀ k : ℤ, ⟪F_l2, fourierBasis k⟫_ℂ * ⟪fourierBasis k, G_l2⟫_ℂ =
      (2 * Real.pi * Complex.I * k / L) * (‖fourierCoeff F_l2 k‖ ^ 2 : ℂ) := fun k => by
    have h1 : ⟪F_l2, fourierBasis k⟫_ℂ = starRingEnd ℂ (fourierCoeff F_l2 k) := by
      rw [← inner_conj_symm, ← fourierBasis.repr_apply_apply, fourierBasis_repr]
    have h2 : ⟪fourierBasis k, G_l2⟫_ℂ = fourierCoeff G_l2 k := by
      rw [← fourierBasis.repr_apply_apply, fourierBasis_repr]
    rw [h1, h2, hcoeff_rel k]
    calc starRingEnd ℂ (fourierCoeff F_l2 k) * ((2 * Real.pi * Complex.I * k / L) * fourierCoeff F_l2 k)
        = (2 * Real.pi * Complex.I * k / L) * (fourierCoeff F_l2 k * starRingEnd ℂ (fourierCoeff F_l2 k)) := by ring
      _ = (2 * Real.pi * Complex.I * k / L) * (‖fourierCoeff F_l2 k‖ ^ 2 : ℂ) := by
          rw [Complex.mul_conj']
  have him_has : HasSum (fun k : ℤ => (2 * Real.pi * k / L) * ‖fourierCoeff F_l2 k‖ ^ 2)
      (⟪F_l2, G_l2⟫_ℂ).im := by
    have h := Complex.imCLM.hasSum (hinner_has.congr_fun fun k => (hterm k).symm)
    refine h.congr_fun fun k => ?_
    symm
    change ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (L : ℂ)) * ((‖fourierCoeff F_l2 k‖ : ℂ) ^ 2)).im = _
    have hmul : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (L : ℂ)) * ((‖fourierCoeff F_l2 k‖ : ℂ) ^ 2) =
        (((2 * Real.pi * k / L) * ‖fourierCoeff F_l2 k‖ ^ 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.mul_I_im, Complex.ofReal_re]
  have hsq_has : HasSum (fun k : ℤ => ‖fourierCoeff G_l2 k‖ ^ 2)
      (∫ t : AddCircle L, ‖G_l2 t‖ ^ 2 ∂AddCircle.haarAddCircle) := hasSum_sq_fourierCoeff G_l2
  have hbd_has : HasSum (fun k : ℤ => (L / (2 * Real.pi)) * ‖fourierCoeff G_l2 k‖ ^ 2)
      ((L / (2 * Real.pi)) * ∫ t : AddCircle L, ‖G_l2 t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
    hsq_has.mul_left (L / (2 * Real.pi))
  have hle_pt : ∀ k : ℤ, |(2 * Real.pi * k / L) * ‖fourierCoeff F_l2 k‖ ^ 2| ≤
      (L / (2 * Real.pi)) * ‖fourierCoeff G_l2 k‖ ^ 2 := fun k => by
    rw [hcoeff_rel k, norm_mul, mul_pow]
    have hcn : ‖(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (L : ℂ))‖ = 2 * Real.pi * |(k : ℝ)| / L := by
      simp [abs_of_pos Real.pi_pos, abs_of_pos hL]
    rw [hcn, abs_mul, abs_of_nonneg (sq_nonneg ‖fourierCoeff F_l2 k‖)]
    have hk_le : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      have : |(k : ℤ)| ≤ k ^ 2 := by
        have := Int.natAbs_le_self_sq k; exact_mod_cast this
      exact_mod_cast this
    have hRHS_eq : (L / (2 * Real.pi)) * ((2 * Real.pi * |(k : ℝ)| / L) ^ 2 * ‖fourierCoeff F_l2 k‖ ^ 2) =
        (2 * Real.pi * (k : ℝ) ^ 2 / L) * ‖fourierCoeff F_l2 k‖ ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, sq_abs]
      field_simp [Real.pi_pos.ne', hL.ne']
    rw [hRHS_eq, abs_div, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos hL]
    gcongr
  have hsum_le : |(⟪F_l2, G_l2⟫_ℂ).im| ≤ (L / (2 * Real.pi)) * ∫ t : AddCircle L, ‖G_l2 t‖ ^ 2 ∂AddCircle.haarAddCircle := by
    have h1 := hasSum_le (fun k => le_trans (le_abs_self _) (hle_pt k)) him_has hbd_has
    have h2 := hasSum_le (fun k => le_trans (neg_le_abs _) (hle_pt k)) him_has.neg hbd_has
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hFG_eq : ⟪F_l2, G_l2⟫_ℂ = (L⁻¹ : ℝ) • ∫ t in (0 : ℝ)..L, starRingEnd ℂ (γ t) * deriv γ t := by
    rw [L2.inner_def]
    have h1 : ∫ t : AddCircle L, ⟪F_l2 t, G_l2 t⟫_ℂ ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle L, starRingEnd ℂ (AddCircle.liftIoc L 0 γ t) * AddCircle.liftIoc L 0 (deriv γ) t ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hF_mem.coeFn_toLp, hG_mem.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2, RCLike.inner_apply, mul_comm]
    rw [h1, AddCircle.integral_haarAddCircle]
    congr 1
    have hprod : (fun t : AddCircle L => starRingEnd ℂ (AddCircle.liftIoc L 0 γ t) * AddCircle.liftIoc L 0 (deriv γ) t) =
        AddCircle.liftIoc L 0 (fun t => starRingEnd ℂ (γ t) * deriv γ t) := by
      ext t; induction t using QuotientAddGroup.induction_on with | H x => rfl
    rw [hprod]
    simpa only [zero_add] using AddCircle.integral_liftIoc_eq_intervalIntegral (T := L) (t := (0 : ℝ))
      (f := fun t => starRingEnd ℂ (γ t) * deriv γ t)
  have hG_eq : ∫ t : AddCircle L, ‖G_l2 t‖ ^ 2 ∂AddCircle.haarAddCircle = L⁻¹ * ∫ t in (0 : ℝ)..L, ‖deriv γ t‖ ^ 2 := by
    have h1 : ∫ t : AddCircle L, ‖G_l2 t‖ ^ 2 ∂AddCircle.haarAddCircle =
        ∫ t : AddCircle L, ‖AddCircle.liftIoc L 0 (deriv γ) t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      refine integral_congr_ae ?_
      filter_upwards [hG_mem.coeFn_toLp] with t ht; rw [ht]
    rw [h1, AddCircle.integral_haarAddCircle, smul_eq_mul]
    congr 1
    have hsq : (fun t : AddCircle L => ‖AddCircle.liftIoc L 0 (deriv γ) t‖ ^ 2) =
        AddCircle.liftIoc L 0 (fun t => ‖deriv γ t‖ ^ 2) := by
      ext t; induction t using QuotientAddGroup.induction_on with | H x => rfl
    rw [hsq]
    simpa only [zero_add] using AddCircle.integral_liftIoc_eq_intervalIntegral (T := L) (t := (0 : ℝ))
      (f := fun t => ‖deriv γ t‖ ^ 2)
  rw [hFG_eq, hG_eq] at hsum_le
  have him_pull : ((L⁻¹ : ℝ) • ∫ t in (0 : ℝ)..L, starRingEnd ℂ (γ t) * deriv γ t).im =
      L⁻¹ * ∫ t in (0 : ℝ)..L, (starRingEnd ℂ (γ t) * deriv γ t).im := by
    rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    congr 1
    exact (Complex.imCLM.intervalIntegral_comp_comm
      ((Complex.continuous_conj.comp hγ.continuous).mul hγ'_cont |>.intervalIntegrable _ _)).symm
  rw [him_pull, abs_mul, abs_of_pos (inv_pos.mpr hL)] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 2 * Real.pi * L by positivity)
  have hLHS : 2 * Real.pi * L * (L⁻¹ * |∫ t in (0 : ℝ)..L, (starRingEnd ℂ (γ t) * deriv γ t).im|) =
      4 * Real.pi * |(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..L, (starRingEnd ℂ (γ t) * deriv γ t).im| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; field_simp [hL.ne']; ring
  have hRHS : 2 * Real.pi * L * (L / (2 * Real.pi) * (L⁻¹ * ∫ t in (0 : ℝ)..L, ‖deriv γ t‖ ^ 2)) =
      L * ∫ t in (0 : ℝ)..L, ‖deriv γ t‖ ^ 2 := by
    field_simp [Real.pi_pos.ne', hL.ne']
  linarith

end GeoSmoothTypeOne
