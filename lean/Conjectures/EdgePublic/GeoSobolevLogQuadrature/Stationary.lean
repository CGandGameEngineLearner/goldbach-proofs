import Conjectures.EdgePublic.GeoSobolevLogQuadrature.ChartEnergy

noncomputable section
namespace GSQ
open Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {R : ℝ}

def drift (R : ℝ) (v : ℂ → ℂ) (p : ℂ) : ℝ :=
  ⟪p, v p⟫ / (4 * R^2 + ‖p‖^2)

def stress (v : ℂ → ℂ) (p q : ℂ) : ℝ :=
  ⟪p - q, v p - v q⟫ / ‖p - q‖^2

def flow (v : ℂ → ℂ) (t : ℝ) (p : ℂ) : ℂ := p + t • v p

lemma flow_zero (v : ℂ → ℂ) (p : ℂ) : flow v 0 p = p := by simp [flow]

lemma flow_deriv (v : ℂ → ℂ) (p : ℂ) :
    HasDerivAt (fun t => flow v t p) (v p) 0 := by
  simpa only [one_smul, flow] using (((hasDerivAt_id' (0 : ℝ)).smul_const (v p)).const_add p)

lemma flow_free (v : ℂ → ℂ) {x : Fin n → ℂ} (hx : Function.Injective x) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Function.Injective (flow v t ∘ x) := by
  have h : ∀ i j, ∀ᶠ t in 𝓝 (0 : ℝ), flow v t (x i) = flow v t (x j) → i = j := by
    intro i j
    by_cases e : i = j
    · exact Eventually.of_forall fun _ _ => e
    have ht := ((flow_deriv v (x i)).continuousAt.ne_iff_eventually_ne
      (flow_deriv v (x j)).continuousAt).mp (by simpa only [flow_zero] using hx.ne e)
    exact ht.mono fun _ h' eq => (h' eq).elim
  simp only [← eventually_all] at h
  exact h.mono fun _ he _ _ => he _ _

lemma flow_log (v : ℂ → ℂ) (p q : ℂ) :
    HasDerivAt (fun t => Real.log ‖flow v t p - flow v t q‖) (stress v p q) 0 := by
  by_cases e : p = q
  · subst q
    simp [stress,hasDerivAt_const]
  have hne : ‖flow v 0 p - flow v 0 q‖ ^ 2 ≠ 0 := by
    rw [flow_zero, flow_zero]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr e))
  have h := ((((flow_deriv v p).sub (flow_deriv v q)).norm_sq).log hne).div_const 2
  simp only [flow_zero, Real.log_pow, Nat.cast_ofNat, Pi.sub_apply] at h
  convert h using 1
  · ext t
    ring
  · unfold stress
    ring

lemma flow_log_b (hR : 0 < R) (v : ℂ → ℂ) (p : ℂ) :
    HasDerivAt (fun t => Real.log (b R (flow v t p))) (drift R v p) 0 := by
  have h := ((((flow_deriv v p).norm_sq.div_const (4*R^2)).const_add 1).log
    (by dsimp; positivity)).div_const 2
  simp only [flow_zero] at h
  convert h using 1
  · ext t
    rw [← b_sq, Real.log_pow, Nat.cast_ofNat]
    ring
  · have hD : 0 < 4*R^2 + ‖p‖^2 := by positivity
    unfold drift
    field_simp


lemma flow_score (hR : 0 < R) (v : ℂ → ℂ) (x : Fin n → ℂ) :
    HasDerivAt (fun t => score R (flow v t ∘ x))
      ((∑ i, ∑ j, stress v (x i) (x j)) -
        2 * ((n:ℝ) - 1) * ∑ i, drift R v (x i)) 0 := by
  have h1 : HasDerivAt
      (fun t => ∑ i, ∑ j, Real.log ‖flow v t (x i) - flow v t (x j)‖)
      (∑ i, ∑ j, stress v (x i) (x j)) 0 := by
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      flow_log v (x i) (x j)
  have h2 : HasDerivAt (fun t => ∑ i, Real.log (b R (flow v t (x i))))
      (∑ i, drift R v (x i)) 0 :=
    HasDerivAt.fun_sum fun i _ => flow_log_b hR v (x i)
  exact h1.sub (h2.const_mul _)

theorem stationary (hR : 0 < R) {x : Fin n → ℂ} (hx : maximal R x) (v : ℂ → ℂ) :
    (∑ i, ∑ j, stress v (x i) (x j)) =
      2 * ((n:ℝ) - 1) * ∑ i, drift R v (x i) := by
  have hm : IsLocalMax (fun t => score R (flow v t ∘ x)) 0 := by
    filter_upwards [flow_free v hx.1] with t ht
    rw [show flow v 0 ∘ x = x by ext i; simp [flow]]
    exact hx.2 _ ht
  have h := hm.deriv_eq_zero
  rw [(flow_score hR v x).deriv] at h
  exact sub_eq_zero.mp h

end GSQ
