import Mathlib

namespace F8Direct.EM10
open Set Filter
open scoped Topology
noncomputable section

theorem shifted_power_hasDerivAt {x a : ℝ} (hxa : 0 < x+a) (c : ℂ) :
    HasDerivAt (fun u : ℝ => ((u+a : ℝ) : ℂ)^c)
      (c*((x+a : ℝ) : ℂ)^(c-1)) x := by
  have hc : HasDerivAt (fun z : ℂ => z^c)
      (c*((x+a : ℝ) : ℂ)^(c-1)) ((x+a : ℝ) : ℂ) :=
    (Complex.hasStrictDerivAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr hxa)).hasDerivAt
  have hr : HasDerivAt (fun u : ℝ => (u : ℂ)^c)
      (c*((x+a : ℝ) : ℂ)^(c-1)) (x+a) := hc.comp_ofReal
  have h := hr.scomp x ((hasDerivAt_id x).add_const a)
  rw [one_smul] at h
  exact h

def powerDerivative (s : ℂ) (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (-1 : ℂ)^n * (ascPochhammer ℂ n).eval s * ((x+a : ℝ) : ℂ)^(-s-n)

theorem powerDerivative_zero (s : ℂ) (a x : ℝ) :
    powerDerivative s a 0 x = ((x+a : ℝ) : ℂ)^(-s) := by
  simp [powerDerivative]

theorem powerDerivative_hasDerivAt (s : ℂ) (a : ℝ) (n : ℕ) {x : ℝ}
    (hxa : 0 < x+a) :
    HasDerivAt (powerDerivative s a n) (powerDerivative s a (n+1) x) x := by
  have hd := (shifted_power_hasDerivAt hxa (-s-n)).const_mul
    ((-1 : ℂ)^n * (ascPochhammer ℂ n).eval s)
  have he : powerDerivative s a (n+1) x =
      ((-1 : ℂ)^n * (ascPochhammer ℂ n).eval s) *
        ((-s-n)*((x+a : ℝ) : ℂ)^(-s-n-1)) := by
    unfold powerDerivative
    rw [ascPochhammer_succ_eval, pow_succ, Nat.cast_add, Nat.cast_one]
    rw [show -s-((n : ℂ)+1) = -s-n-1 by ring]
    ring
  rw [he]
  exact hd

theorem iteratedDeriv_power_component (s : ℂ) (a : ℝ) (p : ℂ →L[ℝ] ℝ)
    (n : ℕ) {x : ℝ} (hxa : 0 < x+a) :
    iteratedDeriv n (fun u : ℝ => p (((u+a : ℝ) : ℂ)^(-s))) x =
      p (powerDerivative s a n x) := by
  induction n generalizing x with
  | zero => simp [powerDerivative]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (fun u : ℝ => p (((u+a : ℝ) : ℂ)^(-s))) =ᶠ[𝓝 x]
        fun u => p (powerDerivative s a n u) := by
      filter_upwards [show {u : ℝ | 0 < u+a} ∈ 𝓝 x from
        (isOpen_lt continuous_const (continuous_id.add_const a)).mem_nhds hxa] with u hu
      exact ih hu
    rw [he.deriv_eq]
    exact (p.hasFDerivAt.comp_hasDerivAt x (powerDerivative_hasDerivAt s a n hxa)).deriv

theorem power_component_hasDerivAt (s : ℂ) (a : ℝ) (p : ℂ →L[ℝ] ℝ)
    (n : ℕ) {x : ℝ} (hxa : 0 < x+a) :
    HasDerivAt (iteratedDeriv n (fun u : ℝ => p (((u+a : ℝ) : ℂ)^(-s))))
      (iteratedDeriv (n+1) (fun u : ℝ => p (((u+a : ℝ) : ℂ)^(-s))) x) x := by
  rw [iteratedDeriv_power_component s a p (n+1) hxa]
  apply (p.hasFDerivAt.comp_hasDerivAt x
    (powerDerivative_hasDerivAt s a n hxa)).congr_of_eventuallyEq
  filter_upwards [show {u : ℝ | 0 < u+a} ∈ 𝓝 x from
    (isOpen_lt continuous_const (continuous_id.add_const a)).mem_nhds hxa] with u hu
  exact iteratedDeriv_power_component s a p n hu

theorem power_component_continuousOn (s : ℂ) (a : ℝ) (p : ℂ →L[ℝ] ℝ)
    (n : ℕ) : ContinuousOn
      (iteratedDeriv n (fun u : ℝ => p (((u+a : ℝ) : ℂ)^(-s)))) {x | 0 < x+a} := by
  intro x hx
  exact (power_component_hasDerivAt s a p n hx).continuousAt.continuousWithinAt

end
end F8Direct.EM10
