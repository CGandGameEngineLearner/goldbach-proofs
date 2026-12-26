import Mathlib

theorem Conjectures.GeneralizedRamanujan.ConeModeDecay : (by
  classical
  exact ∀ (d : ℕ) (T : Fin d → Module.End ℂ ((Fin d → ℕ) → ℂ)), (∀ i f x, T i f x=f (x+Pi.single i 1)) → ∀ (i : Fin d) (f : (Fin d → ℕ) → ℂ) (z : ℂ) (k : ℕ), ((T i-z • 1)^k) f=0 → 1 ≤ ‖z‖ → (∀ x : (Fin d → ℕ), Filter.Tendsto (fun n : ℕ => f (x+Pi.single i n)) Filter.atTop (nhds 0)) → f=0) := by
  classical
  intro d T hT i f z k
  revert f z
  induction k with
  | zero =>
      intro f z hpow hz hdec
      simpa using hpow
  | succ k ih =>
      intro f z hpow hz hdec
      let D : Module.End ℂ ((Fin d → ℕ) → ℂ) := T i - z • 1
      let e : Fin d → ℕ := Pi.single i 1
      have hD (x : (Fin d → ℕ) → ℂ) (y : Fin d → ℕ) : D x y = x (y + e) - z * x y := by
        simp [D, e, hT i]
      have hpowD : (D ^ (k + 1)) f = 0 := by
        change ((T i - z • 1) ^ (k + 1)) f = 0 at hpow
        exact hpow
      have hdecD : ∀ y : Fin d → ℕ,
          Filter.Tendsto (fun n : ℕ => (D f) (y + Pi.single i n)) Filter.atTop (nhds 0) := by
        intro y
        have h1 : Filter.Tendsto (fun n : ℕ => f ((y + e) + Pi.single i n)) Filter.atTop (nhds 0) :=
          hdec (y + e)
        have h2 : Filter.Tendsto (fun n : ℕ => z * f (y + Pi.single i n)) Filter.atTop (nhds (z * 0)) :=
          (hdec y).const_mul z
        have hsub := h1.sub h2
        have hfun : (fun n : ℕ => f ((y + e) + Pi.single i n) - z * f (y + Pi.single i n)) =
            (fun n : ℕ => (D f) (y + Pi.single i n)) := by
          funext n
          rw [hD]
          simp [e, add_assoc, add_comm, add_left_comm]
        rw [hfun] at hsub
        simpa using hsub
      have hpow' : (D ^ k) (D f) = 0 := by
        rw [pow_succ] at hpowD
        exact hpowD
      have hDf0 : D f = 0 := ih (D f) z hpow' hz hdecD
      have hstep : ∀ y : Fin d → ℕ, f (y + e) = z * f y := by
        intro y
        have hn := congrFun hDf0 y
        rw [hD] at hn
        exact sub_eq_zero.mp hn
      have hsingle (n : ℕ) : Pi.single i (n + 1) = Pi.single i n + e := by
        ext j
        by_cases hji : j = i <;> simp [e, Pi.single_apply, hji]
      have hray : ∀ n : ℕ, ∀ y : Fin d → ℕ, f (y + Pi.single i n) = z ^ n * f y := by
        intro n
        induction n with
        | zero =>
            intro y
            simp
        | succ n hn =>
            intro y
            rw [hsingle n, ← add_assoc]
            have h1 : f (y + Pi.single i n + e) = z * f (y + Pi.single i n) :=
              hstep (y + Pi.single i n)
            rw [h1, hn y, pow_succ']
            ring
      funext y
      by_contra hy
      have hnormlim : Filter.Tendsto (fun n : ℕ => ‖f (y + Pi.single i n)‖) Filter.atTop (nhds 0) := by
        simpa using (hdec y).norm
      have hbound : ∀ n : ℕ, ‖f y‖ ≤ ‖f (y + Pi.single i n)‖ := by
        intro n
        rw [hray n y, norm_mul, norm_pow]
        have hp : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz
        calc
          ‖f y‖ = 1 * ‖f y‖ := by ring
          _ ≤ ‖z‖ ^ n * ‖f y‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      have hle : ‖f y‖ ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hnormlim
        (Filter.Eventually.of_forall hbound)
      have hpos : 0 < ‖f y‖ := norm_pos_iff.mpr hy
      linarith
