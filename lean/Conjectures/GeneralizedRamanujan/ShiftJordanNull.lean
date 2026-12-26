import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi

theorem Conjectures.GeneralizedRamanujan.ShiftJordanNull : (by
  classical
  exact ∀ (T : Module.End ℂ (ℕ → ℂ)), (∀ f n, T f n=f (n+1)) → ∀ (z : ℂ) (k : ℕ) (f : ℕ → ℂ), 1 ≤ ‖z‖ → ((T-z • 1)^k) f=0 → Filter.Tendsto f Filter.atTop (nhds 0) → f=0) := by
  intro T hT z k f hz hk hf
  induction k generalizing f with
  | zero => simpa using hk
  | succ k ih =>
    let g := (T - z • 1) f
    have hg (n : ℕ) : g n = f (n+1) - z * f n := by
      simp [g, hT]
    have he : ((T - z • 1)^k) g = 0 := by
      rw [pow_succ] at hk
      exact hk
    have hgl : Filter.Tendsto g Filter.atTop (nhds 0) := by
      rw [show g = (fun n => f (n+1) - z * f n) from funext hg]
      simpa only [mul_zero, sub_zero, Function.comp_def] using
        (hf.comp (Filter.tendsto_add_atTop_nat 1)).sub (hf.const_mul z)
    have hzero := ih g he hgl
    have mono : Monotone (fun i => ‖f i‖) := by
      refine monotone_nat_of_le_succ fun n => ?_
      have eq : f (n+1) = z*f n := sub_eq_zero.mp ((hg n).symm.trans
        (congrFun hzero n))
      rw [eq, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hz
    funext n
    apply norm_le_zero_iff.mp
    have hlim : Filter.Tendsto (fun i => ‖f i‖) Filter.atTop (nhds 0) := by
      simpa using hf.norm
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      ((Filter.eventually_ge_atTop n).mono fun i hi => mono hi)
