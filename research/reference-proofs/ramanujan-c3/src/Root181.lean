import Powers181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable [IsAlgClosed K]
def root (x : K) : K :=
  (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos).choose

omit [CharP K p] in
theorem root_pow (x : K) : root p x ^ p = x :=
  (IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos).choose_spec

theorem root_dist (x y : K) : dist (root p x) (root p y) ^ p = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← norm_pow,sub_pow_expChar,root_pow,root_pow]

theorem root_cont : Continuous (root p : K → K) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε^p,pow_pos hε _,fun y h => ?_⟩
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le (Fact.out : p.Prime).ne_zero).mp
    (by rw [root_dist]; exact h)

def rootFunction (f : Y →ᵇ K) : Y →ᵇ K :=
  ofNormedAddCommGroup (fun y => root p (f y)) ((root_cont p).comp f.continuous)
    (max 1 ‖f‖) (by
      intro y
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) (zero_le_one.trans (le_max_left _ _))
        (Fact.out : p.Prime).ne_zero).mp
      rw [← norm_pow,root_pow]
      exact (norm_coe_le_norm f y).trans ((le_max_right _ _).trans
        (le_self_pow₀ (le_max_left _ _) (Fact.out : p.Prime).ne_zero)))

theorem rootFunction_pow (f : Y →ᵇ K) : rootFunction p f ^ p = f := by
  ext y
  rw [pow_apply]
  exact root_pow p (f y)
#print axioms rootFunction_pow
