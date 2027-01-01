import PackRegular138
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels
attribute [local instance] analytic analytic_group analytic_t2
open ModelSpace
variable {R : ℝ} (x : packed B R)

theorem op_exp (n : ℕ) (N : (End ℂ (Fin m → ℂ))) (t : ℂ) :
    op m (truncated n N t) = ∑ i ∈ Finset.range n, (t^i / (i.factorial : ℂ)) • (op m N)^i := by
  simp_rw [← map_pow]
  change LinearMap.toContinuousLinearMap (truncated n N t) = _
  rw [truncated,map_sum]
  simp only [map_smul]
  rfl

theorem op_inj (m : ℕ) : Function.Injective (op m) :=
  LinearMap.toContinuousLinearMap.injective

theorem pack_nil : x.val.2.toLinearMap ^ (m+2) = 0 := by
  have e : x.val.2 ^ (m+2) = 0 := by
    refine extend_eq x (continuous_snd.pow (m+2)) continuous_const ?_
    intro k
    change (op m k.N) ^ (m+2) = 0
    rw [← map_pow,degree_nil]
    rfl
  apply op_inj m
  rw [map_pow]
  exact e

theorem pack_exp (t : ℂ) :
    (x.val.1 (upper t)).val = truncated (m+2) x.val.2.toLinearMap t := by
  apply op_inj m
  rw [op_exp]
  have hc : Continuous (fun p : Pack m => op m (p.1 (upper t)).val) :=
    Units.continuous_val.comp ((embedding m).continuous.comp (eval_cont m (upper t)))
  have hd : Continuous (fun p : Pack m =>
      ∑ i ∈ Finset.range (m+2), (t^i / (i.factorial : ℂ)) • p.2^i) :=
    continuous_finsetSum _ fun i _ => (continuous_const (y := (t^i / (i.factorial : ℂ)))).smul (continuous_snd.pow i)
  refine extend_eq x hc hd ?_
  intro k
  change op m (k.f (upper t)).val = _
  rw [fixed_exp,op_exp]
  rfl

#print axioms pack_exp
#print axioms pack_nil
