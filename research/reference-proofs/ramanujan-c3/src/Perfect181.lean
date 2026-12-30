import Root181
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open BoundedContinuousFunction
variable {Y K : Type} [TopologicalSpace Y] [NormedField K]
variable (p : ℕ) [Fact p.Prime] [CharP K p]

variable [IsAlgClosed K] (S : Subring (Y →ᵇ K))

theorem root_close {f g : Y →ᵇ K} {ε : ℝ} (hε : 0 < ε) (h : dist f g < ε^p) :
    dist (rootFunction p f) (rootFunction p g) ≤ ε := by
  rw [dist_eq_norm] at h ⊢
  apply (BoundedContinuousFunction.norm_le hε.le).mpr
  intro y
  rw [sub_apply,← dist_eq_norm]
  apply (pow_le_pow_iff_left₀ dist_nonneg hε.le (Fact.out : p.Prime).ne_zero).mp
  change dist (root p (f y)) (root p (g y)) ^ p ≤ _
  rw [root_dist,dist_eq_norm,← sub_apply]
  exact (norm_coe_le_norm _ y).trans h.le

theorem root_mem (f : Y →ᵇ K) (hf : f ∈ perfectClosure p S) :
    rootFunction p f ∈ perfectClosure p S := by
  let U := (⨆ n, rootsAt p S n : Subring (Y →ᵇ K))
  change f ∈ closure (U : Set (Y →ᵇ K)) at hf
  change rootFunction p f ∈ closure (U : Set (Y →ᵇ K))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hf ((ε/2)^p) (by positivity)
  refine ⟨rootFunction p g,?_,(root_close p (half_pos hε) h).trans_lt (half_lt_self hε)⟩
  obtain ⟨n,hn⟩ := (Subring.mem_iSup_of_directed (roots_mono p S).directed_le).mp hg
  apply (le_iSup (rootsAt p S) (n+1))
  change rootFunction p g ^ p ^ (n+1) ∈ S
  rw [pow_succ',pow_mul,rootFunction_pow]
  exact hn
#print axioms root_mem
