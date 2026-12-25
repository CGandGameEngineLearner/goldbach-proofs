import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Mesh

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Peres.Dyadic

def regular (f : ℝ≥0 → ℝ) := ∀ M, ∀ᶠ n in atTop, control f M n

def limit (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n => f (snap n t))

variable {f : ℝ≥0 → ℝ}

lemma shifted {M N : ℕ} {t : ℝ≥0} (ht : (t : ℝ) < M)
    (hh : ∀ n, N ≤ n → control f M n) (i : ℕ) :
    dist (f (snap (i + N) t)) (f (snap (i + 1 + N) t)) ≤ rate ^ N * rate ^ i := by
  rw [show i + 1 + N = i + N + 1 by omega, ← pow_add, Nat.add_comm N i]
  exact parent (hh _ (by omega)) ht

theorem converges (hf : regular f) (t : ℝ≥0) :
    Tendsto (fun n => f (snap n t)) atTop (𝓝 (limit f t)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (t:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf M)
  have hc : CauchySeq (fun i => f (snap (i+N) t)) :=
    cauchySeq_of_le_geometric rate (rate ^ N) rate_lt (shifted hM hN)
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨x,(tendsto_add_atTop_iff_nat N).mp hx⟩

lemma error_at (hf : regular f) {M n : ℕ} {t : ℝ≥0}
    (ht : (t : ℝ) < M) (hn : ∀ m, n ≤ m → control f M m) :
    dist (f (snap n t)) (limit f t) ≤ rate ^ n / (1 - rate) := by
  have htend : Tendsto (fun i => f (snap (i+n) t)) atTop (𝓝 (limit f t)) :=
    (tendsto_add_atTop_iff_nat n).mpr (converges hf t)
  simpa only [Nat.zero_add, pow_zero, mul_one] using
    dist_le_of_le_geometric_of_tendsto rate (rate ^ n) rate_lt (shifted ht hn) htend 0

theorem continuous_limit (hf : regular f) : Continuous (limit f) := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨M,hM⟩ := exists_nat_gt (t:ℝ)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hf M)
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop N).and
    (hr.eventually (gt_mem_nhds (show 0 < ε / 21 by positivity)))).exists
  refine ⟨min (step n) ((M:ℝ) - t), lt_min (step_pos _) (by linarith), ?_⟩
  intro u hu
  rw [lt_min_iff] at hu
  have hu' : (u:ℝ) < M := by
    have hh := hu.2
    rw [NNReal.dist_eq] at hh
    linarith [le_abs_self ((u:ℝ) - t)]
  have he := error_at hf hu' (fun m hm => hN m (hn.trans hm))
  have he' := error_at hf hM (fun m hm => hN m (hn.trans hm))
  have hc := near (hN n hn) hu' hM hu.1
  rw [dist_comm] at he
  calc
    _ ≤ dist (limit f u) (f (snap n u)) + dist (f (snap n u)) (limit f t) :=
      dist_triangle _ _ _
    _ ≤ dist (limit f u) (f (snap n u)) + (dist (f (snap n u)) (f (snap n t)) + dist (f (snap n t)) (limit f t)) := by
      exact add_le_add_right (dist_triangle _ _ _) _
    _ < ε := by
      have heq (x : ℝ) : x / (1 - rate) = 10 * x := by unfold rate; ring
      rw [heq] at he he'
      linarith only [he,he',hc,hsmall]

end Peres.Dyadic
end
