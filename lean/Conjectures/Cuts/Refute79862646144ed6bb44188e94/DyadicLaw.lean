import Conjectures.Cuts.Refute79862646144ed6bb44188e94.Modulus

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Peres.Dyadic

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ}

lemma ae_regular (hX : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, regular (fun t => X t ω) := by
  refine ae_all_iff.mpr fun M => ?_
  let B (n k : ℕ) :=
    {ω | rate ^ n ≤ dist (X (grid n k) ω) (X (grid n (k+1)) ω)}
  let E (n : ℕ) := ⋃ k ∈ Finset.range (M * 2 ^ n), B n k
  have h (n : ℕ) : P.real (E n) ≤ (M * fourth) * ratio ^ n := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range (M * 2 ^ n), fourth * ratio ^ n / 2 ^ n :=
        Finset.sum_le_sum fun k _ => small_tail hX n (grid_dist n k).le
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        field_simp
  filter_upwards [ae_few E (M * fourth) h] with ω hω
  filter_upwards [hω] with n hn
  intro k hk
  exact le_of_not_ge fun hg =>
    hn (Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hk,hg⟩)

theorem ae_at (hX : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (snap n t) ω) atTop (𝓝 (X t ω)) := by
  let E (n : ℕ) := {ω | rate ^ n ≤ dist (X (snap n t) ω) (X t ω)}
  have h (n : ℕ) : P.real (E n) ≤ fourth * ratio ^ n := by
    refine (small_tail hX n (snap_dist n t)).trans ?_
    have hr : 0 ≤ ratio := by norm_num [ratio, rate]
    exact div_le_self (mul_nonneg fourth_nonneg (pow_nonneg hr _)) (one_le_pow₀ (by norm_num))
  filter_upwards [ae_few E fourth h] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hr := tendsto_pow_atTop_nhds_zero_of_lt_one rate_pos.le rate_lt
  filter_upwards [hω,hr.eventually (gt_mem_nhds hε)] with n hn hrn
  exact lt_trans (lt_of_not_ge hn) hrn

theorem modification (hX : IsPreBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ t, X t =ᵐ[P] Y t) ∧ ∀ ω, Continuous (fun t => Y t ω) := by
  classical
  obtain ⟨A,hA,mA,nA⟩ := exists_measurable_superset_of_null (ae_iff.mp (ae_regular hX))
  have hreg (ω : Ω) (h : ω ∉ A) : regular (fun t => X t ω) :=
    Classical.byContradiction fun hn => h (hA hn)
  let Y (t : ℝ≥0) (ω : Ω) := if ω ∈ A then 0 else limit (fun s => X s ω) t
  refine ⟨Y,?_,?_,?_⟩
  · intro t
    let F (n : ℕ) (ω : Ω) := if ω ∈ A then (0:ℝ) else X (snap n t) ω
    have hmF (n : ℕ) : Measurable (F n) := Measurable.ite mA measurable_const (hm _)
    refine measurable_of_tendsto_metrizable' atTop hmF (tendsto_pi_nhds.mpr fun ω => ?_)
    by_cases h : ω ∈ A
    · simp only [F,Y,ite_eq_left h]
      exact tendsto_const_nhds
    simp only [F,Y,ite_eq_right h]
    exact converges (hreg ω h) t
  · intro t
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp nA,ae_at hX t] with ω hn ht
    simp only [Y,ite_eq_right hn]
    exact tendsto_nhds_unique ht (converges (hreg ω hn) t)
  · intro ω
    by_cases h : ω ∈ A
    · simp only [Y,ite_eq_left h]
      exact continuous_const
    simp only [Y,ite_eq_right h]
    exact continuous_limit (hreg ω h)

end Peres.Dyadic
end
