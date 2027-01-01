import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.AdjMass

noncomputable section
namespace HC10.Adj
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel MeasureTheory ProbabilityTheory Filter Topology Finset Air495
open scoped Classical ENNReal
variable {b : ℕ} {m : ℕ → ℕ} {a : Fin b → ℝ}

lemma shrink {u : ∀ l, Fin (m l) → ℝ}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ i, u l i < ε) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ l j, u l j ≤ δ l := by
  let A := fun l => insert (0:ℝ) (Set.range (u l))
  have ha (l : ℕ) : BddAbove (A l) := ((Set.finite_range (u l)).insert 0).bddAbove
  refine ⟨fun l => sSup (A l), ?_, fun l j =>
    le_csSup (ha l) (Set.mem_insert_of_mem _ (Set.mem_range_self j))⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs (ε/2) (half_pos hε)] with l hl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_csSup (ha l) (Set.mem_insert ..))]
  refine lt_of_le_of_lt (csSup_le ⟨0,Set.mem_insert ..⟩ ?_) (half_lt_self hε)
  rintro x (rfl|⟨j,rfl⟩)
  · exact (half_pos hε).le
  · exact (hl j).le

lemma weigh {k : ℕ} (u : Fin k → ℝ) (c : Fin k → Fin b) (D : ℝ) (t : Fin b → ℝ) :
    (∑ j, t (c j) / D * u j) =
      ∑ i, t i * ((∑ j, if c j = i then u j else 0) / D) := by
  simp only [Finset.sum_div, Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_div,zero_div,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  ring

lemma fractions {u : ∀ l, Fin (m l) → ℝ} {D : ℕ → ℝ} (c : ∀ l, Fin (m l) → Fin b)
    (hp : ∀ l, 0 < D l) (hu : ∀ l j, 0 ≤ u l j)
    (hs : ∀ l, ∑ j, u l j = D l)
    (hf : ∀ i, Tendsto (fun l => (∑ j, if c l j = i then u l j else 0)/D l)
      atTop (𝓝 (a i))) :
    (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 := by
  constructor
  · intro i
    apply ge_of_tendsto (hf i)
    exact Eventually.of_forall fun l =>
      div_nonneg (sum_nonneg fun j _ => by split <;> simp [hu]) (hp l).le
  · have ht := tendsto_finsetSum univ (fun i _ => hf i)
    refine tendsto_nhds_unique ht ?_
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun l => ?_)
    have h := weigh (u l) (c l) (D l) (fun _ => 1)
    simp only [one_mul,← mul_sum,hs l,div_mul_cancel₀ _ (hp l).ne'] at h
    exact h

lemma avg (d : ℕ) (hd : 3 ≤ d) {β : ℝ} (hb : 0 < β)
    (q : ∀ l, E d l × ℝ → Fin (m l)) (c : ∀ l, Fin (m l) → Fin b)
    (hq : ∀ l, Measurable (q l)) (t : Fin b → ℝ)
    (hf : ∀ i, Tendsto (fun l => (∑ j, if c l j = i then
        mass (Air495.mark d l β) (vol d l β) (q l) j else 0)/vol d l β)
      atTop (𝓝 (a i))) :
    Tendsto (fun l => ∫ z, t (c l (q l z)) ∂Air495.mark d l β)
      atTop (𝓝 (∑ i, t i * a i)) := by
  refine (tendsto_finsetSum univ (fun i _ => (hf i).const_mul (t i))).congr'
    (Eventually.of_forall fun l => ?_)
  let _ := markProb d l hd hb
  have h := combine (Air495.mark d l β) (vol d l β) (q l) (markVolPos d l hd hb) (hq l)
    (fun j => t (c l j)) (Bd.const 1)
  simp only [integral_const,probReal_univ,one_smul,mul_one] at h
  exact (weigh _ (c l) _ t).symm.trans h

end HC10.Adj
end
