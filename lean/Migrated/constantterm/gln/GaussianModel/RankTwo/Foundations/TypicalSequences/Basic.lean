-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.RankTwo.Foundations.TypicalSequences.Defs

namespace RankTwoForms
open GaussianFoundations Filter MeasureTheory Topology
open scoped ENNReal

theorem eventually_forall_pos {α : Type*} {F : Filter α} [CountableInterFilter F] {p : ℝ → α → Prop} (h : ∀ ε > 0, ∀ᶠ x in F, p ε x)
    (mono : ∀ ε δ x, 0 < ε → ε ≤ δ → p ε x → p δ x) : ∀ᶠ x in F, ∀ ε > 0, p ε x := by
  filter_upwards [eventually_countable_forall.2 fun n : ℕ => h (1 / (n + 1)) (by positivity)] with x h ε e
  obtain ⟨n, k⟩ := exists_nat_one_div_lt e
  exact mono _ _ _ (by positivity) k.le (h n)

theorem tendsto_zero_iff_le {I : Type*} {l : Filter I} {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : Tendsto f l (𝓝 0) ↔ ∀ ε > 0, ∀ᶠ i in l, f i ≤ ε := by
  simp [Metric.nhds_basis_closedBall.tendsto_right_iff, abs_of_nonneg (h _)]

variable {I C α : Type*} {P : I → Type*} [∀ i, MeasurableSpace (P i)] {l : Filter I} {𝒰 : Ultrafilter I} {μ : ∀ i, Measure (P i)}
  {q : (∀ i, P i) → Prop} {p : ∀ i, P i → Prop} {c : ℝ}

theorem typical_of_tendsto (h : Tendsto (fun i => μ i {z | ¬p i z}) l (𝓝 0)) : ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) :=
  fun _ e => ⟨_, h.eventually_le_const e, by simp⟩

theorem typical_of_ae (h : ∀ᶠ i in l, ∀ᵐ z ∂μ i, p i z) : ∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) :=
  typical_of_tendsto (EventuallyEq.tendsto h)

instance [Unbounded l] : CountableInterFilter (typical l μ) where
  countable_sInter_mem S c h ε e := by
    rcases S.eq_empty_or_nonempty with rfl | n
    · exact ⟨fun _ => ∅, by simp⟩
    obtain ⟨s, rfl⟩ := c.exists_eq_range n
    obtain ⟨δ, d, sum⟩ := ENNReal.exists_pos_sum_of_countable' e.ne' ℕ
    choose B b h using fun n => h _ ⟨n, rfl⟩ _ (d n)
    obtain ⟨k, t, b⟩ := exists_slow b
    refine ⟨fun i => ⋃ n ∈ Finset.Iic (k i), B n i, b.mono fun i b => ?_, ?_⟩
    · exact (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun n m => b n (by simpa using m)).trans ((ENNReal.sum_le_tsum _).trans sum.le))
    · rintro x m _ ⟨n, rfl⟩
      refine h n x ?_
      filter_upwards [m, t.eventually_ge_atTop n] with i m k b using m (Set.mem_biUnion (Finset.mem_Iic.2 k) b)

variable [∀ i, IsProbabilityMeasure (μ i)]

theorem typical_iff_real : (∀ᶠ x in typical l μ, q x) ↔
    ∀ ε > (0 : ℝ), ∃ B : ∀ i, Set (P i), (∀ᶠ i in l, (μ i).real (B i) ≤ ε) ∧ ∀ x, (∀ᶠ i in l, x i ∉ B i) → q x := by
  refine ⟨fun h ε e => (h _ (ENNReal.ofReal_pos.2 e)).imp fun _ h => ⟨h.1.mono fun _ => ENNReal.toReal_le_of_le_ofReal e.le, h.2⟩, fun h ε e => ?_⟩
  obtain ⟨r, n, a, b⟩ := ENNReal.lt_iff_exists_real_btwn.1 e
  exact (h r (ENNReal.ofReal_pos.1 a)).imp fun _ h =>
    ⟨h.1.mono fun _ h => ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) n).2 h).trans b.le, h.2⟩

theorem typical_of_small (h : ∀ ε > (0 : ℝ), ∃ p : ∀ i, P i → Prop, (∀ᶠ i in l, (μ i).real {z | ¬p i z} ≤ ε) ∧
    ∀ᶠ x in typical l μ, (∀ᶠ i in l, p i (x i)) → q x) : ∀ᶠ x in typical l μ, q x := by
  refine typical_iff_real.2 fun ε e => ?_
  obtain ⟨p, a, h⟩ := h _ (half_pos e)
  obtain ⟨B, b, h⟩ := typical_iff_real.1 h _ (half_pos e)
  refine ⟨fun i => {z | ¬p i z} ∪ B i, ?_, fun x m => h x (m.mono fun _ n b => n (.inr b)) (m.mono fun _ n => not_not.1 fun b => n (.inl b))⟩
  filter_upwards [a, b] with i a b using (measureReal_union_le _ _).trans (by linarith)

theorem frequently_typical (pos : 0 < c) (h : ∀ᶠ i in l, c ≤ (μ i).real {z | p i z}) : ∃ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i) := fun k => by
  obtain ⟨B, b, k⟩ := typical_iff_real.1 k _ (half_pos pos)
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x, h⟩ := skolem.1 <| (b.and h).mono fun i ⟨b, h⟩ =>
    Set.not_subset.1 fun le => (half_lt_self pos).not_ge (h.trans ((measureReal_mono le).trans b))
  exact k x (h.mono fun _ => And.right) (h.mono fun _ => And.left)

instance : (typical l μ).NeBot :=
  (frequently_true_iff_neBot _).1 ((frequently_typical (p := fun _ _ => True) one_pos (by simp)).mono fun _ _ => trivial)

theorem typical_eventually_iff : (∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ¬p i z} ≤ ε := by
  refine ⟨fun h ε e => ?_, fun h => typical_of_small fun ε e => ⟨p, h ε e, by simp⟩⟩
  obtain ⟨B, b, h⟩ := typical_iff_real.1 h (min ε (1 / 2)) (by positivity)
  have _ i := nonempty_of_isProbabilityMeasure (μ i)
  obtain ⟨x, k⟩ := (skolem (P := fun i z => z ∉ B i ∧ (p i z → {z | ¬p i z} ⊆ B i))).1 <| b.mono fun i b => by
    by_cases s : {z | ¬p i z} ⊆ B i
    · exact ((Set.ne_univ_iff_exists_notMem (B i)).1 fun e => by norm_num [e] at b).imp fun _ n => ⟨n, fun _ => s⟩
    · exact (Set.not_subset.1 s).imp fun _ h => ⟨h.2, fun k => (h.1 k).elim⟩
  filter_upwards [h x (k.mono fun _ => And.left), k, b] with i h k b using (measureReal_mono (k.2 h)).trans (b.trans (min_le_left ..))

theorem typical_iff_tendsto_real : (∀ᶠ x in typical l μ, ∀ᶠ i in l, p i (x i)) ↔ Tendsto (fun i => (μ i).real {z | ¬p i z}) l (𝓝 0) :=
  typical_eventually_iff.trans (tendsto_zero_iff_le fun _ => measureReal_nonneg).symm

section Limits
variable [Unbounded l]

theorem typical_forall_pos_iff {p : ℝ → ∀ i, P i → Prop} (mono : ∀ ε δ i z, 0 < ε → ε ≤ δ → p ε i z → p δ i z) :
    (∀ᶠ x in typical l μ, ∀ ε > 0, ∀ᶠ i in l, p ε i (x i)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ¬p ε i z} ≤ ε := by
  refine ⟨fun h ε e => typical_eventually_iff.1 (h.mono fun _ h => h ε e) ε e, fun h => ?_⟩
  refine eventually_forall_pos (fun ε e => typical_eventually_iff.2 fun δ d => ?_) fun ε δ x a b h => h.mono fun _ => mono _ _ _ _ a b
  filter_upwards [h _ (lt_min e d)] with i h
  exact le_trans (measureReal_mono fun z => mt (mono _ _ i z (lt_min e d) (min_le_left ..))) (h.trans (min_le_right ..))

theorem typical_tendsto_nhds_iff [PseudoMetricSpace α] {f : ∀ i, P i → α} {a : α} :
    (∀ᶠ x in typical l μ, Tendsto (fun i => f i (x i)) l (𝓝 a)) ↔ ∀ ε > 0, ∀ᶠ i in l, (μ i).real {z | ε < dist (f i z) a} ≤ ε := by
  simpa [Metric.nhds_basis_closedBall.tendsto_right_iff] using
    typical_forall_pos_iff (l := l) (μ := μ) (p := fun ε i z => dist (f i z) a ≤ ε) fun _ _ _ _ _ a b => b.trans a

end Limits

variable [Unbounded (𝒰 : Filter I)]

variable [Unbounded l]

end RankTwoForms
