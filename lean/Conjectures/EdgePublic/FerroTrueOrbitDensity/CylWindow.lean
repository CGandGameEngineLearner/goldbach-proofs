import Conjectures.EdgePublic.FerroTrueOrbitDensity.Basic
import Conjectures.EdgePublic.FerroTrueOrbitDensity.CylPass

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

variable {Ω ι : Type} [MeasurableSpace Ω]

private def traceAlive {A : Type} (k : ℕ) (t : ι × Fin (k+1) → A) (i : ι) : Prop :=
  ∀ j : Fin (k+1), 0 < j.val → t (i,j) ≠ t (i,0)

private theorem traceAlive_eq {A : Type} (u : ι → A) (k : ℕ) (σ : Equiv.Perm A) :
    traceAlive k (orbitTrace u k σ) = fun i => Alive σ (u i) k := by
  funext i
  simp only [traceAlive, orbitTrace, Fin.val_zero, pow_zero, Equiv.Perm.one_apply, Alive]
  apply propext
  exact ⟨fun h j hj hjk => h ⟨j, Nat.lt_succ_of_le hjk⟩ hj,
    fun h j hj => h j.val hj (Nat.le_of_lt_succ j.isLt)⟩

private theorem traceAlive_mod [Fintype ι] (k : ℕ) (t : ι × Fin (k+1) → Z) :
    ∀ᶠ l : ℕ in atTop, traceAlive k (md l ∘ t) = traceAlive k t := by
  have hi : ∀ᶠ l : ℕ in atTop, ∀ i : ι, ∀ j : Fin (k+1),
      t (i,j) ≠ t (i,0) → md l (t (i,j)) ≠ md l (t (i,0)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : t (i,j) = t (i,0)
    · exact Eventually.of_forall fun _ he => (he h).elim
    filter_upwards [md_ne_eventually h] with l hl _
    exact hl
  filter_upwards [hi] with l hl
  funext i
  exact propext ⟨fun h j hj he => h j hj (congrArg (md l) he),
    fun h j hj => hl i j (h j hj)⟩

theorem measurable_alive_window {π : Ω → Equiv.Perm Z}
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) [Fintype ι]
    (u : ι → Z) (k : ℕ) (P : (ι → Prop) → Prop) :
    MeasurableSet {ω | P (fun i => Alive (π ω) (u i) k)} := by
  have he : {ω | P (fun i => Alive (π ω) (u i) k)} =
      ⋃ t : {t : ι × Fin (k+1) → Z // P (traceAlive k t)},
        {ω | orbitTrace u k (π ω) = t.val} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨⟨orbitTrace u k (π ω), ?_⟩, rfl⟩, ?_⟩
    · simpa only [traceAlive_eq] using h
    · rintro ⟨t, ht⟩
      simpa only [← ht, traceAlive_eq] using t.property
  rw [he]
  exact MeasurableSet.iUnion fun t => measurable_trace hm u k t.val

theorem tendsto_alive_window (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) {β : ℝ} (hb : 0 < β)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    [Fintype ι] (u : ι → Z) (k : ℕ) (P : (ι → Prop) → Prop) :
    Tendsto (fun l => av l β (fun σ =>
      if P (fun i => Alive σ (md l (u i)) k) then 1 else 0))
      atTop (nhds (μ {ω | P (fun i => Alive (π ω) (u i) k)}).toReal) := by
  have hp : ∀ t : ι × Fin (k+1) → Z, ∀ᶠ l : ℕ in atTop,
      P (traceAlive k (md l ∘ t)) ↔ P (traceAlive k t) := by
    intro t
    filter_upwards [traceAlive_mod k t] with l hl
    rw [hl]
  simpa only [traceAlive_eq, Function.comp_apply] using tendsto_orbit_event μ π hb hm hc u k
    (fun t => P (traceAlive k t)) (fun _ t => P (traceAlive k t)) hp

theorem tendsto_alive (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) {β : ℝ} (hb : 0 < β)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    (z : Z) (k : ℕ) :
    Tendsto (fun l => av l β (fun σ => if Alive σ (md l z) k then 1 else 0))
      atTop (nhds (μ {ω | Alive (π ω) z k}).toReal) :=
  tendsto_alive_window μ π hb hm hc (fun _ : Unit => z) k (fun v => v ())

end FTOD

end

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

variable {Ω ι : Type} [MeasurableSpace Ω]

private lemma cyl_av_eval {A : Type} [Fintype A] (l : ℕ) (β : ℝ)
    (f : Equiv.Perm (X l) → A) (g : A → ℝ) :
    av l β (fun σ => g (f σ)) =
      ∑ t, av l β (fun σ => if f σ = t then 1 else 0) * g t := by
  simp only [av_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single_of_mem (f σ) (Finset.mem_univ _)]
  · simp
  intro t _ h
  simp [Ne.symm h]

private lemma cyl_integral_eval {A : Type} [Fintype A] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → A) (g : A → ℝ) (hf : ∀ t, MeasurableSet {ω | f ω = t}) :
    (∫ ω, g (f ω) ∂μ) = ∑ t, (μ {ω | f ω = t}).toReal * g t := by
  let F (t : A) := {ω | f ω = t}.indicator (fun _ => g t)
  have hI : ∀ t, Integrable (F t) μ := fun t => (integrable_const _).indicator (hf t)
  have he : (fun ω => g (f ω)) = fun ω => ∑ t, F t ω := by
    funext ω
    rw [Finset.sum_eq_single_of_mem (f ω) (Finset.mem_univ _)]
    · exact (Set.indicator_of_mem (show ω ∈ {η | f η = f ω} from rfl) (fun _ => g (f ω))).symm
    intro t _ h
    exact Set.indicator_of_notMem (show ω ∉ {η | f η = t} from Ne.symm h) (fun _ => g t)
  rw [he, integral_finsetSum _ (fun t _ => hI t)]
  refine Finset.sum_congr rfl fun t _ => ?_
  exact integral_indicator_const (g t) (hf t)

private lemma cyl_expect {A : Type} [Fintype A] (μ : Measure Ω) [IsFiniteMeasure μ]
    (β : ℝ) (f : Ω → A) (h : ∀ l, Equiv.Perm (X l) → A)
    (hf : ∀ t, MeasurableSet {ω | f ω = t})
    (hc : ∀ t, Tendsto (fun l => av l β (fun σ => if h l σ = t then 1 else 0))
      atTop (nhds (μ {ω | f ω = t}).toReal)) (g : A → ℝ) :
    Tendsto (fun l => av l β (fun σ => g (h l σ))) atTop (nhds (∫ ω, g (f ω) ∂μ)) := by
  rw [cyl_integral_eval μ f g hf]
  simp only [cyl_av_eval _ _ (h _) g]
  exact tendsto_finsetSum _ fun t _ => (hc t).mul_const _

theorem tendsto_alive_expect (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) {β : ℝ} (hb : 0 < β)
    (hm : ∀ x y, MeasurableSet {ω | π ω x = y}) (hc : Cyl μ π β)
    [Fintype ι] (u : ι → Z) (k : ℕ) (g : (ι → Prop) → ℝ) :
    Tendsto (fun l => av l β (fun σ => g (fun i => Alive σ (md l (u i)) k)))
      atTop (nhds (∫ ω, g (fun i => Alive (π ω) (u i) k) ∂μ)) := by
  exact cyl_expect μ β (fun ω i => Alive (π ω) (u i) k)
    (fun l σ i => Alive σ (md l (u i)) k)
    (fun t => measurable_alive_window hm u k (fun v => v = t))
    (fun t => tendsto_alive_window μ π hb hm hc u k (fun v => v = t)) g

end FTOD

end

noncomputable section

namespace FTOD

open Filter MeasureTheory
open scoped Classical

variable {Ω : Type} [MeasurableSpace Ω]

/-- A volume exponent dominates a geometric series. -/
private theorem volume_tail (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) {a : ℝ} (ha : 0 < a)
    (h : ∀ᶠ R : ℕ in atTop, (μ (E R)).toReal ≤ Real.exp (-a * ((R:ℝ)+1)^3)) :
    ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop, ω ∉ E R := by
  have hsum : Summable fun R => (μ (E R)).toReal := by
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (Real.exp_pos (-a)).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))) ?_
    filter_upwards [h] with R hR
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ← Real.exp_nat_mul, mul_comm]
    refine hR.trans (Real.exp_le_exp.mpr ?_)
    refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr ha.le)
    have h₁ : (1 : ℝ) ≤ (R:ℝ) + 1 := by simp
    exact le_trans (by simp : (R:ℝ) ≤ (R:ℝ) + 1) (le_self_pow₀ h₁ (by decide))
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum
  simp only [ENNReal.ofReal_toReal (measure_ne_top μ _)] at he
  apply ae_eventually_notMem
  rw [← he]
  exact ENNReal.ofReal_ne_top

theorem avg_esc_le_avg_alive (σ : Equiv.Perm Z) (k R : ℕ) (z : Z) :
    avg (fun x => if Esc σ x then 1 else 0) R z ≤
    avg (fun x => if Alive σ x k then 1 else 0) R z := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  by_cases h : Esc σ (z + Cub R x)
  · have ha : Alive σ (z + Cub R x) k := fun j hj _ => h j hj
    simp [h, ha]
  simp only [ite_eq_right h]
  split <;> norm_num

/-- The finite-step cutoff and exponential rate may both depend on the tolerance.
The first Borel-Cantelli lemma even holds for outer measures. -/
theorem esc_ae_upper (μ : Measure Ω) [IsProbabilityMeasure μ]
    (π : Ω → Equiv.Perm Z) {m : ℝ}
    (_hm : ∀ x y, MeasurableSet {ω | π ω x = y})
    (ht : ∀ ε : ℝ, 0 < ε → ∃ (k : ℕ) (a : ℝ), 0 < a ∧
      ∀ᶠ R : ℕ in atTop, (μ {ω | 2*m+ε <
        avg (fun z => if Alive (π ω) z k then 1 else 0) R 0}).toReal ≤
          Real.exp (-a * ((R:ℝ)+1)^3)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℕ in atTop,
      avg (fun z => if Esc (π ω) z then 1 else 0) R 0 ≤ 2*m+ε := by
  have step (ε : ℝ) (hε : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ R : ℕ in atTop,
      avg (fun z => if Esc (π ω) z then 1 else 0) R 0 ≤ 2*m+ε := by
    obtain ⟨k,a,ha,he⟩ := ht ε hε
    let E := fun R => {ω | 2*m+ε < avg (fun z => if Alive (π ω) z k then 1 else 0) R 0}
    filter_upwards [volume_tail μ E ha he] with ω hω
    filter_upwards [hω] with R hR
    exact (avg_esc_le_avg_alive (π ω) k R 0).trans (le_of_not_gt hR)
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∀ᶠ R : ℕ in atTop,
      avg (fun z => if Esc (π ω) z then 1 else 0) R 0 ≤ 2*m+1/((n:ℝ)+1) :=
    ae_all_iff.mpr fun n => step (1/((n:ℝ)+1)) (by positivity)
  filter_upwards [hall] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω n] with R hR
  exact hR.trans (add_le_add_right hn.le _)

end FTOD

end
