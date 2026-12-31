-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Flag.Tails
import GaussianModel.MaassForms.Variety.Hull.CoveringsInclusions
import GaussianModel.MaassForms.Variety.Hull.Mixture
import GaussianModel.MaassForms.Variety.Axiomatic.Counting.RandomVariables

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology Set Hulls
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X Y K : Sys Ω} {N A C : Ω.Sub Unit} {Λ : ℝ}

open Classical in
@[irreducible] def law (k : SubField Ω) (X : Sys Ω) : Measure ℝ :=
  if h : ∃ μ, IsMult μ ∧ ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ then h.choose else 0

instance : IsMult (law k X) := by unfold law; split_ifs with h; exacts [h.choose_spec.1, inferInstance]

def mean (k : SubField Ω) (X : Sys Ω) (f : ℝ → ℝ) : ℝ := (∫ x, f x ∂law k X) / X.rank

def prob (k : SubField Ω) (X : Sys Ω) (s : Set ℝ) : ℝ := (law k X).real s / X.rank

theorem law_eq {μ : Measure ℝ} [IsMult μ] (h : ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ) : law k X = μ := by
  have e : ∃ μ, IsMult μ ∧ ∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂μ = X.raw k Λ := ⟨μ, ‹_›, h⟩
  refine ext_of_min _ _ fun Λ l => ?_
  rw [law, dite_eq_left e, h Λ (by positivity), e.choose_spec.2 Λ (by positivity)]

variable [Complete Ω]

theorem tendsto_minimiser (n : k N) (l : 0 < Λ) (A : Ω.Sub Unit) : Tendsto (minimiser k · N A) (𝓝[<] Λ) (𝓝 (minimiser k Λ N A)) := by
  let Y := ⨅ t : Ioo 0 Λ, minimiser k t N A
  have m := Ioo_mem_nhdsLT l
  have t : Tendsto (minimiser k · N A) (𝓝[<] Λ) (𝓝 Y) := tendsto_iInf_of_eventually
    (fun t => mem_of_superset (Ioo_mem_nhdsLT t.2.2) fun _ h => minimiser_mono n n t.2.1.le h.1.le le_rfl le_rfl)
    (mem_of_superset m fun t h => iInf_le (fun t : Ioo 0 Λ => minimiser k t N A) ⟨t, h⟩)
  have c : Continuous fun p : ℝ × Ω.Sub Unit => exc N p.2 + p.1 * exc p.2 A := by fun_prop
  have y : IsMinimiser k Λ N A Y := isMinimiser_of_le n l.le (k.iInf_mem fun t => (isMinimiser n t.2.1.le A).mem)
    (le_of_tendsto t (mem_of_superset m fun t h => (isMinimiser n h.1.le A).le))
    (le_of_tendsto ((c.tendsto (Λ, Y)).comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds t))
      (mem_of_superset m fun t h => (isMinimiser n h.1.le A).eq.ge.trans (unnormalisedHull_mono h.1.le h.2.le le_rfl le_rfl)))
  rwa [← y.le_minimiser.antisymm (le_iInf fun t => minimiser_mono n n t.2.1.le t.2.2.le le_rfl le_rfl)]

theorem law_spec (n : k N) (A : Ω.Sub Unit) : (∀ Λ, 0 ≤ Λ → ∫ x, min x Λ ∂law k (sys N A) = rawHull k Λ N A) ∧
    ∀ Λ, 0 ≤ Λ → (law k (sys N A)).real (Ici Λ) = exc (minimiser k Λ N A) A := by
  let f (t : ℝ) := exc (minimiser k (max t 0) N A) A
  have e {t} (l : 0 ≤ t) : f t = exc (minimiser k t N A) A := by simp [f, l]
  have low {t} (l : t ≤ 1) : f t = exc N A := by simp only [f]; rw [minimiser_of_le_one n (by simp) (by simpa)]
  have bot : Tendsto f atBot (𝓝 (exc N A)) := tendsto_const_nhds.congr' ((eventually_le_atBot 1).mono fun _ l => (low l).symm)
  obtain ⟨μ, _, h⟩ := GaussianFoundations.Flag.exists_tail (F := f) (fun a b l => excess_mono₃ (minimiser_mono n n (by simp) (by gcongr) le_rfl le_rfl) le_rfl)
    (fun t => by
      obtain l | l := le_or_gt t 0
      · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s (h : s ≤ t) => (low (by linarith)).trans (low (by linarith)).symm)
      refine continuousWithinAt_Iio_iff_Iic.1 ?_
      rw [ContinuousWithinAt, e l.le]
      exact (((by fun_prop : Continuous (exc · A)).tendsto _).comp (tendsto_minimiser n l A)).congr'
        (mem_of_superset (Ioo_mem_nhdsLT l) fun s h => (e h.1.le).symm))
    (squeeze_zero' (.of_forall fun _ => exc_nonneg ..) ((eventually_gt_atTop 0).mono fun t l => (le_div_iff₀' l).2
      (e l.le ▸ (isMinimiser n l.le A).mul_share_le.trans (unnormalisedHull_le_rk l.le))) (tendsto_const_nhds.div_atTop tendsto_id)) bot
  have mass : μ.real univ = exc N A := tendsto_nhds_unique
    (((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_Ici_atBot μ)).congr h) bot
  have one : ∀ᵐ x ∂μ, 1 ≤ x := (measureReal_eq_zero_iff (s := (Ici 1)ᶜ)).1 (by rw [measureReal_compl measurableSet_Ici, mass, h, low le_rfl, sub_self])
  have i {Λ : ℝ} (l : 0 ≤ Λ) : Integrable (fun x => min x Λ) μ := .of_bound (by fun_prop) Λ (one.mono fun x h => by rw [Real.norm_eq_abs]; grind)
  have g {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : ∫ x, min x b ∂μ ≤ ∫ x, min x a ∂μ + f a * (b - a) := by
    have j := (integrable_const (μ := μ) (b - a)).indicator (measurableSet_Ici (a := a))
    rw [← h, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici, ← integral_add (i p) j]
    exact integral_mono (i q) ((i p).add j) fun x => by simp only [indicator, mem_Ici]; grind
  have g' {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) : rawHull k b N A ≤ rawHull k a N A + (b - a) * f a := e p ▸ (isMinimiser n p A).tangent q
  have hull (Λ) (l : 0 ≤ Λ) : ∫ x, min x Λ ∂μ = rawHull k Λ N A := by
    have z : ∫ x, min x 0 ∂μ = 0 := integral_eq_zero_of_ae (one.mono fun x h => min_eq_right (by positivity))
    have a := HarderNarasimhanLattice.le_of_increments (f := fun t => ∫ x, min x t ∂μ - rawHull k t N A) (m := fun t => -f t) l
      fun a b p q _ => by linarith [g p (p.trans q), g' (p.trans q) p]
    have b := HarderNarasimhanLattice.le_of_increments (f := fun t => rawHull k t N A - ∫ x, min x t ∂μ) (m := fun t => -f t) l
      fun a b p q _ => by linarith [g' p (p.trans q), g (p.trans q) p]
    linarith [unnormalisedHull_zero (A := A) n]
  have : IsMult μ := by
    refine { one_le := one, integrable := ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (one.mono fun _ => zero_le_one.trans)).2 ?_⟩ }
    refine (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun (n : ℕ) x => ENNReal.ofReal (min x n)) (by fun_prop)
      (.of_forall fun x a b l => by dsimp only; gcongr) (.of_forall fun x => tendsto_const_nhds.congr'
        ((tendsto_natCast_atTop_atTop.eventually_ge_atTop x).mono fun n h => by simp only [min_eq_left h]))) fun m => ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := rk N))
    rw [← ofReal_integral_eq_lintegral_ofReal (i m.cast_nonneg) (one.mono fun x h => by dsimp; positivity), hull _ m.cast_nonneg]
    exact ENNReal.ofReal_le_ofReal (unnormalisedHull_le_rk m.cast_nonneg)
  rw [law_eq (μ := μ) (by simpa using hull)]
  exact ⟨hull, fun _ l => (h _).trans (e l)⟩

theorem integral_min_law (x : k X.source) (l : 0 ≤ Λ) : ∫ x, min x Λ ∂law k X = X.raw k Λ := by
  simpa [Sys.raw] using (law_spec x X.kernel).1 Λ l

theorem law_univ (x : k X.source) : (law k X).real univ = X.rank := by
  simpa [integral_min_of_le_one, Sys.raw, unnormalisedHull_of_le_one x, Sys.rank] using integral_min_law x zero_le_one

def Above (k : SubField Ω) (Λ : ℝ) (X : Sys Ω) : Prop := ∀ᵐ x ∂law k X, Λ ≤ x

theorem above_iff (x : k X.source) (l : 0 ≤ Λ) : Above k Λ X ↔ Λ * X.rank ≤ X.raw k Λ := by
  rw [(Sys.raw_le_mul_rank x l).ge_iff_eq, ← integral_min_law x l, ← law_univ x, mul_comm, ← smul_eq_mul, ← integral_const,
    integral_eq_iff_of_ae_le (by fun_prop) (by fun_prop) (.of_forall fun _ => min_le_right ..)]
  simp [Above, EventuallyEq]

theorem Above.le_minimiser (h : Above k Λ (sys C A)) (c : k C) (n : k N) (le : C ≤ N) (l : 0 ≤ Λ) : C ≤ minimiser k Λ N A :=
  le_sup_left.trans ((isMinimiser n l A).sup (isMinimiser_self c l (by simpa using (above_iff (by simpa) l).1 h)) le_rfl le le_rfl).le_minimiser

theorem Above.mul (h : Above k Λ X) (r : k.Rich) (x : k X.source) (y : k Y.source) (l : 0 ≤ Λ) : Above k Λ (X * Y) := by
  rw [above_iff (Sys.source_mem_mul x y) l, Sys.rank_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right ((above_iff x l).1 h) Y.rank_nonneg).trans (Sys.unnormalizedHull_le_mul r x y l)

end
end Maass.Varieties.Printed.Counting
