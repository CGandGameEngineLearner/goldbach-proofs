import Mathlib
import Conjectures.EdgePublic.TothConditionalHistoryPath
section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
namespace TimedClock
abbrev S := ℕ × (ℕ → ℝ)
def U (β : ℝ) : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioc 0 β)
def law (β : ℝ) : Measure S :=
  (poissonMeasure β.toNNReal).prod (Measure.infinitePi (fun _ : ℕ => U β))
def count (s : S) (a b : ℝ) := ((Finset.range s.1).filter (fun j => a < s.2 j ∧ s.2 j ≤ b)).card
def mass (t : ℝ) (k : ℕ) := Real.exp (-t) * t ^ k / (Nat.factorial k : ℝ)

theorem uProb (β : ℝ) (hβ : 0 < β) : IsProbabilityMeasure (U β) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hβ).ne'
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
theorem lProb (β : ℝ) (hβ : 0 < β) : IsProbabilityMeasure (law β) := by
  let : IsProbabilityMeasure (U β) := uProb β hβ
  unfold law
  infer_instance

theorem encMeas (a b : ℝ) : Measurable (fun s => count s a b) := by
  apply measurable_from_prod_countable_right
  intro n
  simp only [count, Finset.card_filter]
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  exact Measurable.ite ((measurable_pi_apply i) measurableSet_Ioc) measurable_const measurable_const

theorem encInjMeas : MeasurableSet {s : S | Function.Injective s.2} := by
  change MeasurableSet {s : S | ∀ i j : ℕ, s.2 i = s.2 j → i = j}
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun i => ?_)
  rw [Set.ofPred_forall]
  refine MeasurableSet.iInter (fun j => ?_)
  refine MeasurableSet.imp (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_snd)
    ((measurable_pi_apply j).comp measurable_snd)) ?_
  exact measurableSet_eq_fun measurable_const measurable_const

theorem encInjAE (β : ℝ) (hβ : 0 < β) : ∀ᵐ s ∂law β, Function.Injective s.2 := by
  let : IsProbabilityMeasure (U β) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite
      (by rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_ne_zero_iff.mpr hβ)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hd : ∀ᵐ z ∂(U β).prod (U β), z.1 ≠ z.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).mpr
      (Filter.Eventually.of_forall (fun x => ?_))
    have ac : U β ≪ (volume : Measure ℝ) := ProbabilityTheory.cond_absolutelyContinuous
    apply ac.ae_le
    change ∀ᵐ y ∂(volume : Measure ℝ), x ≠ y
    rw [ae_iff]
    simp
  unfold law
  refine (Measure.ae_prod_iff_ae_ae encInjMeas).mpr (Filter.Eventually.of_forall (fun _ => ?_))
  change ∀ᵐ f ∂Measure.infinitePi (fun _ : ℕ => U β), ∀ i j, f i = f j → i = j
  refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  have h : ∀ᵐ z ∂(Measure.infinitePi (fun _ : ℕ => U β)).map (fun f => (f i, f j)), z.1 ≠ z.2 := by
    rw [Measure.infinitePi_map_eval_prod hij]
    exact hd
  filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable h]
    with _ hf using fun heq => (hf heq).elim

def encBells (β : ℝ) (s : S) : Finset ℝ :=
  if Function.Injective s.2 then
    ((Finset.range s.1).image s.2).filter (fun u => 0 < u ∧ u ≤ β)
  else ∅

theorem encCard (β a b : ℝ) (s : S) :
    ((encBells β s).filter (fun u => a < u ∧ u ≤ b)).card =
      if Function.Injective s.2 then count s (max 0 a) (min β b) else 0 := by
  by_cases h : Function.Injective s.2
  · rw [encBells, ite_eq_left h, ite_eq_left h, Finset.filter_filter, Finset.filter_image,
      Finset.card_image_of_injective _ h]
    unfold count
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro j _
    rw [max_lt_iff, le_min_iff]
    exact and_and_and_comm
  · simp [encBells, h]

theorem encBellsMeas (β a b : ℝ) :
    Measurable (fun s => ((encBells β s).filter (fun u => a < u ∧ u ≤ b)).card) := by
  simp only [encCard]
  exact Measurable.ite encInjMeas (encMeas _ _) measurable_const

theorem encode (β : ℝ) (hβ : 0 < β) (hp : IsProbabilityMeasure (law β)) :
    ∃ (μ : Measure (ℕ → ℝ)), IsProbabilityMeasure μ ∧
    ∃ bells : (ℕ → ℝ) → Finset ℝ,
    (∀ ω, ∀ u ∈ bells ω, 0 < u ∧ u ≤ β) ∧
    (∀ a b : ℝ, Measurable (fun ω => ((bells ω).filter (fun u => a < u ∧ u ≤ b)).card)) ∧
    ∀ (ι : Type) [Fintype ι] (a b : ι → ℝ) (k : ι → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
    μ {ω | ∀ i, ((bells ω).filter (fun u => a i < u ∧ u ≤ b i)).card = k i} =
    law β {s | ∀ i, count s (a i) (b i) = k i} := by
  have hs : ¬Countable S := by
    intro h
    exact not_countable (α := ℝ) (Function.Surjective.countable (f := fun s : S => s.2 0)
      (fun x => ⟨(0, fun _ => x), rfl⟩))
  have hw : ¬Countable (ℕ → ℝ) := by
    intro h
    exact not_countable (α := ℝ) (Function.Surjective.countable (f := fun w : ℕ → ℝ => w 0)
      (fun x => ⟨fun _ => x, rfl⟩))
  let e := PolishSpace.measurableEquivOfNotCountable hs hw
  refine ⟨(law β).map e, (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr hp,
    fun w => encBells β (e.symm w), ?_, ?_, ?_⟩
  · intro w u hu
    dsimp only [encBells] at hu
    split at hu
    · exact (Finset.mem_filter.mp hu).2
    · exact (Finset.notMem_empty u hu).elim
  · intro a b
    exact (encBellsMeas β a b).comp e.symm.measurable
  · intro ι _ a b k ha
    rw [e.map_apply]
    apply measure_congr
    filter_upwards [encInjAE β hβ] with s hs'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, e.symm_apply_apply, encCard, ite_eq_left hs']
    exact forall_congr' fun i => by rw [max_eq_right (ha i).1, min_eq_right (ha i).2.2]

theorem pgfInterval {β a b : ℝ} (hβ : 0 < β) (ha : 0 ≤ a ∧ a < b ∧ b ≤ β) :
    (U β).real (Ioc a b) = β⁻¹ * (b - a) := by
  have hs : Ioc a b ⊆ Ioc 0 β := Ioc_subset_Ioc ha.1 ha.2.2
  rw [measureReal_def, U, cond_apply measurableSet_Ioc, inter_eq_right.mpr hs,
    Real.volume_Ioc, Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hβ.le, ENNReal.toReal_ofReal (sub_nonneg.mpr ha.2.1.le)]

theorem pgfPow (β : ℝ) (hβ : 0 < β) (z : ℂ) :
    (∫ n : ℕ, z ^ n ∂poissonMeasure β.toNNReal) =
      Complex.exp (-(β : ℂ) + β * z) := by
  rw [integral_poissonMeasure, Complex.exp_add]
  have hs := (NormedSpace.expSeries_div_hasSum_exp ((β : ℂ) * z)).mul_left
    (Complex.exp (-(β : ℂ)))
  rw [← Complex.exp_eq_exp_ℂ] at hs
  rw [← hs.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Real.coe_toNNReal β hβ.le, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_natCast, mul_pow]
  ring

theorem pgfProduct (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℂ)
    (hf : Measurable f) (n : ℕ) :
    (∫ x : ℕ → ℝ, ∏ j ∈ Finset.range n, f (x j)
      ∂Measure.infinitePi (fun _ : ℕ => μ)) = (∫ y, f y ∂μ) ^ n := by
  have hi : iIndepFun (fun j (x : ℕ → ℝ) => f (x j))
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ => ℝ) (𝓧 := fun _ => ℂ)
      (X := fun _ => f) (P := fun _ => μ) (fun _ => hf)
  have hp := hi.precomp (Fin.val_injective (n := n))
  have he (j : ℕ) :
      (∫ x : ℕ → ℝ, f (x j) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ y, f y ∂μ := by
    rw [← integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  have hr (x : ℕ → ℝ) := (Fin.prod_univ_eq_prod_range (fun j => f (x j)) n).symm
  simp_rw [hr]
  rw [hp.integral_fun_prod_eq_prod_integral
    (fun i => (hf.comp (measurable_pi_apply i.val)).aestronglyMeasurable)]
  simp_rw [he]
  simp

def pgfOne {ι : Type} [Fintype ι] (a b t : ι → ℝ) (x : ℝ) : ℂ :=
  ∏ i, if a i < x ∧ x ≤ b i then Complex.exp ((t i : ℂ) * Complex.I) else 1

theorem pgfMeas {ι : Type} [Fintype ι] (a b t : ι → ℝ) : Measurable (pgfOne a b t) := by
  unfold pgfOne
  refine Finset.measurable_fun_prod _ (fun i _ => ?_)
  exact Measurable.ite (p := fun x => a i < x ∧ x ≤ b i) measurableSet_Ioc
    measurable_const measurable_const

theorem pgfNorm {ι : Type} [Fintype ι] (a b t : ι → ℝ) (x : ℝ) :
    ‖pgfOne a b t x‖ = 1 := by
  rw [pgfOne, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact norm_one

theorem pgfExpand {ι : Type} [Fintype ι] (a b t : ι → ℝ)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) (x : ℝ) :
    pgfOne a b t x = 1 + ∑ i, (Ioc (a i) (b i)).indicator
      (fun _ => Complex.exp ((t i : ℂ) * Complex.I) - 1) x := by
  unfold pgfOne
  by_cases hx : ∃ i, a i < x ∧ x ≤ b i
  · obtain ⟨i, hi⟩ := hx
    have hn : ∀ j, j ≠ i → ¬ (a j < x ∧ x ≤ b j) := by
      intro j hji hj
      rcases hd j i hji with h | h
      · exact (not_lt_of_ge (hj.2.trans h)) hi.1
      · exact (not_lt_of_ge (hi.2.trans h)) hj.1
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => ite_eq_right (hn j hj)),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => Set.indicator_of_notMem (hn j hj) _),
        ite_eq_left hi, Set.indicator_of_mem hi]
    ring
  · push Not at hx
    have hn (i : ι) : ¬ (a i < x ∧ x ≤ b i) := fun h => (hx i h.1).not_ge h.2
    rw [Finset.prod_eq_one (fun i _ => ite_eq_right (hn i)),
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _), add_zero]

theorem pgfCounts {ι : Type} [Fintype ι] (a b t : ι → ℝ) (s : S) :
    (∏ i, Complex.exp ((count s (a i) (b i) : ℂ) * (t i : ℂ) * Complex.I)) =
      ∏ j ∈ Finset.range s.1, pgfOne a b t (s.2 j) := by
  rw [show (∏ j ∈ Finset.range s.1, pgfOne a b t (s.2 j)) =
      ∏ i, ∏ j ∈ Finset.range s.1, if a i < s.2 j ∧ s.2 j ≤ b i
        then Complex.exp ((t i : ℂ) * Complex.I) else 1 from Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.exp_nat_mul, ← Finset.prod_filter, Finset.prod_const]
  rfl

theorem pgfMean {β : ℝ} (hβ : 0 < β) {ι : Type} [Fintype ι]
    (a b t : ι → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    (∫ x, pgfOne a b t x ∂U β) =
      1 + (β : ℂ)⁻¹ * ∑ i, ((b i : ℂ) - a i) * (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
  let _ : IsProbabilityMeasure (U β) := uProb β hβ
  let g := fun i => (Ioc (a i) (b i)).indicator
    (fun _ => Complex.exp ((t i : ℂ) * Complex.I) - 1)
  have hg (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) (U β) :=
    (integrable_const _).indicator measurableSet_Ioc
  simp_rw [pgfExpand a b t hd]
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ hg),
    integral_finsetSum Finset.univ hg, integral_const, probReal_univ, one_smul,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [g]
  rw [integral_indicator_const _ measurableSet_Ioc, pgfInterval hβ (ha i), Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub, mul_assoc]

theorem pgfMix {β : ℝ} (hβ : 0 < β) (f : ℝ → ℂ) (hf : Measurable f)
    (hn : ∀ y, ‖f y‖ = 1) :
    (∫ s, ∏ j ∈ Finset.range s.1, f (s.2 j) ∂law β) =
      Complex.exp (-(β : ℂ) + β * ∫ y, f y ∂U β) := by
  let _ : IsProbabilityMeasure (U β) := uProb β hβ
  have hm : Measurable fun s : S => ∏ j ∈ Finset.range s.1, f (s.2 j) := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_prod (Finset.range n) (fun j _ => hf.comp (measurable_pi_apply j))
  have hi : Integrable (fun s : S => ∏ j ∈ Finset.range s.1, f (s.2 j)) (law β) := by
    unfold law
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by simp [norm_prod, hn]
  unfold law at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [pgfProduct (U β) f hf]
  exact pgfPow β hβ _
theorem evalCF (β : ℝ) (hβ : 0 < β) (ι : Type) [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β)
    (hd : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i) (t : ι → ℝ) :
    (∫ s, ∏ i, Complex.exp ((count s (a i) (b i) : ℂ) * (t i : ℂ) * Complex.I) ∂law β) =
    ∏ i, Complex.exp (((b i : ℂ) - a i) * (Complex.exp ((t i : ℂ) * Complex.I) - 1)) := by
  simp_rw [pgfCounts a b t]
  rw [pgfMix hβ _ (pgfMeas a b t) (pgfNorm a b t), pgfMean hβ a b t ha hd, ← Complex.exp_sum]
  have hb : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  rw [mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hb, one_mul, ← add_assoc, neg_add_cancel,
    zero_add]


theorem viaCF (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ι : Type) [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (N : ι → Ω → ℕ) (hm : ∀ i, Measurable (N i))
    (cf : ∀ t : ι → ℝ, (∫ s, ∏ i, Complex.exp ((N i s : ℂ) * (t i : ℂ) * Complex.I) ∂μ) =
        ∏ i, Complex.exp ((w i : ℂ) * (Complex.exp ((t i : ℂ) * Complex.I) - 1)))
    (k : ι → ℕ) :
    (μ {s | ∀ i, N i s = k i}).toReal = ∏ i, mass (w i) (k i) := by
  let X : Ω → ι → ℝ := fun s i => N i s
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have hX : Measurable X := Measurable.of_eval fun i => hcast.comp (hm i)
  let ν : ι → Measure ℝ := fun i =>
    (poissonMeasure (w i).toNNReal).map (Nat.cast : ℕ → ℝ)
  have hlin (ℓ : StrongDual ℝ ℝ) (x : ℝ) : ℓ x = x * ℓ 1 := by
    simpa only [smul_eq_mul, mul_one] using map_smul ℓ x (1 : ℝ)
  have hdual (i : ι) (ℓ : StrongDual ℝ ℝ) :
      charFunDual (ν i) ℓ =
        Complex.exp ((w i : ℂ) * (Complex.exp ((ℓ 1 : ℂ) * Complex.I) - 1)) := by
    have h : charFunDual (ν i) ℓ = charFun (ν i) (ℓ 1) := by
      rw [charFunDual_apply, charFun_apply]
      congr 1
      funext x
      rw [hlin ℓ x, Real.inner_apply]
    rw [h]
    simpa only [ν, Real.coe_toNNReal _ (hw i).le] using
      charFun_map_cast_poissonMeasure (w i).toNNReal (ℓ 1)
  have hμ : μ.map X = Measure.pi ν := by
    apply (charFunDual_eq_pi_iff (E := fun _ : ι => ℝ)).mp
    intro L
    let ℓ : ι → StrongDual ℝ ℝ := fun i =>
      L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i)
    rw [charFunDual_apply, integral_map hX.aemeasurable (by fun_prop)]
    refine Eq.trans ?_ ((cf (fun i => ℓ i 1)).trans ?_)
    · congr 1
      funext s
      rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : ι => ℝ) L (X s), Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      change Complex.exp ((ℓ i (X s i) : ℂ) * Complex.I) = _
      rw [hlin _ (X s i), Complex.ofReal_mul]
      simp only [X, Complex.ofReal_natCast]
    · exact Finset.prod_congr rfl fun i _ => (hdual i (ℓ i)).symm
  have hevent : {s | ∀ i, N i s = k i} = X ⁻¹' {fun i => (k i : ℝ)} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, funext_iff, X,
      Nat.cast_inj]
  rw [hevent, ← Measure.map_apply hX (measurableSet_singleton _), hμ,
    Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {(k i : ℝ)} = {k i} := by
    ext n
    simp
  dsimp only [ν]
  rw [Measure.map_apply hcast (measurableSet_singleton _), hpre, ← measureReal_def,
    poissonMeasure_real_singleton, Real.coe_toNNReal _ (hw i).le]
  rfl

open TothCapstone


def cut {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (t : ℝ) :=
  fun e ω => (bells e ω).filter (fun u => u ≤ t)

theorem pathCut {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ) (t : ℝ) (ω : Ω)
    (x : Lat d) (p : ℝ × Lat d) (ht : p.1 ≤ t) :
    Relation.ReflTransGen (frozenStep (cut bells t) ω) (0,x) p ↔
    Relation.ReflTransGen (frozenStep bells ω) (0,x) p := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | @tail p r _ s ih =>
      obtain ⟨hs, hq, e, he, hdir⟩ := s
      exact .tail (ih (hs.le.trans ht)) ⟨hs, fun j hj u hu h₁ h₂ =>
        hq j hj u (Finset.mem_filter.mpr ⟨hu, h₂.le.trans ht⟩) h₁ h₂, e,
        (Finset.mem_filter.mp he).1, hdir⟩
  · intro h
    induction h with
    | refl => exact .refl
    | @tail p r _ s ih =>
      obtain ⟨hs, hq, e, he, hdir⟩ := s
      exact .tail (ih (hs.le.trans ht)) ⟨hs, fun j hj u hu => hq j hj u
        (Finset.mem_filter.mp hu).1, e, Finset.mem_filter.mpr ⟨he, ht⟩, hdir⟩

def byTime {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (ω : Ω) (t : ℝ) (x y : Lat d) : Prop :=
  ∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (frozenStep bells ω) (0,x) (a,y) ∧
    ∀ e, frozenTouches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a

theorem endsCut {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (ω : Ω) (t : ℝ) (ht : 0 ≤ t) (x y : Lat d) :
    frozenEndsAt (cut bells t) ω x y ↔ byTime bells ω t x y := by
  constructor
  · rintro ⟨a, h, hq⟩
    have ha : a ≤ t := by
      rcases h.cases_tail with h0 | ⟨p,_,_,_,_,he,_⟩
      · exact (congrArg Prod.fst h0).le.trans ht
      · exact (Finset.mem_filter.mp he).2
    exact ⟨a, ha, (pathCut bells t ω x (a,y) ha).mp h,
      fun e h₁ u h₂ h₃ => hq e h₁ u (Finset.mem_filter.mpr ⟨h₂,h₃⟩)⟩
  · rintro ⟨a, ha, h, hq⟩
    exact ⟨a, (pathCut bells t ω x (a,y) ha).mpr h, fun e h₁ u hu =>
      hq e h₁ u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2⟩

theorem byZero {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u) (ω : Ω) (x y : Lat d) :
    x = y ↔ byTime bells ω 0 x y := by
  constructor
  · rintro rfl
    exact ⟨0, le_rfl, .refl, fun _ _ _ _ h => h⟩
  · rintro ⟨a, ha, h, _⟩
    rcases h.cases_tail with h0 | ⟨p,_,_,_,e,he,_⟩
    · exact (congrArg Prod.snd h0).symm
    · exact False.elim ((hr e ω a he).not_ge ha)

theorem cutCount {d : ℕ} {Ω : Type} (bells : LatEdge d → Ω → Finset ℝ)
    (t : ℝ) (e : LatEdge d) (s u : ℝ) :
    clockCount (cut bells t) e s u = clockCount bells e s (min t u) := by
  funext ω
  unfold clockCount cut
  congr 1
  ext z
  simp only [Finset.mem_filter, le_min_iff]
  tauto


theorem realize {d : ℕ} (hd : 0 < d) {β : ℝ} {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (bells : LatEdge d → Ω → Finset ℝ)
    (hr : ∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β)
    (hm : ∀ e s t, Measurable (clockCount bells e s t))
    (hp : ∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, mass (b i - a i) (k i)) :
    ∃ π : ℝ → Ω → Equiv.Perm (Lat d),
      (∀ t x, Measurable (fun ω => π t ω x)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ β →
        μ {ω | ¬ (∀ x y, π t ω x = y ↔ byTime bells ω t x y)} = 0) := by
  have hr' (t : ℝ) (e : LatEdge d) (ω : Ω) :
      ∀ u ∈ cut bells t e ω, 0 < u ∧ u ≤ t :=
    fun u hu => ⟨(hr e ω u (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
  have hm' (t : ℝ) (e : LatEdge d) (a b : ℝ) :
      Measurable (clockCount (cut bells t) e a b) := by
    rw [cutCount]
    exact hm _ _ _
  refine ⟨fun t => if h : 0 < t then πInf (cut bells t) t h hd (hr' t) else fun _ => 1,
    ?_, ?_⟩
  · intro t x
    by_cases ht : 0 < t
    · simp only [dite_eq_left ht]
      exact measurable_πInf_apply ht hd (hr' t) (hm' t) x
    · simp only [dite_eq_right ht]
      exact measurable_const
  · intro t h₀ h₁
    rcases h₀.eq_or_lt with h | ht
    · subst t
      have hz := byZero bells (fun e ω u hu => (hr e ω u hu).1)
      apply measure_mono_null (t := ∅) _ (measure_empty)
      intro ω hw
      apply hw
      intro x y
      simpa only [dite_eq_right (lt_irrefl (0 : ℝ)), Equiv.Perm.one_apply] using hz ω x y
    · simp only [dite_eq_left ht]
      refine measure_mono_null (t := (GoodInf (cut bells t) t)ᶜ)
        (fun ω hω hg => hω fun x y => (πInf_iff_endsAt_of_GoodInf ht hd (hr' t) hg x y).trans
          (endsCut bells ω t ht.le x y)) ?_
      apply measure_GoodInf_compl_eq_zero ht μ (cut bells t) (hm' t)
      intro n edge a b k ha hd'
      have hc (i : Fin n) : clockCount (cut bells t) (edge i) (a i) (b i) =
          clockCount bells (edge i) (a i) (b i) := by
        rw [cutCount, min_eq_right (ha i).2.2]
      simp only [hc]
      exact hp n edge a b k (fun i => ⟨(ha i).1,(ha i).2.1,(ha i).2.2.trans h₁⟩) hd'


theorem combine (d : ℕ) (β : ℝ) (hβ : 0 < β) :
    ∃ μ : Measure (LatEdge d → ℕ → ℝ), IsProbabilityMeasure μ ∧
    ∃ bells : LatEdge d → (LatEdge d → ℕ → ℝ) → Finset ℝ,
    (∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) ∧
    (∀ e s t, Measurable (clockCount bells e s t)) ∧
    (∀ (n : ℕ) (edge : Fin n → LatEdge d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
      (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
      (μ {ω | ∀ i, clockCount bells (edge i) (a i) (b i) ω = k i}).toReal =
        ∏ i, mass (b i - a i) (k i)) := by
  let : IsProbabilityMeasure (law β) := lProb β hβ
  obtain ⟨ν,hν,B,hr,hm,hB⟩ := encode β hβ (lProb β hβ)
  let νs := fun _ : LatEdge d => ν
  let bell (e : LatEdge d) (ω : LatEdge d → ℕ → ℝ) := B (ω e)
  refine ⟨Measure.infinitePi νs, inferInstance, bell, fun e ω => hr (ω e),
    fun e s t => (hm s t).comp (measurable_pi_apply e), ?_⟩
  intro n edge a b k ha hd
  let D := Finset.univ.image edge
  let A (e : LatEdge d) := {w | ∀ i : {j // edge j = e},
    ((B w).filter (fun u => a i < u ∧ u ≤ b i)).card = k i}
  have mA (e : LatEdge d) : MeasurableSet (A e) := by
    unfold A
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (hm (a i) (b i)) (measurableSet_singleton (k i))
  have he (i : Fin n) : edge i ∈ D := Finset.mem_image_of_mem edge (Finset.mem_univ i)
  have eq : {ω | ∀ i, clockCount bell (edge i) (a i) (b i) ω = k i} =
      (D : Set (LatEdge d)).pi A := by
    ext ω
    constructor
    · intro h e _ i
      have h' := h i.val
      unfold clockCount bell at h'
      rw [i.property] at h'
      exact h'
    · exact fun h i => h (edge i) (he i) ⟨i,rfl⟩
  rw [eq, Measure.infinitePi_pi νs (fun i _ => mA i), ENNReal.toReal_prod,
    ← Finset.prod_fiberwise_of_maps_to (g := edge) (t := D) (fun i _ => he i)]
  refine Finset.prod_congr rfl fun e _ => ?_
  let J := {i // edge i = e}
  rw [Finset.prod_subtype _ (p := fun j => edge j = e) (fun i => by simp)]
  unfold νs A
  rw [hB J (fun i => a i) (fun i => b i) (fun i => k i) (fun i => ha i)]
  refine viaCF S (law β) J (fun i => b i - a i) (fun i => sub_pos.mpr (ha i).2.1)
    (fun i s => count s (a i) (b i)) (fun i => encMeas _ _) ?_ (fun i => k i)
  intro t
  simp only [Complex.ofReal_sub]
  exact evalCF β hβ J (fun i => a i) (fun i => b i) (fun i => ha i)
    (fun i j hij => hd i j (fun heq => hij (Subtype.ext heq)) (i.property.trans j.property.symm)) t

end TimedClock
end

namespace Win490
theorem realization : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ β : ℝ, 0 < β →
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
let Ω := E → ℕ → ℝ
∃ μ : MeasureTheory.Measure Ω, MeasureTheory.IsProbabilityMeasure μ ∧
∃ bells : E → Ω → Finset ℝ,
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) ∧
(∀ e s t, Measurable (count e s t)) ∧
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) ∧
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∃ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) ∧
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0))) := by

  intro d hd β hβ
  obtain ⟨μ,hμ,bells,hr,hm,hp⟩ := TimedClock.combine d β hβ
  exact ⟨μ,hμ,bells,hr,hm,hp,TimedClock.realize (by omega) μ bells hr hm hp⟩
end Win490
end


open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory Filter Topology
open Path765 RefreshPath
open scoped Classical
noncomputable section
namespace Win490

def box {n : ℕ} (T : ℝ) : Set (Fin n → ℝ) := Set.Icc 0 (fun _ => T)
def path {n : ℕ} (t : Fin n → ℝ) (z : List Y) (u : ℝ) :=
 (z[((Finset.univ.filter (fun i => t i ≤ u)).card)]?).getD 0
def JL (T : ℝ) (F : (ℝ → Y) → ℝ) : Prop :=
 (∀ p, |F p| ≤ 1) ∧
 (∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
 (∀ t ∈ Set.Icc (0:ℝ) T, |φ t-t| ≤ u ∧ ∀ i, |p t i-q (φ t) i| ≤ u) →
 |F p-F q| ≤ u)
def Mapped (z : List Y) : Prop := ∀ a ∈ z, ∀ i : ℕ, 0 ≤ a i ∧ a i ≤ 1/((i:ℝ)+1)
def useF {n : ℕ} (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (z : List Y) :=
 F (path t (z.map (fun x i => min (1/((i:ℝ)+1)) (max 0 (x i)))))



theorem zZero (d : ℕ) (hd : 3 ≤ d) :
    Tendsto (fun l => Z_fn (V d l : ℝ) ^ (-chi_exp d)) atTop (𝓝 0) := by
  have hz : Tendsto (fun l => Z_fn (V d l : ℝ)) atTop atTop :=
    tendsto_atTop.2 fun A => eventually_atTop.2 (exists_N_Z_fn_ge d hd A)
  exact (tendsto_rpow_neg_atTop (chi_exp_pos hd)).comp hz

lemma paramsSeqAvg (d l : ℕ) (F : ∀ n : ℕ, (Fin n → E d l) → ℝ)
    (hF : ∀ n e, |F n e| ≤ 1) {s : ℕ → ℝ} {β : ℝ} (hs : Tendsto s atTop (𝓝 β)) :
    Tendsto (fun j => seqAvg d l (s j) F) atTop (𝓝 (seqAvg d l β F)) := by
  unfold seqAvg
  refine Tendsto.mul (Real.continuous_exp.continuousAt.tendsto.comp (hs.const_mul _)) ?_
  let G (t : ℝ) (n : ℕ) := t ^ n / (n.factorial : ℝ) * ∑ e : Fin n → E d l, F n e
  have hM : Summable (fun n => ‖G (|β|+1) n‖) :=
    (summable_seqAvg_of_bounded d l (|β|+1) F zero_le_one hF).norm
  refine tendsto_tsum_of_dominated_convergence (f := fun j => G (s j)) (g := G β) hM ?_ ?_
  · intro n
    exact ((hs.pow n).div_const _).mul_const _
  · filter_upwards [hs.abs.eventually (gt_mem_nhds (lt_add_one |β|))] with j hj n
    simp only [G, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (abs_nonneg _) (hj.le.trans (le_abs_self _)) _

lemma paramsDiagonal {s : ℕ → ℝ} {β x : ℝ} {N : ℕ} {R : ℕ → ℝ}
    (A : ℕ → ℝ → ℝ) (hr : Tendsto R atTop (𝓝 0))
    (hcont : ∀ k, Tendsto (fun l => A k (s l)) atTop (𝓝 (A k β)))
    (hx : ∀ k ≥ N, |A k β - x| ≤ R k)
    (hm : ∀ᶠ l in atTop, ∃ y : ℝ, ∀ k ≥ N, |A k (s l) - y| ≤ R k) :
    Tendsto (fun l => A l (s l)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε/4 := by positivity
  have hsmall := hr.eventually (gt_mem_nhds he)
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop N).and hsmall).exists
  filter_upwards [eventually_ge_atTop N, hsmall, hm,
    Metric.tendsto_nhds.1 (hcont k) (ε/4) he] with l hl hl' h hc
  obtain ⟨y, hy⟩ := h
  rw [Real.dist_eq] at hc ⊢
  have h₁ := hy l hl
  have h₂ := hy k hk
  have h₃ := hx k hk
  rw [abs_sub_comm] at h₂
  have h₄ := abs_sub_le (A l (s l)) y x
  have h₅ := abs_sub_le y (A k (s l)) x
  have h₆ := abs_sub_le (A k (s l)) (A k β) x
  linarith only [hk', hl', h₁, h₂, h₃, h₄, h₅, h₆, hc]

lemma paramsNear {A B : ℕ → ℝ} {x : ℝ}
    (h : Tendsto B atTop (𝓝 x)) {R : ℕ → ℝ} (hr : Tendsto R atTop (𝓝 0))
    (hAB : ∀ᶠ l in atTop, |A l - B l| ≤ R l) :
    Tendsto A atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have he : 0 < ε/2 := by positivity
  filter_upwards [hr.eventually (gt_mem_nhds he), hAB, Metric.tendsto_nhds.1 h (ε/2) he]
    with l hl ha hb
  rw [Real.dist_eq] at hb ⊢
  linarith only [abs_sub_le (A l) (B l) x, hl, ha, hb]

theorem varParams (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hb : 1 < β) (hb0 : β₀_Q5 d < β)
    (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 β))
    {D c : ℝ} (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) (β+1) D c) (_hD : 0 < D) : (by
  classical
  exact (
let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let _hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let _rho := (μ {ω | one ω ∨ two ω}).toReal
let _mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal


(Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η) ∧
 Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l)) atTop (𝓝 lam)))) := by
  classical
  intro X₀ E₀ tip touches Ω m μ hμ bells count hr hm hp quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
  obtain ⟨L, _, N₁, rate⟩ := Usha411.lambdaRate hd (β+1)
  obtain ⟨R, _, N₂, win⟩ := Usha411.etaWindow hd (β+1)
  let Z (l : ℕ) := Z_fn (V d l : ℝ) ^ (-chi_exp d)
  have hz : Tendsto Z atTop (𝓝 0) := zZero d hd
  have hzero (C : ℝ) : Tendsto (fun l => C * Z l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul C
  have hnear : ∀ᶠ l in atTop, 1 < s l ∧ β₀_Q5 d ≤ s l ∧ s l ≤ β+1 := by
    filter_upwards [hs.eventually (lt_mem_nhds hb), hs.eventually (lt_mem_nhds hb0),
      hs.eventually (gt_mem_nhds (lt_add_one β))] with l h h' h''
    exact ⟨h,h'.le,h''.le⟩
  have hfix (k : ℕ) (hk : N₁ ≤ k) :
      |lambda_L d k (by omega) β - lam| ≤ L * Z k ∧
      |pLong d k (a_loc k) β - η| ≤ L * Z k :=
    rate k β hk hb hb0.le (lt_add_one β).le Ω μ bells hr hm hp π hπ hpath i
  have hmov : ∀ᶠ l in atTop, ∃ u v : ℝ, ∀ k ≥ N₁,
      |lambda_L d k (by omega) (s l) - u| ≤ L * Z k ∧
      |pLong d k (a_loc k) (s l) - v| ≤ L * Z k := by
    filter_upwards [hnear] with l hl
    obtain ⟨ν,hν,b,hr',hm',hp',p,hmP,heP⟩ :=
      Win490.realization d hd (s l) (zero_lt_one.trans hl.1)
    have pair (k : ℕ) (hk : N₁ ≤ k) :=
      rate k (s l) hk hl.1 hl.2.1 hl.2.2 _ ν b hr' hm' hp' p hmP heP i
    exact ⟨_,_,pair⟩
  constructor
  · refine paramsNear (B := fun l => pLong d l (a_loc l) (s l)) ?_ (hzero R) ?_
    · refine paramsDiagonal (s := s) (β := β) (N := N₁)
        (fun k => pLong d k (a_loc k)) (hzero L) ?_ (fun k hk => (hfix k hk).2) ?_
      · intro k
        unfold pLong
        simp only [avg_eq_seqAvg]
        apply paramsSeqAvg _ _ _ _ hs
        intro n e
        split_ifs <;> norm_num
      · filter_upwards [hmov] with l h
        obtain ⟨u,v,h⟩ := h
        exact ⟨v, fun k hk => (h k hk).2⟩
    · filter_upwards [hnear, eventually_ge_atTop N₂] with l hl hn
      exact win l (s l) hn hl.1 hl.2.1 hl.2.2
  · refine paramsNear (B := fun l => lambda_L d l (by omega) (s l)) ?_ (hzero D) ?_
    · refine paramsDiagonal (s := s) (β := β) (N := N₁)
        (fun k => lambda_L d k (by omega)) (hzero L) ?_ (fun k hk => (hfix k hk).1) ?_
      · intro k
        unfold lambda_L
        simp only [avg_eq_seqAvg]
        apply paramsSeqAvg _ _ _ _ hs
        intro n e
        split_ifs <;> norm_num
      · filter_upwards [hmov] with l h
        obtain ⟨u,v,h⟩ := h
        exact ⟨u, fun k hk => (h k hk).1⟩
    · filter_upwards [hnear, sp] with l hl hsp
      exact (Usha411.topBall hsp (zero_le_one.trans hl.1.le)).trans hsp.hinv_sqrt_k



def zr (d l : ℕ) := Z_fn (V d l : ℝ) ^ (-chi_exp d)
def speed (d l : ℕ) := 1 / Real.sqrt (k_param d l : ℝ)


lemma condCost (D z x : ℝ) (hz : 0 < z) :
    pathCost D (1 + x / z) * z = pathCost D 1 * z + 832 * x := by
  unfold pathCost
  field_simp
  ring

theorem condSeq {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he : 0 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (zr d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l))
      atTop (𝓝 p))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => avg d l (s l) (fun σ => |Path765.diff d l η p G n σ|)) atTop (𝓝 0) := by
  let x (l : ℕ) := |η - eta_L d l (s l)| +
    |p - lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l)|
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero, add_zero, x] using
      (hu.const_sub η).abs.add (hq.const_sub p).abs
  have hlim : Tendsto (fun l => Real.sqrt
      ((pathCost D 1 * zr d l + 832 * x l) * (1 + (n:ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero, zero_mul, Real.sqrt_zero] using
      (((hz.const_mul (pathCost D 1)).add (hx.const_mul 832)).mul_const (1 + (n:ℝ))).sqrt
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hs] with l hl
    exact avg_nonneg d l hl (fun _ => abs_nonneg _)
  filter_upwards [hs, sp] with l hl spec
  have hzpos : 0 < zr d l :=
    Real.rpow_pos_of_pos (Z_fn_pos (Nat.cast_nonneg _)) _
  have hxpos : 0 ≤ x l := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 < 1 + x l / zr d l := by positivity
  have hb : x l ≤ (1 + x l / zr d l) * zr d l := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hzpos.ne']
    exact le_add_of_nonneg_left hzpos.le
  have h4 : avg d l (s l) (fun σ => Path765.diff d l η p G n σ ^ 2) ≤ 4 := by
    apply avg_le_const _ _ _ _ hl
    intro σ
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      (Path765.diff_bound hd he he' hp hp' hg n σ) 2).trans (by norm_num)
  have hstep := Path765.compare_step (@actual_compare) (@ideal_compare) (@initialBound)
    hd hl spec hD hc hB he he' hp hp' hg n hb h4
  have hcs := avg_cs_sq d l hl (fun σ => |Path765.diff d l η p G n σ|) (fun _ => 1)
  simp only [mul_one, one_pow, sq_abs, avg_const] at hcs
  apply Real.le_sqrt_of_sq_le
  rw [← condCost D (zr d l) (x l) hzpos]
  exact hcs.trans hstep

theorem speedSeq {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hz : Tendsto (zr d) atTop (𝓝 0)) : Tendsto (speed d) atTop (𝓝 0) := by
  have hlim : Tendsto (fun l => D * zr d l) atTop (𝓝 0) := by
    simpa only [mul_zero] using hz.const_mul D
  refine squeeze_zero' (.of_forall fun l => by unfold speed; positivity) ?_ hlim
  filter_upwards [sp] with l hl
  exact hl.hinv_sqrt_k

theorem cutBound {d l : ℕ} (hd : 3 ≤ d) {s M D c : ℝ} (hs : 0 ≤ s)
    (sp : WindowParamsSpec d l hd s M D c) (hD : 0 < D)
    (I : Equiv.Perm (X d l) → ℝ) (B : Equiv.Perm (Fin (k_param d l)) → ℝ)
    (hI : ∀ σ, |I σ| ≤ 1)
    {C u : ℝ} (hc : 0 ≤ C)
    (he : ∀ σ τ, |I σ - B τ| ≤ C * (distK (k_param d l) (eta_L d l s) (ranks d l σ) τ + u)) :
    |avg d l s I - unifK (k_param d l) B| ≤
      3 * speed d l + C * ((20*D+20)*speed d l+u) := by
  let r := r_param d l
  let k := k_param d l
  let R := fun (σ : Equiv.Perm (X d l)) τ => distK k (eta_L d l s) (ranks d l σ) τ
  let J : Equiv.Perm (X d l) → Equiv.Perm (Fin k) → ℝ := fun σ _ => I σ
  let H : Equiv.Perm (X d l) → Equiv.Perm (Fin k) → ℝ := fun _ τ => B τ
  let W := fun σ τ => C * (R σ τ + u)
  have h1 : |avg d l s I - coupled r k s J| ≤ 3 * speed d l := by
    rw [abs_sub_comm]
    unfold J
    rw [coupled_project]
    rw [speed, mul_one_div]
    exact sp.hQ25 I hI
  have h2 : coupled r k s H = unifK k B := by
    unfold H coupled
    simp only [unifK_mul_left, avg_const, boxCutAvg_const (r := r) (k := k) sp.hr_le sp.hkr]
  have h3 : coupled r k s R ≤ (20*D+20)*speed d l := by
    rw [speed,mul_one_div]
    exact initialBound hd hs sp hD
  have h4 : coupled r k s W ≤ C * ((20*D+20)*speed d l+u) := by
    unfold W
    rw [coupled_mul, coupled_add, coupled_const sp.hr_le sp.hkr]
    exact mul_le_mul_of_nonneg_left (add_le_add_left h3 _) hc
  have h5 : |coupled r k s J - coupled r k s H| ≤ coupled r k s W := by
    have a : coupled r k s J ≤ coupled r k s (fun σ τ => W σ τ + H σ τ) := by
      apply coupled_mono _ _ hs
      intro σ τ
      exact sub_le_iff_le_add.mp (abs_le.mp (he σ τ)).2
    have b : coupled r k s H ≤ coupled r k s (fun σ τ => W σ τ + J σ τ) := by
      apply coupled_mono _ _ hs
      intro σ τ
      exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) ((abs_sub_comm (B τ) (I σ)).le.trans (he σ τ)))
    rw [coupled_add] at a b
    exact abs_le.mpr ⟨by linarith only [b], by linarith only [a]⟩
  rw [h2] at h5
  exact (abs_sub_le _ _ _).trans (add_le_add h1 (h5.trans h4))

theorem cutIR {η p : ℝ} (he : 1/8 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) {k : ℕ} (hk : 16 ≤ k)
    (u : ℝ) (x : Y) (hx : State x) (π : Equiv.Perm (Fin k)) :
    |ip η p G n [] x - rp η p G n [] (TothMixing.PN k π)| ≤
    (1+32*(n:ℝ)) * (distK k u x π + (|η-u| + (2*n+1)/(k:ℝ))) := by
  let E := distK k u x π + (|η-u| + (2*n+1)/(k:ℝ))
  have hd : 0 ≤ distK k u x π := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hn : 0 ≤ (2:ℝ)*n/k := by positivity
  have eq : E = distK k u x π + |η-u| + 2*n/k + 1/k := by unfold E; ring
  have hee : 1/(k:ℝ) ≤ E := by rw [eq]; exact le_add_of_nonneg_left (by positivity)
  have hi : preD (k+2*n) x (scl η (TothMixing.PN k π)) ≤ E := by
    rw [eq]
    exact (preInit hk η u n x hx π).trans (le_add_of_nonneg_right (by positivity))
  have hh : 0 ≤ η := le_trans (by norm_num) he
  have hk0 : 0 < k := by omega
  have h := ir_diff hk0 he he' hp hp' hh he' hp hp' hg hee n le_rfl hx
    (TothMixing.PN_state hk0 π) (pn_vanish π) hi
    (Seen.refl [] (add_nonneg ((by positivity : 0 ≤ 1/(k:ℝ)).trans hee) (abs_nonneg _)))
  refine h.trans_eq ?_
  change E + |η - η| + n * (32*E + 2*|p-p|) = _ * E
  rw [sub_self, sub_self, abs_zero]
  ring

theorem pdPoint {d l : ℕ} (hd : 3 ≤ d) {s M D c : ℝ} (hs : 0 ≤ s)
    (sp : WindowParamsSpec d l hd s M D c) (hD : 0 < D)
    {η p : ℝ} (he : 1/8 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hU : Measurable U) (hP : Measurable P)
    (hu₀ : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp₀ : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    |avg d l s (fun σ => ip η p G n [] (ranks d l σ)) - ∫ θ, rp η p G n [] (P θ) ∂ν| ≤
    3 * speed d l + (1+32*(n:ℝ)) * ((20*D+20)*speed d l +
      (|η - eta_L d l s| + (2*(n:ℝ)+1) * (speed d l)^2)) +
      (1+2*1*(n:ℝ)) * (8 * speed d l) := by
  let k := k_param d l
  let B := rp η p G n []
  have he0 : 0 ≤ η := le_trans (by norm_num) he
  have hk : 16 ≤ k := sp.hk_ge16
  have hk0 : 0 < k := by omega
  have hu : speed d l ^ 2 = 1/(k:ℝ) := by
    rw [speed, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),one_pow]
  have h : |avg d l s (fun σ => ip η p G n [] (ranks d l σ)) -
      unifK k (B ∘ TothMixing.PN k)| ≤
      3 * speed d l + (1+32*(n:ℝ)) * ((20*D+20)*speed d l +
      (|η - eta_L d l s| + (2*(n:ℝ)+1) * (speed d l)^2)) := by
    rw [hu,mul_one_div]
    exact cutBound hd hs sp hD _ _
      (fun σ => ip_bound he0 he' hp hp' hg n [] _ (rank_state σ))
      (by positivity) (fun σ τ => cutIR he he' hp hp' hg n hk _ _ (rank_state σ) τ)
  refine (abs_sub_le _ (unifK k (B ∘ TothMixing.PN k)) _).trans (add_le_add h ?_)
  rw [speed,mul_one_div]
  exact Usha411.stickPath hk0 hU hP hu₀ hlaw hp₀ B (1+2*1*(n:ℝ)) (by positivity)
    (rp_bound hp hp' hg n []) (rp_lip he0 he' hp hp' hg n [])

theorem pdSeq {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D)
    {η p : ℝ} (he : 1/8 ≤ η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : Tendsto (speed d) atTop (𝓝 0))
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hU : Measurable U) (hP : Measurable P)
    (hu₀ : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp₀ : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    {G : List Y → ℝ} (hg : observable G) (n : ℕ) :
    Tendsto (fun l => avg d l (s l) (fun σ => ip η p G n [] (ranks d l σ)))
      atTop (𝓝 (∫ θ, rp η p G n [] (P θ) ∂ν)) := by
  have lim := ((hz.const_mul 3).add (((hz.const_mul (20*D+20)).add
    ((((tendsto_const_nhds (x := η)).sub hu).abs).add
      ((hz.pow 2).const_mul (2*(n:ℝ)+1)))).const_mul (1+32*(n:ℝ)))).add
      ((hz.const_mul 8).const_mul (1+2*1*(n:ℝ)))
  simp only [sub_self, abs_zero, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] at lim
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hs,sp] with l h₁ h₂
  rw [Real.dist_eq]
  exact pdPoint hd h₁ h₂ hD he he' hp hp' hU hP hu₀ hlaw hp₀ hg n


lemma scIndex {x : Y} (hx : State x) (i : ℕ) :
    0 ≤ x i ∧ x i ≤ 1 / ((i : ℝ) + 1) := by
  refine ⟨hx.2.1 i, (le_div_iff₀' (by positivity : (0 : ℝ) < (i : ℝ) + 1)).mpr ?_⟩
  calc
    ((i : ℝ) + 1) * x i = ∑ _j ∈ Finset.range (i+1), x i := by simp
    _ ≤ ∑ j ∈ Finset.range (i+1), x j :=
      Finset.sum_le_sum fun j hj => hx.1 (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ ≤ 1 := sum_bound hx.2.1 hx.2.2 _

lemma scAppend {z : List Y} (hz : Mapped z) {x : Y}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 / ((i : ℝ) + 1)) : Mapped (z ++ [x]) := by
  intro y hy
  rcases List.mem_append.mp hy with hy | hy
  · exact hz _ hy
  · simpa only [List.mem_singleton.mp hy] using hx

lemma scUnclip {n : ℕ} (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) {z : List Y}
    (hz : Mapped z) : useF F t z = F (path t z) := by
  have h : z.map (fun x (i : ℕ) => min (1/((i:ℝ)+1)) (max 0 (x i))) = z := by
    calc
      _ = z.map id := by
        apply List.map_congr_left
        intro x hx
        funext i
        exact (congrArg (min (1/((i:ℝ)+1))) (max_eq_right (hz x hx i).1)).trans
          (min_eq_right (hz x hx i).2)
      _ = _ := List.map_id _
  unfold useF
  rw [h]

theorem unclip {n : ℕ} (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) {z : List Y}
    (hz : ∀ x ∈ z, State x) : useF F t z = F (path t z) :=
  scUnclip F t fun x h => scIndex (hz x h)

lemma scProb {η : ℝ} (hη : 0 < η) {x : Y} (hx : State x) :
    prob η (scl η x) = x := by
  funext i
  have h := mul_le_mul_of_nonneg_left (sum_bound hx.2.1 hx.2.2 (Finset.range (i+1))) hη.le
  rw [Finset.sum_range_succ, mul_one, mul_add] at h
  unfold prob scl
  rw [← Finset.mul_sum, min_eq_left ((show η * x i ≤ η - η * ∑ j ∈ Finset.range i, x j by
    linarith only [h]).trans (le_max_right _ _)), mul_div_cancel_left₀ _ hη.ne']

lemma scPay {η : ℝ} (hη : 0 < η) {x : Y} (hx : State x) {f g : Y → ℝ}
    (heq : ∀ z, State z → f (scl η z) = g z) : payoff f (scl η x) = payoff g x := by
  funext i j
  unfold payoff
  split
  · apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have e : cut (scl η x) i t = scl η (cut x i t) := by
      funext k
      simp only [scl, cut]
      split_ifs <;> ring
    dsimp only
    rw [e, scl_rank hη]
    exact heq _ (RefreshPath.rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
  · rename_i hij
    have e : RefreshPath.join (scl η x) i j = scl η (RefreshPath.join x i j) := by
      funext k
      simp only [scl, RefreshPath.join]
      split_ifs <;> ring
    rw [e, scl_rank hη]
    exact heq _ (RefreshPath.rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))

lemma scOne (z : Y) : scl 1 z = z := by
  funext i
  exact one_mul _

lemma scKScaled {η lam : ℝ} (hη : 0 < η) {x : Y} (hx : State x) {f g : Y → ℝ}
    (heq : ∀ z, State z → f (scl η z) = g z) (hg : ∀ z, State z → |g z| ≤ 1) :
    Path765.kernel η lam f (scl η x) = op lam g x := by
  have h1 : prob 1 x = x := by simpa only [scOne] using scProb zero_lt_one hx
  calc
    _ = Path765.kernel 1 lam g x := by
      unfold Path765.kernel
      rw [heq _ hx, scProb hη hx, h1, scPay hη hx heq]
    _ = _ := by rw [kernel_mix zero_lt_one le_rfl hx lam hg, h1, op, kernel_eq]

lemma scKCongr {η lam : ℝ} (hη : 0 < η) (he : η ≤ 1) {x : Y} (hx : State x) {f g : Y → ℝ}
    (heq : ∀ z, State z → f z = g z) (hg : ∀ z, State z → |g z| ≤ 1) :
    Path765.kernel η lam f x = Path765.kernel η lam g x := by
  have e : payoff f x = payoff g x := by
    have eh : ∀ z, State z → f (scl 1 z) = g z := fun z hz => by simpa only [scOne] using heq z hz
    simpa only [scOne] using scPay zero_lt_one hx eh
  have hb (z : Y) (hz : State z) : |f z| ≤ 1 := (heq z hz).symm ▸ hg z hz
  rw [kernel_mix hη he hx lam hb, kernel_mix hη he hx lam hg, heq _ hx, e]

theorem original {n : ℕ} {η lam : ℝ} (hη : 0 < η) (he : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (hf : observable (useF F t))
    (x : Y) (hx : State x) :
    Path765.ideal η lam (fun z => F (path t z)) n x = ip η lam (useF F t) n [] x := by
  suffices h : ∀ m (w : List Y) (y : Y), Mapped w → State y →
      ip η lam (fun z => F (path t z)) m w y = ip η lam (useF F t) m w y from
    h n [] x (by simp [Mapped]) hx
  intro m
  induction m with
  | zero =>
    intro w y hw hy
    exact (scUnclip F t (scAppend hw (scIndex hy))).symm
  | succ m ih =>
    intro w y hw hy
    rw [ip_step, ip_step]
    exact scKCongr hη he hy (fun z hz => ih _ z (scAppend hw (scIndex hy)) hz)
      (ip_bound hη.le he hl hl' hf m _)

theorem scaled {n : ℕ} {η lam : ℝ} (hη : 0 < η) (he : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    (F : (ℝ → Y) → ℝ) (t : Fin n → ℝ) (hf : observable (useF F t))
    (x : Y) (hx : State x) :
    Path765.ideal η lam (fun z => F (path t z)) n (scl η x) = rp η lam (useF F t) n [] x := by
  have hs {y : Y} (hy : State y) (i : ℕ) :
      0 ≤ scl η y i ∧ scl η y i ≤ 1 / ((i : ℝ) + 1) :=
    ⟨mul_nonneg hη.le (hy.2.1 i), (mul_le_of_le_one_left (hy.2.1 i) he).trans (scIndex hy i).2⟩
  suffices h : ∀ m (w : List Y) (y : Y), Mapped w → State y →
      ip η lam (fun z => F (path t z)) m w (scl η y) = rp η lam (useF F t) m w y from
    h n [] x (by simp [Mapped]) hx
  intro m
  induction m with
  | zero =>
    intro w y hw hy
    exact (scUnclip F t (scAppend hw (hs hy))).symm
  | succ m ih =>
    intro w y hw hy
    rw [ip_step, rp]
    exact scKScaled hη hy (fun z hz => ih _ z (scAppend hw (hs hy)) hz)
      (rp_bound hl hl' hf m _)

lemma scIpLip {a p : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    {G : List Y → ℝ} (hG : observable G) (n : ℕ) (w : List Y) :
    Lips (1 + 2 * (2 / a) * ↑n) (ip a p G n w) := by
  refine walk_lip hG hp hp' (by positivity : 0 ≤ 2 / a) id (prob a)
    (fun _ _ hx hy => coord_d hx hy) (fun _ => prob_state ha ha') ?_
    _ (ip_bound ha.le ha' hp hp' hG) (fun _ _ => rfl) ?_ n w
  · intro x y hx hy
    rw [div_mul_eq_mul_div, le_div_iff₀' ha]
    exact prob_lip ha ha' hx hy
  · intro m u x hx
    rw [ip_step, kernel_mix ha ha' hx _ (ip_bound ha.le ha' hp hp' hG _ _)]
    rfl

lemma scMix {p ε L : ℝ} {u x : Y} (hu : State u) (hx : State x)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hL : 0 ≤ L)
    {f g : Y → ℝ} (hf : ∀ z, State z → |f z| ≤ 1) (hg : ∀ z, State z → |g z| ≤ 1)
    (lf : Lips L f) (lg : Lips L g) (h : ∀ z, State z → |f z - g z| ≤ ε) :
    |((1-p)*f x+p*pairAvg u (payoff f x)) - ((1-p)*g x+p*pairAvg u (payoff g x))| ≤ ε := by
  refine (mix_gap hu hu hx hx hp hp' hf hg (h x hx) ?_).trans ?_
  · intro i j _ _
    apply pay_gap hx hx hL hL lf lg
    · intro t ht
      exact h _ (RefreshPath.rank_state (cut_nn hx.2.1 i ht) (cut_sum hx.2.2 i t))
    · intro hij
      exact h _ (RefreshPath.rank_state (join_nn hx.2.1 i j) (join_sum hx.2.2 hij))
  · simp [TothMixing.d1]

theorem testMove {η lam : ℝ} (hη : 0 < η) (he : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    {G H : List Y → ℝ} (hG : observable G) (hH : observable H) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ z, |G z - H z| ≤ ε) (n : ℕ) (x : Y) (hx : State x) :
    |ip η lam G n [] x - ip η lam H n [] x| ≤ ε ∧
    |rp η lam G n [] x - rp η lam H n [] x| ≤ ε := by
  rcases hε.eq_or_lt with rfl | hε
  · have heq : G = H := funext fun z => sub_eq_zero.mp (abs_nonpos_iff.mp (hg z))
    simp [heq]
  suffices h : ∀ m (w : List Y) (y : Y), State y →
      |ip η lam G m w y - ip η lam H m w y| ≤ ε ∧
      |rp η lam G m w y - rp η lam H m w y| ≤ ε from h n [] x hx
  intro m
  induction m with
  | zero =>
    intro w y _
    exact ⟨hg (w ++ [y]), hg (w ++ [scl η y])⟩
  | succ m ih =>
    intro w y hy
    constructor
    · have bG := ip_bound hη.le he hl hl' hG m (w ++ [y])
      have bH := ip_bound hη.le he hl hl' hH m (w ++ [y])
      rw [ip_step, ip_step, kernel_mix hη he hy lam bG, kernel_mix hη he hy lam bH]
      exact scMix (prob_state hη he hy) hy hl hl' (by positivity : 0 ≤ 1 + 2 * (2 / η) * ↑m)
        bG bH (scIpLip hη he hl hl' hG m _) (scIpLip hη he hl hl' hH m _)
        (fun z hz => (ih _ z hz).1)
    · rw [rp, rp, op, op, kernel_eq, kernel_eq]
      exact scMix hy hy hl hl' (by positivity : 0 ≤ 1 + 2 * 1 * (m : ℝ))
        (rp_bound hl hl' hG m _) (rp_bound hl hl' hH m _)
        (rp_lip hη.le he hl hl' hG m _) (rp_lip hη.le he hl hl' hH m _)
        (fun z hz => (ih _ z hz).2)



theorem thOrder {ι : Type} {ε : ℝ} (hε : 0 < ε) (f g : ι → ℝ)
    (hf : Function.Injective f) (hg : ∀ i, |g i| ≤ ε)
    (hl : ∀ i j, |g i - g j| ≤ 1 / 2 * |f i - f j|) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, |φ x - x| ≤ ε) ∧ ∀ i, φ (f i) = f i + g i := by
  let h := Function.extend f g (fun _ => (0 : ℝ))
  have L : LipschitzOnWith (1 / 2 : NNReal) h (Set.range f) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    dsimp only [h]
    rw [hf.extend_apply, hf.extend_apply, Real.dist_eq, Real.dist_eq]
    simpa using hl i j
  obtain ⟨w, hw, he⟩ := L.extend_real
  let u : ℝ → ℝ := fun x => min ε (max (-ε) (w x))
  have ulip : LipschitzWith (1 / 2 : NNReal) u := (hw.const_max (-ε)).const_min ε
  have ub (x : ℝ) : -ε ≤ u x ∧ u x ≤ ε :=
    ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩
  let v : ℝ → ℝ := fun x => x + u x
  have hcont : Continuous v := continuous_id.add ulip.continuous
  have hmono : StrictMono v := by
    intro x y hxy
    have hh : |u x - u y| ≤ 1 / 2 * |x - y| := by
      simpa [Real.dist_eq] using ulip.dist_le_mul x y
    rw [abs_of_neg (sub_neg.mpr hxy)] at hh
    dsimp only [v]
    linarith [(abs_le.mp hh).2]
  have hsur : Function.Surjective v := by
    intro y
    have hy : y ∈ Set.Icc (v (y - ε)) (v (y + ε)) := by
      dsimp only [v]
      exact ⟨by linarith [(ub (y - ε)).2], by linarith [(ub (y + ε)).1]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : y - ε ≤ y + ε)
      hcont.continuousOn hy
    exact ⟨x, hx⟩
  refine ⟨StrictMono.orderIsoOfSurjective v hmono hsur, fun x => ?_, fun i => ?_⟩
  · change |x + u x - x| ≤ ε
    rw [add_sub_cancel_left]
    exact abs_le.mpr (ub x)
  · have H : w (f i) = g i :=
      (he (Set.mem_range_self i)).symm.trans (hf.extend_apply _ _ i)
    change f i + min ε (max (-ε) (w (f i))) = f i + g i
    rw [H, max_eq_right (abs_le.mp (hg i)).1, min_eq_right (abs_le.mp (hg i)).2]

def thMark {n : ℕ} (T : ℝ) (t : Fin n → ℝ) : Option (Option (Fin n)) → ℝ
  | none => 0
  | some none => T
  | some (some i) => t i

theorem thAeInj (n : ℕ) : ∀ᵐ t : Fin n → ℝ, Function.Injective t := by
  change ∀ᵐ t : Fin n → ℝ, ∀ i j, t i = t j → i = j
  refine ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => ?_))
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall (fun _ _ => hij)
  let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
  have hne : f.ker ≠ ⊤ := by
    intro he
    have h := LinearMap.congr_fun (LinearMap.ker_eq_top.mp he) (fun k => if k = i then 1 else 0)
    simp [f, Ne.symm hij] at h
  rw [ae_iff]
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume f.ker hne)
  intro t ht
  change ¬(t i = t j → i = j) at ht
  have h : t i = t j := Classical.byContradiction (fun h => ht (fun h' => (h h').elim))
  change t ∈ f.ker
  rw [LinearMap.mem_ker]
  exact sub_eq_zero.mpr h

theorem thAeAvoid (n : ℕ) (x : ℝ) : ∀ᵐ t : Fin n → ℝ, ∀ i, t i ≠ x := by
  apply ae_all_iff.mpr
  intro i
  rw [ae_iff]
  simp only [not_not]
  exact Measure.pi_eval_preimage_null (α := fun _ : Fin n => ℝ)
    (fun _ => volume) (i := i) (s := {x}) (measure_singleton x)

theorem thAeMark (n : ℕ) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ t : Fin n → ℝ, Function.Injective (thMark T t) := by
  filter_upwards [thAeInj n, thAeAvoid n 0, thAeAvoid n T] with t ht hz he
  rintro (_|(_|i)) (_|(_|j)) h
  · rfl
  · exact (hT.ne h).elim
  · exact (hz j (Eq.symm h)).elim
  · exact (hT.ne' h).elim
  · rfl
  · exact (he j (Eq.symm h)).elim
  · exact (hz i h).elim
  · exact (he i h).elim
  · exact congrArg (fun k => some (some k)) (ht h)

theorem thOrderNear {n : ℕ} {T ε : ℝ} {t : Fin n → ℝ}
    (ht : Function.Injective (thMark T t)) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 t, ∃ φ : ℝ ≃o ℝ, φ 0 = 0 ∧ φ T = T ∧
      (∀ x, |φ x - x| ≤ ε) ∧ (∀ i, φ (t i) = v i) := by
  let f := thMark T t
  let g := fun i (v : Fin n → ℝ) => thMark T v i - f i
  have hg (i) : Continuous (g i) := by
    rcases i with (_|(_|i))
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_apply i).sub continuous_const
  have hzero (i) : g i t = 0 := sub_self _
  have hb : ∀ᶠ v in 𝓝 t, ∀ i, |g i v| ≤ ε := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((hg i).abs.continuousAt.tendsto).eventually_le_const (by simpa [hzero] using hε)
  have hl : ∀ᶠ v in 𝓝 t, ∀ i j, |g i v - g j v| ≤ 1 / 2 * |f i - f j| := by
    refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
    by_cases hij : i = j
    · subst j
      exact Filter.Eventually.of_forall (fun _ => by simp)
    have hpos : 0 < |f i - f j| := abs_pos.mpr (sub_ne_zero.mpr (ht.ne hij))
    apply (((hg i).sub (hg j)).abs.continuousAt.tendsto).eventually_le_const
    change |g i t - g j t| < 1 / 2 * |f i - f j|
    simp only [hzero, sub_zero, abs_zero]
    positivity
  filter_upwards [hb, hl] with v hv hv'
  obtain ⟨φ, hφ, hmap⟩ := thOrder hε f (fun i => g i v) ht hv hv'
  have H (i) : φ (thMark T t i) = thMark T v i := by
    change φ (f i) = thMark T v i
    rw [hmap]
    exact add_sub_cancel _ _
  exact ⟨φ, H none, H (some none), hφ, fun i => H (some (some i))⟩

theorem thTime {n : ℕ} {F : (ℝ → Y) → ℝ} {T : ℝ} (hT : 0 < T) (hF : JL T F) :
    ∀ᵐ t : Fin n → ℝ ∂volume.restrict (box T), ∀ ε : ℝ, 0 < ε →
      ∀ᶠ v in 𝓝 t, ∀ z, |useF F v z - useF F t z| ≤ ε := by
  apply ae_restrict_of_ae
  filter_upwards [thAeMark n hT] with t ht
  intro ε hε
  filter_upwards [thOrderNear ht hε] with v hv
  obtain ⟨φ, h0, he, hd, hm⟩ := hv
  intro z
  rw [abs_sub_comm]
  unfold useF
  refine hF.2 _ _ φ ε hε.le h0 he (fun u _ => ⟨hd u, fun i => ?_⟩)
  have heq : Finset.univ.filter (fun j => t j ≤ u) =
      Finset.univ.filter (fun j => v j ≤ φ u) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hm j, φ.le_iff_le]
  unfold path
  rw [heq, sub_self, abs_zero]
  exact hε.le

def thClip (a : Y) (i : ℕ) : ℝ := min (1/((i:ℝ)+1)) (max 0 (a i))

theorem thClipDist (a b : Y) (i : ℕ) :
    |thClip a i - thClip b i| ≤ |a i - b i| := by
  have hl : LipschitzWith 1 (fun r : ℝ => min (1/((i:ℝ)+1)) (max 0 r)) :=
    (LipschitzWith.id.const_max 0).const_min _
  simpa [thClip, Real.dist_eq] using hl.dist_le_mul (a i) (b i)

theorem thClipTail (a b : Y) (i : ℕ) :
    |thClip a i - thClip b i| ≤ 1 / ((i:ℝ)+1) := by
  have hb (x : Y) : 0 ≤ thClip x i ∧ thClip x i ≤ 1 / ((i:ℝ)+1) :=
    ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩
  exact abs_le.mpr ⟨by linarith [(hb a).1, (hb b).2], by linarith [(hb a).2, (hb b).1]⟩

theorem thListBound {n m : ℕ} {F : (ℝ → Y) → ℝ} {T : ℝ} (hF : JL T F)
    (t : Fin n → ℝ) (x y : Fin m → Y) {r : ℝ} (hr : 0 ≤ r)
    (hxy : ∀ i j, |thClip (x i) j - thClip (y i) j| ≤ r) :
    |useF F t (List.ofFn x) - useF F t (List.ofFn y)| ≤ r := by
  unfold useF
  refine hF.2 _ _ (OrderIso.refl ℝ) r hr rfl rfl (fun u _ => ⟨?_, fun j => ?_⟩)
  · simpa using hr
  · change |path t ((List.ofFn x).map thClip) u j -
        path t ((List.ofFn y).map thClip) u j| ≤ r
    simp only [path, List.map_ofFn, List.getElem?_ofFn]
    split
    · exact hxy _ j
    · simpa using hr

theorem thObs {n : ℕ} {F : (ℝ → Y) → ℝ} {T : ℝ} (hF : JL T F)
    (t : Fin n → ℝ) : observable (useF F t) := by
  refine ⟨fun z => hF.1 _, fun m => ?_, fun m x y r hr hxy => ?_⟩
  · apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro x
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    have he : 0 < ε / 2 := half_pos hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const he)
    have hsmall : ∀ᶠ y in 𝓝 x, ∀ i, ∀ j : Fin N, |y i j.val - x i j.val| ≤ ε / 2 := by
      refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
      have hc : Continuous (fun y : Fin m → ℕ → ℝ => y i j.val) :=
        (continuous_apply j.val).comp (continuous_apply i)
      filter_upwards [Metric.continuousAt_iff'.mp (hc.continuousAt (x := x)) (ε/2) he] with y hy
      simpa [Real.dist_eq] using hy.le
    filter_upwards [hsmall] with y hy
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (thListBound hF t y x he.le ?_) (half_lt_self hε)
    intro i j
    by_cases hj : j < N
    · exact (thClipDist _ _ _).trans (hy i ⟨j, hj⟩)
    · exact (thClipTail _ _ _).trans (hN j (le_of_not_gt hj))
  · exact thListBound hF t x y hr (fun i j => (thClipDist _ _ _).trans (hxy i j))



theorem swJoint {n : ℕ} {S : Set (Fin n → ℝ)}
    (g : (Fin n → ℝ) → Y → ℝ)
    (hx : ∀ t, ContinuousOn (g t) {x | State x})
    (ht : ∀ t ∈ S, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 t,
      ∀ x, State x → |g v x - g t x| ≤ ε) :
    ContinuousOn (fun z : Y × (Fin n → ℝ) => g z.2 z.1) ({x | State x} ×ˢ S) := by
  intro z hz
  have h₁ : ContinuousWithinAt (fun w : Y × (Fin n → ℝ) => g z.2 w.1)
      ({x | State x} ×ˢ S) z :=
    (hx z.2 z.1 hz.1).comp continuousWithinAt_fst (fun _ hw => hw.1)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε he
  have he' := half_pos he
  have h₂ : ∀ᶠ w in 𝓝[({x | State x} ×ˢ S)] z,
      ∀ x, State x → |g w.2 x - g z.2 x| ≤ ε / 2 :=
    continuous_snd.continuousWithinAt.tendsto.eventually (ht z.2 hz.2 _ he')
  filter_upwards [self_mem_nhdsWithin, h₂,
      Metric.tendsto_nhds.mp h₁.tendsto _ he'] with w hw hv hw'
  rw [Real.dist_eq] at hw' ⊢
  exact (abs_sub_le _ (g z.2 w.1) _).trans_lt
    ((add_lt_add_of_le_of_lt (hv w.1 hw.1) hw').trans_eq (add_halves ε))

theorem swIntegrable {n : ℕ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → Y} (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, State (P θ))
    (g : (Fin n → ℝ) → Y → ℝ)
    (hb : ∀ t x, State x → |g t x| ≤ 1)
    (hx : ∀ t, ContinuousOn (g t) {x | State x})
    (ht : ∀ᵐ t ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ v in 𝓝 t,
      ∀ x, State x → |g v x - g t x| ≤ ε) :
    Integrable (Function.uncurry (fun θ t => g t (P θ))) (ν.prod μ) := by
  obtain ⟨E, hE, hEm, hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp ht)
  have hgood : ∀ᵐ t ∂μ, t ∈ Eᶜ := by
    rw [ae_iff]
    simpa using hE0
  let m : Θ × (Fin n → ℝ) → Y × (Fin n → ℝ) := fun z => (P z.1, z.2)
  have hm : Measurable m := (hP.comp measurable_fst).prodMk measurable_snd
  let B := {x | State x} ×ˢ Eᶜ
  have hB : MeasurableSet B := TothMixing.measurableSet_state.prod hEm.compl
  have hae : ∀ᵐ z ∂ν.prod μ, m z ∈ B := by
    apply (Measure.ae_prod_iff_ae_ae (hB.preimage hm)).mpr
    filter_upwards [hs] with θ hθ
    filter_upwards [hgood] with t ht'
    exact ⟨hθ, ht'⟩
  have hres : ((ν.prod μ).map m).restrict B = (ν.prod μ).map m :=
    Measure.restrict_eq_self_of_ae_mem ((ae_map_iff hm.aemeasurable hB).mpr hae)
  have hc := swJoint (S := Eᶜ) g hx (fun _ ht' => Classical.byContradiction (fun h => ht' (hE h)))
  have hmeas := hc.aemeasurable (μ := (ν.prod μ).map m) hB
  rw [hres] at hmeas
  refine Integrable.of_bound (hmeas.comp_measurable hm).aestronglyMeasurable 1 ?_
  filter_upwards [hae] with z hz
  exact (Real.norm_eq_abs _).trans_le (hb _ _ hz.1)

def blend (T : ℝ) (f : ∀ n : ℕ, (Fin n → ℝ) → ℝ) : ℝ :=
 Real.exp (-T) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∫ t in box T, f n t

theorem swBoxNorm {n : ℕ} {T : ℝ} (hT : 0 < T) (g : (Fin n → ℝ) → ℝ)
    (hg : ∀ t, |g t| ≤ 1) :
    ‖1/(n.factorial:ℝ) * ∫ t in box T, g t‖ ≤ T^n / n.factorial := by
  have : IsFiniteMeasure (volume.restrict (box (n := n) T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hv : (volume.restrict (box (n := n) T)).real Set.univ = T^n := by
    rw [Measure.real, Measure.restrict_apply_univ]
    unfold box
    rw [Real.volume_Icc_pi_toReal (a := (0 : Fin n → ℝ)) (b := fun _ => T) (fun _ => hT.le)]
    simp
  have hh := norm_integral_le_of_norm_le_const (μ := volume.restrict (box T)) (f := g)
    (C := 1) (Filter.Eventually.of_forall (fun t => (Real.norm_eq_abs _).trans_le (hg t)))
  rw [hv, one_mul] at hh
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1/(n.factorial:ℝ))]
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1/(n.factorial:ℝ))).trans_eq
    (by ring)

theorem swBlend {T : ℝ} (hT : 0 < T)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    (g : ∀ n : ℕ, Θ → (Fin n → ℝ) → ℝ)
    (hb : ∀ n, ∀ᵐ θ ∂ν, ∀ t, |g n θ t| ≤ 1)
    (hi : ∀ n, Integrable (Function.uncurry (g n)) (ν.prod (volume.restrict (box T)))) :
    (∫ θ, blend T (fun n t => g n θ t) ∂ν) =
    blend T (fun n t => ∫ θ, g n θ t ∂ν) := by
  let f (n : ℕ) (θ : Θ) := 1/(n.factorial:ℝ) * ∫ t in box T, g n θ t
  have hf (n) : Integrable (f n) ν := (hi n).integral_prod_left.const_mul _
  have hsum : Summable (fun n => ∫ θ, ‖f n θ‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (Real.summable_pow_div_factorial T)
    calc
      (∫ θ, ‖f n θ‖ ∂ν) ≤ ∫ _θ, T^n / (n.factorial:ℝ) ∂ν := by
        apply integral_mono_ae (hf n).norm (integrable_const _)
        filter_upwards [hb n] with θ hθ
        exact swBoxNorm hT (g n θ) hθ
      _ = _ := by simp
  unfold blend
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hf hsum]
  congr 1
  apply tsum_congr
  intro n
  unfold f
  rw [integral_const_mul, integral_integral_swap (hi n)]

theorem pdSwap {T : ℝ} (hT : 0 < T) {F : (ℝ → Y) → ℝ} (hF : JL T F)
    {η lam : ℝ} (he : 0 < η) (he' : η ≤ 1) (hl : 0 ≤ lam) (hl' : lam ≤ 1)
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → Y} (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, State (P θ))
    (mov : ∀ {G H : List Y → ℝ}, observable G → observable H → ∀ {ε : ℝ}, 0 ≤ ε →
      (∀ z, |G z - H z| ≤ ε) → ∀ (n : ℕ) (x : Y), State x →
      |rp η lam G n [] x - rp η lam H n [] x| ≤ ε) :
    (∫ θ, blend T (fun n t => rp η lam (useF F t) n [] (P θ)) ∂ν) =
    blend T (fun n t => ∫ θ, rp η lam (useF F t) n [] (P θ) ∂ν) := by
  refine swBlend hT (fun n θ t => rp η lam (useF F t) n [] (P θ)) ?_ ?_
  · intro n
    filter_upwards [hs] with θ hθ
    exact fun t => rp_bound hl hl' (thObs hF t) n [] _ hθ
  · intro n
    have : IsFiniteMeasure (volume.restrict (box (n := n) T)) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    refine swIntegrable hP hs (fun t => rp η lam (useF F t) n [])
      (fun t => rp_bound hl hl' (thObs hF t) n []) (fun t => ?_) ?_
    · exact Usha411.pathContinuous (by positivity : 0 ≤ 1 + 2*1*(n:ℝ))
        (rp_lip he.le he' hl hl' (thObs hF t) n [])
    · filter_upwards [thTime (n := n) hT hF] with t ht
      intro ε hε
      filter_upwards [ht ε hε] with v hv
      exact mov (thObs hF v) (thObs hF t) hε.le hv n

lemma avBoxFinite {n : ℕ} (T : ℝ) :
    volume (box (n := n) T) < ⊤ :=
  isCompact_Icc.measure_lt_top

lemma avBoxReal {n : ℕ} {T : ℝ} (hT : 0 < T) :
    volume.real (box (n := n) T) = T ^ n := by
  have h : (0 : Fin n → ℝ) ≤ (fun _ => T) := fun _ => hT.le
  rw [measureReal_def, box, Real.volume_Icc_pi_toReal h]
  simp

def avTerm (T : ℝ) (n : ℕ) (f : (Fin n → ℝ) → ℝ) :=
  (1 / (n.factorial : ℝ)) * ∫ t in box T, f t

lemma avTermBound {n : ℕ} {T : ℝ} (hT : 0 < T) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ t, |f t| ≤ 2) :
    ‖avTerm T n f‖ ≤ 2 * (T^n / (n.factorial : ℝ)) := by
  have h := norm_setIntegral_le_of_norm_le_const (f := f) (avBoxFinite T)
    (fun t _ => (Real.norm_eq_abs _).trans_le (hf t))
  rw [avBoxReal hT] at h
  have hp : (0 : ℝ) ≤ 1 / (n.factorial : ℝ) := by positivity
  rw [avTerm, norm_mul, Real.norm_eq_abs (1 / _), abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by ring)

lemma avTermSum {T : ℝ} (hT : 0 < T) (f : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (hf : ∀ n t, |f n t| ≤ 2) :
    Summable (fun n => avTerm T n (f n)) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial T).mul_left 2)
    (fun n => avTermBound hT (hf n))

lemma avAvgSeries {d l : ℕ} (s : ℝ) (g : ℕ → Equiv.Perm (X d l) → ℝ)
    (hg : ∀ σ, Summable (fun n => g n σ)) :
    TorusModel.avg d l s (fun σ => ∑' n, g n σ) = ∑' n, TorusModel.avg d l s (g n) := by
  simp_rw [avg_eq_sum_avgWeight]
  rw [Summable.tsum_finsetSum (f := fun σ n => avgWeight d l s σ * g n σ)
    (s := Finset.univ) (fun σ _ => (hg σ).mul_left _)]
  simp_rw [tsum_mul_left]

lemma avAvgIntegrable {d l n : ℕ} {T : ℝ} (s : ℝ)
    (g : (Fin n → ℝ) → Equiv.Perm (X d l) → ℝ)
    (hg : ∀ σ, IntegrableOn (fun t => g t σ) (box T) volume) :
    IntegrableOn (fun t => TorusModel.avg d l s (g t)) (box T) volume := by
  simp_rw [avg_eq_sum_avgWeight]
  unfold IntegrableOn at *
  exact integrable_finsetSum (f := fun σ t => avgWeight d l s σ * g t σ) _
    (fun σ _ => (hg σ).const_mul _)

lemma avAvgTerm {d l n : ℕ} {T : ℝ} (s : ℝ)
    (g : (Fin n → ℝ) → Equiv.Perm (X d l) → ℝ)
    (hg : ∀ σ, IntegrableOn (fun t => g t σ) (box T) volume) :
    TorusModel.avg d l s (fun σ => avTerm T n (fun t => g t σ)) =
      avTerm T n (fun t => TorusModel.avg d l s (g t)) := by
  unfold avTerm
  rw [avg_mul_const]
  simp_rw [avg_eq_sum_avgWeight]
  unfold IntegrableOn at hg
  rw [integral_finsetSum (f := fun σ t => avgWeight d l s σ * g t σ) _
    (fun σ _ => (hg σ).const_mul _)]
  simp_rw [integral_const_mul]

lemma avBlendSwap {d l : ℕ} {T : ℝ} (hT : 0 < T) (s : ℝ)
    (g : ∀ n : ℕ, (Fin n → ℝ) → Equiv.Perm (X d l) → ℝ)
    (bg : ∀ n t σ, |g n t σ| ≤ 2)
    (mg : ∀ n σ, IntegrableOn (fun t => g n t σ) (box T) volume) :
    TorusModel.avg d l s (fun σ => blend T (fun n t => g n t σ)) =
      blend T (fun n t => TorusModel.avg d l s (g n t)) := by
  change TorusModel.avg d l s (fun σ => Real.exp (-T) * ∑' n, avTerm T n (fun t => g n t σ)) =
    Real.exp (-T) * ∑' n, avTerm T n (fun t => TorusModel.avg d l s (g n t))
  rw [avg_mul_const, avAvgSeries s (fun n σ => avTerm T n (fun t => g n t σ))
    (fun σ => avTermSum hT (fun n t => g n t σ) (fun n t => bg n t σ))]
  exact congrArg (Real.exp (-T) * ·) (tsum_congr fun n => avAvgTerm s (g n) (mg n))

lemma avTermDiff {T : ℝ} {n : ℕ} {f g : (Fin n → ℝ) → ℝ}
    (mf : IntegrableOn f (box T) volume) (mg : IntegrableOn g (box T) volume) :
    ‖avTerm T n f - avTerm T n g‖ ≤ avTerm T n (fun t => |f t - g t|) := by
  have hp : (0 : ℝ) ≤ 1 / (n.factorial : ℝ) := by positivity
  unfold avTerm
  rw [← mul_sub, ← integral_sub mf mg, norm_mul, Real.norm_eq_abs (1 / _), abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_left _ hp
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := volume.restrict (box T)) (fun t => f t - g t))

lemma avBlendDiff {T : ℝ} (hT : 0 < T) (f g : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (bf : ∀ n t, |f n t| ≤ 1) (bg : ∀ n t, |g n t| ≤ 1)
    (mf : ∀ n, IntegrableOn (f n) (box T) volume)
    (mg : ∀ n, IntegrableOn (g n) (box T) volume) :
    |blend T f - blend T g| ≤ blend T (fun n t => |f n t - g n t|) := by
  have sf := avTermSum hT f (fun n t => (bf n t).trans one_le_two)
  have sg := avTermSum hT g (fun n t => (bg n t).trans one_le_two)
  have sd := avTermSum hT (fun n t => |f n t - g n t|) (fun n t => by
    rw [abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (bf n t) (bg n t)).trans_eq (by norm_num)))
  rw [blend, blend, blend, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  change |(∑' n, avTerm T n (f n)) - ∑' n, avTerm T n (g n)| ≤
    ∑' n, avTerm T n (fun t => |f n t - g n t|)
  rw [← sf.tsum_sub sg, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (sf.sub sg).norm).trans
    ((sf.sub sg).norm.tsum_le_tsum (fun n => avTermDiff (mf n) (mg n)) sd)

lemma avBlendConverge {T : ℝ} (hT : 0 < T)
    (f : ℕ → ∀ n : ℕ, (Fin n → ℝ) → ℝ) (r : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (bf : ∀ᶠ l in atTop, ∀ n t, |f l n t| ≤ 2)
    (mf : ∀ l n, IntegrableOn (f l n) (box T) volume)
    (cf : ∀ n t, Tendsto (fun l => f l n t) atTop (𝓝 (r n t))) :
    Tendsto (fun l => blend T (f l)) atTop (𝓝 (blend T r)) := by
  have hterm (n : ℕ) : Tendsto (fun l => avTerm T n (f l n)) atTop (𝓝 (avTerm T n (r n))) := by
    unfold avTerm
    refine Tendsto.const_mul _ ?_
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
      (Eventually.of_forall (fun l => (mf l n).aestronglyMeasurable)) ?_
      (integrableOn_const (avBoxFinite T).ne) (Eventually.of_forall (cf n))
    filter_upwards [bf] with _l hl
    exact Eventually.of_forall (fun t => (Real.norm_eq_abs _).trans_le (hl n t))
  exact (tendsto_tsum_of_dominated_convergence
    (f := fun l n => avTerm T n (f l n)) (g := fun n => avTerm T n (r n))
    ((Real.summable_pow_div_factorial T).mul_left 2) hterm
    (bf.mono fun _ hl n => avTermBound hT (hl n))).const_mul (Real.exp (-T))

lemma avBlendLimit {d : ℕ} {T : ℝ} (hT : 0 < T)
    {s : ℕ → ℝ} (hs : ∀ᶠ l in atTop, 0 ≤ s l)
    (A : ∀ l n : ℕ, (Fin n → ℝ) → Equiv.Perm (X d l) → ℝ)
    (R : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (ba : ∀ l n t σ, |A l n t σ| ≤ 2)
    (ma : ∀ l n σ, IntegrableOn (fun t => A l n t σ) (box T) volume)
    (ca : ∀ n t, Tendsto (fun l => TorusModel.avg d l (s l) (A l n t)) atTop (𝓝 (R n t))) :
    Tendsto (fun l => TorusModel.avg d l (s l) (fun σ => blend T (fun n t => A l n t σ)))
      atTop (𝓝 (blend T R)) := by
  have hb : ∀ᶠ l in atTop, ∀ n t, |TorusModel.avg d l (s l) (A l n t)| ≤ 2 := by
    filter_upwards [hs] with l hl
    exact fun n t => (avg_abs_le d l hl (A l n t)).trans
      (avg_le_const d l (s l) 2 hl _ (ba l n t))
  have lim := avBlendConverge hT (fun l n t => TorusModel.avg d l (s l) (A l n t)) R hb
    (fun l n => avAvgIntegrable (s l) (A l n) (ma l n)) ca
  exact lim.congr' (Eventually.of_forall fun l =>
    (avBlendSwap hT (s l) (A l) (ba l) (ma l)).symm)

theorem blendLimits {d : ℕ} {T : ℝ} (hT : 0 < T)
    {s : ℕ → ℝ} (hs : ∀ᶠ l in atTop, 0 ≤ s l)
    (A I : ∀ l n : ℕ, (Fin n → ℝ) → Equiv.Perm (X d l) → ℝ)
    (R : ∀ n : ℕ, (Fin n → ℝ) → ℝ)
    (ba : ∀ l n t σ, |A l n t σ| ≤ 1)
    (bi : ∀ l n t σ, |I l n t σ| ≤ 1)
    (ma : ∀ l n σ, IntegrableOn (fun t => A l n t σ) (box T) volume)
    (mi : ∀ l n σ, IntegrableOn (fun t => I l n t σ) (box T) volume)
    (c1 : ∀ n t, Tendsto (fun l => avg d l (s l) (fun σ => |A l n t σ-I l n t σ|)) atTop (𝓝 0))
    (c2 : ∀ n t, Tendsto (fun l => avg d l (s l) (A l n t)) atTop (𝓝 (R n t))) :
    Tendsto (fun l => avg d l (s l) (fun σ =>
      |blend T (fun n t => A l n t σ) - blend T (fun n t => I l n t σ)|)) atTop (𝓝 0) ∧
    Tendsto (fun l => avg d l (s l) (fun σ => blend T (fun n t => A l n t σ))) atTop
      (𝓝 (blend T R)) := by
  constructor
  · let B := fun (l n : ℕ) (t : Fin n → ℝ) (σ : Equiv.Perm (X d l)) =>
      |A l n t σ - I l n t σ|
    have bb (l n : ℕ) (t : Fin n → ℝ) (σ : Equiv.Perm (X d l)) : |B l n t σ| ≤ 2 := by
      dsimp only [B]
      rw [abs_abs]
      exact (abs_sub _ _).trans ((add_le_add (ba l n t σ) (bi l n t σ)).trans_eq (by norm_num))
    have mb (l n : ℕ) (σ : Equiv.Perm (X d l)) :
        IntegrableOn (fun t => B l n t σ) (box T) volume :=
      (Integrable.sub (ma l n σ) (mi l n σ)).abs
    have lim := avBlendLimit hT hs B (fun _ _ => 0) bb mb c1
    rw [show blend T (fun _ _ => 0) = 0 by simp [blend]] at lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
    · filter_upwards [hs] with l hl
      exact avg_nonneg d l hl fun _ => abs_nonneg _
    · filter_upwards [hs] with l hl
      exact avg_mono d l (s l) hl _ _ fun σ =>
        avBlendDiff hT (fun n t => A l n t σ) (fun n t => I l n t σ)
          (fun n t => ba l n t σ) (fun n t => bi l n t σ) (fun n => ma l n σ) (fun n => mi l n σ)
  · exact avBlendLimit hT hs A R (fun l n t σ => (ba l n t σ).trans one_le_two) ma c2



lemma contInt {n : ℕ} (T : ℝ) (g : (Fin n → ℝ) → ℝ) (hb : ∀ t, |g t| ≤ 1)
    (hc : ∀ᵐ t ∂volume.restrict (box T), ContinuousAt g t) : IntegrableOn g (box T) volume := by
  let μ := (volume : Measure (Fin n → ℝ)).restrict (box T)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (avBoxFinite T).ne
  obtain ⟨E,hE,hEm,hE0⟩ := exists_measurable_superset_of_null (ae_iff.mp hc)
  have hgood : ∀ᵐ t ∂μ, t ∈ Eᶜ := by
    rw [ae_iff]
    simpa [μ] using hE0
  have hcont : ContinuousOn g Eᶜ := fun t ht =>
    (show ContinuousAt g t from Classical.byContradiction fun h => ht (hE h)).continuousWithinAt
  have hm := hcont.aemeasurable (μ := μ) hEm.compl
  rw [Measure.restrict_eq_self_of_ae_mem hgood] at hm
  show Integrable g μ
  exact Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun t => (Real.norm_eq_abs _).trans_le (hb t))

lemma contReal {d l n : ℕ} {T : ℝ} {F : (ℝ → Y) → ℝ} (hT : 0 < T) (hF : JL T F)
    (σ : Equiv.Perm (X d l)) :
    IntegrableOn (fun t : Fin n → ℝ => actual d l (useF F t) n σ) (box T) volume := by
  unfold actual IntegrableOn
  apply Integrable.div_const
  apply integrable_finsetSum
  intro e _
  apply contInt T _ (fun t => (thObs hF t).1 _)
  filter_upwards [thTime (n := n) hT hF] with t ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht _ (half_pos hε)] with v hv
  rw [Real.dist_eq]
  exact (hv _).trans_lt (half_lt_self hε)

lemma contIdeal {d l n : ℕ} {T : ℝ} {F : (ℝ → Y) → ℝ} (hT : 0 < T) (hF : JL T F)
    {η p : ℝ} (he : 0 < η) (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (σ : Equiv.Perm (X d l)) :
    IntegrableOn (fun t : Fin n → ℝ => ip η p (useF F t) n [] (ranks d l σ)) (box T) volume := by
  apply contInt T _ (fun t => ip_bound he.le he' hp hp' (thObs hF t) n [] _ (rank_state σ))
  filter_upwards [thTime (n := n) hT hF] with t ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht _ (half_pos hε)] with v hv
  rw [Real.dist_eq]
  exact (testMove he he' hp hp' (thObs hF v) (thObs hF t)
    (half_pos hε).le hv n _ (rank_state σ)).1.trans_lt (half_lt_self hε)

theorem transfer {d : ℕ} {s : ℕ → ℝ} (hs : ∀ᶠ l in atTop, 0 ≤ s l)
    (A I : ∀ l, Equiv.Perm (X d l) → ℝ) {r : ℝ}
    (h : Tendsto (fun l => avg d l (s l) (fun σ => |A l σ - I l σ|)) atTop (𝓝 0))
    (hI : Tendsto (fun l => avg d l (s l) (I l)) atTop (𝓝 r)) :
    Tendsto (fun l => avg d l (s l) (A l)) atTop (𝓝 r) := by
  have low := hI.sub h
  have high := hI.add h
  rw [sub_zero] at low
  rw [add_zero] at high
  have hv : ∀ᶠ l in atTop, |avg d l (s l) (A l) - avg d l (s l) (I l)| ≤
      avg d l (s l) (fun σ => |A l σ - I l σ|) := by
    filter_upwards [hs] with l hl
    rw [← PoissonInsertion.avg_sub]
    exact PoissonInsertion.avg_abs_le d l hl _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [hv] with l hl
    linarith [(abs_le.mp hl).1]
  · filter_upwards [hv] with l hl
    linarith [(abs_le.mp hl).2]

def realVal (d l : ℕ) (T : ℝ) (F : (ℝ → Y) → ℝ) (σ : Equiv.Perm (X d l)) :=
  blend T (fun n t => actual d l (fun z => F (path t z)) n σ)
def idealVal (T η p : ℝ) (F : (ℝ → Y) → ℝ) (x : Y) :=
  blend T (fun n t => Path765.ideal η p (fun z => F (path t z)) n x)

theorem sameReal {d l : ℕ} (T : ℝ) (F : (ℝ → Y) → ℝ) (σ : Equiv.Perm (X d l)) :
    realVal d l T F σ = blend T (fun n t => actual d l (useF F t) n σ) := by
  unfold realVal
  apply congrArg (blend T)
  funext n t
  unfold actual
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  symm
  apply unclip
  intro x hx
  rw [List.mem_ofFn] at hx
  obtain ⟨i,rfl⟩ := hx
  exact rank_state _

theorem winEnd {d : ℕ} (hd : 3 ≤ d) {s : ℕ → ℝ} {M D c : ℝ}
    (hs : ∀ᶠ l in atTop, 0 ≤ s l) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (s l) M D c)
    (hD : 0 < D) (hc : 0 < c)
    {η p : ℝ} (he' : η ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hu : Tendsto (fun l => eta_L d l (s l)) atTop (𝓝 η))
    (hq : Tendsto (fun l => lambda_ball d l (by omega) (R_ball_param l) (a_loc l) (s l))
      atTop (𝓝 p))
    {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {U P : Θ → Y} (hU : Measurable U) (hP : Measurable P)
    (hu₀ : ∀ θ i, 0 < U θ i ∧ U θ i < 1)
    (hlaw : ∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
      (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i)
    (hp₀ : ∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
      ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j))
    (T : ℝ) (hT : 0 < T) (F : (ℝ → Y) → ℝ) (hF : JL T F) :
    Tendsto (fun l => avg d l (s l) (fun σ =>
      |realVal d l T F σ - idealVal T η p F (ranks d l σ)|)) atTop (𝓝 0) ∧
    Tendsto (fun l => avg d l (s l) (fun σ => realVal d l T F σ)) atTop
      (𝓝 (∫ θ, idealVal T η p F (scl η (P θ)) ∂ν)) := by
  have he4 : 1/4 ≤ η := ge_of_tendsto hu (sp.mono fun l h => h.heta_lo)
  have he : 0 < η := by linarith
  have he8 : 1/8 ≤ η := by linarith
  let A := fun l n (t : Fin n → ℝ) => actual d l (useF F t) n
  let I := fun l n (t : Fin n → ℝ) σ => ip η p (useF F t) n [] (ranks d l σ)
  let R := fun n (t : Fin n → ℝ) => ∫ θ, rp η p (useF F t) n [] (P θ) ∂ν
  have c1 : ∀ n t, Tendsto (fun l => avg d l (s l) (fun σ =>
      |A l n t σ - I l n t σ|)) atTop (𝓝 0) :=
    fun n t => condSeq hd hs sp hD hc he.le he' hp hp' (zZero d hd) hu hq (thObs hF t) n
  have c2 : ∀ n t, Tendsto (fun l => avg d l (s l) (A l n t)) atTop (𝓝 (R n t)) := by
    intro n t
    apply transfer hs (fun l => A l n t) (fun l => I l n t) (c1 n t)
    exact pdSeq hd hs sp hD he8 he' hp hp' (speedSeq hd sp (zZero d hd)) hu
      hU hP hu₀ hlaw hp₀ (thObs hF t) n
  have lim := blendLimits hT hs A I R
    (fun l n t σ => actual_bound hd _ (thObs hF t) n σ)
    (fun l n t σ => ip_bound he.le he' hp hp' (thObs hF t) n [] _ (rank_state σ))
    (fun l n σ => contReal hT hF σ) (fun l n σ => contIdeal hT hF he he' hp hp' σ) c1 c2
  have eI : ∀ l σ, idealVal T η p F (ranks d l σ) = blend T (fun n t => I l n t σ) := by
    intro l σ
    unfold idealVal
    apply congrArg (blend T)
    funext n t
    exact original he he' hp hp' F t (thObs hF t) _ (rank_state σ)
  have hst := RefreshPath.initial_states hu₀ hlaw hp₀
  have ePD : (∫ θ, idealVal T η p F (scl η (P θ)) ∂ν) = blend T R := by
    refine Eq.trans ?_ (pdSwap hT hF he he' hp hp' hP hst
      (fun {G H} hG hH {ε} hε hdiff n x hx => (testMove he he' hp hp' hG hH hε hdiff n x hx).2))
    refine integral_congr_ae ?_
    filter_upwards [hst] with θ ht
    unfold idealVal
    apply congrArg (blend T)
    funext n t
    exact scaled he he' hp hp' F t (thObs hF t) _ ht
  simp only [sameReal, eI, ePD]
  exact lim
end Win490
end

open Win490


theorem Conjectures.EdgePublic.TothTimedInterchangeJoneWindow : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := (Fin d → ℤ)
let E := X × Fin d
let tip := fun e : E => fun j : Fin d => e.1 j + (if j = e.2 then 1 else 0)
let touches := fun (e : E) (x : X) => x = e.1 ∨ x = tip e
∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
  (bells : E → Ω → Finset ℝ),
let count := fun (e : E) (s t : ℝ) (ω : Ω) =>
  ((bells e ω).filter (fun u => s < u ∧ u ≤ t)).card
(∀ e ω, ∀ u ∈ bells e ω, 0 < u ∧ u ≤ β) →
(∀ e s t, Measurable (count e s t)) →
(∀ (n : ℕ) (edge : Fin n → E) (a b : Fin n → ℝ) (k : Fin n → ℕ),
  (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β) →
  (∀ i j, i ≠ j → edge i = edge j → b i ≤ a j ∨ b j ≤ a i) →
  (μ {ω | ∀ i, count (edge i) (a i) (b i) ω = k i}).toReal =
    ∏ i, (Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))) →
let quiet := fun (ω : Ω) (x : X) (s t : ℝ) =>
  ∀ e, touches e x → ∀ u ∈ bells e ω, s < u → u < t → False
let step := fun (ω : Ω) (p r : ℝ × X) =>
  p.1 < r.1 ∧ quiet ω p.2 p.1 r.1 ∧
    ∃ e, r.1 ∈ bells e ω ∧ ((p.2 = e.1 ∧ r.2 = tip e) ∨ (p.2 = tip e ∧ r.2 = e.1))

∀ π : ℝ → Ω → Equiv.Perm X,
(∀ t x, Measurable (fun ω => π t ω x)) →
(∀ t : ℝ, 0 ≤ t → t ≤ β →
 μ {ω | ¬ (∀ x y, π t ω x = y ↔
   (∃ a : ℝ, a ≤ t ∧ Relation.ReflTransGen (step ω) (0,x) (a,y) ∧
    ∀ e, touches e y → ∀ u ∈ bells e ω, u ≤ t → u ≤ a))} = 0) →
let orbit := fun ω n (x : X) => Nat.iterate (π β ω : X → X) n x
let hit := fun ω (T : Finset X) x y (j : ℕ) =>
  0 < j ∧ orbit ω j x = y ∧ ∀ k : ℕ, 0 < k → k < j → orbit ω k x ∉ T
let free := fun ω x => ∀ k : ℕ, 0 < k → orbit ω k x ≠ x

let η := (μ {ω | free ω 0}).toReal

∀ i : Fin d,
let y : X := fun j => if j = i then 1 else 0
let one := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k 0 = y
let two := fun ω => free ω 0 ∧ free ω y ∧ ∃ k : ℕ, orbit ω k y = 0
let rho := (μ {ω | one ω ∨ two ω}).toReal
let mix := (μ {ω | free ω 0 ∧ ¬ free ω y}).toReal
let lam := (μ {ω | free ω 0 ∧ free ω y ∧ ¬ one ω ∧ ¬ two ω}).toReal

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (Θ : Type) [MeasurableSpace Θ] (ν : MeasureTheory.Measure Θ) [MeasureTheory.IsProbabilityMeasure ν]
  (U P : Θ → ℕ → ℝ),
Measurable U → Measurable P →
(∀ θ i, 0 < U θ i ∧ U θ i < 1) →
(∀ (n : ℕ) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (0:ℝ) 1) →
 (ν {θ | ∀ i, U θ i.val ≤ t i}).toReal = ∏ i, t i) →
(∀ θ, Antitone (P θ) ∧ ∃ e : Equiv.Perm ℕ,
 ∀ i, P θ i = U θ (e i) * ∏ j ∈ Finset.range (e i), (1-U θ j)) →

let Y := ℕ → ℝ
let sort := fun (x : Y) (n : ℕ) => sSup {t : ℝ | 0 < t ∧
 ∃ e : Fin (n+1) → ℕ, Function.Injective e ∧ ∀ i, t ≤ x (e i)}

let prob := fun (x : Y) (i : ℕ) => min (x i) (max 0 (η-∑ j ∈ Finset.range i, x j))/η
let kernel := fun (f : Y → ℝ) (x : Y) =>
 f x + lam * ∑' i, ∑' j, prob x i*prob x j*((if i = j then
   ∫ t in (0:ℝ)..1, f (sort (fun k => if k = 0 then t*x i else if k-1 = i then (1-t)*x i else x (k-1)))
  else f (sort (fun k => if k = i then x i+x j else if k = j then 0 else x k))) - f x)

∀ T : ℝ, 0 < T → ∀ F : (ℝ → Y) → ℝ, (∀ p, |F p| ≤ 1) →
(∀ p q (φ : ℝ ≃o ℝ) (u : ℝ), 0 ≤ u → φ 0 = 0 → φ T = T →
 (∀ t ∈ Set.Icc (0:ℝ) T, |φ t-t| ≤ u ∧ ∀ i, |p t i-q (φ t) i| ≤ u) →
 |F p-F q| ≤ u) →
let path := fun (n : ℕ) (t : Fin n → ℝ) (z : List Y) => fun u : ℝ =>
 (z[((Finset.univ.filter (fun i => t i ≤ u)).card)]?).getD 0
let box := fun n => Set.Icc (0:Fin n → ℝ) (fun _ => T)
let ideal := fun (x : Y) =>
 Real.exp (-T) * ∑' n : ℕ, (1/(n.factorial:ℝ)) *
 ∫ t in box n,
  let go := fun (h : List Y → Y → ℝ) (p : List Y) (z : Y) => kernel (h (p ++ [z])) z
  (go^[n] (fun p z => F (path n t (p ++ [z])))) [] x
let act := fun l (σ : Equiv.Perm (X l)) =>
 Real.exp (-T) * ∑' n : ℕ, (1/(n.factorial:ℝ)) * ∫ t in box n,
 (∑ e : Fin n → E l, F (path n t (List.ofFn (fun j : Fin (n+1) => ranks l
   ((((List.finRange n).take j.val).map (fun i => step l (e i))).reverse.prod*σ))))) /
   ((d:ℝ)*V l)^n
∀ (s : ℕ → ℝ), Filter.Tendsto s Filter.atTop (nhds β) →
∀ a : ℝ,
let start := fun l => s l + a/((d:ℝ)*V l)
Filter.Tendsto (fun l => avg l (start l) (fun σ => |act l σ-ideal (ranks l σ)|))
 Filter.atTop (nhds 0) ∧
Filter.Tendsto (fun l => avg l (start l) (act l))
 Filter.atTop (nhds (∫ θ, ideal (fun j => η*P θ j) ∂ν)))) := by

  classical
  intro d hd
  obtain ⟨b,hb,hw⟩ := exists_window_params_spec hd
  have hb1 : 1 < b := by linarith [sixteen_le_β₀_Q5 d]
  refine ⟨b+1, by linarith, ?_⟩
  intro β hβ X₀ E₀ tip touches Ω m μ hμ bells count hr hm hpois quiet st
    π hπ hpath orbit hit free η i y one two rho mix lam
    X₁ E₁ V₁ st₁ net₁ avg₁ len₁ above₁ ranks₁ Θ mθ ν hν U P hU hP hu hlaw hPP
    Y sort prob kernel T hT F hf hj path box ideal act s hs a start
  have hβ1 : 1 < β := by linarith
  obtain ⟨D,c,N,hD,hc,_,spec⟩ := hw (M := β+1) (by linarith)
  have hv : Tendsto (fun l : ℕ => (V d l : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun l => show l ≤ V d l from
      (show l ≤ l+3 by omega).trans (Nat.le_self_pow (by omega : d ≠ 0) _)) tendsto_id
  have hx : Tendsto start atTop (𝓝 β) := by
    have e := hs.add ((hv.const_mul_atTop (show 0 < (d:ℝ) by exact_mod_cast
      (by omega : 0 < d))).const_div_atTop a)
    rw [add_zero] at e
    exact e
  have hh := hx.eventually (Ioo_mem_nhds (show b < β by linarith) (show β < β+1 by linarith))
  have sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd (start l) (β+1) D c := by
    filter_upwards [hh,eventually_ge_atTop N] with l h hN
    exact spec l _ hN h.1.le h.2.le
  have hz : ∀ᶠ l in atTop, 0 ≤ start l :=
    hh.mono (fun l h => (zero_le_one.trans hb1.le).trans h.1.le)
  obtain ⟨huL,hqL⟩ := varParams d hd β hβ1 (by linarith) start hx sp hD
    Ω μ bells hr hm hpois π hπ hpath i
  exact winEnd hd hz sp hD hc (η := η) (p := lam) measureReal_le_one ENNReal.toReal_nonneg
    measureReal_le_one huL hqL hU hP hu hlaw hPP T hT F ⟨hf,hj⟩
