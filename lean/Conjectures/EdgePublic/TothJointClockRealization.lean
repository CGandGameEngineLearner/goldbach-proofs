import Mathlib
import Conjectures.EdgePublic.TothOpenBridgeCommonLaw.InfiniteVolume
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
namespace Clock484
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

end Clock484
end

theorem Conjectures.EdgePublic.TothJointClockRealization : (by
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
  obtain ⟨μ,hμ,bells,hr,hm,hp⟩ := Clock484.combine d β hβ
  exact ⟨μ,hμ,bells,hr,hm,hp,Clock484.realize (by omega) μ bells hr hm hp⟩
