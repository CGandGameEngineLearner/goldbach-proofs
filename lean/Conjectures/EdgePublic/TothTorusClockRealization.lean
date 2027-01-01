import Mathlib

open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal NNReal
noncomputable section
namespace TorusRingsAF

-- The Poisson generating function and characteristic-function uniqueness argument
-- adapt the corresponding steps in the verified TothJointClockRealization proof.
abbrev Sample (α : Type) := ℕ × (ℕ → α)
def law {α : Type} [MeasurableSpace α] (r : ℝ) (μ : Measure α) : Measure (Sample α) :=
  (poissonMeasure r.toNNReal).prod (Measure.infinitePi (fun _ : ℕ => μ))
def count {α : Type} (s : Sample α) (B : Set α) :=
  ((Finset.range s.1).filter (fun j => s.2 j ∈ B)).card
def mass (t : ℝ) (k : ℕ) := Real.exp (-t) * t ^ k / (Nat.factorial k : ℝ)

theorem countMeas {α : Type} [MeasurableSpace α] {B : Set α} (h : MeasurableSet B) :
    Measurable (fun s : Sample α => count s B) := by
  apply measurable_from_prod_countable_right
  intro n
  simp only [count, Finset.card_filter]
  refine Finset.measurable_fun_sum _ (fun i _ => ?_)
  exact Measurable.ite ((measurable_pi_apply i) h) measurable_const measurable_const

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

theorem pgfProduct {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℂ)
    (hf : Measurable f) (n : ℕ) :
    (∫ x : ℕ → α, ∏ j ∈ Finset.range n, f (x j)
      ∂Measure.infinitePi (fun _ : ℕ => μ)) = (∫ y, f y ∂μ) ^ n := by
  have hi : iIndepFun (fun j (x : ℕ → α) => f (x j))
      (Measure.infinitePi (fun _ : ℕ => μ)) :=
    iIndepFun_infinitePi (Ω := fun _ : ℕ => α) (𝓧 := fun _ => ℂ)
      (X := fun _ => f) (P := fun _ => μ) (fun _ => hf)
  have hp := hi.precomp (Fin.val_injective (n := n))
  have he (j : ℕ) :
      (∫ x : ℕ → α, f (x j) ∂Measure.infinitePi (fun _ : ℕ => μ)) = ∫ y, f y ∂μ := by
    rw [← integral_map (measurable_pi_apply j).aemeasurable hf.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  have hr (x : ℕ → α) := (Fin.prod_univ_eq_prod_range (fun j => f (x j)) n).symm
  simp_rw [hr]
  rw [hp.integral_fun_prod_eq_prod_integral
    (fun i => (hf.comp (measurable_pi_apply i.val)).aestronglyMeasurable)]
  simp_rw [he]
  simp

theorem pgfMix {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 < β) (f : α → ℂ) (hf : Measurable f)
    (hn : ∀ y, ‖f y‖ = 1) :
    (∫ s, ∏ j ∈ Finset.range s.1, f (s.2 j) ∂law β μ) =
      Complex.exp (-(β : ℂ) + β * ∫ y, f y ∂μ) := by
  have hm : Measurable fun s : Sample α => ∏ j ∈ Finset.range s.1, f (s.2 j) := by
    apply measurable_from_prod_countable_right
    intro n
    exact Finset.measurable_fun_prod (Finset.range n) (fun j _ => hf.comp (measurable_pi_apply j))
  have hi : Integrable (fun s : Sample α => ∏ j ∈ Finset.range s.1, f (s.2 j)) (law β μ) := by
    unfold law
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun s => by simp [norm_prod, hn]
  unfold law at hi ⊢
  rw [integral_prod _ hi]
  simp_rw [pgfProduct μ f hf]
  exact pgfPow β hβ _

theorem viaCF (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ι : Type) [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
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
    simpa only [ν, Real.coe_toNNReal _ (hw i)] using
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
    poissonMeasure_real_singleton, Real.coe_toNNReal _ (hw i)]
  rfl

section
variable {α ι : Type} [Fintype ι]

def oneMark (B : ι → Set α) (t : ι → ℝ) (x : α) : ℂ :=
  ∏ i, if x ∈ B i then Complex.exp ((t i : ℂ) * Complex.I) else 1

theorem oneMeas [MeasurableSpace α] {B : ι → Set α} (hB : ∀ i, MeasurableSet (B i))
    (t : ι → ℝ) : Measurable (oneMark B t) := by
  unfold oneMark
  refine Finset.measurable_fun_prod _ (fun i _ => ?_)
  exact Measurable.ite (p := fun x => x ∈ B i) (hB i) measurable_const measurable_const

theorem oneNorm (B : ι → Set α) (t : ι → ℝ) (x : α) : ‖oneMark B t x‖ = 1 := by
  rw [oneMark, norm_prod]
  apply Finset.prod_eq_one
  intro i _
  split
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact norm_one

theorem expand {B : ι → Set α} (hd : Pairwise (Function.onFun Disjoint B))
    (t : ι → ℝ) (x : α) :
    oneMark B t x = 1 + ∑ i, (B i).indicator
      (fun _ => Complex.exp ((t i : ℂ) * Complex.I) - 1) x := by
  unfold oneMark
  by_cases hx : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := hx
    have hn : ∀ j, j ≠ i → x ∉ B j :=
      fun _ hji hj => Set.disjoint_left.mp (hd hji) hj hi
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => ite_eq_right (hn j hj)),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
          (fun j _ hj => Set.indicator_of_notMem (hn j hj) _),
        ite_eq_left hi, Set.indicator_of_mem hi]
    ring
  · have hn : ∀ i, x ∉ B i := fun i h => hx ⟨i,h⟩
    rw [Finset.prod_eq_one (fun i _ => ite_eq_right (hn i)),
        Finset.sum_eq_zero (fun i _ => Set.indicator_of_notMem (hn i) _), add_zero]

theorem factors (B : ι → Set α) (t : ι → ℝ) (s : Sample α) :
    (∏ i, Complex.exp ((count s (B i) : ℂ) * (t i : ℂ) * Complex.I)) =
      ∏ j ∈ Finset.range s.1, oneMark B t (s.2 j) := by
  rw [show (∏ j ∈ Finset.range s.1, oneMark B t (s.2 j)) =
      ∏ i, ∏ j ∈ Finset.range s.1, if s.2 j ∈ B i
        then Complex.exp ((t i : ℂ) * Complex.I) else 1 from Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_assoc, Complex.exp_nat_mul, ← Finset.prod_filter, Finset.prod_const]
  rfl

variable [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]

theorem oneMean {B : ι → Set α} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (t : ι → ℝ) :
    (∫ x, oneMark B t x ∂μ) = 1 + ∑ i, (μ.real (B i) : ℂ) *
      (Complex.exp ((t i : ℂ) * Complex.I) - 1) := by
  let g := fun i => (B i).indicator (fun _ => Complex.exp ((t i : ℂ) * Complex.I) - 1)
  have hg (i : ι) (_ : i ∈ Finset.univ) : Integrable (g i) μ :=
    (integrable_const _).indicator (hB i)
  simp_rw [expand hd t]
  rw [integral_add (integrable_const _) (integrable_finsetSum Finset.univ hg),
    integral_finsetSum Finset.univ hg, integral_const, probReal_univ, one_smul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp [g]
  rw [integral_indicator_const _ (hB i), Complex.real_smul]

theorem blockLaw {r : ℝ} (hr : 0 < r) {B : ι → Set α} (hB : ∀ i, MeasurableSet (B i))
    (hd : Pairwise (Function.onFun Disjoint B)) (k : ι → ℕ) :
    (law r μ {s | ∀ i, count s (B i) = k i}).toReal =
      ∏ i, mass (r * μ.real (B i)) (k i) := by
  have : IsProbabilityMeasure (law r μ) := by unfold law; infer_instance
  refine viaCF _ (law r μ) ι (fun i => r * μ.real (B i))
    (fun _ => mul_nonneg hr.le measureReal_nonneg)
    (fun i s => count s (B i)) (fun i => countMeas (hB i)) ?_ k
  intro t
  simp_rw [factors B t]
  rw [pgfMix μ hr _ (oneMeas hB t) (oneNorm B t), oneMean μ hB hd,
    ← Complex.exp_sum, mul_add, mul_one, ← add_assoc, neg_add_cancel, zero_add,
    Finset.mul_sum]
  simp only [Complex.ofReal_mul, mul_assoc]
end

section
variable {E : Type}

abbrev Raw (E : Type) := Sample (E × ℝ)
def times (s : Raw E) (i : ℕ) := (s.2 i).2
def good (T : ℝ) (s : Raw E) :=
  Function.Injective (times s) ∧ ∀ i, times s i ∈ Ioc 0 T
def stamps (s : Raw E) := (Finset.range s.1).image (times s)
def len (T : ℝ) (s : Raw E) := if good T s then (stamps s).card else 0
def time (s : Raw E) (k : ℕ) : ℝ :=
  if h : k < (stamps s).card then (stamps s).orderEmbOfFin rfl ⟨k,h⟩ else 0
def label (s : Raw E) (x : ℝ) := (s.2 (Function.invFun (times s) x)).1
def edge (s : Raw E) (k : ℕ) := label s (time s k)
def tally (T : ℝ) (s : Raw E) (u : E) (A : Set ℝ) :=
  ((Finset.range (len T s)).filter (fun k => edge s k = u ∧ time s k ∈ A)).card

theorem ordered (T : ℝ) (s : Raw E) (k : ℕ) (hk : k < len T s) :
    0 < time s k ∧ time s k ≤ T ∧ ∀ j, j < k → time s j < time s k := by
  by_cases h : good T s
  · rw [len, ite_eq_left h] at hk
    rw [time, dite_eq_left hk]
    have hm := (stamps s).orderEmbOfFin_mem rfl ⟨k,hk⟩
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have hr := h.2 i
    rw [hi] at hr
    refine ⟨hr.1, hr.2, fun j hj => ?_⟩
    rw [time, dite_eq_left (hj.trans hk)]
    exact (stamps s).orderEmbOfFin rfl |>.strictMono (show (⟨j,hj.trans hk⟩ : Fin _) < ⟨k,hk⟩ from hj)
  · simp [len, h] at hk

theorem filterStamps (s : Raw E) (P : ℝ → Prop) [DecidablePred P] :
    ((Finset.range (stamps s).card).filter (fun k => P (time s k))).card =
      ((stamps s).filter P).card := by
  let f := (stamps s).orderEmbOfFin rfl
  have he : Finset.univ.image f = stamps s := (stamps s).image_orderEmbOfFin_univ rfl
  calc
    _ = (Finset.univ.filter (fun i : Fin (stamps s).card => P (f i))).card := by
      rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [time, dite_eq_left i.isLt]
    _ = ((Finset.univ.image f).filter P).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ f.injective]
    _ = _ := by rw [he]

theorem sameFilter (s : Finset ℕ) (p q : ℕ → Prop) (d : DecidablePred p) (e : DecidablePred q)
    (h : ∀ i, p i ↔ q i) : @Finset.filter _ p d s = @Finset.filter _ q e s := by
  have hp : p = q := funext fun i => propext (h i)
  subst q
  rw [Subsingleton.elim d e]

theorem tally_eq (T : ℝ) (s : Raw E) (u : E) (A : Set ℝ) :
    tally T s u A = if good T s then count s ({u} ×ˢ A) else 0 := by
  by_cases h : good T s
  · rw [ite_eq_left h, tally, len, ite_eq_left h]
    refine (filterStamps s (fun x => label s x = u ∧ x ∈ A)).trans ?_
    rw [stamps, Finset.filter_image, Finset.card_image_of_injective _ h.1]
    unfold count
    apply congrArg Finset.card
    refine sameFilter _ _ _ _ _ fun i => ?_
    rw [label, Function.leftInverse_invFun h.1 i]
    rfl
  · simp [tally, len, h]

variable [MeasurableSpace E]

theorem goodMeas (T : ℝ) : MeasurableSet {s : Raw E | good T s} := by
  have ht (i : ℕ) : Measurable fun s : Raw E => times s i :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_snd)
  change MeasurableSet ({s : Raw E | ∀ i j : ℕ, times s i = times s j → i = j} ∩
    {s : Raw E | ∀ i, times s i ∈ Ioc 0 T})
  apply MeasurableSet.inter
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.imp (measurableSet_eq_fun (ht i) (ht j))
      (measurableSet_eq_fun measurable_const measurable_const)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ht i measurableSet_Ioc

theorem tallyMeas [MeasurableSingletonClass E] (T : ℝ) (u : E) {A : Set ℝ}
    (hA : MeasurableSet A) : Measurable (fun s => tally T s u A) := by
  simp only [tally_eq]
  exact Measurable.ite (goodMeas T)
    (countMeas ((measurableSet_singleton u).prod hA)) measurable_const
end

def U (T : ℝ) : Measure ℝ := ProbabilityTheory.cond (volume : Measure ℝ) (Ioc 0 T)

theorem uProb {T : ℝ} (hT : 0 < T) : IsProbabilityMeasure (U T) := by
  apply ProbabilityTheory.cond_isProbabilityMeasure_of_finite
  · rw [Real.volume_Ioc, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne'
  · rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top

section
variable {E : Type} [MeasurableSpace E]
def marks (E : Type) [MeasurableSpace E] (T : ℝ) : Measure (E × ℝ) :=
  (uniformOn (univ : Set E)).prod (U T)

variable [Fintype E] [Nonempty E] [MeasurableSingletonClass E] {T : ℝ}

theorem markProb (E : Type) [Fintype E] [Nonempty E] [MeasurableSpace E]
    [MeasurableSingletonClass E] (hT : 0 < T) : IsProbabilityMeasure (marks E T) := by
  have := uProb hT
  unfold marks
  infer_instance

theorem intensity (hT : 0 < T) (u : E) (A : Set ℝ) (hA : A ⊆ Ioc 0 T) :
    ((Fintype.card E : ℝ) * T) * (marks E T).real ({u} ×ˢ A) = volume.real A := by
  have := uProb hT
  have hc : (Fintype.card E : ℝ) ≠ 0 := by positivity
  rw [marks, measureReal_prod_prod, measureReal_def, uniformOn_univ,
    Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
    measureReal_def, U, cond_apply measurableSet_Ioc, inter_eq_right.mpr hA,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hT.le, measureReal_def]
  field_simp

theorem goodAE (E : Type) [MeasurableSpace E] [Fintype E] [Nonempty E]
    [MeasurableSingletonClass E] (hT : 0 < T) (r : ℝ) :
    ∀ᵐ s ∂law r (marks E T), good T s := by
  have := uProb hT
  have := markProb E hT
  have hm : (marks E T).map Prod.snd = U T := by
    rw [marks, Measure.map_snd_prod, measure_univ, one_smul]
  have hs : ∀ᵐ z ∂marks E T, z.2 ∈ Ioc 0 T := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [hm]
    exact ae_cond_mem measurableSet_Ioc
  have hd : ∀ᵐ z ∂(marks E T).prod (marks E T), z.1.2 ≠ z.2.2 := by
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      measurable_fst.snd measurable_snd.snd).compl).mpr
        (Filter.Eventually.of_forall fun x => ?_)
    change ∀ᵐ y ∂marks E T, x.2 ≠ y.2
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [hm]
    have ac : U T ≪ (volume : Measure ℝ) := ProbabilityTheory.cond_absolutelyContinuous
    apply ac.ae_le
    change ∀ᵐ y ∂(volume : Measure ℝ), x.2 ≠ y
    rw [ae_iff]
    simp
  let M := Measure.infinitePi (fun _ : ℕ => marks E T)
  unfold law
  refine (Measure.ae_prod_iff_ae_ae (goodMeas T)).mpr (Filter.Eventually.of_forall fun n => ?_)
  change ∀ᵐ f ∂M, (∀ i j : ℕ, (f i).2 = (f j).2 → i = j) ∧
    ∀ i, (f i).2 ∈ Ioc 0 T
  apply Filter.Eventually.and
  · refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    have h : ∀ᵐ z ∂M.map (fun f => (f i, f j)), z.1.2 ≠ z.2.2 := by
      unfold M
      rw [Measure.infinitePi_map_eval_prod hij]
      exact hd
    filter_upwards [ae_of_ae_map ((measurable_pi_apply i).prodMk
      (measurable_pi_apply j)).aemeasurable h] with _ hf using fun heq => (hf heq).elim
  · refine ae_all_iff.mpr fun i => ?_
    have h : ∀ᵐ z ∂M.map (fun f => f i), z.2 ∈ Ioc 0 T := by
      unfold M
      rw [Measure.infinitePi_map_eval]
      exact hs
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h
end

abbrev Row := ℕ → ℝ

theorem single (E : Type) [Fintype E] [Nonempty E] {T : ℝ} (hT : 0 < T) :
    ∃ ν : Measure Row, IsProbabilityMeasure ν ∧
    ∃ read : Row → Raw E,
      (∀ (u : E) (A : Set ℝ), MeasurableSet A → Measurable (fun w => tally T (read w) u A)) ∧
      ∀ n (u : Fin n → E) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
        (∀ i, MeasurableSet (A i) ∧ A i ⊆ Ioc 0 T) →
        (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
        (ν {w | ∀ i, tally T (read w) (u i) (A i) = k i}).toReal =
          ∏ i, mass (volume.real (A i)) (k i) := by
  let : MeasurableSpace E := ⊤
  have : MeasurableSingletonClass E := ⟨fun _ => trivial⟩
  have := markProb E hT
  let r := (Fintype.card E : ℝ) * T
  have hr : 0 < r := by unfold r; positivity
  let μ := law r (marks E T)
  have hp : IsProbabilityMeasure μ := by unfold μ law; infer_instance
  have hs : ¬Countable (Raw E) := by
    intro h
    exact not_countable (α := ℝ) (Function.Surjective.countable (f := fun s : Raw E => (s.2 0).2)
      (fun x => ⟨(0, fun _ => (Classical.arbitrary E, x)), rfl⟩))
  have hw : ¬Countable Row := by
    intro h
    exact not_countable (α := ℝ) (Function.Surjective.countable (f := fun w : Row => w 0)
      (fun x => ⟨fun _ => x, rfl⟩))
  let φ := PolishSpace.measurableEquivOfNotCountable hs hw
  refine ⟨μ.map φ, (Measure.isProbabilityMeasure_map_iff φ.measurable.aemeasurable).mpr hp,
    φ.symm, fun u _ hA => (tallyMeas T u hA).comp φ.symm.measurable, ?_⟩
  intro n u A k ha hd
  let B : Fin n → Set (E × ℝ) := fun i => {u i} ×ˢ A i
  have mb (i : Fin n) : MeasurableSet (B i) := (measurableSet_singleton _).prod (ha i).1
  have db : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have hi : x.1 = u i := hx.1
    have hj : x.1 = u j := hy.1
    exact Set.disjoint_left.mp (hd i j hij (hi.symm.trans hj)) hx.2 hy.2
  rw [φ.map_apply]
  calc
    _ = (μ {s | ∀ i, count s (B i) = k i}).toReal := by
      apply congrArg ENNReal.toReal
      apply measure_congr
      filter_upwards [goodAE E hT r] with s h
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ.symm_apply_apply, tally_eq,
        ite_eq_left h, B]
    _ = _ := by
      rw [show μ = law r (marks E T) from rfl, blockLaw _ hr mb db]
      exact Finset.prod_congr rfl fun i _ => congrArg (fun z => mass z (k i))
        (intensity hT (u i) (A i) (ha i).2)

end TorusRingsAF
end

open TorusRingsAF

theorem Conjectures.EdgePublic.TothTorusClockRealization : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ T : ℕ → ℝ, (∀ l, 0 < T l) →
let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let W0 := ℕ → ℕ → ℝ
∃ ρ : MeasureTheory.Measure W0, MeasureTheory.IsProbabilityMeasure ρ ∧
∃ (N : ℕ → W0 → ℕ) (e : ∀ l, W0 → ℕ → E l) (t : ℕ → W0 → ℕ → ℝ),
let num := fun l w (u : E l) (A : Set ℝ) =>
 ((Finset.range (N l w)).filter (fun k => e l w k = u ∧ t l w k ∈ A)).card
(∀ l w k, k < N l w → 0 < t l w k ∧ t l w k ≤ T l ∧
 (∀ j, j < k → t l w j < t l w k)) ∧
(∀ l u A, MeasurableSet A → Measurable (fun w => num l w u A)) ∧
(∀ l n (u : Fin n → E l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
 (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 (T l)) →
 (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
 (ρ {w | ∀ i, num l w (u i) (A i) = k i}).toReal =
 ∏ i, let v := (MeasureTheory.volume (A i)).toReal;
       Real.exp (-v)*v^(k i)/((k i).factorial:ℝ)))) := by
  intro d hd T hT
  let E := fun l : ℕ => (Fin d → ZMod (l+3)) × Fin d
  have : NeZero d := ⟨by omega⟩
  choose ν hν using fun l => single (E l) (hT l)
  have hp : ∀ l, IsProbabilityMeasure (ν l) := fun l => (hν l).1
  choose read hr using fun l => (hν l).2
  let ρ := Measure.infinitePi ν
  refine ⟨ρ, inferInstance, fun l w => len (T l) (read l (w l)),
    fun l w => edge (read l (w l)), fun l w => time (read l (w l)), ?_⟩
  intro num
  have eqnum (l : ℕ) (w : ℕ → Row) (u : E l) (A : Set ℝ) :
      num l w u A = tally (T l) (read l (w l)) u A := by
    apply congrArg Finset.card
    exact sameFilter _ _ _ _ _ fun _ => Iff.rfl
  simp only [eqnum]
  refine ⟨?_, ?_, ?_⟩
  · exact fun l w => ordered (T l) (read l (w l))
  · exact fun l u A hA => ((hr l).1 u A hA).comp (measurable_pi_apply l)
  · intro l n u A k ha hd'
    let S := {v : Row | ∀ i, tally (T l) (read l v) (u i) (A i) = k i}
    have hS : MeasurableSet S := by
      unfold S
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i =>
        (hr l).1 (u i) (A i) (ha i).1 (measurableSet_singleton (k i))
    have he : ρ ((fun w => w l) ⁻¹' S) = ν l S := by
      rw [← Measure.map_apply (measurable_pi_apply l) hS]
      exact congrArg (fun μ : Measure Row => μ S) (Measure.infinitePi_map_eval ν l)
    exact (congrArg ENNReal.toReal he).trans ((hr l).2 n u A k ha hd')
