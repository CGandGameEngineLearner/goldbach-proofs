import Conjectures.EdgePublic.TothPoissonTableOfLoops.GridCoupling

noncomputable section
namespace TothWindowLaw

open MeasureTheory ProbabilityTheory TothPTL
open scoped NNReal

variable {d n M : ℕ} {β : ℝ}

lemma atom_sum (r : Fin M → ℝ≥0) (k : ℕ) (hM : 0 < M) :
    ((Measure.pi (fun i => poissonMeasure (r i))) {x | (∑ i, x i) = k}).toReal =
    Real.exp (-((∑ i, r i : ℝ≥0) : ℝ)) * ((∑ i, r i : ℝ≥0) : ℝ) ^ k / k.factorial := by
  let μ := Measure.pi (fun i => poissonMeasure (r i))
  let X := fun i : Fin M => fun x : Fin M → ℕ => x i
  have hm (i : Fin M) : Measurable (X i) := measurable_pi_apply _
  have hl (i : Fin M) : HasLaw (X i) (poissonMeasure (r i)) μ :=
    (measurePreserving_eval (fun j => poissonMeasure (r j)) i).hasLaw
  have hi : iIndepFun X μ :=
    iIndepFun_pi (μ := fun i => poissonMeasure (r i)) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have ha (s : Finset (Fin M)) (hs : s.Nonempty) :
      HasLaw (∑ i ∈ s, X i) (poissonMeasure (∑ i ∈ s, r i)) μ := by
    induction s using Finset.induction_on with
    | empty => simp at hs
    | @insert i s hi' ih =>
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simpa using hl i
      rw [Finset.sum_insert hi', Finset.sum_insert hi', add_comm (X i), add_comm (r i)]
      exact (hi.indepFun_finsetSum_of_notMem hm hi').hasLaw_add_poissonMeasure (ih hne) (hl i)
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  have ht := (ha _ Finset.univ_nonempty).measureReal_eq
    (p := fun x => x = k) (measurableSet_singleton k)
  rw [show {x | x = k} = ({k} : Set ℕ) from rfl, poissonMeasure_real_singleton] at ht
  simpa only [measureReal_def, Finset.sum_apply] using ht

lemma law_strict {ι : Type} [Fintype ι] (I : InterchangeData d β)
    (e : ι → Edge d) (a b : ι → ℝ) (k : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ β)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    (I.μ {ω | ∀ i, bellCount I (e i) (a i) (b i) ω = k i}).toReal =
      ∏ i, Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial := by
  let g := (Fintype.equivFin ι).symm
  have h := I.hcount_law _ (e ∘ g) (a ∘ g) (b ∘ g) (k ∘ g) (fun i => ha (g i))
    (fun i j hij => he _ _ (g.injective.ne hij))
  rw [← g.prod_comp (fun i => Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial)]
  refine Eq.trans ?_ h
  congr 2
  ext ω
  exact g.surjective.forall (p := fun i => bellCount I (e i) (a i) (b i) ω = k i)

lemma count_empty (I : InterchangeData d β) (e : Edge d) (a : ℝ) (ω : I.Ω) :
    bellCount I e a a ω = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := (Finset.mem_filter.mp hx).2
  exact h.1.not_ge h.2

lemma law_weak {ι : Type} [Fintype ι] (I : InterchangeData d β)
    (e : ι → Edge d) (a b : ι → ℝ) (k : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ β)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    (I.μ {ω | ∀ i, bellCount I (e i) (a i) (b i) ω = k i}).toReal =
      ∏ i, Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial := by
  classical
  by_cases hz : ∀ i, a i = b i → k i = 0
  · let s := Finset.univ.filter (fun i => a i < b i)
    have eq : {ω | ∀ i, bellCount I (e i) (a i) (b i) ω = k i} =
        {ω | ∀ i : s, bellCount I (e i) (a i) (b i) ω = k i} := by
      ext ω
      refine ⟨fun h i => h i, fun h i => ?_⟩
      rcases (ha i).2.1.eq_or_lt with hi | hi
      · rw [hz i hi, hi, count_empty]
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hs (i : s) : 0 ≤ a i ∧ a i < b i ∧ b i ≤ β :=
      ⟨(ha i).1, (Finset.mem_filter.mp i.property).2, (ha i).2.2⟩
    rw [eq, law_strict I (fun i : s => e i) (fun i => a i) (fun i => b i)
      (fun i => k i) hs (fun i j hij => he i j fun h => hij (Subtype.ext h))]
    let f := fun i => Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial
    change (∏ i : s, f i) = ∏ i, f i
    rw [Finset.prod_coe_sort]
    refine Finset.prod_subset (Finset.subset_univ s) fun i _ hi => ?_
    have hi' : a i = b i := (ha i).2.1.antisymm
      (le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    simp [f, hz i hi', hi']
  push Not at hz
  obtain ⟨i, heq, hne⟩ := hz
  have hempty : {ω | ∀ i, bellCount I (e i) (a i) (b i) ω = k i} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ω h
    apply hne
    rw [← h i, heq, count_empty]
  rw [hempty, measure_empty, ENNReal.toReal_zero]
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [heq, zero_pow hne])).symm


def block (I : InterchangeData d β) (e : Fin n × Fin M → Edge d)
    (a b : Fin n × Fin M → ℝ) (ω : I.Ω) (i : Fin n) (j : Fin M) :=
  bellCount I (e (i,j)) (a (i,j)) (b (i,j)) ω

lemma block_meas (I : InterchangeData d β) (e : Fin n × Fin M → Edge d)
    (a b : Fin n × Fin M → ℝ) : Measurable (block I e a b) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => I.hcount_meas _ _ _

def rate (a b : Fin n × Fin M → ℝ) (i : Fin n) (j : Fin M) : ℝ≥0 :=
  (b (i,j) - a (i,j)).toNNReal

lemma block_map (I : InterchangeData d β) (e : Fin n × Fin M → Edge d)
    (a b : Fin n × Fin M → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ β)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    I.μ.map (block I e a b) =
      Measure.pi (fun i => Measure.pi (fun j => poissonMeasure (rate a b i j))) := by
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (block_meas _ _ _ _) (measurableSet_singleton w)]
  have hw : block I e a b ⁻¹' {w} =
      {ω | ∀ i, bellCount I (e i) (a i) (b i) ω = w i.1 i.2} := by
    ext ω
    change block I e a b ω = w ↔ _
    refine ⟨fun h i => ?_, fun h => funext fun i => funext fun j => h (i,j)⟩
    rw [← h]
    rfl
  rw [hw, law_weak I e a b (fun i => w i.1 i.2) ha he, Measure.pi_singleton,
    ENNReal.toReal_prod, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := poissonMeasure_real_singleton (rate a b i j) (w i j)
  rw [measureReal_def, rate, Real.coe_toNNReal _ (sub_nonneg.mpr (ha (i,j)).2.1)] at hj
  exact hj.symm

lemma row_law (I : InterchangeData d β) (e : Fin n × Fin M → Edge d)
    (a b : Fin n × Fin M → ℝ) (k : Fin n → ℕ) (hM : 0 < M)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ β)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    (I.μ {ω | ∀ i, (∑ j, block I e a b ω i j) = k i}).toReal =
      ∏ i, Real.exp (-(∑ j, (b (i,j)-a (i,j)))) *
        (∑ j, (b (i,j)-a (i,j))) ^ k i / (k i).factorial := by
  let T := fun i => {x : Fin M → ℕ | (∑ j, x j) = k i}
  have hT : MeasurableSet (Set.univ.pi T) := Set.to_countable _ |>.measurableSet
  have hpre : {ω | ∀ i, (∑ j, block I e a b ω i j) = k i} =
      block I e a b ⁻¹' Set.univ.pi T := by
    ext ω
    simp [Set.mem_pi, T]
  rw [hpre, ← Measure.map_apply (block_meas _ _ _ _) hT, block_map I e a b ha he,
    Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := atom_sum (rate a b i) (k i) hM
  have hsum : ((∑ j, rate a b i j : ℝ≥0) : ℝ) = ∑ j, (b (i,j) - a (i,j)) := by
    rw [NNReal.coe_sum]
    exact Finset.sum_congr rfl fun j _ =>
      Real.coe_toNNReal _ (sub_nonneg.mpr (ha (i,j)).2.1)
  rw [hsum] at hi
  exact hi

end TothWindowLaw
