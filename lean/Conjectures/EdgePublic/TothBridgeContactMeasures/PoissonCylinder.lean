import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel

open scoped BigOperators Classical
open MeasureTheory
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder

noncomputable section

section PoissonCylinderLaw

/-- Elementary inequality `1 - exp(-h) * (1 + h) ≤ h^2` for `h ≥ 0`. -/
private lemma one_sub_exp_neg_mul_one_add_le_sq {h : ℝ} (hh : 0 ≤ h) :
    1 - Real.exp (-h) * (1 + h) ≤ h ^ 2 := by
  have h1 : 1 - h ≤ Real.exp (-h) := by linarith [Real.add_one_le_exp (-h)]
  nlinarith

/-- Elementary inequality `1 - exp(-h) ≤ h` for `h ≥ 0`. -/
private lemma one_sub_exp_neg_le {h : ℝ} : 1 - Real.exp (-h) ≤ h := by
  linarith [Real.add_one_le_exp (-h)]

/-- Tail bound for a Poisson(λ) random variable on `(W0, ρ)`. -/
private lemma prob_num_ge_two_le {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    {X : W0 → ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hX : ∀ k : ℕ, MeasurableSet {w | X w = k})
    (hprob : ∀ k : ℕ, (ρ {w | X w = k}).toReal = Real.exp (-h) * h ^ k / (k.factorial : ℝ)) :
    (ρ {w | 2 ≤ X w}).toReal ≤ h ^ 2 := by
  have hcompl : {w | 2 ≤ X w} = ({w | X w = 0} ∪ {w | X w = 1})ᶜ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]; omega
  have hdisj : Disjoint {w | X w = 0} {w | X w = 1} := Set.disjoint_left.mpr fun w h0 h1 => by
    simp only [Set.mem_ofPred_eq] at h0 h1; omega
  have hmeas01 : MeasurableSet ({w | X w = 0} ∪ {w | X w = 1}) := (hX 0).union (hX 1)
  rw [hcompl, measure_compl hmeas01 (measure_ne_top ρ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, measure_union hdisj (hX 1),
    ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _), hprob 0, hprob 1]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one, Nat.factorial_one]
  have heq : 1 - (Real.exp (-h) + Real.exp (-h) * h) = 1 - Real.exp (-h) * (1 + h) := by ring
  rw [heq]
  exact one_sub_exp_neg_mul_one_add_le_sq hh

/-- Joint tail `P(X ≥ 1 ∧ Y ≥ 1) ≤ h^2` for two independent Poisson(h) counts. -/
private lemma prob_two_num_ge_one_le {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    {X Y : W0 → ℕ} {h : ℝ} (hh : 0 ≤ h)
    (hX0 : MeasurableSet {w | X w = 0}) (hY0 : MeasurableSet {w | Y w = 0})
    (hPX0 : (ρ {w | X w = 0}).toReal = Real.exp (-h))
    (hPY0 : (ρ {w | Y w = 0}).toReal = Real.exp (-h))
    (hPXY0 : (ρ ({w | X w = 0} ∩ {w | Y w = 0})).toReal = Real.exp (-h) * Real.exp (-h)) :
    (ρ {w | 1 ≤ X w ∧ 1 ≤ Y w}).toReal ≤ h ^ 2 := by
  have hcompl : {w | 1 ≤ X w ∧ 1 ≤ Y w} = ({w | X w = 0} ∪ {w | Y w = 0})ᶜ := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union]; omega
  rw [hcompl, measure_compl (hX0.union hY0) (measure_ne_top ρ _), measure_univ,
    ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have hu : (ρ ({w | X w = 0} ∪ {w | Y w = 0})).toReal =
      (ρ {w | X w = 0}).toReal + (ρ {w | Y w = 0}).toReal - (ρ ({w | X w = 0} ∩ {w | Y w = 0})).toReal := by
    have hadd := measure_union_add_inter (μ := ρ) (s := {w | X w = 0}) hY0
    have htr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _),
      ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at htr
    linarith
  rw [hu, hPX0, hPY0, hPXY0]
  have heq : 1 - (Real.exp (-h) + Real.exp (-h) - Real.exp (-h) * Real.exp (-h)) = (1 - Real.exp (-h)) ^ 2 := by ring
  rw [heq]
  have h0 : 0 ≤ 1 - Real.exp (-h) := by
    have : Real.exp (-h) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hle : 1 - Real.exp (-h) ≤ h := one_sub_exp_neg_le
  nlinarith

/-- Uniform slice partition `Ioc (a + m * len / M, a + (m + 1) * len / M]`. -/
def subSlice (a len : ℝ) (M : ℕ) (m : Fin M) : Set ℝ :=
  Set.Ioc (a + (m.val : ℝ) * len / (M : ℝ)) (a + ((m.val + 1 : ℕ) : ℝ) * len / (M : ℝ))

lemma measurableSet_subSlice (a len : ℝ) (M : ℕ) (m : Fin M) :
    MeasurableSet (subSlice a len M m) := measurableSet_Ioc

lemma subSlice_subset (a len : ℝ) (hlen : 0 < len) {M : ℕ} (hM : 0 < M) (m : Fin M) :
    subSlice a len M m ⊆ Set.Ioc a (a + len) := by
  intro x hx
  simp only [subSlice, Set.mem_Ioc] at hx ⊢
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hm0 : (0 : ℝ) ≤ (m.val : ℝ) * len / (M : ℝ) := by positivity
  have hm1 : ((m.val + 1 : ℕ) : ℝ) * len / (M : ℝ) ≤ len := by
    rw [div_le_iff₀ hMp]
    have hmle : ((m.val + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
    nlinarith
  constructor <;> linarith

lemma subSlice_disjoint (a len : ℝ) (hlen : 0 < len) {M : ℕ} (hM : 0 < M)
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    Disjoint (subSlice a len M m₁) (subSlice a len M m₂) := by
  rw [Set.disjoint_left]
  intro x h1 h2
  simp only [subSlice, Set.mem_Ioc] at h1 h2
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : ((m₁.val + 1 : ℕ) : ℝ) ≤ (m₂.val : ℝ) := by exact_mod_cast hlt
    have hmul : ((m₁.val + 1 : ℕ) : ℝ) * len / (M : ℝ) ≤ (m₂.val : ℝ) * len / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlen.le) hMp.le
    linarith
  · have hle : ((m₂.val + 1 : ℕ) : ℝ) ≤ (m₁.val : ℝ) := by exact_mod_cast hgt
    have hmul : ((m₂.val + 1 : ℕ) : ℝ) * len / (M : ℝ) ≤ (m₁.val : ℝ) * len / (M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlen.le) hMp.le
    linarith

lemma volume_subSlice_toReal (a len : ℝ) (hlen : 0 < len) {M : ℕ} (hM : 0 < M) (m : Fin M) :
    (volume (subSlice a len M m)).toReal = len / (M : ℝ) := by
  unfold subSlice
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal]
  · push_cast; ring
  · have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have : (a + ((m.val + 1 : ℕ) : ℝ) * len / (M : ℝ)) - (a + (m.val : ℝ) * len / (M : ℝ)) = len / (M : ℝ) := by
      push_cast; ring
    rw [this]; positivity

lemma mem_subSlice_unique (a len : ℝ) (hlen : 0 < len) {M : ℕ} (hM : 0 < M)
    {x : ℝ} (hx : x ∈ Set.Ioc a (a + len)) :
    ∃! m : Fin M, x ∈ subSlice a len M m := by
  have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Find the largest `m` with `a + m * len / M < x`:
  have hex : ∃ m : Fin M, x ∈ subSlice a len M m := by
    let S : Finset (Fin M) := Finset.univ.filter (fun m => x ≤ a + ((m.val + 1 : ℕ) : ℝ) * len / (M : ℝ))
    have hSne : S.Nonempty := by
      refine ⟨⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have h1 : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel hM
      rw [h1, mul_div_cancel_left₀ _ hMp.ne']
      exact hx.2
    let m0 := S.min' hSne
    have hm0_mem : m0 ∈ S := Finset.min'_mem S hSne
    have hm0_hi : x ≤ a + ((m0.val + 1 : ℕ) : ℝ) * len / (M : ℝ) := (Finset.mem_filter.mp hm0_mem).2
    refine ⟨m0, ?_, hm0_hi⟩
    by_cases h0 : m0.val = 0
    · rw [h0]; simp [hx.1]
    · have hm_lt : m0.val - 1 < M := by omega
      let mprev : Fin M := ⟨m0.val - 1, hm_lt⟩
      have hnot : mprev ∉ S := fun hmem => by
        have hle := Finset.min'_le S mprev hmem
        change m0.val ≤ m0.val - 1 at hle; omega
      have hgt : ¬ (x ≤ a + ((mprev.val + 1 : ℕ) : ℝ) * len / (M : ℝ)) := by
        intro hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      have hprev_eq : mprev.val + 1 = m0.val := by change m0.val - 1 + 1 = m0.val; omega
      rw [hprev_eq] at hgt
      exact lt_of_not_ge hgt
  obtain ⟨m, hm⟩ := hex
  exact ⟨m, hm, fun m' hm' => by
    by_contra hne
    exact Set.disjoint_left.mp (subSlice_disjoint a len hlen hM hne) hm' hm⟩

/-- The `M`-slice collision event on `(a, a + len]` has probability `≤ 2 * (d * V * len)^2 / M`. -/
lemma prob_slice_collision_le {d l : ℕ} {β : ℝ} (hd : 0 < d)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (num : TorusModel.E d l → Set ℝ → W0 → ℕ)
    (hMeas : ∀ u A, MeasurableSet A → Measurable (fun w => num u A w))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, num (u i) (A i) w = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    {a len : ℝ} (ha0 : 0 ≤ a) (hlen : 0 < len) (halen : a + len ≤ β)
    {M : ℕ} (hM : 0 < M) :
    let G : Set W0 := {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice a len M m) w) ≤ 1}
    MeasurableSet G ∧ (ρ Gᶜ).toReal ≤ 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * len) ^ 2 / (M : ℝ) := by
  intro G
  have hGmeas : MeasurableSet G := by
    have hGeq : G = ⋂ m : Fin M, {w | (∑ u : TorusModel.E d l, num u (subSlice a len M m) w) ≤ 1} := by
      ext w; simp [G]
    rw [hGeq]
    refine MeasurableSet.iInter fun m => ?_
    have hm : Measurable (fun w => ∑ u : TorusModel.E d l, num u (subSlice a len M m) w) :=
      Finset.measurable_sum _ fun u _ => hMeas u _ (measurableSet_subSlice a len M m)
    exact hm (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | n ≤ 1})
  refine ⟨hGmeas, ?_⟩
  have hSub : ∀ m : Fin M, subSlice a len M m ⊆ Set.Ioc 0 β := fun m =>
    (subSlice_subset a len hlen hM m).trans (Set.Ioc_subset_Ioc ha0 halen)
  have hVol : ∀ m : Fin M, (volume (subSlice a len M m)).toReal = len / (M : ℝ) :=
    volume_subSlice_toReal a len hlen hM
  have hh_nn : 0 ≤ len / (M : ℝ) := by positivity
  have hGcompl : Gᶜ = ⋃ m : Fin M, {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w} := by
    ext w; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, not_forall, not_le]; rfl
  have hm_bound : ∀ m : Fin M,
      (ρ {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w}).toReal ≤
      2 * ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2 := by
    intro m
    let I := subSlice a len M m
    have hI_m : MeasurableSet I := measurableSet_subSlice a len M m
    have hI_sub : I ⊆ Set.Ioc 0 β := hSub m
    have hI_vol : (volume I).toReal = len / (M : ℝ) := hVol m
    have hcov : {w | 2 ≤ ∑ u : TorusModel.E d l, num u I w} ⊆
        (⋃ u : TorusModel.E d l, {w | 2 ≤ num u I w}) ∪
        (⋃ p : TorusModel.E d l × TorusModel.E d l,
          if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅) := by
      intro w hw
      simp only [Set.mem_ofPred_eq] at hw
      by_cases h1 : ∃ u : TorusModel.E d l, 2 ≤ num u I w
      · rcases h1 with ⟨u, hu⟩; exact Or.inl (Set.mem_iUnion.mpr ⟨u, hu⟩)
      · push Not at h1
        have hpos_card : 2 ≤ (Finset.univ.filter (fun u : TorusModel.E d l => 1 ≤ num u I w)).card := by
          have hle : ∑ u : TorusModel.E d l, num u I w ≤
              ∑ u : TorusModel.E d l, if 1 ≤ num u I w then 1 else 0 :=
            Finset.sum_le_sum fun u _ => by have := h1 u; split_ifs <;> omega
          rw [Finset.sum_boole, Nat.cast_id] at hle
          omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter (fun u : TorusModel.E d l => 1 ≤ num u I w)).card)
        refine Or.inr (Set.mem_iUnion.mpr ⟨(u₁, u₂), ?_⟩)
        rw [ite_eq_left hne]
        exact ⟨(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2⟩
    have hmono := ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono hcov)
    have hadd := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ρ _, measure_ne_top ρ _⟩)
      (measure_union_le (μ := ρ) (⋃ u : TorusModel.E d l, {w | 2 ≤ num u I w})
        (⋃ p : TorusModel.E d l × TorusModel.E d l, if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅))
    rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hadd
    have hu1 : (ρ (⋃ u : TorusModel.E d l, {w | 2 ≤ num u I w})).toReal ≤
        ∑ u : TorusModel.E d l, (ρ {w | 2 ≤ num u I w}).toReal := by
      have hle := measure_iUnion_fintype_le ρ (fun u : TorusModel.E d l => {w | 2 ≤ num u I w})
      have hfin : ∑ u : TorusModel.E d l, ρ {w | 2 ≤ num u I w} ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ρ _
      simpa [ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)] using ENNReal.toReal_mono hfin hle
    have hu2 : (ρ (⋃ p : TorusModel.E d l × TorusModel.E d l,
          if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅)).toReal ≤
        ∑ p : TorusModel.E d l × TorusModel.E d l,
          (ρ (if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅)).toReal := by
      have hle := measure_iUnion_fintype_le ρ
        (fun p : TorusModel.E d l × TorusModel.E d l =>
          if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅)
      have hfin : ∑ p : TorusModel.E d l × TorusModel.E d l,
          ρ (if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ρ _
      simpa [ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)] using ENNReal.toReal_mono hfin hle
    have hsingle : ∀ u : TorusModel.E d l, (ρ {w | 2 ≤ num u I w}).toReal ≤ (len / (M : ℝ)) ^ 2 := fun u => by
      refine prob_num_ge_two_le ρ hh_nn (fun k => (hMeas u I hI_m) (MeasurableSet.singleton k)) (fun k => ?_)
      have h1 := hPoiss 1 (fun _ => u) (fun _ => I) (fun _ => k)
        (fun _ => ⟨hI_m, hI_sub⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      simpa only [Fin.forall_fin_one, Fin.prod_univ_one, hI_vol] using h1
    have hpair : ∀ p : TorusModel.E d l × TorusModel.E d l,
        (ρ (if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅)).toReal ≤
        (len / (M : ℝ)) ^ 2 := fun p => by
      by_cases hne : p.1 ≠ p.2
      · rw [ite_eq_left hne]
        have hP0 : ∀ u : TorusModel.E d l, (ρ {w | num u I w = 0}).toReal = Real.exp (-(len / (M : ℝ))) := fun u => by
          have h1 := hPoiss 1 (fun _ => u) (fun _ => I) (fun _ => 0)
            (fun _ => ⟨hI_m, hI_sub⟩) (fun i j hij => absurd (Subsingleton.elim i j) hij)
          simpa only [Fin.forall_fin_one, Fin.prod_univ_one, hI_vol, pow_zero, Nat.factorial_zero,
            Nat.cast_one, mul_one, div_one] using h1
        have hP00 : (ρ ({w | num p.1 I w = 0} ∩ {w | num p.2 I w = 0})).toReal =
            Real.exp (-(len / (M : ℝ))) * Real.exp (-(len / (M : ℝ))) := by
          have h1 := hPoiss 2 ![p.1, p.2] ![I, I] ![0, 0]
            (fun i => by fin_cases i <;> exact ⟨hI_m, hI_sub⟩)
            (fun i j hij heq => by
              fin_cases i <;> fin_cases j <;> simp at hij heq
              · exact absurd heq hne
              · exact absurd heq.symm hne)
          have hset : {w | ∀ i : Fin 2, num (![p.1, p.2] i) (![I, I] i) w = ![0, 0] i} =
              {w | num p.1 I w = 0} ∩ {w | num p.2 I w = 0} := by
            ext w; simp [Fin.forall_fin_two]
          rw [hset] at h1
          simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            hI_vol, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] using h1
        exact prob_two_num_ge_one_le ρ hh_nn
          ((hMeas p.1 I hI_m) (MeasurableSet.singleton 0))
          ((hMeas p.2 I hI_m) (MeasurableSet.singleton 0))
          (hP0 p.1) (hP0 p.2) hP00
      · rw [ite_eq_right hne, measure_empty, ENNReal.toReal_zero]; positivity
    have hcardE : (Fintype.card (TorusModel.E d l) : ℝ) = (d : ℝ) * (TorusModel.V d l : ℝ) := by
      simp only [TorusModel.E, TorusModel.X, TorusModel.V, Fintype.card_prod, Fintype.card_pi,
        ZMod.card, Finset.prod_const, Finset.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
      ring
    have hdV_ge1 : (1 : ℝ) ≤ (d : ℝ) * (TorusModel.V d l : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hV1 : (1 : ℝ) ≤ (TorusModel.V d l : ℝ) := by
        unfold TorusModel.V; exact_mod_cast Nat.one_le_pow d (l + 3) (by omega)
      nlinarith
    have hs1 : ∑ u : TorusModel.E d l, (ρ {w | 2 ≤ num u I w}).toReal ≤
        ((d : ℝ) * (TorusModel.V d l : ℝ)) * (len / (M : ℝ)) ^ 2 := by
      calc _ ≤ ∑ _u : TorusModel.E d l, (len / (M : ℝ)) ^ 2 := Finset.sum_le_sum fun u _ => hsingle u
        _ = ((d : ℝ) * (TorusModel.V d l : ℝ)) * (len / (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardE]
    have hs2 : ∑ p : TorusModel.E d l × TorusModel.E d l,
          (ρ (if p.1 ≠ p.2 then {w | 1 ≤ num p.1 I w ∧ 1 ≤ num p.2 I w} else ∅)).toReal ≤
        ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2 := by
      calc _ ≤ ∑ _p : TorusModel.E d l × TorusModel.E d l, (len / (M : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p _ => hpair p
        _ = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, hcardE]; ring
    have hle1 : (d : ℝ) * (TorusModel.V d l : ℝ) * (len / (M : ℝ)) ^ 2 ≤
        ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [hdV_ge1]) (sq_nonneg _)
    dsimp only [I] at hmono hadd hu1 hu2 hs1 hs2
    linarith [hmono, hadd, hu1, hu2, hs1, hs2, hle1]
  rw [hGcompl]
  have hle := measure_iUnion_fintype_le ρ (fun m : Fin M => {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w})
  have hfin : ∑ m : Fin M, ρ {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w} ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top ρ _
  have htr : (ρ (⋃ m : Fin M, {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w})).toReal ≤
      ∑ m : Fin M, (ρ {w | 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice a len M m) w}).toReal := by
    simpa [ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)] using ENNReal.toReal_mono hfin hle
  calc _ ≤ ∑ _m : Fin M, (2 * ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2) :=
        htr.trans (Finset.sum_le_sum fun m _ => hm_bound m)
    _ = (M : ℝ) * (2 * ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (len / (M : ℝ)) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * len) ^ 2 / (M : ℝ) := by
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        field_simp [hM0]

/-- Limit `(M.choose n : ℝ) / (M : ℝ)^n → 1 / (n! : ℝ)` as `M → ∞`. -/
private lemma tendsto_choose_div_pow (n : ℕ) :
    Filter.Tendsto (fun M : ℕ => (M.choose n : ℝ) / (M : ℝ) ^ n) Filter.atTop (nhds ((n.factorial : ℝ)⁻¹)) := by
  have hfact : ∀ M : ℕ, (M.choose n : ℝ) / (M : ℝ) ^ n =
      (n.factorial : ℝ)⁻¹ * ∏ j : Fin n, (((M : ℝ) - (j.val : ℝ)) / (M : ℝ)) := by
    intro M
    by_cases hM : M = 0
    · subst hM
      cases n with
      | zero => simp
      | succ n =>
        simp [Nat.choose_zero_succ]
    · have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
      have hdesc : (M.choose n : ℝ) * (n.factorial : ℝ) = (M.descFactorial n : ℝ) := by
        have h := Nat.descFactorial_eq_factorial_mul_choose M n
        exact_mod_cast (mul_comm _ _).trans h.symm
      have hprod : (M.descFactorial n : ℝ) = ∏ j : Fin n, ((M : ℝ) - (j.val : ℝ)) := by
        clear hdesc
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Nat.descFactorial_succ, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih]
          by_cases hm : m ≤ M
          · rw [Nat.cast_mul, Nat.cast_sub hm]; ring
          · have h0 : M.descFactorial m = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
            rw [Nat.cast_mul, h0, Nat.cast_zero, mul_zero, zero_mul]
      have hdiv : ∏ j : Fin n, (((M : ℝ) - (j.val : ℝ)) / (M : ℝ)) =
          (∏ j : Fin n, ((M : ℝ) - (j.val : ℝ))) / (M : ℝ) ^ n := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hdiv, ← hprod, ← hdesc]
      have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hM0, hfac0]
  simp_rw [hfact]
  have h1 : Filter.Tendsto (fun M : ℕ => ∏ j : Fin n, (((M : ℝ) - (j.val : ℝ)) / (M : ℝ)))
      Filter.atTop (nhds (∏ _j : Fin n, (1 : ℝ))) := by
    have hterm : ∀ j : Fin n, Filter.Tendsto (fun M : ℕ => (((M : ℝ) - (j.val : ℝ)) / (M : ℝ))) Filter.atTop (nhds 1) := fun j => by
      have heq : (fun M : ℕ => (((M : ℝ) - (j.val : ℝ)) / (M : ℝ))) =ᶠ[Filter.atTop]
          (fun M : ℕ => (1 : ℝ) - (j.val : ℝ) / (M : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop 1] with M hM
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hM0]
      refine Filter.Tendsto.congr' heq.symm ?_
      have h0 : Filter.Tendsto (fun M : ℕ => (j.val : ℝ) / (M : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.sub h0
    refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) ?_
    intro a s ha ih
    simp_rw [Finset.prod_insert ha]
    exact (hterm a).mul ih
  rw [Finset.prod_const_one] at h1
  simpa using h1.const_mul (n.factorial : ℝ)⁻¹

/-- Exact Poisson word law on any sub-interval `(a, a + len] ⊆ (0, β]`, and independence across two
    disjoint sub-intervals `(0, s]` and `(s, β]`! -/
theorem poisson_two_interval_law {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    {s : ℝ} (hs0 : 0 < s) (hsβ : s < β)
    (n₁ n₂ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) (f₂ : Fin n₂ → TorusModel.E d l) :
    let E_evt : Set W0 := {w : W0 |
      N w = n₁ + n₂ ∧
      (∀ j : Fin n₁, t w j.val ≤ s ∧ e w j.val = f₁ j) ∧
      (∀ j : Fin n₂, s < t w (n₁ + j.val) ∧ e w (n₁ + j.val) = f₂ j)}
    MeasurableSet E_evt ∧
      (ρ E_evt).toReal =
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (s ^ n₁ / (n₁.factorial : ℝ)) * ((β - s) ^ n₂ / (n₂.factorial : ℝ)) := by
  intro E_evt
  let num : TorusModel.E d l → Set ℝ → W0 → ℕ :=
    fun u A w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card
  have hlen₂ : 0 < β - s := sub_pos.mpr hsβ
  let G : ℕ → Set W0 := fun M =>
    {w | (∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1) ∧
         (∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1)}
  -- For any `M ≥ 1`, describe `E_evt ∩ G M` as a finite disjoint union over strictly increasing pairs `(S₁, S₂)`:
  let sliceEvt (M : ℕ) (S₁ : Finset (Fin M)) (hS₁ : S₁.card = n₁)
      (S₂ : Finset (Fin M)) (hS₂ : S₂.card = n₂) : Set W0 :=
    {w | (∀ (m : Fin M) (u : TorusModel.E d l),
            num u (subSlice 0 s M m) w =
              if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then 1 else 0) ∧
         (∀ (m : Fin M) (u : TorusModel.E d l),
            num u (subSlice s (β - s) M m) w =
              if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then 1 else 0)}
  have hSlice_meas : ∀ M S₁ hS₁ S₂ hS₂, MeasurableSet (sliceEvt M S₁ hS₁ S₂ hS₂) := fun M S₁ hS₁ S₂ hS₂ => by
    have heq : sliceEvt M S₁ hS₁ S₂ hS₂ =
        (⋂ m : Fin M, ⋂ u : TorusModel.E d l,
          {w | num u (subSlice 0 s M m) w = if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then 1 else 0}) ∩
        (⋂ m : Fin M, ⋂ u : TorusModel.E d l,
          {w | num u (subSlice s (β - s) M m) w = if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then 1 else 0}) := by
      ext w; simp [sliceEvt]
    rw [heq]
    refine MeasurableSet.inter ?_ ?_
    · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun u => ?_
      exact (hMeas u _ (measurableSet_subSlice 0 s M m)) (MeasurableSet.singleton _)
    · refine MeasurableSet.iInter fun m => MeasurableSet.iInter fun u => ?_
      exact (hMeas u _ (measurableSet_subSlice s (β - s) M m)) (MeasurableSet.singleton _)
  -- Step 1: On `G M`, `w ∈ E_evt` iff `w ∈ sliceEvt M S₁ S₂` for a unique pair `(S₁, S₂)`:
  have hSlice_eq : ∀ {M : ℕ} (hM : 0 < M),
      E_evt ∩ G M =
        ⋃ (p : {S₁ : Finset (Fin M) // S₁.card = n₁} × {S₂ : Finset (Fin M) // S₂.card = n₂}),
          sliceEvt M p.1.1 p.1.2 p.2.1 p.2.2 := by
    intro M hM
    ext w
    simp only [Set.mem_inter_iff, Set.mem_iUnion, Prod.exists, Subtype.exists]
    constructor
    · rintro ⟨⟨hN, h1, h2⟩, hG1, hG2⟩
      -- Map each `j : Fin n₁` to its unique slice `m₁ j : Fin M` in `(0, s]`, strictly increasing!
      have hex1 : ∀ j : Fin n₁, ∃ m : Fin M, t w j.val ∈ subSlice 0 s M m := fun j =>
        (mem_subSlice_unique 0 s hs0 hM (by
          have hord := hOrd w j.val (by omega)
          exact ⟨by simpa using hord.1, by simpa using (h1 j).1⟩)).exists
      let m₁ : Fin n₁ → Fin M := fun j => Classical.choose (hex1 j)
      have hm₁_mem : ∀ j : Fin n₁, t w j.val ∈ subSlice 0 s M (m₁ j) := fun j => Classical.choose_spec (hex1 j)
      have hm₁_mono : StrictMono m₁ := by
        intro j₁ j₂ hlt
        have ht_lt : t w j₁.val < t w j₂.val := (hOrd w j₂.val (by omega)).2.2 j₁.val hlt
        have h1m := hm₁_mem j₁; have h2m := hm₁_mem j₂
        simp only [subSlice, Set.mem_Ioc, zero_add] at h1m h2m
        have hne : m₁ j₁ ≠ m₁ j₂ := fun heq => by
          have hsum_ge2 : 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice 0 s M (m₁ j₁)) w := by
            have htot : ∑ u : TorusModel.E d l, num u (subSlice 0 s M (m₁ j₁)) w =
                ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M (m₁ j₁))).card := by
              rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
                hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
              congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩, fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩⟩
            rw [htot]
            have hsub : ({j₁.val, j₂.val} : Finset ℕ) ⊆ (Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M (m₁ j₁)) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm₁_mem j₁⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq ▸ hm₁_mem j₂⟩
            calc 2 = ({j₁.val, j₂.val} : Finset ℕ).card := (Finset.card_pair (Fin.val_ne_of_ne hlt.ne)).symm
              _ ≤ _ := Finset.card_le_card hsub
          have := hG1 (m₁ j₁); omega
        by_contra hge
        have hgt : (m₁ j₂).val < (m₁ j₁).val := lt_of_le_of_ne (not_lt.mp hge) (Fin.val_ne_of_ne hne).symm
        have hle : (((m₁ j₂).val + 1 : ℕ) : ℝ) ≤ ((m₁ j₁).val : ℝ) := by exact_mod_cast hgt
        have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hmul : (((m₁ j₂).val + 1 : ℕ) : ℝ) * s / (M : ℝ) ≤ ((m₁ j₁).val : ℝ) * s / (M : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hs0.le) hMp.le
        linarith
      -- Similarly for `j : Fin n₂` in `(s, β]`:
      have hex2 : ∀ j : Fin n₂, ∃ m : Fin M, t w (n₁ + j.val) ∈ subSlice s (β - s) M m := fun j =>
        (mem_subSlice_unique s (β - s) hlen₂ hM (by
          have hord := hOrd w (n₁ + j.val) (by omega)
          exact ⟨(h2 j).1, by linarith [hord.2.1]⟩)).exists
      let m₂ : Fin n₂ → Fin M := fun j => Classical.choose (hex2 j)
      have hm₂_mem : ∀ j : Fin n₂, t w (n₁ + j.val) ∈ subSlice s (β - s) M (m₂ j) := fun j => Classical.choose_spec (hex2 j)
      have hm₂_mono : StrictMono m₂ := by
        intro j₁ j₂ hlt
        have ht_lt : t w (n₁ + j₁.val) < t w (n₁ + j₂.val) := (hOrd w (n₁ + j₂.val) (by omega)).2.2 (n₁ + j₁.val) (by omega)
        have h1m := hm₂_mem j₁; have h2m := hm₂_mem j₂
        simp only [subSlice, Set.mem_Ioc] at h1m h2m
        have hne : m₂ j₁ ≠ m₂ j₂ := fun heq => by
          have hsum_ge2 : 2 ≤ ∑ u : TorusModel.E d l, num u (subSlice s (β - s) M (m₂ j₁)) w := by
            have htot : ∑ u : TorusModel.E d l, num u (subSlice s (β - s) M (m₂ j₁)) w =
                ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M (m₂ j₁))).card := by
              rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
                hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
              congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩, fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩⟩
            rw [htot]
            have hsub : ({n₁ + j₁.val, n₁ + j₂.val} : Finset ℕ) ⊆
                (Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M (m₂ j₁)) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm₂_mem j₁⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq ▸ hm₂_mem j₂⟩
            calc 2 = ({n₁ + j₁.val, n₁ + j₂.val} : Finset ℕ).card := (Finset.card_pair (by have := Fin.val_ne_of_ne hlt.ne; omega)).symm
              _ ≤ _ := Finset.card_le_card hsub
          have := hG2 (m₂ j₁); omega
        by_contra hge
        have hgt : (m₂ j₂).val < (m₂ j₁).val := lt_of_le_of_ne (not_lt.mp hge) (Fin.val_ne_of_ne hne).symm
        have hle : (((m₂ j₂).val + 1 : ℕ) : ℝ) ≤ ((m₂ j₁).val : ℝ) := by exact_mod_cast hgt
        have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hmul : (((m₂ j₂).val + 1 : ℕ) : ℝ) * (β - s) / (M : ℝ) ≤ ((m₂ j₁).val : ℝ) * (β - s) / (M : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlen₂.le) hMp.le
        linarith
      let S₁ : Finset (Fin M) := Finset.univ.image m₁
      let S₂ : Finset (Fin M) := Finset.univ.image m₂
      have hS₁ : S₁.card = n₁ := by rw [Finset.card_image_of_injective _ hm₁_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hS₂ : S₂.card = n₂ := by rw [Finset.card_image_of_injective _ hm₂_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hemb₁ : ∀ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m₁ j := fun j =>
        (congrFun (Finset.orderEmbOfFin_unique hS₁ (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hm₁_mono) j).symm
      have hemb₂ : ∀ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m₂ j := fun j =>
        (congrFun (Finset.orderEmbOfFin_unique hS₂ (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) hm₂_mono) j).symm
      refine ⟨S₁, hS₁, S₂, hS₂, fun m u => ?_, fun m u => ?_⟩
      · simp_rw [hemb₁]
        by_cases hex : ∃ j : Fin n₁, m₁ j = m ∧ f₁ j = u
        · rw [ite_eq_left hex]
          rcases hex with ⟨j, rfl, rfl⟩
          have hfilt : (Finset.range (N w)).filter (fun k => e w k = f₁ j ∧ t w k ∈ subSlice 0 s M (m₁ j)) = {j.val} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hkN, hke, hkt⟩
              by_cases hk1 : k < n₁
              · have hm_eq := (mem_subSlice_unique 0 s hs0 hM (subSlice_subset 0 s hs0 hM _ hkt)).unique
                  hkt (hm₁_mem ⟨k, hk1⟩)
                exact congrArg Fin.val (hm₁_mono.injective hm_eq.symm)
              · have ht_gt : s < t w k := by
                  have hlt2 : k - n₁ < n₂ := by omega
                  have := (h2 ⟨k - n₁, hlt2⟩).1
                  rwa [show n₁ + (k - n₁) = k by omega] at this
                have ht_le := (subSlice_subset 0 s hs0 hM _ hkt).2
                linarith
            · rintro rfl; exact ⟨by omega, (h1 j).2, hm₁_mem j⟩
          dsimp only [num]; rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hex]
          have hfilt : (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ subSlice 0 s M m) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hkN, hke, hkt⟩
            by_cases hk1 : k < n₁
            · have hm_eq := (mem_subSlice_unique 0 s hs0 hM (subSlice_subset 0 s hs0 hM _ hkt)).unique
                (hm₁_mem ⟨k, hk1⟩) hkt
              exact hex ⟨⟨k, hk1⟩, hm_eq, (h1 ⟨k, hk1⟩).2.symm.trans hke⟩
            · have ht_gt : s < t w k := by
                have hlt2 : k - n₁ < n₂ := by omega
                have := (h2 ⟨k - n₁, hlt2⟩).1
                rwa [show n₁ + (k - n₁) = k by omega] at this
              have ht_le := (subSlice_subset 0 s hs0 hM _ hkt).2
              linarith
          dsimp only [num]; rw [hfilt, Finset.card_empty]
      · simp_rw [hemb₂]
        by_cases hex : ∃ j : Fin n₂, m₂ j = m ∧ f₂ j = u
        · rw [ite_eq_left hex]
          rcases hex with ⟨j, rfl, rfl⟩
          have hfilt : (Finset.range (N w)).filter (fun k => e w k = f₂ j ∧ t w k ∈ subSlice s (β - s) M (m₂ j)) = {n₁ + j.val} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
            constructor
            · rintro ⟨hkN, hke, hkt⟩
              by_cases hk1 : k < n₁
              · have ht_le := (h1 ⟨k, hk1⟩).1
                have ht_gt := (subSlice_subset s (β - s) hlen₂ hM _ hkt).1
                linarith
              · have hlt2 : k - n₁ < n₂ := by omega
                have hkt' : t w (n₁ + (k - n₁)) ∈ subSlice s (β - s) M (m₂ j) := by
                  rwa [show n₁ + (k - n₁) = k by omega]
                have hm_eq := (mem_subSlice_unique s (β - s) hlen₂ hM (subSlice_subset s (β - s) hlen₂ hM _ hkt')).unique
                  hkt' (hm₂_mem ⟨k - n₁, hlt2⟩)
                have hjeq := congrArg Fin.val (hm₂_mono.injective hm_eq.symm)
                dsimp only at hjeq; omega
            · rintro rfl; exact ⟨by omega, (h2 j).2, hm₂_mem j⟩
          dsimp only [num]; rw [hfilt, Finset.card_singleton]
        · rw [ite_eq_right hex]
          have hfilt : (Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ subSlice s (β - s) M m) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
            rintro ⟨hkN, hke, hkt⟩
            by_cases hk1 : k < n₁
            · have ht_le := (h1 ⟨k, hk1⟩).1
              have ht_gt := (subSlice_subset s (β - s) hlen₂ hM _ hkt).1
              linarith
            · have hlt2 : k - n₁ < n₂ := by omega
              have hkt' : t w (n₁ + (k - n₁)) ∈ subSlice s (β - s) M m := by
                rwa [show n₁ + (k - n₁) = k by omega]
              have hm_eq := (mem_subSlice_unique s (β - s) hlen₂ hM (subSlice_subset s (β - s) hlen₂ hM _ hkt')).unique
                (hm₂_mem ⟨k - n₁, hlt2⟩) hkt'
              have he2 := (h2 ⟨k - n₁, hlt2⟩).2
              rw [show n₁ + (k - n₁) = k by omega] at he2
              exact hex ⟨⟨k - n₁, hlt2⟩, hm_eq, he2.symm.trans hke⟩
          dsimp only [num]; rw [hfilt, Finset.card_empty]
    · -- Converse: `w ∈ sliceEvt M S₁ S₂` implies `w ∈ E_evt ∩ G M`!
      rintro ⟨S₁, hS₁, S₂, hS₂, hC1, hC2⟩
      have hG1 : ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1 := fun m => by
        simp_rw [hC1 m]
        by_cases hm : ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m
        · rcases hm with ⟨j, rfl⟩
          have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = S₁.orderEmbOfFin hS₁ j ∧ f₁ j' = u) ↔ u = f₁ j := fun u => by
            constructor
            · rintro ⟨j', hj', rfl⟩; rw [(S₁.orderEmbOfFin hS₁).injective hj']
            · rintro rfl; exact ⟨j, rfl, rfl⟩
          simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
        · have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = u :=
            fun _ ⟨j', hj', _⟩ => hm ⟨j', hj'⟩
          simp only [hnone, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
      have hG2 : ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1 := fun m => by
        simp_rw [hC2 m]
        by_cases hm : ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m
        · rcases hm with ⟨j, rfl⟩
          have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = S₂.orderEmbOfFin hS₂ j ∧ f₂ j' = u) ↔ u = f₂ j := fun u => by
            constructor
            · rintro ⟨j', hj', rfl⟩; rw [(S₂.orderEmbOfFin hS₂).injective hj']
            · rintro rfl; exact ⟨j, rfl, rfl⟩
          simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
        · have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = u :=
            fun _ ⟨j', hj', _⟩ => hm ⟨j', hj'⟩
          simp only [hnone, ↓reduceIte, Finset.sum_const_zero, Nat.zero_le]
      -- Extract the unique index `k₁ j` for each `j : Fin n₁` and `k₂ j` for each `j : Fin n₂`:
      have hexk1 : ∀ j : Fin n₁, ∃ k < N w, e w k = f₁ j ∧ t w k ∈ subSlice 0 s M (S₁.orderEmbOfFin hS₁ j) := fun j => by
        have h1 := hC1 (S₁.orderEmbOfFin hS₁ j) (f₁ j)
        rw [ite_eq_left ⟨j, rfl, rfl⟩] at h1
        have hne : ((Finset.range (N w)).filter (fun k => e w k = f₁ j ∧ t w k ∈ subSlice 0 s M (S₁.orderEmbOfFin hS₁ j))).Nonempty :=
          Finset.card_pos.mp (by dsimp only [num] at h1; omega)
        rcases hne with ⟨k, hk⟩
        rcases Finset.mem_filter.mp hk with ⟨hkN, hke, hkt⟩
        exact ⟨k, Finset.mem_range.mp hkN, hke, hkt⟩
      have hexk2 : ∀ j : Fin n₂, ∃ k < N w, e w k = f₂ j ∧ t w k ∈ subSlice s (β - s) M (S₂.orderEmbOfFin hS₂ j) := fun j => by
        have h1 := hC2 (S₂.orderEmbOfFin hS₂ j) (f₂ j)
        rw [ite_eq_left ⟨j, rfl, rfl⟩] at h1
        have hne : ((Finset.range (N w)).filter (fun k => e w k = f₂ j ∧ t w k ∈ subSlice s (β - s) M (S₂.orderEmbOfFin hS₂ j))).Nonempty :=
          Finset.card_pos.mp (by dsimp only [num] at h1; omega)
        rcases hne with ⟨k, hk⟩
        rcases Finset.mem_filter.mp hk with ⟨hkN, hke, hkt⟩
        exact ⟨k, Finset.mem_range.mp hkN, hke, hkt⟩
      let k₁ : Fin n₁ → ℕ := fun j => Classical.choose (hexk1 j)
      let k₂ : Fin n₂ → ℕ := fun j => Classical.choose (hexk2 j)
      have hk₁_spec := fun j => Classical.choose_spec (hexk1 j)
      have hk₂_spec := fun j => Classical.choose_spec (hexk2 j)
      -- Count total bells in `(0, β]` = `n₁ + n₂`:
      have hcard_tot : N w = n₁ + n₂ := by
        have hpart : (Finset.range (N w)) =
            (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m)) ∪
            (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)) := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · intro hkN
            have hord := hOrd w k hkN
            by_cases hts : t w k ≤ s
            · obtain ⟨m, hm⟩ := (mem_subSlice_unique 0 s hs0 hM ⟨by simpa using hord.1, by simpa using hts⟩).exists
              exact Or.inl ⟨m, hkN, hm⟩
            · obtain ⟨m, hm⟩ := (mem_subSlice_unique s (β - s) hlen₂ hM ⟨lt_of_not_ge hts, by linarith [hord.2.1]⟩).exists
              exact Or.inr ⟨m, hkN, hm⟩
          · rintro (⟨_, hkN, _⟩ | ⟨_, hkN, _⟩) <;> exact hkN
        have hdisj12 : Disjoint
            (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m))
            (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)) := by
          rw [Finset.disjoint_left]; intro k h1 h2
          rcases Finset.mem_biUnion.mp h1 with ⟨m₁, _, hm₁⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨m₂, _, hm₂⟩
          have hle := (subSlice_subset 0 s hs0 hM m₁ (Finset.mem_filter.mp hm₁).2).2
          have hgt := (subSlice_subset s (β - s) hlen₂ hM m₂ (Finset.mem_filter.mp hm₂).2).1
          linarith
        have hsum1 : (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m)).card = n₁ := by
          have hdisj1 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M)) (fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m)) :=
            fun m₁ _ m₂ _ hne => Finset.disjoint_left.mpr fun k hk1 hk2 =>
              Set.disjoint_left.mp (subSlice_disjoint 0 s hs0 hM hne) (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
          rw [Finset.card_biUnion hdisj1]
          have hterm : ∀ m : Fin M, ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m)).card =
              if m ∈ S₁ then 1 else 0 := fun m => by
            have htot : ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s M m)).card =
                ∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w := by
              rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
                hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
              congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩, fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩⟩
            rw [htot]; simp_rw [hC1 m]
            by_cases hm : m ∈ S₁
            · rw [ite_eq_left hm]
              obtain ⟨j, hj⟩ : ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m := by
                have := (Finset.range_orderEmbOfFin S₁ hS₁).symm ▸ (Finset.mem_coe.mpr hm)
                exact Set.mem_range.mp this
              have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = u) ↔ u = f₁ j := fun u => by
                constructor
                · rintro ⟨j', hj', rfl⟩; rw [(S₁.orderEmbOfFin hS₁).injective (hj'.trans hj.symm)]
                · rintro rfl; exact ⟨j, hj, rfl⟩
              simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · rw [ite_eq_right hm]
              have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = u :=
                fun _ ⟨j', hj', _⟩ => hm (hj' ▸ Finset.orderEmbOfFin_mem S₁ hS₁ j')
              simp only [hnone, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS₁]
        have hsum2 : (Finset.univ.biUnion fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)).card = n₂ := by
          have hdisj2 : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin M)) : Set (Fin M)) (fun m : Fin M => (Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)) :=
            fun m₁ _ m₂ _ hne => Finset.disjoint_left.mpr fun k hk1 hk2 =>
              Set.disjoint_left.mp (subSlice_disjoint s (β - s) hlen₂ hM hne) (Finset.mem_filter.mp hk1).2 (Finset.mem_filter.mp hk2).2
          rw [Finset.card_biUnion hdisj2]
          have hterm : ∀ m : Fin M, ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)).card =
              if m ∈ S₂ then 1 else 0 := fun m => by
            have htot : ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) M m)).card =
                ∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w := by
              rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
                hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
              congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
              exact ⟨fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩, fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩⟩
            rw [htot]; simp_rw [hC2 m]
            by_cases hm : m ∈ S₂
            · rw [ite_eq_left hm]
              obtain ⟨j, hj⟩ : ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m := by
                have := (Finset.range_orderEmbOfFin S₂ hS₂).symm ▸ (Finset.mem_coe.mpr hm)
                exact Set.mem_range.mp this
              have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = u) ↔ u = f₂ j := fun u => by
                constructor
                · rintro ⟨j', hj', rfl⟩; rw [(S₂.orderEmbOfFin hS₂).injective (hj'.trans hj.symm)]
                · rintro rfl; exact ⟨j, hj, rfl⟩
              simp only [huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · rw [ite_eq_right hm]
              have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = u :=
                fun _ ⟨j', hj', _⟩ => hm (hj' ▸ Finset.orderEmbOfFin_mem S₂ hS₂ j')
              simp only [hnone, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hterm, Finset.sum_boole, Nat.cast_id]
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hS₂]
        have hc := congrArg Finset.card hpart
        rw [Finset.card_range, Finset.card_union_of_disjoint hdisj12, hsum1, hsum2] at hc
        exact hc
      -- Combine `k₁, k₂` into a strictly monotone map `Fin (n₁ + n₂) → Fin (n₁ + n₂)` → must be the identity!
      let K : Fin (n₁ + n₂) → ℕ := fun idx =>
        if h : idx.val < n₁ then k₁ ⟨idx.val, h⟩ else k₂ ⟨idx.val - n₁, by omega⟩
      have hK_lt : ∀ idx : Fin (n₁ + n₂), K idx < n₁ + n₂ := fun idx => by
        dsimp only [K]; split_ifs with h
        · have h1 : k₁ ⟨idx.val, h⟩ < N w := (hk₁_spec ⟨idx.val, h⟩).1; omega
        · have h2 : k₂ ⟨idx.val - n₁, by omega⟩ < N w := (hk₂_spec ⟨idx.val - n₁, by omega⟩).1; omega
      have hK_mono : StrictMono K := by
        intro a b hab
        have ht_lt : t w (K a) < t w (K b) := by
          dsimp only [K]
          split_ifs with ha hb hb
          · have h1 := (hk₁_spec ⟨a.val, ha⟩).2.2; have h2 := (hk₁_spec ⟨b.val, hb⟩).2.2
            change t w (k₁ ⟨a.val, ha⟩) ∈ subSlice 0 s M (S₁.orderEmbOfFin hS₁ ⟨a.val, ha⟩) at h1
            change t w (k₁ ⟨b.val, hb⟩) ∈ subSlice 0 s M (S₁.orderEmbOfFin hS₁ ⟨b.val, hb⟩) at h2
            simp only [subSlice, Set.mem_Ioc, zero_add] at h1 h2
            have hm_lt : (S₁.orderEmbOfFin hS₁ ⟨a.val, ha⟩).val < (S₁.orderEmbOfFin hS₁ ⟨b.val, hb⟩).val :=
              (S₁.orderEmbOfFin hS₁).strictMono (show (⟨a.val, ha⟩ : Fin n₁) < ⟨b.val, hb⟩ from hab)
            have hle : (((S₁.orderEmbOfFin hS₁ ⟨a.val, ha⟩).val + 1 : ℕ) : ℝ) ≤ ((S₁.orderEmbOfFin hS₁ ⟨b.val, hb⟩).val : ℝ) := by
              exact_mod_cast hm_lt
            have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
            have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hs0.le) hMp.le
            linarith
          · have h1 := (subSlice_subset 0 s hs0 hM _ (hk₁_spec ⟨a.val, ha⟩).2.2).2
            have h2 := (subSlice_subset s (β - s) hlen₂ hM _ (hk₂_spec ⟨b.val - n₁, by omega⟩).2.2).1
            linarith
          · omega
          · have h1 := (hk₂_spec ⟨a.val - n₁, by omega⟩).2.2; have h2 := (hk₂_spec ⟨b.val - n₁, by omega⟩).2.2
            change t w (k₂ ⟨a.val - n₁, by omega⟩) ∈ subSlice s (β - s) M (S₂.orderEmbOfFin hS₂ ⟨a.val - n₁, by omega⟩) at h1
            change t w (k₂ ⟨b.val - n₁, by omega⟩) ∈ subSlice s (β - s) M (S₂.orderEmbOfFin hS₂ ⟨b.val - n₁, by omega⟩) at h2
            simp only [subSlice, Set.mem_Ioc] at h1 h2
            have hm_lt : (S₂.orderEmbOfFin hS₂ ⟨a.val - n₁, by omega⟩).val < (S₂.orderEmbOfFin hS₂ ⟨b.val - n₁, by omega⟩).val :=
              (S₂.orderEmbOfFin hS₂).strictMono (show (⟨a.val - n₁, by omega⟩ : Fin n₂) < ⟨b.val - n₁, by omega⟩ by change a.val - n₁ < b.val - n₁; omega)
            have hle : (((S₂.orderEmbOfFin hS₂ ⟨a.val - n₁, by omega⟩).val + 1 : ℕ) : ℝ) ≤ ((S₂.orderEmbOfFin hS₂ ⟨b.val - n₁, by omega⟩).val : ℝ) := by
              exact_mod_cast hm_lt
            have hMp : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
            have hmul := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hlen₂.le) hMp.le
            linarith
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
        · rw [heq] at ht_lt; exact lt_irrefl _ ht_lt
        · have := (hOrd w (K a) (by rw [hcard_tot]; exact hK_lt a)).2.2 (K b) hgt
          linarith
      have hK_eq : ∀ idx : Fin (n₁ + n₂), K idx = idx.val := by
        have hlb : ∀ idx : Fin (n₁ + n₂), idx.val ≤ K idx := fun idx => by
          rcases idx with ⟨v, hv⟩
          induction v with
          | zero => exact Nat.zero_le _
          | succ v ih =>
            have h1 : v ≤ K ⟨v, by omega⟩ := ih (by omega)
            have h2 : K ⟨v, by omega⟩ < K ⟨v + 1, hv⟩ := hK_mono (by change v < v + 1; omega)
            change v + 1 ≤ K ⟨v + 1, hv⟩; omega
        have hub : ∀ (m : ℕ) (idx : Fin (n₁ + n₂)), n₁ + n₂ - 1 - idx.val = m → K idx ≤ idx.val := fun m => by
          induction m with
          | zero =>
            intro idx hm
            have := hK_lt idx; have := idx.isLt; omega
          | succ m ih =>
            intro idx hm
            have hnext : idx.val + 1 < n₁ + n₂ := by have := idx.isLt; omega
            have h1 : K ⟨idx.val + 1, hnext⟩ ≤ idx.val + 1 := ih ⟨idx.val + 1, hnext⟩ (by dsimp only; omega)
            have h2 : K idx < K ⟨idx.val + 1, hnext⟩ := hK_mono (by change idx.val < idx.val + 1; omega)
            omega
        intro idx; exact le_antisymm (hub (n₁ + n₂ - 1 - idx.val) idx rfl) (hlb idx)
      refine ⟨⟨hcard_tot, fun j => ?_, fun j => ?_⟩, hG1, hG2⟩
      · have hk_eq : k₁ j = j.val := by
          have := hK_eq ⟨j.val, by omega⟩
          simpa only [K, j.isLt, ↓reduceDIte, Fin.eta] using this
        have hsp : k₁ j < N w ∧ e w (k₁ j) = f₁ j ∧ t w (k₁ j) ∈ subSlice 0 s M (S₁.orderEmbOfFin hS₁ j) := hk₁_spec j
        rw [hk_eq] at hsp
        exact ⟨by simpa using (subSlice_subset 0 s hs0 hM _ hsp.2.2).2, hsp.2.1⟩
      · have hk_eq : k₂ j = n₁ + j.val := by
          have := hK_eq ⟨n₁ + j.val, by omega⟩
          have hnot : ¬ (n₁ + j.val < n₁) := by omega
          have hsub : n₁ + j.val - n₁ = j.val := by omega
          simpa only [K, hnot, ↓reduceDIte, hsub, Fin.eta] using this
        have hsp : k₂ j < N w ∧ e w (k₂ j) = f₂ j ∧ t w (k₂ j) ∈ subSlice s (β - s) M (S₂.orderEmbOfFin hS₂ j) := hk₂_spec j
        rw [hk_eq] at hsp
        exact ⟨(subSlice_subset s (β - s) hlen₂ hM _ hsp.2.2).1, hsp.2.1⟩
  -- Step 2: `E_evt = ⋃ M, E_evt ∩ G (M + 1)` → hence `MeasurableSet E_evt`!
  have hE_union : E_evt = ⋃ M : ℕ, E_evt ∩ G (M + 1) := by
    ext w; simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hw => ?_, fun ⟨_, hw, _⟩ => hw⟩
    -- Pick `M` large enough that slice width `< min gap` among the finitely many bell times!
    have hexM : ∃ M : ℕ, w ∈ G (M + 1) := by
      rcases hw with ⟨hN, h1, h2⟩
      let pairs := ((Finset.range (N w)) ×ˢ (Finset.range (N w))).filter (fun p => p.1 < p.2)
      let δ : ℝ := if hne : pairs.Nonempty then pairs.inf' hne (fun p => t w p.2 - t w p.1) else 1
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        split_ifs with hne
        · rw [Finset.lt_inf'_iff]; intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp', hlt⟩
          rcases Finset.mem_product.mp hp' with ⟨_, h2N⟩
          exact sub_pos.mpr ((hOrd w p.2 (Finset.mem_range.mp h2N)).2.2 p.1 hlt)
        · norm_num
      obtain ⟨M, hMgt⟩ := exists_nat_gt (β / δ)
      refine ⟨M, fun m => ?_, fun m => ?_⟩
      · have htot : ∑ u : TorusModel.E d l, num u (subSlice 0 s (M + 1) m) w =
            ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice 0 s (M + 1) m)).card := by
          rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
            hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
          congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩, fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩⟩
        rw [htot, Finset.card_le_one_iff]
        intro a b ha hb
        rcases Finset.mem_filter.mp ha with ⟨haN, hat⟩
        rcases Finset.mem_filter.mp hb with ⟨hbN, hbt⟩
        by_contra hne
        have hgap : δ ≤ |t w a - t w b| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haN, hbN⟩, hlt⟩
            have hle : δ ≤ t w b - t w a := by
              dsimp only [δ]; rw [dite_eq_left ⟨(a, b), hmem⟩]; exact Finset.inf'_le _ hmem
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ((hOrd w b (Finset.mem_range.mp hbN)).2.2 a hlt))]; exact hle
          · have hmem : (b, a) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbN, haN⟩, hgt⟩
            have hle : δ ≤ t w a - t w b := by
              dsimp only [δ]; rw [dite_eq_left ⟨(b, a), hmem⟩]; exact Finset.inf'_le _ hmem
            rw [abs_of_pos (sub_pos.mpr ((hOrd w a (Finset.mem_range.mp haN)).2.2 b hgt))]; exact hle
        simp only [subSlice, Set.mem_Ioc, zero_add] at hat hbt
        have hwidth : |t w a - t w b| < s / ((M + 1 : ℕ) : ℝ) := by
          have h1 : (((m.val + 1 : ℕ) : ℝ) * s / ((M + 1 : ℕ) : ℝ)) - ((m.val : ℝ) * s / ((M + 1 : ℕ) : ℝ)) =
              s / ((M + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [abs_lt]; constructor <;> linarith
        have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlt : s / ((M + 1 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hM1]
          have h1 : β < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hMgt
          push_cast; nlinarith
        linarith
      · have htot : ∑ u : TorusModel.E d l, num u (subSlice s (β - s) (M + 1) m) w =
            ((Finset.range (N w)).filter (fun k => t w k ∈ subSlice s (β - s) (M + 1) m)).card := by
          rw [← Finset.card_biUnion (fun u₁ _ u₂ _ hu => Finset.disjoint_left.mpr fun k hk1 hk2 =>
            hu ((Finset.mem_filter.mp hk1).2.1.symm.trans (Finset.mem_filter.mp hk2).2.1))]
          congr 1; ext k; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨_, hk, _, ht⟩ => ⟨hk, ht⟩, fun ⟨hk, ht⟩ => ⟨e w k, hk, rfl, ht⟩⟩
        rw [htot, Finset.card_le_one_iff]
        intro a b ha hb
        rcases Finset.mem_filter.mp ha with ⟨haN, hat⟩
        rcases Finset.mem_filter.mp hb with ⟨hbN, hbt⟩
        by_contra hne
        have hgap : δ ≤ |t w a - t w b| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haN, hbN⟩, hlt⟩
            have hle : δ ≤ t w b - t w a := by
              dsimp only [δ]; rw [dite_eq_left ⟨(a, b), hmem⟩]; exact Finset.inf'_le _ hmem
            rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ((hOrd w b (Finset.mem_range.mp hbN)).2.2 a hlt))]; exact hle
          · have hmem : (b, a) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbN, haN⟩, hgt⟩
            have hle : δ ≤ t w a - t w b := by
              dsimp only [δ]; rw [dite_eq_left ⟨(b, a), hmem⟩]; exact Finset.inf'_le _ hmem
            rw [abs_of_pos (sub_pos.mpr ((hOrd w a (Finset.mem_range.mp haN)).2.2 b hgt))]; exact hle
        simp only [subSlice, Set.mem_Ioc] at hat hbt
        have hwidth : |t w a - t w b| < (β - s) / ((M + 1 : ℕ) : ℝ) := by
          have h1 : (s + ((m.val + 1 : ℕ) : ℝ) * (β - s) / ((M + 1 : ℕ) : ℝ)) -
              (s + (m.val : ℝ) * (β - s) / ((M + 1 : ℕ) : ℝ)) =
              (β - s) / ((M + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [abs_lt]; constructor <;> linarith
        have hM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlt : (β - s) / ((M + 1 : ℕ) : ℝ) < δ := by
          rw [div_lt_iff₀ hM1]
          have h1 : β < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hMgt
          push_cast; nlinarith
        linarith
    rcases hexM with ⟨M, hGM⟩
    exact ⟨M, hw, hGM⟩
  have hE_meas : MeasurableSet E_evt := by
    rw [hE_union]
    refine MeasurableSet.iUnion fun M => ?_
    rw [hSlice_eq (Nat.succ_pos M)]
    exact MeasurableSet.iUnion fun p => hSlice_meas (M + 1) p.1.1 p.1.2 p.2.1 p.2.2
  refine ⟨hE_meas, ?_⟩
  -- Step 3: Exact measure of each `sliceEvt M S₁ S₂` via `hPoiss`:
  have hSlice_prob : ∀ {M : ℕ} (hM : 0 < M)
      (S₁ : Finset (Fin M)) (hS₁ : S₁.card = n₁)
      (S₂ : Finset (Fin M)) (hS₂ : S₂.card = n₂),
      (ρ (sliceEvt M S₁ hS₁ S₂ hS₂)).toReal =
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          (s / (M : ℝ)) ^ n₁ * ((β - s) / (M : ℝ)) ^ n₂ := by
    intro M hM S₁ hS₁ S₂ hS₂
    let idxT := (Bool × Fin M) × TorusModel.E d l
    let eEquiv : Fin (Fintype.card idxT) ≃ idxT := (Fintype.equivFin idxT).symm
    let uFn : Fin (Fintype.card idxT) → TorusModel.E d l := fun i => (eEquiv i).2
    let AFn : Fin (Fintype.card idxT) → Set ℝ := fun i =>
      if (eEquiv i).1.1 = false then subSlice 0 s M (eEquiv i).1.2 else subSlice s (β - s) M (eEquiv i).1.2
    let kFn : Fin (Fintype.card idxT) → ℕ := fun i =>
      if (eEquiv i).1.1 = false then
        if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = (eEquiv i).1.2 ∧ f₁ j = (eEquiv i).2 then 1 else 0
      else
        if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = (eEquiv i).1.2 ∧ f₂ j = (eEquiv i).2 then 1 else 0
    have hEqSet : sliceEvt M S₁ hS₁ S₂ hS₂ = {w | ∀ i, num (uFn i) (AFn i) w = kFn i} := by
      ext w; simp only [sliceEvt, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i
        dsimp only [uFn, AFn, kFn]
        cases hb : (eEquiv i).1.1
        · simpa [hb] using h1 (eEquiv i).1.2 (eEquiv i).2
        · simpa [hb] using h2 (eEquiv i).1.2 (eEquiv i).2
      · intro hall
        refine ⟨fun m u => ?_, fun m u => ?_⟩
        · have hi := hall (eEquiv.symm ((false, m), u))
          dsimp only [uFn, AFn, kFn] at hi; rw [Equiv.apply_symm_apply] at hi
          simpa using hi
        · have hi := hall (eEquiv.symm ((true, m), u))
          dsimp only [uFn, AFn, kFn] at hi; rw [Equiv.apply_symm_apply] at hi
          simpa using hi
    dsimp only [num] at hEqSet
    rw [hEqSet, hPoiss _ uFn AFn kFn]
    · -- Evaluate the product over `idxT`:
      rw [Fintype.prod_equiv eEquiv
        (fun i => let v := (volume (AFn i)).toReal; Real.exp (-v) * v ^ kFn i / ((kFn i).factorial : ℝ))
        (fun p : idxT =>
          let A := if p.1.1 = false then subSlice 0 s M p.1.2 else subSlice s (β - s) M p.1.2
          let k := if p.1.1 = false then
            if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = p.1.2 ∧ f₁ j = p.2 then 1 else 0
          else
            if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = p.1.2 ∧ f₂ j = p.2 then 1 else 0
          let v := (volume A).toReal
          Real.exp (-v) * v ^ k / (k.factorial : ℝ)) (fun _ => rfl)]
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_bool]
      have hcardE : (Fintype.card (TorusModel.E d l) : ℝ) = (d : ℝ) * (TorusModel.V d l : ℝ) := by
        simp only [TorusModel.E, TorusModel.X, TorusModel.V, Fintype.card_prod, Fintype.card_pi,
          ZMod.card, Finset.prod_const, Finset.card_fin, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
        ring
      have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
      have hfalse : (∏ m : Fin M, ∏ u : TorusModel.E d l,
            let v := (volume (subSlice 0 s M m)).toReal
            let k := if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then 1 else 0
            Real.exp (-v) * v ^ k / (k.factorial : ℝ)) =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s / (M : ℝ)) ^ n₁ := by
        have hvol : ∀ m : Fin M, (volume (subSlice 0 s M m)).toReal = s / (M : ℝ) :=
          volume_subSlice_toReal 0 s hs0 hM
        have hterm : ∀ (m : Fin M) (u : TorusModel.E d l),
            (let v := (volume (subSlice 0 s M m)).toReal
             let k := if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then 1 else 0
             Real.exp (-v) * v ^ k / (k.factorial : ℝ)) =
            Real.exp (-(s / (M : ℝ))) *
              (if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then s / (M : ℝ) else 1) := fun m u => by
          dsimp only; rw [hvol m]; split_ifs <;> simp
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hexp : (Real.exp (-(s / (M : ℝ))) ^ Fintype.card (TorusModel.E d l)) ^ M =
            Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hcardE]
          congr 1; field_simp [hM0]
        have hpow : (∏ m : Fin M, ∏ u : TorusModel.E d l,
              if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then s / (M : ℝ) else 1) =
            (s / (M : ℝ)) ^ n₁ := by
          have hinner : ∀ m : Fin M, (∏ u : TorusModel.E d l,
                if ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m ∧ f₁ j = u then s / (M : ℝ) else 1) =
              if m ∈ S₁ then s / (M : ℝ) else 1 := fun m => by
            by_cases hm : m ∈ S₁
            · rw [ite_eq_left hm]
              obtain ⟨j, hj⟩ : ∃ j : Fin n₁, S₁.orderEmbOfFin hS₁ j = m :=
                Set.mem_range.mp ((Finset.range_orderEmbOfFin S₁ hS₁).symm ▸ (Finset.mem_coe.mpr hm))
              have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = u) ↔ u = f₁ j := fun u => by
                constructor
                · rintro ⟨j', hj', rfl⟩; rw [(S₁.orderEmbOfFin hS₁).injective (hj'.trans hj.symm)]
                · rintro rfl; exact ⟨j, hj, rfl⟩
              simp only [huniq, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            · rw [ite_eq_right hm]
              have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₁, S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = u :=
                fun _ ⟨j', hj', _⟩ => hm (hj' ▸ Finset.orderEmbOfFin_mem S₁ hS₁ j')
              simp only [hnone, ↓reduceIte, Finset.prod_const_one]
          simp_rw [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            Finset.filter_mem_eq_inter, Finset.univ_inter, hS₁]
        rw [hexp, hpow]
      have htrue : (∏ m : Fin M, ∏ u : TorusModel.E d l,
            let v := (volume (subSlice s (β - s) M m)).toReal
            let k := if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then 1 else 0
            Real.exp (-v) * v ^ k / (k.factorial : ℝ)) =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) * ((β - s) / (M : ℝ)) ^ n₂ := by
        have hvol : ∀ m : Fin M, (volume (subSlice s (β - s) M m)).toReal = (β - s) / (M : ℝ) :=
          volume_subSlice_toReal s (β - s) hlen₂ hM
        have hterm : ∀ (m : Fin M) (u : TorusModel.E d l),
            (let v := (volume (subSlice s (β - s) M m)).toReal
             let k := if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then 1 else 0
             Real.exp (-v) * v ^ k / (k.factorial : ℝ)) =
            Real.exp (-((β - s) / (M : ℝ))) *
              (if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then (β - s) / (M : ℝ) else 1) := fun m u => by
          dsimp only; rw [hvol m]; split_ifs <;> simp
        simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hexp : (Real.exp (-((β - s) / (M : ℝ))) ^ Fintype.card (TorusModel.E d l)) ^ M =
            Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hcardE]
          congr 1; field_simp [hM0]
        have hpow : (∏ m : Fin M, ∏ u : TorusModel.E d l,
              if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then (β - s) / (M : ℝ) else 1) =
            ((β - s) / (M : ℝ)) ^ n₂ := by
          have hinner : ∀ m : Fin M, (∏ u : TorusModel.E d l,
                if ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m ∧ f₂ j = u then (β - s) / (M : ℝ) else 1) =
              if m ∈ S₂ then (β - s) / (M : ℝ) else 1 := fun m => by
            by_cases hm : m ∈ S₂
            · rw [ite_eq_left hm]
              obtain ⟨j, hj⟩ : ∃ j : Fin n₂, S₂.orderEmbOfFin hS₂ j = m :=
                Set.mem_range.mp ((Finset.range_orderEmbOfFin S₂ hS₂).symm ▸ (Finset.mem_coe.mpr hm))
              have huniq : ∀ u : TorusModel.E d l, (∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = u) ↔ u = f₂ j := fun u => by
                constructor
                · rintro ⟨j', hj', rfl⟩; rw [(S₂.orderEmbOfFin hS₂).injective (hj'.trans hj.symm)]
                · rintro rfl; exact ⟨j, hj, rfl⟩
              simp only [huniq, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
            · rw [ite_eq_right hm]
              have hnone : ∀ u : TorusModel.E d l, ¬ ∃ j' : Fin n₂, S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = u :=
                fun _ ⟨j', hj', _⟩ => hm (hj' ▸ Finset.orderEmbOfFin_mem S₂ hS₂ j')
              simp only [hnone, ↓reduceIte, Finset.prod_const_one]
          simp_rw [hinner, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
            Finset.filter_mem_eq_inter, Finset.univ_inter, hS₂]
        rw [hexp, hpow]
      simp only [↓reduceIte, Bool.true_eq_false]
      rw [htrue, hfalse]
      have hexp_mul : Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) *
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) =
          Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) * ((β - s) / (M : ℝ)) ^ n₂ *
            (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s) * (s / (M : ℝ)) ^ n₁)
          = (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) * Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * s)) *
            (s / (M : ℝ)) ^ n₁ * ((β - s) / (M : ℝ)) ^ n₂ := by ring
        _ = Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * (s / (M : ℝ)) ^ n₁ * ((β - s) / (M : ℝ)) ^ n₂ := by rw [hexp_mul]
    · intro i
      dsimp only [AFn]
      split_ifs
      · exact ⟨measurableSet_subSlice 0 s M _, (subSlice_subset 0 s hs0 hM _).trans (Set.Ioc_subset_Ioc le_rfl (by linarith))⟩
      · exact ⟨measurableSet_subSlice s (β - s) M _, (subSlice_subset s (β - s) hlen₂ hM _).trans (Set.Ioc_subset_Ioc hs0.le (by linarith))⟩
    · intro i j hij hu
      have hne : eEquiv i ≠ eEquiv j := fun h => hij (eEquiv.injective h)
      have h1ne : (eEquiv i).1 ≠ (eEquiv j).1 := fun h => hne (Prod.ext h hu)
      dsimp only [AFn]
      cases hbi : (eEquiv i).1.1 <;> cases hbj : (eEquiv j).1.1
      · simp only [↓reduceIte]
        have hmne : (eEquiv i).1.2 ≠ (eEquiv j).1.2 := fun hm => h1ne (Prod.ext (hbi.trans hbj.symm) hm)
        exact subSlice_disjoint 0 s hs0 hM hmne
      · simp only [↓reduceIte, Bool.true_eq_false]
        rw [Set.disjoint_left]; intro x hx1 hx2
        have h1 := (subSlice_subset 0 s hs0 hM _ hx1).2
        have h2 := (subSlice_subset s (β - s) hlen₂ hM _ hx2).1
        linarith
      · simp only [↓reduceIte, Bool.true_eq_false]
        rw [Set.disjoint_left]; intro x hx1 hx2
        have h1 := (subSlice_subset s (β - s) hlen₂ hM _ hx1).1
        have h2 := (subSlice_subset 0 s hs0 hM _ hx2).2
        linarith
      · simp only [Bool.true_eq_false, ↓reduceIte]
        have hmne : (eEquiv i).1.2 ≠ (eEquiv j).1.2 := fun hm => h1ne (Prod.ext (hbi.trans hbj.symm) hm)
        exact subSlice_disjoint s (β - s) hlen₂ hM hmne
  -- Step 4: Pairwise disjointness of `sliceEvt M S₁ S₂` across `(S₁, S₂)`:
  have hSlice_disj : ∀ {M : ℕ}, Pairwise fun
      (p q : {S₁ : Finset (Fin M) // S₁.card = n₁} × {S₂ : Finset (Fin M) // S₂.card = n₂}) =>
      Disjoint (sliceEvt M p.1.1 p.1.2 p.2.1 p.2.2) (sliceEvt M q.1.1 q.1.2 q.2.1 q.2.2) := by
    intro M p q hpq
    rw [Set.disjoint_left]; intro w hwp hwq
    apply hpq
    rcases p with ⟨⟨S₁, hS₁⟩, ⟨S₂, hS₂⟩⟩
    rcases q with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
    have h1 : S₁ = T₁ := by
      ext m; constructor <;> intro hm
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S₁ hS₁).symm ▸ (Finset.mem_coe.mpr hm))
        have ha := hwp.1 m (f₁ j); rw [ite_eq_left ⟨j, hj, rfl⟩] at ha
        have hb := hwq.1 m (f₁ j)
        rw [ha] at hb
        have : ∃ j', T₁.orderEmbOfFin hT₁ j' = m ∧ f₁ j' = f₁ j := by
          by_contra hno; rw [ite_eq_right hno] at hb; omega
        rcases this with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem T₁ hT₁ j'
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin T₁ hT₁).symm ▸ (Finset.mem_coe.mpr hm))
        have ha := hwq.1 m (f₁ j); rw [ite_eq_left ⟨j, hj, rfl⟩] at ha
        have hb := hwp.1 m (f₁ j)
        rw [ha] at hb
        have : ∃ j', S₁.orderEmbOfFin hS₁ j' = m ∧ f₁ j' = f₁ j := by
          by_contra hno; rw [ite_eq_right hno] at hb; omega
        rcases this with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem S₁ hS₁ j'
    have h2 : S₂ = T₂ := by
      ext m; constructor <;> intro hm
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin S₂ hS₂).symm ▸ (Finset.mem_coe.mpr hm))
        have ha := hwp.2 m (f₂ j); rw [ite_eq_left ⟨j, hj, rfl⟩] at ha
        have hb := hwq.2 m (f₂ j)
        rw [ha] at hb
        have : ∃ j', T₂.orderEmbOfFin hT₂ j' = m ∧ f₂ j' = f₂ j := by
          by_contra hno; rw [ite_eq_right hno] at hb; omega
        rcases this with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem T₂ hT₂ j'
      · obtain ⟨j, hj⟩ := Set.mem_range.mp ((Finset.range_orderEmbOfFin T₂ hT₂).symm ▸ (Finset.mem_coe.mpr hm))
        have ha := hwq.2 m (f₂ j); rw [ite_eq_left ⟨j, hj, rfl⟩] at ha
        have hb := hwp.2 m (f₂ j)
        rw [ha] at hb
        have : ∃ j', S₂.orderEmbOfFin hS₂ j' = m ∧ f₂ j' = f₂ j := by
          by_contra hno; rw [ite_eq_right hno] at hb; omega
        rcases this with ⟨j', hj', _⟩; exact hj' ▸ Finset.orderEmbOfFin_mem S₂ hS₂ j'
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  -- Step 5: Compute `(ρ (E_evt ∩ G M)).toReal` and pass to `M → ∞`:
  have hEG_prob : ∀ {M : ℕ} (hM : 0 < M),
      (ρ (E_evt ∩ G M)).toReal =
        Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          ((M.choose n₁ : ℝ) / (M : ℝ) ^ n₁ * s ^ n₁) *
          ((M.choose n₂ : ℝ) / (M : ℝ) ^ n₂ * (β - s) ^ n₂) := by
    intro M hM
    rw [hSlice_eq hM, measure_iUnion hSlice_disj (fun p => hSlice_meas M p.1.1 p.1.2 p.2.1 p.2.2),
      tsum_fintype, ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)]
    simp_rw [hSlice_prob hM]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod]
    have hcard_sub : ∀ k : ℕ, Fintype.card {S : Finset (Fin M) // S.card = k} = M.choose k := fun k => by
      rw [show Fintype.card {S : Finset (Fin M) // S.card = k} = (Finset.powersetCard k (Finset.univ : Finset (Fin M))).card by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, x.2⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl },
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard_sub n₁, hcard_sub n₂, Nat.cast_mul, div_pow, div_pow]
    ring
  have hG_tail : ∀ {M : ℕ} (hM : 0 < M),
      (ρ (G M)ᶜ).toReal ≤ 4 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := by
    intro M hM
    have h1 := prob_slice_collision_le (β := β) hd ρ num hMeas hPoiss le_rfl hs0 (by linarith) hM
    have h2 := prob_slice_collision_le (β := β) hd ρ num hMeas hPoiss hs0.le hlen₂ (by linarith) hM
    have hcompl : (G M)ᶜ =
        {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}ᶜ ∪
        {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1}ᶜ := by
      ext w; simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [hcompl]
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ρ _, measure_ne_top ρ _⟩)
      (measure_union_le (μ := ρ)
        {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}ᶜ
        {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1}ᶜ)
    rw [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hle
    have hs_le : s ^ 2 ≤ β ^ 2 := by nlinarith
    have hβs_le : (β - s) ^ 2 ≤ β ^ 2 := by nlinarith
    have h1' : 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ 2 / (M : ℝ) ≤
        2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
      have : ((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ 2 = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * s ^ 2 := by ring
      have : ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * β ^ 2 := by ring
      nlinarith [sq_nonneg ((d : ℝ) * (TorusModel.V d l : ℝ))]
    have h2' : 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) ^ 2 / (M : ℝ) ≤
        2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
      have : ((d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) ^ 2 = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * (β - s) ^ 2 := by ring
      have : ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 = ((d : ℝ) * (TorusModel.V d l : ℝ)) ^ 2 * β ^ 2 := by ring
      nlinarith [sq_nonneg ((d : ℝ) * (TorusModel.V d l : ℝ))]
    have h1b : (ρ {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}ᶜ).toReal ≤
        2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * s) ^ 2 / (M : ℝ) := h1.2
    have h2b : (ρ {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1}ᶜ).toReal ≤
        2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * (β - s)) ^ 2 / (M : ℝ) := h2.2
    calc (ρ ({w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}ᶜ ∪
              {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1}ᶜ)).toReal
        ≤ (ρ {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice 0 s M m) w) ≤ 1}ᶜ).toReal +
          (ρ {w | ∀ m : Fin M, (∑ u : TorusModel.E d l, num u (subSlice s (β - s) M m) w) ≤ 1}ᶜ).toReal := hle
      _ ≤ 2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) +
          2 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := add_le_add (h1b.trans h1') (h2b.trans h2')
      _ = 4 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := by ring
  have hdiff : ∀ {M : ℕ} (hM : 0 < M),
      |(ρ E_evt).toReal - (ρ (E_evt ∩ G M)).toReal| ≤
        4 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ) := by
    intro M hM
    have hle1 : (ρ (E_evt ∩ G M)).toReal ≤ (ρ E_evt).toReal :=
      ENNReal.toReal_mono (measure_ne_top ρ _) (measure_mono Set.inter_subset_left)
    have hle2 : (ρ E_evt).toReal ≤ (ρ (E_evt ∩ G M)).toReal + (ρ (G M)ᶜ).toReal := by
      have hsub : E_evt ⊆ (E_evt ∩ G M) ∪ (G M)ᶜ := fun w hw => by
        by_cases hG : w ∈ G M
        · exact Or.inl ⟨hw, hG⟩
        · exact Or.inr hG
      have hm := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top ρ _, measure_ne_top ρ _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
      rwa [ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith [hG_tail hM]
  have htend1 : Filter.Tendsto (fun M : ℕ => (ρ (E_evt ∩ G M)).toReal) Filter.atTop
      (nhds (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
        (s ^ n₁ / (n₁.factorial : ℝ)) * ((β - s) ^ n₂ / (n₂.factorial : ℝ)))) := by
    have hev : (fun M : ℕ => (ρ (E_evt ∩ G M)).toReal) =ᶠ[Filter.atTop]
        (fun M : ℕ => Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) *
          ((M.choose n₁ : ℝ) / (M : ℝ) ^ n₁ * s ^ n₁) *
          ((M.choose n₂ : ℝ) / (M : ℝ) ^ n₂ * (β - s) ^ n₂)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      exact hEG_prob hM
    refine Filter.Tendsto.congr' hev.symm ?_
    have h1 := (tendsto_choose_div_pow n₁).mul_const (s ^ n₁)
    have h2 := (tendsto_choose_div_pow n₂).mul_const ((β - s) ^ n₂)
    have h3 := (h1.const_mul (Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β))).mul h2
    convert h3 using 2; ring
  have htend2 : Filter.Tendsto (fun M : ℕ => (ρ (E_evt ∩ G M)).toReal) Filter.atTop (nhds (ρ E_evt).toReal) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun M : ℕ => 4 * ((d : ℝ) * (TorusModel.V d l : ℝ) * β) ^ 2 / (M : ℝ)) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_sub_comm]
      exact hdiff hM
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique htend2 htend1

/-- Exact Poisson word law on `(0, β]` for `(N, e)` (summed over all splits at `β/2`). -/
theorem poisson_word_law {d l : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {W0 : Type} [MeasurableSpace W0] (ρ : Measure W0) [IsProbabilityMeasure ρ]
    (N : W0 → ℕ) (e : W0 → ℕ → TorusModel.E d l) (t : W0 → ℕ → ℝ)
    (hOrd : ∀ w k, k < N w → 0 < t w k ∧ t w k ≤ β ∧ ∀ j, j < k → t w j < t w k)
    (hMeas : ∀ u A, MeasurableSet A →
      Measurable (fun w => ((Finset.range (N w)).filter (fun k => e w k = u ∧ t w k ∈ A)).card))
    (hPoiss : ∀ (n : ℕ) (u : Fin n → TorusModel.E d l) (A : Fin n → Set ℝ) (k : Fin n → ℕ),
      (∀ i, MeasurableSet (A i) ∧ A i ⊆ Set.Ioc 0 β) →
      (∀ i j, i ≠ j → u i = u j → Disjoint (A i) (A j)) →
      (ρ {w | ∀ i, ((Finset.range (N w)).filter (fun r => e w r = u i ∧ t w r ∈ A i)).card = k i}).toReal =
      ∏ i, let v := (volume (A i)).toReal; Real.exp (-v) * v ^ (k i) / ((k i).factorial : ℝ))
    (n : ℕ) (f : Fin n → TorusModel.E d l) :
    let cyl : Set W0 := {w : W0 | N w = n ∧ ∀ j : Fin n, e w j.val = f j}
    MeasurableSet cyl ∧
      (ρ cyl).toReal = Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) * β ^ n / (n.factorial : ℝ) := by
  intro cyl
  let s : ℝ := β / 2
  have hs0 : 0 < s := by positivity
  have hsβ : s < β := by dsimp only [s]; linarith
  let part (m : Fin (n + 1)) : Set W0 :=
    {w : W0 |
      N w = m.val + (n - m.val) ∧
      (∀ j : Fin m.val, t w j.val ≤ s ∧ e w j.val = f ⟨j.val, by omega⟩) ∧
      (∀ j : Fin (n - m.val), s < t w (m.val + j.val) ∧ e w (m.val + j.val) = f ⟨m.val + j.val, by omega⟩)}
  have hpart_eq : cyl = ⋃ m : Fin (n + 1), part m := by
    ext w; simp only [cyl, part, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hN, hf⟩
      let S := (Finset.range n).filter (fun k => t w k ≤ s)
      have hm_le : S.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
      refine ⟨⟨S.card, Nat.lt_succ_of_le hm_le⟩, by dsimp only; omega, fun j => ?_, fun j => ?_⟩
      · have hjle : t w j.val ≤ s := by
          by_contra hgt
          have hgt' : s < t w j.val := lt_of_not_ge hgt
          have hsub : S ⊆ Finset.range j.val := fun k hk => by
            rcases Finset.mem_filter.mp hk with ⟨hk1, hk2⟩
            refine Finset.mem_range.mpr ?_
            by_contra hge
            rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
            · linarith
            · have := (hOrd w k (by rw [hN]; exact Finset.mem_range.mp hk1)).2.2 j.val hlt; linarith
          have hc := (Finset.card_le_card hsub).trans_eq (Finset.card_range j.val)
          have := j.isLt; dsimp only at this; omega
        exact ⟨hjle, hf ⟨j.val, by have := j.isLt; dsimp only at this; omega⟩⟩
      · have hjgt : s < t w (S.card + j.val) := by
          by_contra hle
          have hle' : t w (S.card + j.val) ≤ s := not_lt.mp hle
          have hjlt : j.val < n - S.card := j.isLt
          have hsub : Finset.range (S.card + j.val + 1) ⊆ S := fun k hk => by
            have hk_lt : k < S.card + j.val + 1 := Finset.mem_range.mp hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk_lt) with rfl | hlt
            · exact hle'
            · exact le_trans ((hOrd w (S.card + j.val) (by omega)).2.2 k hlt).le hle'
          have hc := (Finset.card_le_card hsub)
          rw [Finset.card_range] at hc; omega
        have hjlt : j.val < n - S.card := j.isLt
        exact ⟨hjgt, hf ⟨S.card + j.val, by omega⟩⟩
    · rintro ⟨m, hN, h1, h2⟩
      refine ⟨by omega, fun j => ?_⟩
      by_cases hj : j.val < m.val
      · exact (h1 ⟨j.val, hj⟩).2
      · have h2j := (h2 ⟨j.val - m.val, by omega⟩).2
        have heq : m.val + (j.val - m.val) = j.val := by omega
        simpa only [heq, Fin.eta] using h2j
  have hpart_meas : ∀ m : Fin (n + 1), MeasurableSet (part m) := fun m =>
    (poisson_two_interval_law hd hβ ρ N e t hOrd hMeas hPoiss hs0 hsβ m.val (n - m.val)
      (fun j => f ⟨j.val, by omega⟩) (fun j => f ⟨m.val + j.val, by omega⟩)).1
  have hpart_disj : Pairwise fun m₁ m₂ : Fin (n + 1) => Disjoint (part m₁) (part m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]; intro w h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have ha := (h1.2.2 ⟨0, by omega⟩).1
      have hb := (h2.2.1 ⟨m₁.val, hlt⟩).1
      simp only [add_zero] at ha; linarith
    · have ha := (h2.2.2 ⟨0, by omega⟩).1
      have hb := (h1.2.1 ⟨m₂.val, hgt⟩).1
      simp only [add_zero] at ha; linarith
  rw [hpart_eq]
  refine ⟨MeasurableSet.iUnion hpart_meas, ?_⟩
  rw [measure_iUnion hpart_disj hpart_meas, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top ρ _)]
  have hterm : ∀ m : Fin (n + 1), (ρ (part m)).toReal =
      Real.exp (-(d : ℝ) * (TorusModel.V d l : ℝ) * β) / (n.factorial : ℝ) *
        ((n.choose m.val : ℝ) * s ^ m.val * (β - s) ^ (n - m.val)) := fun m => by
    rw [(poisson_two_interval_law hd hβ ρ N e t hOrd hMeas hPoiss hs0 hsβ m.val (n - m.val)
      (fun j => f ⟨j.val, by omega⟩) (fun j => f ⟨m.val + j.val, by omega⟩)).2]
    have hch : (n.choose m.val : ℝ) * (m.val.factorial : ℝ) * ((n - m.val).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp m.isLt)
    have h1 : (m.val.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((n - m.val).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3]
    rw [← hch]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hbin : ∑ m : Fin (n + 1), (n.choose m.val : ℝ) * s ^ m.val * (β - s) ^ (n - m.val) = β ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun m => (n.choose m : ℝ) * s ^ m * (β - s) ^ (n - m))]
    have hb := add_pow s (β - s) n
    rw [add_sub_cancel] at hb
    rw [hb]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hbin]; ring

end PoissonCylinderLaw


end

end Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonCylinder
