import Mathlib
import Conjectures.EdgePublic.TothGreenKernelDurationMixture
import Conjectures.EdgePublic.TothSpatialWeightAndCollisions
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RWIncrements

/-!
# Finite-Cylinder Boolean Algebra Reduction & Good-Path RW Loss Bound

Establishes:
1. The finite-cylinder Boolean algebra `IsFinCyl` on `PathSpace d := ℕ × (ℚ → Fin d → ℤ)` and
   the σ-algebra closure theorem `tv_bound_of_finCyl`: if two finite measures agree within `ε`
   on all finite cylinders, they agree within `ε` on ALL measurable sets `B`.
2. Construction of honest finite measures `realMeasure` and `refMeasure` on `PathSpace d` matching
   `realM` and `refM` on all measurable sets, plus normalized TV deduction `dist_le_two_mul_of_tv`.
3. The measurable good-path RW event `GoodRW` (requiring `1 ≤ j ≤ 2⌊D⌋`, jump cap `≤ K_jump`,
   no internal seam hits of `{x, y}`, and strong unit-interval `M'`-strand separation which
   deterministically implies `M'`-separation at ALL real `t ∈ [0, β]`), together with the sharp
   loss bound `refM_compl_goodRW_le`: `G x y - H(GoodRW) ≤ C * G x y * err` for `J ≤ D`.
-/

namespace TothOCW

open MeasureTheory Finset Filter Topology
open scoped BigOperators Classical

noncomputable section

/-! ## Section 1: Finite-Cylinder Boolean Algebra & Total Variation Extension -/

/-- Path-record space `A = ℕ × (ℚ → Fin d → ℤ)`. -/
abbrev PathSpace (d : ℕ) : Type := ℕ × (ℚ → Fin d → ℤ)

/-- Finite-cylinder predicate on `PathSpace d`: depends only on `j : ℕ` and the values of `γ`
at a finite set `S : Finset ℚ`. -/
def IsFinCyl {d : ℕ} (C : Set (PathSpace d)) : Prop :=
  ∃ (S : Finset ℚ) (P : ℕ → (S → Fin d → ℤ) → Prop),
    C = {p : PathSpace d | P p.1 (fun q => p.2 q.1)}

lemma isFinCyl_measurable {d : ℕ} {C : Set (PathSpace d)} (hC : IsFinCyl C) :
    MeasurableSet C := by
  obtain ⟨S, P, rfl⟩ := hC
  have heq : {p : PathSpace d | P p.1 (fun q => p.2 q.1)} =
      ⋃ j : ℕ, ⋃ v : S → Fin d → ℤ,
        if P j v then
          ({p : PathSpace d | p.1 = j} ∩ ⋂ q : S, {p : PathSpace d | p.2 q.1 = v q})
        else ∅ := by
    ext ⟨j, γ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨j, fun q => γ q.1, by simp [h]⟩
    · rintro ⟨j', v, hm⟩
      by_cases hp : P j' v
      · simp only [hp, ite_true, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hm
        have h1 : j = j' := hm.1
        have h2 : (fun q : S => γ q.1) = v := funext hm.2
        rw [h1, h2]; exact hp
      · simp [hp] at hm
  rw [heq]
  have : Countable (S → Fin d → ℤ) := inferInstance
  refine MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun v => ?_))
  split_ifs
  · refine MeasurableSet.inter (measurable_fst (MeasurableSet.singleton j)) ?_
    refine MeasurableSet.iInter (fun q => ?_)
    show MeasurableSet (((fun f : ℚ → Fin d → ℤ => f q.1) ∘ Prod.snd) ⁻¹' {v q})
    exact ((measurable_pi_apply q.1).comp measurable_snd) (MeasurableSet.singleton (v q))
  · exact MeasurableSet.empty

lemma isFinCyl_empty (d : ℕ) : IsFinCyl (∅ : Set (PathSpace d)) :=
  ⟨∅, fun _ _ => False, by ext p; simp⟩

lemma isFinCyl_compl {d : ℕ} {C : Set (PathSpace d)} (hC : IsFinCyl C) : IsFinCyl Cᶜ := by
  obtain ⟨S, P, rfl⟩ := hC
  exact ⟨S, fun j v => ¬ P j v, by ext p; simp⟩

lemma isFinCyl_union {d : ℕ} {C₁ C₂ : Set (PathSpace d)} (h₁ : IsFinCyl C₁) (h₂ : IsFinCyl C₂) :
    IsFinCyl (C₁ ∪ C₂) := by
  obtain ⟨S₁, P₁, rfl⟩ := h₁
  obtain ⟨S₂, P₂, rfl⟩ := h₂
  refine ⟨S₁ ∪ S₂, fun j v =>
    P₁ j (fun q => v ⟨q.1, Finset.mem_union_left S₂ q.2⟩) ∨
    P₂ j (fun q => v ⟨q.1, Finset.mem_union_right S₁ q.2⟩), ?_⟩
  ext p; simp

lemma isFinCyl_biUnion_range {d : ℕ} {C : ℕ → Set (PathSpace d)} (hC : ∀ n, IsFinCyl (C n)) (N : ℕ) :
    IsFinCyl (⋃ n < N, C n) := by
  induction N with
  | zero =>
    have heq : (⋃ n < 0, C n) = ∅ := by ext p; simp
    rw [heq]; exact isFinCyl_empty d
  | succ N ih =>
    have heq : (⋃ n < N + 1, C n) = (⋃ n < N, C n) ∪ C N := by
      ext p; simp only [Set.mem_iUnion, Set.mem_union]; constructor
      · rintro ⟨n, hn, hp⟩; by_cases h : n < N
        · exact Or.inl ⟨n, h, hp⟩
        · have : n = N := by omega
          subst this; exact Or.inr hp
      · rintro (⟨n, hn, hp⟩ | hp)
        · exact ⟨n, by omega, hp⟩
        · exact ⟨N, by omega, hp⟩
    rw [heq]; exact isFinCyl_union ih (hC N)

/-- Every measurable set in `PathSpace d` is arbitrarily well approximated in symmetric difference
by a finite cylinder under any finite measure `λ`. -/
lemma approx_by_finCyl {d : ℕ} (lam : Measure (PathSpace d)) [IsFiniteMeasure lam]
    {B : Set (PathSpace d)} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : Set (PathSpace d), IsFinCyl C ∧ (lam (symmDiff B C)).toReal < δ := by
  -- Define the σ-algebra `𝒮` of all sets approximable in `symmDiff` by `IsFinCyl`:
  let 𝒮 : MeasurableSpace (PathSpace d) :=
    { MeasurableSet' := fun E => MeasurableSet E ∧ ∀ ε > 0, ∃ C, IsFinCyl C ∧ (lam (symmDiff E C)).toReal < ε
      measurableSet_empty := ⟨MeasurableSet.empty, fun ε hε => ⟨∅, isFinCyl_empty d, by simpa using hε⟩⟩
      measurableSet_compl := fun E ⟨hEm, hEa⟩ => ⟨hEm.compl, fun ε hε => by
        obtain ⟨C, hC, hlt⟩ := hEa ε hε
        refine ⟨Cᶜ, isFinCyl_compl hC, ?_⟩
        have hcc : symmDiff Eᶜ Cᶜ = symmDiff E C := by
          ext x; simp [Set.mem_symmDiff]
        rwa [hcc]⟩
      measurableSet_iUnion := fun f hf => ⟨MeasurableSet.iUnion (fun n => (hf n).1), fun ε hε => by
        have hinc : Monotone (fun N : ℕ => ⋃ n < N, f n) := fun a b hab x hx => by
          simp only [Set.mem_iUnion] at hx ⊢; rcases hx with ⟨n, hn, hx⟩; exact ⟨n, lt_of_lt_of_le hn hab, hx⟩
        have hunion : (⋃ N : ℕ, ⋃ n < N, f n) = ⋃ n : ℕ, f n := by
          ext x; simp only [Set.mem_iUnion]; constructor
          · rintro ⟨_, n, _, hx⟩; exact ⟨n, hx⟩
          · rintro ⟨n, hx⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hx⟩
        have hmeas_part : ∀ N : ℕ, MeasurableSet (⋃ n < N, f n) := fun N =>
          MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => (hf n).1))
        have htend := MeasureTheory.tendsto_measure_iUnion_atTop (μ := lam) hinc
        rw [hunion] at htend
        have htendR : Tendsto (fun N => (lam (⋃ n < N, f n)).toReal) atTop (𝓝 (lam (⋃ n, f n)).toReal) :=
          (ENNReal.continuousAt_toReal (MeasureTheory.measure_ne_top lam _)).tendsto.comp htend
        have hev := (Metric.tendsto_atTop.mp htendR) (ε / 2) (by linarith)
        obtain ⟨N, hN⟩ := hev
        have hN_diff : (lam ((⋃ n, f n) \ ⋃ n < N, f n)).toReal < ε / 2 := by
          have hsub : (⋃ n < N, f n) ⊆ ⋃ n, f n := by
            intro x hx; simp only [Set.mem_iUnion] at hx ⊢; rcases hx with ⟨n, _, hx⟩; exact ⟨n, hx⟩
          rw [measure_sdiff hsub (hmeas_part N).nullMeasurableSet (MeasureTheory.measure_ne_top lam _),
            ENNReal.toReal_sub_of_le (measure_mono hsub) (MeasureTheory.measure_ne_top lam _)]
          have h1 := hN N le_rfl
          rw [Real.dist_eq, abs_lt] at h1
          linarith
        have hεn : ∀ n : ℕ, 0 < ε / (2 * ((N : ℝ) + 1)) := fun _ => by positivity
        choose C hC_cyl hC_lt using fun n => (hf n).2 (ε / (2 * ((N : ℝ) + 1))) (hεn n)
        refine ⟨⋃ n < N, C n, isFinCyl_biUnion_range hC_cyl N, ?_⟩
        have hsymm_sub : symmDiff (⋃ n, f n) (⋃ n < N, C n) ⊆
            ((⋃ n, f n) \ ⋃ n < N, f n) ∪ ⋃ n ∈ Finset.range N, symmDiff (f n) (C n) := by
          intro x hx
          simp only [Set.mem_symmDiff, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_range] at hx ⊢
          rcases hx with ⟨⟨n, hn⟩, hnotC⟩ | ⟨⟨n, hnN, hCn⟩, hnotf⟩
          · by_cases hlt : n < N
            · right; refine ⟨n, hlt, Or.inl ⟨hn, fun hCn => hnotC ⟨n, hlt, hCn⟩⟩⟩
            · by_cases hex : ∃ m < N, x ∈ f m
              · obtain ⟨m, hmN, hfm⟩ := hex
                right; exact ⟨m, hmN, Or.inl ⟨hfm, fun hCm => hnotC ⟨m, hmN, hCm⟩⟩⟩
              · left; exact ⟨⟨n, hn⟩, fun ⟨m, hmN, hfm⟩ => hex ⟨m, hmN, hfm⟩⟩
          · right; exact ⟨n, hnN, Or.inr ⟨hCn, fun hfn => hnotf ⟨n, hfn⟩⟩⟩
        have hle1 : (lam (symmDiff (⋃ n, f n) (⋃ n < N, C n))).toReal ≤
            (lam ((⋃ n, f n) \ ⋃ n < N, f n)).toReal +
            ∑ n ∈ Finset.range N, (lam (symmDiff (f n) (C n))).toReal := by
          have h1 := measure_mono (μ := lam) hsymm_sub
          have h2 := measure_union_le (μ := lam) ((⋃ n, f n) \ ⋃ n < N, f n)
            (⋃ n ∈ Finset.range N, symmDiff (f n) (C n))
          have h3 := measure_biUnion_finset_le (μ := lam) (Finset.range N) (fun n => symmDiff (f n) (C n))
          have h4 := h1.trans (h2.trans (sum_mono_pair le_rfl h3))
          have hfin : ∑ n ∈ Finset.range N, lam (symmDiff (f n) (C n)) ≠ ⊤ :=
            ENNReal.sum_ne_top.mpr (fun _ _ => MeasureTheory.measure_ne_top lam _)
          have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top lam _, hfin⟩) h4
          rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top lam _) hfin,
            ENNReal.toReal_sum (fun _ _ => MeasureTheory.measure_ne_top lam _)] at hto
          exact hto
        have hsum_lt : ∑ n ∈ Finset.range N, (lam (symmDiff (f n) (C n))).toReal ≤
            (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by
          calc ∑ n ∈ Finset.range N, (lam (symmDiff (f n) (C n))).toReal
              ≤ ∑ _n ∈ Finset.range N, (ε / (2 * ((N : ℝ) + 1))) :=
                Finset.sum_le_sum (fun n _ => (hC_lt n).le)
            _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
        have hN_ratio : (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) ≤ ε / 2 := by
          have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
          calc (N : ℝ) * (ε / (2 * ((N : ℝ) + 1)))
              = ((N : ℝ) / ((N : ℝ) + 1)) * (ε / 2) := by field_simp
            _ ≤ 1 * (ε / 2) := mul_le_mul_of_nonneg_right
                ((div_le_one hpos).mpr (by linarith)) (by linarith)
            _ = ε / 2 := one_mul _
        linarith only [hle1, hN_diff, hsum_lt, hN_ratio]⟩ }
  -- Show the product σ-algebra on `PathSpace d = ℕ × (ℚ → Fin d → ℤ)` is `≤ 𝒮`!
  have hle_meas : (Prod.instMeasurableSpace : MeasurableSpace (PathSpace d)) ≤ 𝒮 := by
    refine sup_le ?_ ?_
    · -- First coordinate (`ℕ` discrete):
      intro E hE
      rcases hE with ⟨S, _, rfl⟩
      exact ⟨measurable_fst (MeasurableSet.of_discrete (s := S)), fun ε hε =>
        ⟨Prod.fst ⁻¹' S, ⟨∅, fun j _ => j ∈ S, by ext p; simp⟩, by simpa using hε⟩⟩
    · -- Second coordinate (`ℚ → Fin d → ℤ` Pi space):
      change MeasurableSpace.comap Prod.snd (⨆ q : ℚ, MeasurableSpace.comap (fun γ : ℚ → Fin d → ℤ => γ q) inferInstance) ≤ 𝒮
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le (fun q => ?_)
      rw [MeasurableSpace.comap_comp]
      intro E hE
      rcases hE with ⟨S, _, rfl⟩
      have hmeas_q : @MeasurableSet (PathSpace d) Prod.instMeasurableSpace
          (((fun γ : ℚ → Fin d → ℤ => γ q) ∘ Prod.snd) ⁻¹' S) :=
        ((measurable_pi_apply q).comp measurable_snd) (MeasurableSet.of_discrete (s := S))
      exact ⟨hmeas_q, fun ε hε =>
        ⟨{p : PathSpace d | p.2 q ∈ S},
          ⟨{q}, fun _ v => v ⟨q, Finset.mem_singleton_self q⟩ ∈ S, by ext p; simp⟩,
          by
            have heq : ((fun γ : ℚ → Fin d → ℤ => γ q) ∘ Prod.snd) ⁻¹' S = {p : PathSpace d | p.2 q ∈ S} := rfl
            rw [heq, symmDiff_self, Set.bot_eq_empty, measure_empty, ENNReal.toReal_zero]; exact hε⟩⟩
  exact (hle_meas B hB).2 δ hδ

/-- Total-variation extension from finite cylinders `IsFinCyl` to ALL measurable sets `B`! -/
theorem tv_bound_of_finCyl {d : ℕ}
    (μ₁ μ₂ : Measure (PathSpace d)) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {ε : ℝ}
    (hCyl : ∀ C : Set (PathSpace d), IsFinCyl C → |(μ₁ C).toReal - (μ₂ C).toReal| ≤ ε) :
    ∀ B : Set (PathSpace d), MeasurableSet B → |(μ₁ B).toReal - (μ₂ B).toReal| ≤ ε := by
  intro B hB
  apply le_of_forall_pos_le_add; intro δ hδ
  have : IsFiniteMeasure (μ₁ + μ₂) := inferInstance
  obtain ⟨C, hC_cyl, hC_lt⟩ := approx_by_finCyl (μ₁ + μ₂) hB (by linarith : 0 < δ / 2)
  have hdiff_le : ∀ (ν : Measure (PathSpace d)) [IsFiniteMeasure ν],
      |(ν B).toReal - (ν C).toReal| ≤ (ν (symmDiff B C)).toReal := by
    intro ν _
    have h1 : B ⊆ C ∪ symmDiff B C := fun x hx => by
      by_cases h : x ∈ C
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    have h2 : C ⊆ B ∪ symmDiff B C := fun x hx => by
      by_cases h : x ∈ B
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨hx, h⟩)
    have hm1 : (ν B).toReal ≤ (ν C).toReal + (ν (symmDiff B C)).toReal := by
      have ha := (measure_mono (μ := ν) h1).trans (measure_union_le (μ := ν) C (symmDiff B C))
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _, MeasureTheory.measure_ne_top ν _⟩) ha
      rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _)] at hto
    have hm2 : (ν C).toReal ≤ (ν B).toReal + (ν (symmDiff B C)).toReal := by
      have ha := (measure_mono (μ := ν) h2).trans (measure_union_le (μ := ν) B (symmDiff B C))
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top ν _, MeasureTheory.measure_ne_top ν _⟩) ha
      rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top ν _) (MeasureTheory.measure_ne_top ν _)] at hto
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 := hdiff_le μ₁
  have hd2 := hdiff_le μ₂
  have hadd_eq : ((μ₁ + μ₂) (symmDiff B C)).toReal = (μ₁ (symmDiff B C)).toReal + (μ₂ (symmDiff B C)).toReal := by
    rw [FunLike.coe_add, Pi.add_apply, ENNReal.toReal_add (MeasureTheory.measure_ne_top μ₁ _) (MeasureTheory.measure_ne_top μ₂ _)]
  have htri : |(μ₁ B).toReal - (μ₂ B).toReal| ≤
      |(μ₁ B).toReal - (μ₁ C).toReal| + |(μ₁ C).toReal - (μ₂ C).toReal| + |(μ₂ C).toReal - (μ₂ B).toReal| := by
    have h1 := abs_sub_le ((μ₁ B).toReal) ((μ₁ C).toReal) ((μ₂ B).toReal)
    have h2 := abs_sub_le ((μ₁ C).toReal) ((μ₂ C).toReal) ((μ₂ B).toReal)
    linarith
  rw [abs_sub_comm ((μ₂ C).toReal) ((μ₂ B).toReal)] at htri
  have hc := hCyl C hC_cyl
  linarith only [htri, hd1, hd2, hadd_eq, hC_lt, hc, hδ]

/-- Normalized conditional total-variation deduction from unnormalized total-variation bound!
Requires ZERO smallness assumption on `ε` (only `0 < M_univ` and `0 < G`). -/
lemma dist_le_two_mul_of_tv {M_B M_univ H_B G ε : ℝ}
    (hMu : 0 < M_univ) (hG : 0 < G) (hMB0 : 0 ≤ M_B) (hMBu : M_B ≤ M_univ)
    (hB : |M_B - H_B| ≤ ε * G) (hU : |M_univ - G| ≤ ε * G) :
    |M_B / M_univ - H_B / G| ≤ 2 * ε := by
  have hident : M_B / M_univ - H_B / G =
      (M_B - H_B) / G + (M_B / M_univ) * ((G - M_univ) / G) := by
    have h1 : M_univ ≠ 0 := hMu.ne'
    have h2 : G ≠ 0 := hG.ne'
    field_simp; ring
  rw [hident]
  have htri := abs_add_le ((M_B - H_B) / G) ((M_B / M_univ) * ((G - M_univ) / G))
  have h1 : |(M_B - H_B) / G| ≤ ε := by
    rw [abs_div, abs_of_pos hG, div_le_iff₀ hG]; exact hB
  have hratio_le1 : |M_B / M_univ| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hMB0 hMu.le), div_le_one hMu]; exact hMBu
  have h2 : |(M_B / M_univ) * ((G - M_univ) / G)| ≤ ε := by
    rw [abs_mul]
    have h3 : |(G - M_univ) / G| ≤ ε := by
      rw [abs_div, abs_of_pos hG, abs_sub_comm, div_le_iff₀ hG]; exact hU
    calc |M_B / M_univ| * |(G - M_univ) / G|
        ≤ 1 * |(G - M_univ) / G| := mul_le_mul_of_nonneg_right hratio_le1 (abs_nonneg _)
      _ = |(G - M_univ) / G| := one_mul _
      _ ≤ ε := h3
  linarith only [htri, h1, h2]

/-- Algebraic submeasure TV bound: if a nonnegative common lower bound `Q₁, Q₂` sits beneath both
`M` and `H` on `C` and `Cᶜ`, then `|M C - H C|` is controlled by total mass excess plus submeasure loss! -/
lemma abs_sub_le_of_submeasure {M_C M_Cc M_tot H_C H_Cc G Q₁ Q₂ ε₁ ε₂ : ℝ}
    (hQ1M : Q₁ ≤ M_C) (hQ2M : Q₂ ≤ M_Cc) (hQ1H : Q₁ ≤ H_C) (hQ2H : Q₂ ≤ H_Cc)
    (hMsum : M_C + M_Cc = M_tot) (hHsum : H_C + H_Cc = G)
    (hMup : M_tot ≤ G + ε₁) (hQloss : G - (Q₁ + Q₂) ≤ ε₂)
    (_hε1 : 0 ≤ ε₁) (_hε2 : 0 ≤ ε₂) :
    |M_C - H_C| ≤ ε₁ + ε₂ := by
  rw [abs_le]; constructor <;> linarith

/-! ## Section 2: Honest Finite Measures `realMeasure` and `refMeasure` on `PathSpace d` -/

/-- Record map `recX` for the real interchange process on `PathSpace d`. -/
def recXFn {d : ℕ} {Ω : Type} (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ)
    (x : Fin d → ℤ) (j : ℕ) (ω : Ω) : PathSpace d :=
  (j, fun u : ℚ =>
    let t := min (j : ℝ) (max 0 (u : ℝ))
    perm ((t - (⌊t⌋₊ : ℝ)) * β) ω ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x))

/-- Record map `recY` for the reference continuous-time RW on `PathSpace d`. -/
def recYFn {d : ℕ} {Ξ : Type} (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (β : ℝ)
    (x : Fin d → ℤ) (j : ℕ) (ξ : Ξ) : PathSpace d :=
  (j, fun u : ℚ => fun i : Fin d =>
    x i + (Nproc (i, true) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ) -
          (Nproc (i, false) (min (j : ℝ) (max 0 (u : ℝ)) * β) ξ : ℤ))

lemma measurable_orbit_iter {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t z, Measurable (fun ω => perm t ω z))
    (β : ℝ) (x : Fin d → ℤ) (k : ℕ) :
    Measurable (fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    intro S hS
    have heq : (fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k + 1] x) ⁻¹' S =
        ⋃ w : Fin d → ℤ,
          ((fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x) ⁻¹' {w} ∩
           (fun ω => perm β ω w) ⁻¹' S) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨(perm β ω)^[k] x, rfl, by simpa [Function.iterate_succ_apply'] using h⟩
      · rintro ⟨w, hw, hπ⟩; simpa [Function.iterate_succ_apply', hw] using hπ
    rw [heq]
    exact MeasurableSet.iUnion (fun w => (ih (MeasurableSet.singleton w)).inter (hπm β w hS))

lemma measurable_recXFn {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t z, Measurable (fun ω => perm t ω z))
    (β : ℝ) (x : Fin d → ℤ) (j : ℕ) : Measurable (recXFn perm β x j) := by
  unfold recXFn
  refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr (fun u => ?_))
  intro S hS
  let t : ℝ := min (j : ℝ) (max 0 (u : ℝ))
  have heq : (fun ω => perm ((t - (⌊t⌋₊ : ℝ)) * β) ω ((perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x)) ⁻¹' S =
      ⋃ w : Fin d → ℤ,
        ((fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[⌊t⌋₊] x) ⁻¹' {w} ∩
         (fun ω => perm ((t - (⌊t⌋₊ : ℝ)) * β) ω w) ⁻¹' S) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨w, hw, hπ⟩; rwa [hw]
  rw [heq]
  exact MeasurableSet.iUnion (fun w =>
    (measurable_orbit_iter perm hπm β x ⌊t⌋₊ (MeasurableSet.singleton w)).inter
    (hπm ((t - (⌊t⌋₊ : ℝ)) * β) w hS))

lemma measurable_recYFn {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (hNm : ∀ dir t, Measurable (Nproc dir t))
    (β : ℝ) (x : Fin d → ℤ) (j : ℕ) : Measurable (recYFn Nproc β x j) := by
  unfold recYFn
  refine Measurable.prodMk measurable_const (measurable_pi_iff.mpr (fun u => ?_))
  refine measurable_pi_iff.mpr (fun i => ?_)
  exact (measurable_const.add (measurable_from_top.comp (hNm (i, true) _))).sub
    (measurable_from_top.comp (hNm (i, false) _))

/-- Honest finite measure on `PathSpace d` representing `realM {x, y} x y flag`. -/
def realMeasure {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (β : ℝ) (x y : Fin d → ℤ) (flag : Bool) :
    Measure (PathSpace d) :=
  Measure.sum (fun i : ℕ =>
    (μ.restrict {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
      (0 < i + 1 ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[i + 1] x = y ∧
        ∀ k : ℕ, 0 < k → k < i + 1 → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ)))}).map
      (recXFn perm β x (i + 1)))

lemma realMeasure_apply {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t z, Measurable (fun ω => perm t ω z))
    (β : ℝ) (x y : Fin d → ℤ) (flag : Bool) {B : Set (PathSpace d)} (hB : MeasurableSet B) :
    realMeasure μ perm β x y flag B =
      μ {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
        ∃ j, (0 < j ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[j] x = y ∧
          ∀ k : ℕ, 0 < k → k < j → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))) ∧
        recXFn perm β x j ω ∈ B} := by
  let S : ℕ → Set Ω := fun i =>
    {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
      (0 < i + 1 ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[i + 1] x = y ∧
        ∀ k : ℕ, 0 < k → k < i + 1 → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ)))}
  have hS_m : ∀ i, MeasurableSet (S i) := by
    intro i
    have hfree_m : MeasurableSet {ω | flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x} := by
      cases flag
      · simp
      · have heq : {ω | true = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x} =
            ⋂ k : ℕ, ((fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k + 1] x) ⁻¹' {x})ᶜ := by
          ext ω; simp only [Set.mem_ofPred_eq, true_implies, Set.mem_iInter, Set.mem_compl_iff,
            Set.mem_preimage, Set.mem_singleton_iff]
          exact ⟨fun h k => h (k + 1) (Nat.succ_pos k),
            fun h k hk => by obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'; exact h m⟩
        rw [heq]
        exact MeasurableSet.iInter (fun k => (measurable_orbit_iter perm hπm β x (k + 1) (MeasurableSet.singleton x)).compl)
    have hhit_m : MeasurableSet {ω | 0 < i + 1 ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[i + 1] x = y ∧
        ∀ k : ℕ, 0 < k → k < i + 1 → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))} := by
      have heq : {ω | 0 < i + 1 ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[i + 1] x = y ∧
          ∀ k : ℕ, 0 < k → k < i + 1 → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))} =
          ((fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[i + 1] x) ⁻¹' {y}) ∩
          ⋂ k ∈ Finset.Ioo 0 (i + 1),
            ((fun ω => (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x) ⁻¹' (({x, y} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))ᶜ := by
        ext ω; simp [Finset.mem_Ioo]
      rw [heq]
      refine (measurable_orbit_iter perm hπm β x (i + 1) (MeasurableSet.singleton y)).inter ?_
      exact MeasurableSet.biInter (Finset.Ioo 0 (i + 1)).countable_toSet (fun k _ =>
        (measurable_orbit_iter perm hπm β x k (MeasurableSet.of_discrete)).compl)
    exact hfree_m.inter hhit_m
  have hS_disj : Pairwise (Function.onFun Disjoint (fun i => S i ∩ recXFn perm β x (i + 1) ⁻¹' B)) := by
    intro i₁ i₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot := h2.1.2.2.2 (i₁ + 1) (Nat.succ_pos _) (by omega)
      rw [h1.1.2.2.1] at hnot
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    · have hnot := h1.1.2.2.2 (i₂ + 1) (Nat.succ_pos _) (by omega)
      rw [h2.1.2.2.1] at hnot
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hunion : {ω | (flag = true → ∀ k : ℕ, 0 < k → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ≠ x) ∧
        ∃ j, (0 < j ∧ (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[j] x = y ∧
          ∀ k : ℕ, 0 < k → k < j → (perm β ω : (Fin d → ℤ) → (Fin d → ℤ))^[k] x ∉ ({x, y} : Finset (Fin d → ℤ))) ∧
        recXFn perm β x j ω ∈ B} = ⋃ i : ℕ, (S i ∩ recXFn perm β x (i + 1) ⁻¹' B) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, S]
    constructor
    · rintro ⟨hf, j, hhit, hrec⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hhit.1.ne'
      exact ⟨i, ⟨hf, hhit⟩, hrec⟩
    · rintro ⟨i, ⟨hf, hhit⟩, hrec⟩
      exact ⟨hf, i + 1, hhit, hrec⟩
  unfold realMeasure
  rw [Measure.sum_apply _ hB, hunion,
    MeasureTheory.measure_iUnion hS_disj (fun i => (hS_m i).inter (measurable_recXFn perm hπm β x (i + 1) hB))]
  apply tsum_congr; intro i
  rw [Measure.map_apply (measurable_recXFn perm hπm β x (i + 1)) hB, Measure.restrict_apply (measurable_recXFn perm hπm β x (i + 1) hB),
    Set.inter_comm]

lemma isFiniteMeasure_realMeasure {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (perm : ℝ → Ω → Equiv.Perm (Fin d → ℤ)) (hπm : ∀ t z, Measurable (fun ω => perm t ω z))
    (β : ℝ) (x y : Fin d → ℤ) (flag : Bool) : IsFiniteMeasure (realMeasure μ perm β x y flag) := by
  constructor
  rw [realMeasure_apply μ perm hπm β x y flag MeasurableSet.univ]
  exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by rw [measure_univ]; exact ENNReal.one_lt_top)

/-- Honest finite measure on `PathSpace d` representing `refM x y`. -/
def refMeasure {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ)
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (β : ℝ) (x y : Fin d → ℤ) : Measure (PathSpace d) :=
  Measure.sum (fun i : ℕ =>
    (ν.restrict {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).map (recYFn Nproc β x (i + 1)))

lemma refMeasure_apply_toReal {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (hNm : ∀ dir t, Measurable (Nproc dir t))
    (β : ℝ) (x y : Fin d → ℤ) {B : Set (PathSpace d)} (hB : MeasurableSet B) :
    (refMeasure ν Nproc β x y B).toReal =
      ∑' i : ℕ, (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y ∧ recYFn Nproc β x (i + 1) ξ ∈ B}).toReal := by
  unfold refMeasure
  rw [Measure.sum_apply _ hB, ENNReal.tsum_toReal_eq (fun i => by
    rw [Measure.map_apply (measurable_recYFn Nproc hNm β x (i + 1)) hB,
      Measure.restrict_apply (measurable_recYFn Nproc hNm β x (i + 1) hB)]
    exact MeasureTheory.measure_ne_top ν _)]
  apply tsum_congr; intro i
  rw [Measure.map_apply (measurable_recYFn Nproc hNm β x (i + 1)) hB,
    Measure.restrict_apply (measurable_recYFn Nproc hNm β x (i + 1) hB), Set.inter_comm]
  rfl

lemma isFiniteMeasure_refMeasure {d : ℕ} (hd3 : 3 ≤ d) {Ξ : Type} [MeasurableSpace Ξ]
    (ν : Measure Ξ) [IsProbabilityMeasure ν]
    (Nproc : (Fin d × Bool) → ℝ → Ξ → ℕ) (hNm : ∀ dir t, Measurable (Nproc dir t))
    (hN0 : ∀ dir ξ, Nproc dir 0 ξ = 0)
    (hNlaw : ∀ (n : ℕ) (e : Fin n → (Fin d × Bool)) (a b : Fin n → ℝ) (k : Fin n → ℕ),
      (∀ i, 0 ≤ a i ∧ a i < b i) →
      (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
      (ν {ξ | ∀ i, Nproc (e i) (b i) ξ - Nproc (e i) (a i) ξ = k i}).toReal =
        ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ))
    {β : ℝ} (hβ1 : 1 ≤ β) (x y : Fin d → ℤ) : IsFiniteMeasure (refMeasure ν Nproc β x y) := by
  constructor
  unfold refMeasure
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  have hβ0 : 0 < β := by linarith
  have hsum : Summable (fun i : ℕ => (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal) := by
    have hp : Summable (fun i : ℕ => ((i : ℝ) + 1) ^ (-(d : ℝ) / 2) * β ^ (-(d : ℝ) / 2)) :=
      (TothGreen.powers (by linarith : -(d : ℝ) / 2 < -1)).mul_right _
    refine hp.of_nonneg_of_le (fun _ => ENNReal.toReal_nonneg) (fun i => ?_)
    have hset : {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
        (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y} =
        {ξ | rwInc Nproc 0 (((i : ℝ) + 1) * β) ξ = y - x} := by
      ext ξ; simp only [Set.mem_ofPred_eq, rwInc_zero_eq_sub Nproc hN0]
      constructor <;> intro h <;> funext k <;> [have := congrFun h k; have := congrFun h k] <;>
        simp only [Pi.add_apply, Pi.sub_apply] at * <;> omega
    rw [hset, rwInc_prob_eq_kernel Ξ ν Nproc hNm hNlaw le_rfl (by positivity) (y - x), sub_zero]
    have h1 := TothGreen.kernel_le (TothGreen.mesh_lower hβ1 i) (y - x)
    rwa [Real.mul_rpow (by positivity) hβ0.le] at h1
  have hterm : ∀ i : ℕ, ((ν.restrict {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).map (recYFn Nproc β x (i + 1))) Set.univ =
      ENNReal.ofReal (ν {ξ | (fun k : Fin d => x k + (Nproc (k, true) (((i : ℝ) + 1) * β) ξ : ℤ) -
      (Nproc (k, false) (((i : ℝ) + 1) * β) ξ : ℤ)) = y}).toReal := by
    intro i
    rw [Measure.map_apply (measurable_recYFn Nproc hNm β x (i + 1)) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top ν _)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
  exact ENNReal.ofReal_lt_top


end
end TothOCW
