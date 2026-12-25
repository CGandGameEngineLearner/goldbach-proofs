module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework

theorem integrableOnGtIoi_2 {J : Type*} [Countable J] {c r : J → ℝ} (hc : ∀ l, 0 ≤ c l)
    (hs : Summable fun l => r l ^ 2 * c l) {g : ℝ → ℝ} (anti : Antitone g) (pos : ∀ a, 0 ≤ g a)
    (le : ∀ a > 0, ENNReal.ofReal (g a) ≤ ∑' l, (Iic (r l)).indicator (fun _ => ENNReal.ofReal (c l)) a) :
    IntegrableOn (fun a => a * g a) (Ioi 0) := by
  refine ⟨(measurable_id.mul anti.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => mul_nonneg ha.le (pos a))]
  calc ∫⁻ a in Ioi 0, ENNReal.ofReal (a * g a)
      ≤ ∫⁻ a in Ioi 0, ∑' l, (Iic (r l)).indicator (fun _ => ENNReal.ofReal (r l * c l)) a := by
        refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
        rw [ENNReal.ofReal_mul ha.le]
        refine (mul_le_mul_right (le a ha) _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun l => ?_
        by_cases h : a ∈ Iic (r l)
        · rw [indicator_of_mem h, indicator_of_mem h, ← ENNReal.ofReal_mul ha.le]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h (hc l))
        · simp [indicator_of_notMem h]
    _ = ∑' l, ENNReal.ofReal (r l * c l) * volume (Iic (r l) ∩ Ioi 0) := by
        rw [lintegral_tsum fun l => (measurable_const.indicator measurableSet_Iic).aemeasurable]
        simp only [lintegral_indicator_const measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    _ ≤ ∑' l, ENNReal.ofReal (r l ^ 2 * c l) := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [Iic_inter_Ioi, Real.volume_Ioc, sub_zero]
        rcases le_total 0 (r l) with h | h
        · rw [← ENNReal.ofReal_mul (mul_nonneg h (hc l))]
          exact le_of_eq (by congr 1; ring)
        · simp [ENNReal.ofReal_of_nonpos h]
    _ < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg (sq_nonneg _) (hc l)) hs]
        exact ENNReal.ofReal_lt_top

theorem CompleteRankLattice.sumBound_49 {L : Type*} [CompleteRankLattice L] {J : Type*} {a : J → L} (h : Summable fun j => val (a j)) :
    val (⨆ j, a j) ≤ ∑' j, val (a j) := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.supStrictBound a hε
  have fin : ∀ s : Finset J, val (s.sup a) ≤ ∑ j ∈ s, val (a j) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [CompleteRankLattice.val_bot]
    | insert j s hj ih =>
      rw [Finset.sup_insert, Finset.sum_insert hj]
      linarith [RealValuedLattice.val_sup_add_val_inf (a j) (s.sup a), CompleteRankLattice.padicValRatNonneg (a j ⊓ s.sup a)]
  linarith [fin s, h.sum_le_tsum s fun j _ => CompleteRankLattice.padicValRatNonneg (a j)]

namespace L2Filtration
variable {L : Type*} [CompleteRankLattice L]

theorem IsOpposite.sEqStep_3 {x x' : L2Filtration L} (h : IsOpposite x x') {S : L} (hS : PairingsCancelAt x x' S) (a : ℝ) :
    S = S ⊓ x.step a ⊔ S ⊓ ⨆ b ∈ Ioi (-a), x'.step b := by
  set C := ⨆ b ∈ Ioi (-a), x'.step b
  have atoms : {b | 0 < x.rankMeasure {t | id t = b}}.Countable := Measure.countable_meas_level_set_pos measurable_id
  have algebraMapIdentity_17 : ∃ᶠ b in 𝓝[<] a, x.rankMeasure {b} = 0 := (nhdsLT_basis a).frequently_iff.2 fun l hl => by
    obtain ⟨b, hb, hb'⟩ := (atoms.dense_compl ℝ).exists_between hl
    exact ⟨b, hb', by simpa using hb⟩
  have bound : ∃ᶠ b in 𝓝[<] a, val S - val (S ⊓ x.step a) - val (S ⊓ C) + val (x.step a) ≤ val (x.step b) := by
    refine (algebraMapIdentity_17.and_eventually self_mem_nhdsWithin).mono fun b ⟨hb, hba⟩ => ?_
    have h₁ := RealValuedLattice.val_sup_add_val_inf (S ⊓ x.step b) (S ⊓ x'.step (-b))
    rw [← (h.sEqStep_2 S).1 hS b hb] at h₁
    have h₂ : val (S ⊓ x'.step (-b)) ≤ val (S ⊓ C) :=
      strictMonotoneLe (inf_le_inf_left S (le_iSup₂_of_le (-b) (neg_lt_neg hba) le_rfl))
    linarith [RealValuedLattice.subLeAdd S (x.anti hba.le), padicValRatNonneg (S ⊓ x.step b ⊓ (S ⊓ x'.step (-b)))]
  have lim := isClosed_Ici.mem_of_frequently_of_tendsto bound (tendstoGtStep x a)
  have disjointSpan : S ⊓ x.step a ⊓ (S ⊓ C) = ⊥ :=
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans (h.isComplMemIoi a).inf_eq_bot.le)
  have h₃ := RealValuedLattice.val_sup_add_val_inf (S ⊓ x.step a) (S ⊓ C)
  rw [disjointSpan, CompleteRankLattice.val_bot] at h₃
  exact (RealValuedLattice.aEqB_3 (sup_le inf_le_left inf_le_left) (by linarith [mem_Ici.1 lim])).symm

theorem summableGtStep (x : L2Filtration L) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun i : ℤ => (i : ℝ) ^ 2 * (val (x.step (i * δ)) - val (x.step ((i + 1 : ℤ) * δ))) := by
  have measurableGtENNReal : Measurable fun a : ℝ => (⌊a / δ⌋ : ℝ) := by fun_prop
  have mem : MemLp (fun a : ℝ => (⌊a / δ⌋ : ℝ)) 2 x.rankMeasure := by
    have := (((memLpInProof x).mul_const δ⁻¹).norm.add (memLp_const (μ := x.rankMeasure) (1 : ℝ)))
    refine this.mono' measurableGtENNReal.aestronglyMeasurable (ae_of_all _ fun a => ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, ← div_eq_mul_inv]
    rw [abs_le]
    constructor <;>
      linarith [Int.floor_le (a / δ), Int.lt_floor_add_one (a / δ), le_abs_self (a / δ), neg_abs_le (a / δ)]
  have cell : ∀ i : ℤ, (fun a : ℝ => ⌊a / δ⌋) ⁻¹' {i} = Ici (i * δ) \ Ici ((i + 1 : ℤ) * δ) := fun i => by
    ext a
    simp [Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  have sum := hasSum_integral_iUnion (μ := x.rankMeasure) (f := fun a => (⌊a / δ⌋ : ℝ) ^ 2)
    (s := fun i : ℤ => (fun a : ℝ => ⌊a / δ⌋) ⁻¹' {i}) (fun i => cell i ▸ measurableSet_Ici.diff measurableSet_Ici)
    (fun i j hij => (Set.disjoint_singleton.2 hij).preimage _) mem.integrable_sq.integrableOn
  refine sum.summable.congr fun i => ?_
  rw [setIntegral_congr_fun (g := fun _ => (i : ℝ) ^ 2) (cell i ▸ measurableSet_Ici.diff measurableSet_Ici)
    (fun a ha => by simp only [show ⌊a / δ⌋ = i from ha]), setIntegral_const, cell, smul_eq_mul, mul_comm,
    measureReal_sdiff (Ici_subset_Ici.2 (by push_cast; linarith)) measurableSet_Ici, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step]
end L2Filtration

end ArithmeticProofFramework
