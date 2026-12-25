module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.MixedMoment

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace L2Filtration.IntegralMapAemeasurableTheory
variable {L : Type*} [CompleteRankLattice L]

theorem stepBoundInProof_53 (x y : L2Filtration L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (convolution x y).step (a + b) := by
  rw [stepEqIio_2]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem infinitePlaceLeLogHeight {x y z : L2Filtration L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : convolution x y ≤ z := fun c => by
  rw [stepEqIio_2, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem infLeInfStepBoundLe {x x' y y' : L2Filtration L} (h : x ≤ x') (h' : y ≤ y') : convolution x y ≤ convolution x' y' :=
  infinitePlaceLeLogHeight fun a b => (inf_le_inf (h a) (h' b)).trans (stepBoundInProof_53 x' y' a b)

theorem constEqNatAbs_2 (x : L2Filtration L) (c : ℝ) : convolution x (const c) = x.shift c := by
  refine le_antisymm (infinitePlaceLeLogHeight fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [constEqBot_3 h, inf_bot_eq]; exact bot_le
  · have := stepBoundInProof_53 x (const c) (a - c) c
    rwa [constEqTop_2 le_rfl, inf_top_eq, sub_add_cancel] at this

theorem natAbsBound_12 (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y ≤ (convolution x y).shift c :=
  infinitePlaceLeLogHeight fun a b => by
    rw [natAbsEqStep, natAbsEqStep, ← sub_add_eq_add_sub]
    exact stepBoundInProof_53 x y (a - c) b

theorem natAbsIdentity_23 (x y : L2Filtration L) (c : ℝ) : convolution (x.shift c) y = (convolution x y).shift c := by
  refine le_antisymm (natAbsBound_12 x y c) fun a => ?_
  have := natAbsBound_12 (x.shift c) y (-c) (a - c)
  rwa [natAbsIdentity, add_neg_cancel, natAbsEqX, natAbsEqStep, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) {a : ℝ}

theorem stepBoundInProof_51 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem stepIdentity_21 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (stepBoundInProof_51 h x ((hc c).2 le_rfl))

theorem stepEqTop_4 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => stepBoundInProof_51 h x (ha b))

theorem stepEqBot_4 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem stepLeT {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [comp_step, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | hNeInProof
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, CompleteRankLattice.infLeInfLeftRelBoundEq dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem monotoneIdEqX (h : PrimesPminLogPminData id) (x : L2Filtration L) : comp id h x = x := by
  ext a; exact stepIdentity_21 h x fun _ => Iff.rfl

theorem evalIffEqMulGt (t : ℝ≥0) (h : PrimesPminLogPminData fun a => t * a) (x : L2Filtration L) : dilate t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [zModEqCone, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [constEqTop_2 ha, stepEqTop_4 h x fun b => by simpa using ha]
    · rw [constEqBot_3 ha, stepEqBot_4 h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [evalIffEqStep ht, stepIdentity_21 h x fun b => (div_le_iff₀' pos).symm]

theorem stepIdentityLeMaxLeftEq (A : ℝ≥0) (h : PrimesPminLogPminData fun a => max (-A) (min A a)) (x : L2Filtration L) : truncate A x = comp _ h x := by
  ext a
  rw [stepIdentity]
  split_ifs with h₁ h₂
  · rw [stepEqTop_4 h x fun b => h₁.trans (le_max_left _ _)]
  · rw [stepIdentity_21 h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [stepEqBot_4 h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem inlBoundIdentity {δ θ : ℝ} (hδ : 0 < δ) (h : PrimesPminLogPminData fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : L2Filtration L) :
    discretize δ θ hδ x = comp _ h x := by
  ext a
  rw [inlBoundEqStep, stepIdentity_21 h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem addBound_217 {x y : L2Filtration L} {δ : ℝ} (h : x ≤ y.shift δ) : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂jointRankMeasure x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      measureEqStep_2, jointRankMeasure_Ici_prod_Ici, ← natAbsEqStep, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrableGt_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.1) (jointRankMeasure x y) :=
  (memLpGtMeasure x y).integrable one_le_two

theorem integrableGtMeasure_2 (x y : L2Filtration L) : Integrable (fun p : ℝ × ℝ => p.2) (jointRankMeasure x y) :=
  (memLpGtMeasure_2 x y).integrable one_le_two

theorem measureIdentity_7 (x y : L2Filtration L) : x.firstMoment = ∫ p, p.1 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_fst_jointRankMeasure x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem measureIdentity_6 (x y : L2Filtration L) : y.firstMoment = ∫ p, p.2 ∂jointRankMeasure x y := by
  rw [firstMoment, ← map_snd_jointRankMeasure x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem xEqY_7 {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  have le : ∀ᵐ p ∂jointRankMeasure x y, p.1 ≤ p.2 := by
    simpa using addBound_217 (δ := 0) (by rwa [natAbsEqX])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[jointRankMeasure x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrableGt_2 x y) (integrableGtMeasure_2 x y) le]
    refine le_antisymm (integral_mono_ae (integrableGt_2 x y) (integrableGtMeasure_2 x y) le) ?_
    rwa [← measureIdentity_7, ← measureIdentity_6]
  have bGt : x.rankMeasure = y.rankMeasure := by
    rw [← map_fst_jointRankMeasure x y, ← map_snd_jointRankMeasure x y]
    exact Measure.map_congr eq
  ext a
  exact RealValuedLattice.aEqB_3 (h a) (by rw [← rankMeasure_Ici_eq_val_step, ← rankMeasure_Ici_eq_val_step, bGt])

theorem addIdentity_502 (x y : L2Filtration L) : (convolution x y).firstMoment = x.firstMoment + y.firstMoment := by
  rw [firstMoment, addIdentity_60, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrableGt_2 x y) (integrableGtMeasure_2 x y), ← measureIdentity_7, ← measureIdentity_6]

theorem monoMeasurableEq {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).rankMeasure = x.rankMeasure.map φ := by
  have m := h.mono.measurable
  rw [rankMeasure, measureIdentity_10, rankMeasure, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrableSubMembership {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : Integrable φ x.rankMeasure := by
  have := (memLpInProof (comp φ h x)).integrable one_le_two
  rw [monoMeasurableEq] at this
  exact this.comp_measurable h.mono.measurable

theorem cardEqSum_3 {φ : ℝ → ℝ} (h : PrimesPminLogPminData φ) (x : L2Filtration L) : (comp φ h x).firstMoment = ∫ a, φ a ∂x.rankMeasure := by
  rw [firstMoment, monoMeasurableEq, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem addIdentity_306 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (V x : L2Filtration L) :
    convolution (comp φ hφ V) (convolution (comp ψ hψ V) x) = convolution (comp (φ + ψ) h V) x := by
  refine (xEqY_7 (infinitePlaceLeLogHeight fun u v => stepLeT h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (stepBoundInProof_51 hφ V le_rfl) (inf_le_inf_right _ (stepBoundInProof_51  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (convolution (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (stepBoundInProof_53 ..)
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := stepBoundInProof_53 ..
      _ ≤ (convolution (comp φ hφ V) (convolution (comp ψ hψ V) x)).step (u + v) :=
        L2Filtration.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [addIdentity_502, cardEqSum_3, Pi.add_apply]
    rw [integral_add (integrableSubMembership hφ V) (integrableSubMembership hψ V), add_assoc]

theorem addIdentity_190 (φ ψ : ℝ → ℝ) (hφ : PrimesPminLogPminData φ) (hψ : PrimesPminLogPminData ψ) (h : PrimesPminLogPminData (φ + ψ)) (x : L2Filtration L) :
    convolution (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [constEqNatAbs_2, natAbsEqX] using addIdentity_306 φ ψ hφ hψ h x (const 0)

end L2Filtration.IntegralMapAemeasurableTheory
end ArithmeticProofFramework
