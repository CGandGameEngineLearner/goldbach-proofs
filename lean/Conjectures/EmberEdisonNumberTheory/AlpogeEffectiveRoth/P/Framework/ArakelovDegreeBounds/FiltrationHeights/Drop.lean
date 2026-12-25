module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal2

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.ZeroNeTopSupMemTheory
open SubmoduleSystem SubmoduleSystem.Sub ClosedSubmoduleSystem
variable {T : ClosedSubmoduleSystem} {n : T.toSubmoduleSystem.Sub Unit}

theorem integrableOnIoi_5 {f : ℝ → ℝ} (hf : Antitone f) {a : ℝ} (h : ∀ r, a ≤ r → f r = 0) :
    IntegrableOn f (Ioi 0) := by
  have h₁ : IntegrableOn f (Icc 0 a) := (hf.antitoneOn _).integrableOn_isCompact isCompact_Icc
  have hEq : Set.EqOn f (fun _ => (0 : ℝ)) (Ici a) := by
    intro r hr
    exact h r (Set.mem_Ici.mp hr)
  have h₂ : IntegrableOn f (Ici a) :=
    (integrableOn_congr_fun hEq measurableSet_Ici).2 integrableOn_zero
  exact (h₁.union h₂).mono_set fun r hr => (le_total r a).imp (fun hra => ⟨le_of_lt hr, hra⟩) id

def drop (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : ℝ := (T.rel A (T.scale (-r) B)).toReal

theorem dropNonneg (A B : T.toSubmoduleSystem.Sub Unit) (r : ℝ) : 0 ≤ drop A B r := ENNReal.toReal_nonneg

theorem relEqDrop (A B : T.L Unit) (r : ℝ) : RealValuedLattice.rel A (ShiftLattice.shift r B) = drop A.1 B.1 r := by
  have e : (ShiftLattice.shift r B).1 = T.scale (-r) B.1 := by rw [T.scale_eq_shift_neg, neg_neg]; rfl
  rw [drop, ← e, ← T.rel_inf, ← comapDistinctEqRel inf_le_left]
  exact (comapDistinctEqIntegralIdentity A.2 (A ⊓ ShiftLattice.shift r B).2).symm

theorem maxIdentity_2 (x x' : T.toLatticeSystem.X) (r : ℝ) : L2Point.shiftedRelativeRank x x' r = drop x.pt.1 x'.pt.1 r := relEqDrop _ _ r

theorem specIdentity_5 : (ShiftLattice.base : T.L Unit).1 = T.o := SubmoduleSystem.Sub.nIdentity T.o

variable {A A' B B' : T.toSubmoduleSystem.Sub Unit}

theorem dropEqRel (hB : B ∈ T.L Unit) : drop A B 0 = (T.rel A B).toReal := by
  rw [drop, neg_zero, sIdentity (T.L_le_C _ hB)]

theorem antitoneDrop (hA : A ∈ T.L Unit) (hB : B ∈ T.L Unit) : Antitone (drop A B) := fun r _ h =>
  ENNReal.toReal_mono (relDistinct (T.L_le_C _ hA) (hSTendstoMem (-r) hB))
    (T.relBound A (subAddCancelSubNonnegLe (neg_le_neg h) (T.L_le_C _ hB)))

theorem dropEqZero (hB : B ∈ T.L Unit) {a b r : ℝ} (h : A ≤ T.scale (-a) T.o) (h' : T.scale b T.o ≤ B)
    (hr : a + b ≤ r) : drop A B r = 0 := by
  have ho := T.L_le_C _ (submoduleSystemSubMem_2 (T := T))
  have : A ≤ T.scale (-r) B :=
    calc A ≤ T.scale (-r + b) T.o := h.trans (subAddCancelSubNonnegLe (by linarith) ho)
      _ ≤ T.scale (-r) B := by
        rw [singleEqMul _ _ ho]
        exact (monotoneInProof _ (T.scale_mem_C _ _ ho) (T.L_le_C _ hB)).2 h'
  rw [drop, T.rel_eq_zero_of_le this, ENNReal.toReal_zero]

def valuationIdentity_4 (hn : n ∈ T.L Unit) {φ : ℝ} (h : T.scale φ T.o ≤ n) (h' : n ≤ T.scale (-φ) T.o) : T.toLatticeSystem.X where
  pt := ⟨n, hn⟩
  chain s hs := by
    have := T.scale_eq_shift_neg (-s) (⟨n, hn⟩ : T.L Unit)
    rw [neg_neg] at this
    exact ((sIdentity (T.L_le_C _ hn)).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 hs) (T.L_le_C _ hn))).trans this.le
  integrableOn_rel_pt_shift_base := by
    simp only [relEqDrop, specIdentity_5]
    exact integrableOnIoi_5 (antitoneDrop hn submoduleSystemSubMem_2) (a := φ + 0) fun r =>
      dropEqZero submoduleSystemSubMem_2 h' (sIdentity (T.L_le_C _ submoduleSystemSubMem_2)).le
  integrableOn_rel_base_shift_pt := by
    simp only [relEqDrop, specIdentity_5]
    refine integrableOnIoi_5 (antitoneDrop submoduleSystemSubMem_2 hn) (a := 0 + φ) fun r => dropEqZero hn ?_ h
    rw [neg_zero, sIdentity (T.L_le_C _ submoduleSystemSubMem_2)]

theorem relLeDist_2 (x x' : T.toLatticeSystem.X) : (T.rel x.pt.1 x'.pt.1).toReal ≤ dist x x' := by
  rcases (dist_nonneg (x := x) (y := x')).eq_or_lt with h | h
  · rw [← h, dist_eq_zero.1 h.symm, T.relEqZero_2, ENNReal.toReal_zero]
  obtain ⟨μ, hμ, hell, -, hd⟩ := L2Point.univEqENNReal x x'
  have : IsProbabilityMeasure μ := ⟨hμ.trans (by change ENNReal.ofReal (Fintype.card Unit) = 1; simp)⟩
  have hint : Integrable (fun a => a ^ 2) μ := Integrable.of_integral_ne_zero (hd ▸ (pow_pos h 2).ne')
  set d := dist x x'
  calc (T.rel x.pt.1 x'.pt.1).toReal = ∫ a, max (a - 0) 0 ∂μ := by rw [← hell, maxIdentity_2, dropEqRel x'.pt.2]
    _ ≤ ∫ a, (a ^ 2 / (2 * d) + d / 2) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun a => le_max_right _ _)
        ((hint.div_const _).add (integrable_const _)) (.of_forall fun a => max_le ?_ (by positivity))
      rw [sub_zero, ← sub_nonneg, show a ^ 2 / (2 * d) + d / 2 - a = (a - d) ^ 2 / (2 * d) by field_simp; ring]
      positivity
    _ = d := by
      rw [integral_add (hint.div_const _) (integrable_const _), integral_div, ← hd]
      simp only [integral_const, probReal_univ, one_smul]
      field_simp
      ring

theorem distIdentity_11 (x x' : T.toLatticeSystem.X) :
    dist x x' = √(2 * ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r)) := by
  simp only [L2Point.distEqIoi, maxIdentity_2]

theorem onePointLeCard (x x' : T.toLatticeSystem.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    add_nonneg (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rInProof_3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rInProof_3,
          dropEqZero x.pt.2 h₂' h₁         rInProof_3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [distIdentity_11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

def trunc (x : T.toLatticeSystem.X) (φ : ℕ) : T.toLatticeSystem.X :=
  valuationIdentity_4 (n := x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o) (φ := φ)
    ((T.L Unit).sup_mem ((T.L Unit).inf_mem x.pt.2 (hSTendstoMem _ submoduleSystemSubMem_2)) (hSTendstoMem _ submoduleSystemSubMem_2)) le_sup_right
    (sup_le inf_le_right (subAddCancelSubNonnegLe (neg_le_self φ.cast_nonneg) (T.L_le_C _ submoduleSystemSubMem_2)))

theorem truncIdentity_8 (x : T.toLatticeSystem.X) (φ : ℕ) :
    (trunc x φ).pt.1 = x.pt.1 ⊓ T.scale (-(φ : ℝ)) T.o ⊔ T.scale φ T.o := rfl

theorem tendstoGtRel_6 (x : T.toLatticeSystem.X) :
    Tendsto (fun φ => T.rel (trunc x φ).pt.1 x.pt.1 + T.rel x.pt.1 (trunc x φ).pt.1) atTop (𝓝 0) := by
  have h := (T.tails x.pt.1 x.pt.2).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) fun φ => ?_
  simp only [Function.comp, SubmoduleSystem.Sub.nIdentity, truncIdentity_8]
  rw [add_comm, T.relIdentity_9 inf_le_left]
  exact add_le_add ((T.relBound _ le_sup_left).trans_eq (T.rel_inf _ _)) le_rfl

theorem dropBound (x : T.toLatticeSystem.X) (φ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r ≤ drop T.o x.pt.1 r + drop x.pt.1 T.o r := by
  have ho := T.L_le_C _ (submoduleSystemSubMem_2 (T := T))
  have hx := T.L_le_C _ x.pt.2
  have hxr : x.pt.1 ≤ T.scale (-r) x.pt.1 := (sIdentity hx).ge.trans (subAddCancelSubNonnegLe (neg_nonpos.2 hr) hx)
  refine add_le_add (ENNReal.toReal_mono (relDistinct ho (hSTendstoMem _ x.pt.2)) ?_)
    (ENNReal.toReal_mono (relDistinct hx (hSTendstoMem _ submoduleSystemSubMem_2)) ?_)
  · rw [truncIdentity_8, T.relIdentity_9 (inf_le_left.trans hxr)]
    exact T.relBound_3 (T.scale_le _ φ.cast_nonneg _ ho) _
  · rw [← T.rel_inf x.pt.1 (T.scale (-r) T.o)]
    refine T.relBound _ ?_
    rw [truncIdentity_8, supMemHSEq _ ((T.C _).inf_mem hx (T.scale_mem_C _ _ ho)) (T.scale_mem_C _ _ ho), infMemHSEq _ hx (T.scale_mem_C _ _ ho),
      ← singleEqMul _ _ ho]
    exact le_sup_of_le_left (inf_le_inf hxr (subAddCancelSubNonnegLe (add_le_of_nonpos_right (neg_nonpos.2 φ.cast_nonneg)) ho))

theorem tendstoTrunc (x : T.toLatticeSystem.X) : Tendsto (trunc x) atTop (𝓝 x) := by
  have hdom : IntegrableOn (fun r => drop T.o x.pt.1 r + drop x.pt.1 T.o r) (Ioi 0) := by
    have h₁ := x.integrableOn_rel_pt_shift_base
    have h₂ := x.integrableOn_rel_base_shift_pt
    simp only [relEqDrop, specIdentity_5] at h₁ h₂
    exact h₂.add h₁
  have hanti : ∀ φ, Antitone fun r => drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ =>
    (antitoneDrop (trunc x φ).pt.2 x.pt.2).add (antitoneDrop x.pt.2 (trunc x φ).pt.2)
  have hpos : ∀ φ r, 0 ≤ drop (trunc x φ).pt.1 x.pt.1 r + drop x.pt.1 (trunc x φ).pt.1 r := fun φ r =>
    add_nonneg (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hzeroImpl : Tendsto (fun φ => drop (trunc x φ).pt.1 x.pt.1 0 + drop x.pt.1 (trunc x φ).pt.1 0) atTop (𝓝 0) := by
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendstoGtRel_6 x)).congr fun φ => ?_
    rw [dropEqRel x.pt.2, dropEqRel (trunc x φ).pt.2, Function.comp, ENNReal.toReal_add
      (relDistinct (T.L_le_C _ (trunc x φ).pt.2) x.pt.2) (relDistinct (T.L_le_C _ x.pt.2) (trunc x φ).pt.2)]
  have hint := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ)) _
    (fun φ => (hanti φ).measurable.aestronglyMeasurable) hdom
    (fun φ => (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => by
      rw [Real.norm_of_nonneg (hpos φ r)]
      exact dropBound x φ (le_of_lt hr)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr =>
      squeeze_zero (hpos · r) (fun φ => hanti φ (le_of_lt hr)) hzeroImpl))
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [distIdentity_11, integral_zero, mul_zero, Real.sqrt_zero] using (hint.const_mul 2).sqrt

end ArithmeticProofFramework.ZeroNeTopSupMemTheory
