module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.Flat
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : L2Filtration L} {A B : Set Ω} {S T : L}

theorem powEqFinrank (hx : Φ.Rep f x) : radius x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← matrixEqPow, Φ.lowIdentity hx hx]
  simp only [sq]

theorem distEqSubmodule (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [integrableOnEqIoi, powEqFinrank hx, powEqFinrank hy, Φ.lowIdentity hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem isomorphicImpl (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using distEqSubmodule hx hy

theorem aevalIff (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem realEqRank (Φ : Flat L ν) : ν.real univ = totalRank L := by
  rw [← rankMeasure_univ 0, Φ.law Φ.aevalIff, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem polynomialLePos (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← rankMeasure_Ici_eq_val_step, Φ.law hx, map_measureReal_apply (Φ.measurableGtENNReal hx) measurableSet_Ici]

theorem integralEqSSup (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.rankMeasure = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.measurableGtENNReal hx).aemeasurable hF.aestronglyMeasurable]

theorem integrableIff (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.rankMeasure ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.measurableGtENNReal hx).aemeasurable]
  rfl

structure subringInProof_10 (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  measurableGtENNReal : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (ofLatticeElement S)

theorem subringInProof_10.lowIdentity (hS : Φ.subringInProof_10 A S) (hx : Φ.Rep f x) : conePairing (ofLatticeElement S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.lowIdentity hS.rep hx, ← integral_indicator hS.measurableGtENNReal]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem subringInProof_10.realIdentity_6 (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← matrixIdentity_29, hS.lowIdentity hT.rep, integral_indicator_one hT.measurableGtENNReal, measureReal_restrict_apply hT.measurableGtENNReal, inter_comm]

theorem subringInProof_10.aevalEqC (hS : Φ.subringInProof_10 A S) : val S = ν.real A := by simpa using hS.realIdentity_6 hS

theorem subringInProof_10.mono (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (RealValuedLattice.aEqB_3 inf_le_left (by rw [hS.realIdentity_6 hT, inter_eq_left.2 h, hS.aevalEqC]))

variable [IsFiniteMeasure ν]
theorem existsMvPowerSeries (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.subringInProof_10 A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [stepEqTop _ h₀, eq_comm]
    refine CompleteRankLattice.aEqTop ?_
    rw [polynomialLePos hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.realEqRank]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [stepEqS _ h₀ h₁]
    exact RealValuedLattice.aEqB_3 (x.anti h₁) (by rw [polynomialLePos hx, polynomialLePos hx, one h₀ h₁, one one_pos le_rfl])
  · rw [stepEqBot_3 _ h₁, eq_comm]
    refine CompleteRankLattice.aEqBot ?_
    rw [polynomialLePos hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem subringInProof_10.degreeOfLeN (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : Φ.subringInProof_10 (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.existsMvPowerSeries (hS.measurableGtENNReal.inter hT.measurableGtENNReal)
  rwa [← RealValuedLattice.aEqB_3 (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.realIdentity_6 hT, hU.aevalEqC])]

theorem subringInProof_10.submoduleEqTop (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 B T) : Φ.subringInProof_10 (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.existsMvPowerSeries (hS.measurableGtENNReal.union hT.measurableGtENNReal)
  have cNePow := RealValuedLattice.val_sup_add_val_inf S T
  rw [hS.realIdentity_6 hT, hS.aevalEqC, hT.aevalEqC, ← measureReal_union_add_inter hT.measurableGtENNReal, ← hU.aevalEqC] at cNePow
  rwa [RealValuedLattice.aEqB_3 (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem subringIci (hx : Φ.Rep f x) (a : ℝ) : Φ.subringInProof_10 (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.existsMvPowerSeries (Φ.measurableGtENNReal hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (jointRankMeasure (ofLatticeElement S) x) :=
    ((integrableGtMeasure_2 _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (jointRankMeasure (ofLatticeElement S) x) := (integrableGt_2 _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (jointRankMeasure (ofLatticeElement S) x) :=
    (integrableGtMeasure_4 _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂jointRankMeasure (ofLatticeElement S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), map_snd_jointRankMeasure,
      integralEqSSup hx (by fun_prop), ← integral_indicator hS.measurableGtENNReal]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂jointRankMeasure (ofLatticeElement S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrableGtMeasure_4 _ _) i₂, integral_const_mul, ← L2Filtration.lowIdentity, ← measureIdentity_7, matrixIdentityEq,
      hS.lowIdentity hx, hS.aevalEqC, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂jointRankMeasure (ofLatticeElement S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [map_fst_jointRankMeasure, Φ.law hS.rep]
    refine (ae_map_iff (Φ.measurableGtENNReal hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[jointRankMeasure (ofLatticeElement S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[jointRankMeasure (ofLatticeElement S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (RealValuedLattice.aEqB_3 inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, jointRankMeasure_Ici_prod_Ici, measureEqStep_2, stepEqS_2] at this))
  rwa [← RealValuedLattice.aEqB_3 below (by rw [polynomialLePos hx, hS.aevalEqC])]

theorem distEqPow_6 (hx : Φ.Rep f x) (hy : Φ.Rep g y) : jointRankMeasure x y = ν.map fun ω => (f ω, g ω) :=
  measureIdentity _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.measurableGtENNReal hx).prodMk (Φ.measurableGtENNReal hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (subringIci hx a).realIdentity_6 (subringIci hy b)]
    rfl

theorem integralEqZero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ conePairing (ofLatticeElement (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ conePairing (ofLatticeElement (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, conePairing (ofLatticeElement (y.step a)) x = 0) (hz0Impl : ∀ b, conePairing (ofLatticeElement (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (isIntegralIff : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integralEqZero_2 (Φ.measurableGtENNReal hx) int ((Φ.measurableGtENNReal hy).prodMk (Φ.measurableGtENNReal hz)) (fun a b => ?_) hF isIntegralIff
  have mulBoundInProof := subringIci hy a
  have constantCoeffEqAdd := subringIci hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := hz0Impl b
  rw [(mulBoundInProof.degreeOfLeN constantCoeffEqAdd).lowIdentity hx] at h₁
  rw [(mulBoundInProof.submoduleEqTop constantCoeffEqAdd).lowIdentity hx] at h₂
  rw [mulBoundInProof.lowIdentity hx] at h₃
  rw [constantCoeffEqAdd.lowIdentity hx] at h₄
  have cNePow := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) constantCoeffEqAdd.measurableGtENNReal
  have := congrArg (fun m => ∫ ω, f ω ∂m) cNePow
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem univIciEqIci (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : univIci x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [univIci, distEqPow_6 hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.measurableGtENNReal hx).prodMk (Φ.measurableGtENNReal hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem univIciIdentity (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : univIci (c • x) y a = c ^ 2 * univIci x y a := by
  simp only [univIciEqIci (Φ.smul c hx) hy, univIciEqIci hx hy, mul_pow, integral_const_mul]

theorem indicatorIdentityIdentity_4 (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : univIci (x ⊞₂ y) z a = univIci x z a + univIci y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [univIciEqIci (Φ.add hx hy) hz, univIciEqIci hx hz, univIciEqIci hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem univIciDist (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(univIci x z a) - √(univIci y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.measurableGtENNReal hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(univIci x z a) = radius u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.measurableGtENNReal hx).indicator hA) ((Φ.memLp hx).indicator hA.nullMeasurableSet)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (valueNonneg u), powEqFinrank hu, univIciEqIci hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, euImpl⟩ := cut hx
  obtain ⟨v, hvImpl, ev⟩ := cut hy
  rw [euImpl, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [distEqSubmodule hu hvImpl, distEqSubmodule hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integralIdentity_5 (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, univIci x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integralEqZero_2 (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.measurableGtENNReal hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.measurableGtENNReal hy).prodMk (Φ.measurableGtENNReal hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← univIciEqIci hx hy, hc, setIntegral_const,
      polynomialLePos hy, smul_eq_mul, sub_self]

end ArithmeticProofFramework.L2Filtration.Flat
