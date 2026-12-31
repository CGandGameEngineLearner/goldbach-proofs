import Conjectures.Liuxiv.FunctionFieldAdeleObstruction
import Conjectures.Liuxiv.CompactPeriodFourier

/-!
# Finite Fourier support on the additive adelic quotient

Liuxiv 2612.0205v1, p. 145, proof of Theorem 6.11. A box fixes a finite set
of admissible frequencies. They detect its cosets exactly.
-/

noncomputable section
namespace Liuxiv.FunctionFieldAdeleFourier

open FunctionFieldAdeleCocompact FunctionFieldAdeleObstruction CompactPeriodFourier
open FunctionFieldRiemannInequality FunctionFieldRiemannRochBounds
open PrincipalAdeleDiscreteness MeasureTheory

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  (h : IsGlobalFunctionField k F) (D : GlobalFunctionFieldPlace k F →₀ ℤ)

abbrev AdeleClass := FunctionFieldAdeleRing k F ⧸ principalAdeles h

def projection : AdeleClass h →+ Obstruction h D := QuotientAddGroup.mk' (imageGroup h D)

theorem projection_surjective : Function.Surjective (projection h D) :=
  QuotientAddGroup.mk'_surjective _

theorem projection_lc : IsLocallyConstant (projection h D) := by
  have : DiscreteTopology (Obstruction h D) := QuotientAddGroup.discreteTopology (image_open h D)
  exact (IsLocallyConstant.of_discrete (id : Obstruction h D → Obstruction h D)).comp_continuous
    QuotientAddGroup.continuous_mk

theorem projection_eq_zero (x : AdeleClass h) : projection h D x = 0 ↔ x ∈ imageGroup h D :=
  QuotientAddGroup.eq_zero_iff x

theorem projection_mk (x : FunctionFieldAdeleRing k F) :
    projection h D (QuotientAddGroup.mk x) = obstruction h D x :=
  rfl

/-- All frequencies of this level, as characters on the compact quotient. -/
def frequencies : Set (AddChar (AdeleClass h) ℂ) :=
  Set.range (fun ψ : AddChar (Obstruction h D) ℂ => ψ.compAddMonoidHom (projection h D))

theorem mem_frequencies (χ : AddChar (AdeleClass h) ℂ) :
    χ ∈ frequencies h D ↔ ∀ a ∈ imageGroup h D, χ a = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩ a ha
    rw [AddChar.compAddMonoidHom_apply, (projection_eq_zero h D a).mpr ha,
      AddChar.map_zero_eq_one]
  intro hp
  have he : imageGroup h D ≤ χ.toAddMonoidHom.ker := fun a ha => hp a ha
  let q := QuotientAddGroup.lift _ χ.toAddMonoidHom he
  exact ⟨AddChar.toAddMonoidHomEquiv.symm q, rfl⟩

theorem lc_of_mem {χ : AddChar (AdeleClass h) ℂ} (hχ : χ ∈ frequencies h D) :
    IsLocallyConstant χ := by
  obtain ⟨ψ, rfl⟩ := hχ
  exact (projection_lc h D).comp ψ

theorem frequencies_finite : (frequencies h D).Finite := by
  have := finite_obstruction h D
  let : Fintype (AddChar (Obstruction h D) ℂ) := AddChar.instFintype (Obstruction h D) ℂ
  exact Set.finite_range _

private theorem card_addChar (Q : Type*) [AddCommGroup Q] [Finite Q] :
    Nat.card (AddChar Q ℂ) = Nat.card Q := by
  let := Fintype.ofFinite Q
  rw [Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card]

theorem frequencies_card :
    Nat.card (frequencies h D) = Nat.card k ^ (riemannConstant h - defect h D).toNat := by
  have := finite_obstruction h D
  let e : AddChar (Obstruction h D) ℂ ≃ frequencies h D :=
    Equiv.ofInjective _ (AddChar.compAddMonoidHom_injective_left _ (projection_surjective h D))
  exact (Nat.card_congr e.symm).trans
    ((card_addChar (Obstruction h D)).trans (card_obstruction h D))

theorem frequencies_antitone (E : GlobalFunctionFieldPlace k F →₀ ℤ) (hle : D ≤ E) :
    frequencies h E ⊆ frequencies h D := by
  intro χ hχ
  exact (mem_frequencies h D χ).mpr fun a ha =>
    (mem_frequencies h E χ).mp hχ a (imageGroup_mono h D E hle ha)

theorem separates (x : AdeleClass h) :
    (∀ χ ∈ frequencies h D, χ x = 1) ↔ x ∈ imageGroup h D := by
  refine ⟨fun hp => ?_, fun hx χ hχ => (mem_frequencies h D χ).mp hχ _ hx⟩
  have := finite_obstruction h D
  refine (projection_eq_zero h D x).mp (AddChar.forall_apply_eq_zero.mp ?_)
  exact fun ψ => hp _ ⟨ψ, rfl⟩

theorem approximation_iff (x : FunctionFieldAdeleRing k F) :
    (∀ χ ∈ frequencies h D, χ (QuotientAddGroup.mk x) = 1) ↔
      ∃ y : F, x - diagonalEmbedding h y ∈ box h D := by
  rw [separates, ← projection_eq_zero, projection_mk, obstruction_eq_zero]

variable {B : Type*} (f : AdeleClass h → B)

theorem descends (hf : imageGroup h D ≤ periods f) (x y : AdeleClass h)
    (he : projection h D x = projection h D y) : f x = f y := by
  have hm : x - y ∈ imageGroup h D := QuotientAddGroup.eq_iff_sub_mem.mp he
  simpa only [sub_add_cancel] using (mem_periods f _).mp (hf hm) y

theorem locallyConstant_of_level (hf : imageGroup h D ≤ periods f) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open _).mpr fun x =>
    ⟨_, (projection_lc h D).isOpen_fiber (projection h D x), rfl, fun _ hy => ?_⟩
  exact descends h D f hf _ _ hy

theorem locallyConstant_iff :
    IsLocallyConstant f ↔ ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ,
      E ≤ 0 ∧ imageGroup h E ≤ periods f := by
  constructor
  · intro hf
    have := compact_adele_quotient h
    have ho := (isOpen_periods f hf).preimage
      (QuotientAddGroup.continuous_mk (N := principalAdeles h))
    obtain ⟨E,he,hsub⟩ := (box_nhds_iff h _).mp (ho.mem_nhds (by
      change (QuotientAddGroup.mk' (principalAdeles h)) 0 ∈ periods f
      rw [map_zero]
      exact (periods f).zero_mem))
    refine ⟨E,he,fun _ hx => ?_⟩
    obtain ⟨x,hx,rfl⟩ := hx
    exact hsub hx
  rintro ⟨E,_,he⟩
  exact locallyConstant_of_level h E f he

theorem locallyConstant_char_iff (χ : AddChar (AdeleClass h) ℂ) :
    IsLocallyConstant χ ↔ ∃ E : GlobalFunctionFieldPlace k F →₀ ℤ,
      E ≤ 0 ∧ χ ∈ frequencies h E := by
  constructor
  · intro hc
    obtain ⟨E, he, hp⟩ := (locallyConstant_iff h χ).mp hc
    refine ⟨E, he, (mem_frequencies h E χ).mpr fun a ha => ?_⟩
    simpa only [add_zero, AddChar.map_zero_eq_one] using (mem_periods χ a).mp (hp ha) 0
  rintro ⟨E, _, he⟩
  exact lc_of_mem h E he

theorem separates_classes (x : AdeleClass h) :
    (∀ χ : AddChar (AdeleClass h) ℂ, IsLocallyConstant χ → χ x = 1) ↔ x = 0 := by
  refine ⟨fun hp => ?_, fun hx χ _ => hx.symm ▸ χ.map_zero_eq_one⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  by_contra ha
  have ho := (principalAdeles_closed h).isOpen_compl.preimage
    (continuous_const.sub continuous_id : Continuous fun b => a - b)
  obtain ⟨E, _, he⟩ := (box_nhds_iff h _).mp (ho.mem_nhds (by
    change a - 0 ∉ principalAdeles h
    rwa [sub_zero]))
  obtain ⟨y, hy⟩ := (approximation_iff h E a).mp fun χ hc => hp χ (lc_of_mem h E hc)
  have hn := he hy
  change a - (a - diagonalEmbedding h y) ∉ principalAdeles h at hn
  rw [sub_sub_cancel] at hn
  exact hn ⟨y, rfl⟩

/-- The characteristic function of a single open subgroup. -/
def levelIndicator : AdeleClass h → ℂ := (imageGroup h D : Set (AdeleClass h)).indicator 1

theorem indicator_periods : periods (levelIndicator h D) = imageGroup h D := by
  ext a
  rw [mem_periods]
  constructor
  · intro he
    by_contra ha
    have h0 := he 0
    rw [add_zero, levelIndicator, Set.indicator_of_notMem ha,
      Set.indicator_of_mem (imageGroup h D).zero_mem] at h0
    exact zero_ne_one h0
  intro ha y
  by_cases hy : y ∈ imageGroup h D
  · rw [levelIndicator, Set.indicator_of_mem ((imageGroup h D).add_mem ha hy),
      Set.indicator_of_mem hy]
    rfl
  · rw [levelIndicator, Set.indicator_of_notMem (mt ((imageGroup h D).add_mem_cancel_left ha).mp hy),
      Set.indicator_of_notMem hy]

section Harmonic

variable [MeasurableSpace (AdeleClass h)] [BorelSpace (AdeleClass h)]

theorem exists_probability :
    ∃ μ : Measure (AdeleClass h), μ.IsAddHaarMeasure ∧ IsProbabilityMeasure μ := by
  have := compact_adele_quotient h
  let S : TopologicalSpace.PositiveCompacts (AdeleClass h) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  exact ⟨Measure.addHaarMeasure S, inferInstance, ⟨Measure.addHaarMeasure_self (K₀ := S)⟩⟩

variable (μ : Measure (AdeleClass h))

theorem indicator_coeff (χ : AddChar (AdeleClass h) ℂ) (hχ : χ ∈ frequencies h D) :
    coeff μ (levelIndicator h D) χ = (μ.real (imageGroup h D : Set (AdeleClass h)) : ℂ) := by
  have hfun : (fun x => levelIndicator h D x * χ (-x)) = levelIndicator h D := by
    funext x
    by_cases hx : x ∈ imageGroup h D
    · rw [(mem_frequencies h D χ).mp hχ _ ((imageGroup h D).neg_mem hx), mul_one]
    · rw [levelIndicator, Set.indicator_of_notMem hx, zero_mul]
  unfold coeff
  rw [hfun, levelIndicator, integral_indicator (image_open h D).measurableSet]
  simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one]

variable [μ.IsAddLeftInvariant] (g : AdeleClass h → ℂ)

theorem support_subset (hg : imageGroup h D ≤ periods g) :
    Function.support (coeff μ g) ⊆ frequencies h D := by
  intro χ hχ
  refine (mem_frequencies h D χ).2 fun a ha => ?_
  by_contra hne
  exact hχ (coeff_eq_zero_of_period μ g χ a (hg ha) hne)

theorem support_bound (hg : imageGroup h D ≤ periods g) :
    Nat.card (Function.support (coeff μ g)) ≤
      Nat.card k ^ (riemannConstant h - defect h D).toNat := by
  rw [← frequencies_card h D]
  exact Nat.card_mono (frequencies_finite h D) (support_subset h D μ g hg)

theorem finite_support (hg : IsLocallyConstant g) :
    (Function.support (coeff μ g)).Finite := by
  obtain ⟨E, _, he⟩ := (locallyConstant_iff h g).mp hg
  exact (frequencies_finite h E).subset (support_subset h E μ g he)

variable [IsProbabilityMeasure μ]

theorem mass_formula :
    (Nat.card k : ℝ) ^ (riemannConstant h - defect h D).toNat *
      μ.real (imageGroup h D : Set (AdeleClass h)) = 1 := by
  have := finite_obstruction h D
  have : (imageGroup h D).FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have he := MeasureTheory.AddSubgroup.index_mul_measure (imageGroup h D)
    (image_open h D).measurableSet μ
  rw [measure_univ, obstruction_index] at he
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    Nat.cast_pow, ENNReal.toReal_one] using congrArg ENNReal.toReal he

theorem indicator_support :
    Function.support (coeff μ (levelIndicator h D)) = frequencies h D := by
  refine Set.Subset.antisymm (support_subset h D μ _ (indicator_periods h D).ge) ?_
  intro χ hχ
  rw [Function.mem_support, indicator_coeff h D μ χ hχ, Complex.ofReal_ne_zero]
  intro hz
  have he := mass_formula h D μ
  rw [hz, mul_zero] at he
  exact zero_ne_one he

theorem inversion (hg : imageGroup h D ≤ periods g) (x : AdeleClass h) :
    g x = ∑ χ ∈ (frequencies_finite h D).toFinset, coeff μ g χ * χ x := by
  classical
  have := compact_adele_quotient h
  have := finite_obstruction h D
  have H := finite_inversion (Q := Obstruction h D) μ g (projection h D) (projection_surjective h D) (projection_lc h D)
    (locallyConstant_of_level h D g hg) (descends h D g hg) x
  refine H.trans ?_
  refine Finset.sum_bij (fun ψ _ => ψ.compAddMonoidHom (projection h D)) ?_ ?_ ?_ ?_
  · exact fun ψ _ => (Set.Finite.mem_toFinset _).mpr ⟨ψ, rfl⟩
  · exact fun _ _ _ _ he =>
      AddChar.compAddMonoidHom_injective_left _ (projection_surjective h D) he
  · intro χ hχ
    obtain ⟨ψ, rfl⟩ := (Set.Finite.mem_toFinset _).mp hχ
    exact ⟨ψ, Finset.mem_univ _, rfl⟩
  · exact fun _ _ => rfl

theorem support_inversion (hg : IsLocallyConstant g) (x : AdeleClass h) :
    g x = ∑ χ ∈ (finite_support h μ g hg).toFinset, coeff μ g χ * χ x := by
  obtain ⟨E, _, he⟩ := (locallyConstant_iff h g).mp hg
  refine (inversion h E μ g he x).trans (Finset.sum_subset ?_ ?_).symm
  · exact fun χ hχ => (Set.Finite.mem_toFinset _).mpr
      (support_subset h E μ g he ((Set.Finite.mem_toFinset _).mp hχ))
  · intro χ _ hn
    simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hn
    rw [hn, zero_mul]

theorem support_iff (hg : IsLocallyConstant g) :
    Function.support (coeff μ g) ⊆ frequencies h D ↔ imageGroup h D ≤ periods g := by
  refine ⟨fun hs a ha y => ?_, support_subset h D μ g⟩
  rw [support_inversion h μ g hg (a + y), support_inversion h μ g hg y]
  refine Finset.sum_congr rfl fun χ hχ => ?_
  rw [AddChar.map_add_eq_mul, (mem_frequencies h D χ).mp
    (hs ((Set.Finite.mem_toFinset _).mp hχ)) a ha, one_mul]

theorem detects (hg : imageGroup h D ≤ periods g)
    (x : AdeleClass h) (hx : g x ≠ 0) :
    ∃ χ ∈ frequencies h D, coeff μ g χ ≠ 0 := by
  by_contra! hn
  apply hx
  rw [inversion h D μ g hg]
  exact Finset.sum_eq_zero fun χ hχ => by
    rw [hn χ ((Set.Finite.mem_toFinset _).mp hχ), zero_mul]

theorem level_transfer {A H : Type*} [Group H] (χ : A → AddChar (AdeleClass h) ℂ)
    (hχ : ∀ ψ ∈ frequencies h D, ∃ a, χ a = ψ)
    (N : Subgroup H) (η : N → ℂ) (l : A → H) (r : AdeleClass h → H)
    (w : AdeleClass h → ℂ) (f₀ : H → ℂ)
    (he : ∀ (u : N) (z : H), f₀ (u.val * z) = η u * f₀ z)
    (hi : ∀ a z, f₀ (l a * z) = f₀ z)
    (hc : ∀ a y, ∃ u : N,
      u.val = l a * r y * (l a)⁻¹ * (r y)⁻¹ ∧ η u = χ a y)
    (hr : r 0 = 1) (hw : w 0 = 1)
    {X : Type*} [MeasurableSpace X] (ν : Measure X) (s : X → H) (b : X → ℂ)
    (z : H) (hf : ∀ x, imageGroup h D ≤ periods (periodFunction r w f₀ (s x * z)))
    (hne : (∫ x, b x * f₀ (s x * z) ∂ν) ≠ 0) :
    ∃ (x : X) (a : A), b x * f₀ (s x * z) ≠ 0 ∧ χ a ∈ frequencies h D ∧
      (∫ y, w y * f₀ (r y * (l a * (s x * z))) ∂μ) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero hne
  have h0 : periodFunction r w f₀ (s x * z) 0 ≠ 0 := by
    rw [periodFunction, hr, hw, one_mul, one_mul]
    intro hzero
    exact hx (by rw [hzero, mul_zero])
  obtain ⟨ψ, hψ, hval⟩ := detects h D μ _ (hf x) _ h0
  obtain ⟨a, rfl⟩ := hχ ψ hψ
  rw [coeff_eq_translated_period μ χ N η l r w f₀ he hi hc] at hval
  exact ⟨x, a, hx, hψ, hval⟩

end Harmonic

end Liuxiv.FunctionFieldAdeleFourier
end
