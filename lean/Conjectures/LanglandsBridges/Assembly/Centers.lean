import Conjectures.LanglandsBridges.Assembly.Reciprocal
open IsDedekindDomain Polynomial
noncomputable section
namespace DanusWeil.Places
variable (F : Type) [Field F]
theorem center (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (hh : ∀ x : R, algebraMap R F x ∈ V) :
    ∃ i : HeightOneSpectrum R, (i.valuation F).valuationSubring = V := by
  let f : R →+* V := (algebraMap R F).codRestrict V.toSubring hh
  let P := Ideal.comap f (IsLocalRing.maximalIdeal V)
  have unit (b : R) (hb : b ∉ P) : (algebraMap R F b)⁻¹ ∈ V := by
    have hu : IsUnit (f b) := IsLocalRing.notMem_maximalIdeal.mp hb
    obtain ⟨u,hu⟩ := hu
    have he := Units.val_inv_eq_inv_val (u.map (algebraMap V F).toMonoidHom)
    exact (show (↑(u⁻¹) : V).val = (algebraMap R F b)⁻¹ from by
      change (↑(u⁻¹) : V).val = (f b).val⁻¹
      rw [← hu];exact he) ▸ (↑(u⁻¹) : V).property
  have hn : P ≠ ⊥ := by
    intro he
    apply hne
    apply top_unique
    intro x _
    obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
    rw [div_eq_mul_inv]
    exact V.toSubring.mul_mem (hh a) (unit b (by rw [he,Ideal.mem_bot];exact nonZeroDivisors.ne_zero hb))
  let i : HeightOneSpectrum R := ⟨P,inferInstance,hn⟩
  refine ⟨i,?_⟩
  have : Ring.KrullDimLE 1 (i.valuation F).valuationSubring := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    infer_instance
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  intro x hx
  obtain ⟨a,b,hb⟩ := i.exists_primeCompl_mul_eq_of_integer x hx
  have hnz : algebraMap R F b.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr (fun h => b.property (h.symm ▸ i.asIdeal.zero_mem))
  rw [← mul_inv_cancel_right₀ hnz x,hb]
  exact V.toSubring.mul_mem (hh a) (unit _ b.property)

theorem integral_mem {R : Type} [CommRing R] [Algebra R F] (V : ValuationSubring F)
    (hh : ∀ x : R, algebraMap R F x ∈ V) (x : F) (hx : IsIntegral R x) : x ∈ V := by
  let f : R →+* V := (algebraMap R F).codRestrict V.toSubring hh
  let := f.toAlgebra
  have : IsScalarTower R V F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hx.tower_top (A := V))
  exact (show a.val = x from ha) ▸ a.property

theorem bounded_polynomials (k : Type) [Field k] [Fintype k] [Algebra (Polynomial k) F]
    (V : ValuationSubring F) (hx : algebraMap (Polynomial k) F X ∈ V) :
    ∀ p : Polynomial k, algebraMap (Polynomial k) F p ∈ V := by
  intro p
  induction p using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add];exact V.toSubring.add_mem ha hb
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    refine V.toSubring.mul_mem ?_ (V.pow_mem hx n)
    by_cases h : a = 0
    · simp [h]
    apply (V.valuation_le_one_iff _).mp
    apply le_of_eq
    apply (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_pos_of_lt (Fintype.one_lt_card :
      1 < Fintype.card k)).ne').mp
    rw [← map_pow,← map_pow,← map_pow,FiniteField.pow_card_sub_one_eq_one _ h,map_one,map_one,map_one]

variable (k : Type) [Field k] [Fintype k] [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
local notation "O₀" => (FunctionField.ringOfIntegers k F)

theorem affine_center (V : ValuationSubring F) (hne : V ≠ ⊤)
    (hx : algebraMap (Polynomial k) F X ∈ V) :
    ∃ i : HeightOneSpectrum O₀, (i.valuation F).valuationSubring = V := by
  refine center F O₀ V hne (fun x => ?_)
  exact integral_mem F V (bounded_polynomials F k V hx) x.val x.property

attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
local notation "O₁" => (Atlas.R (reciprocalChart k F))

theorem reciprocal_center (V : ValuationSubring F) (hne : V ≠ ⊤)
    (hx : (algebraMap (Polynomial k) F X)⁻¹ ∈ V) :
    ∃ i : HeightOneSpectrum O₁, (i.valuation F).valuationSubring = V := by
  have he : @algebraMap (Polynomial k) F _ _ (invPoly k F) X ∈ V := by
    rw [inv_coordinate]
    rwa [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) F,RatFunc.algebraMap_X] at hx
  have ht := inv_tower k F
  have hf := inverse_finite k F
  have hs := inverse_separable k F
  let := invPoly k F
  let := invAlg k F
  exact affine_center F k V hne he
#print axioms reciprocal_center


abbrev Point := ClosedPt k F O₁
def basePlace : Point F k → ValuationSubring F :=
  Sum.elim (fun i => (i.valuation F).valuationSubring)
    (fun i => (i.val.valuation F).valuationSubring)

omit [Fintype k] in
theorem basePlace_ne_top (i : Point F k) : basePlace F k i ≠ ⊤ := by
  cases i with
  | inl a =>
    change (a.valuation F).valuationSubring ≠ ⊤
    simp only [ne_eq,Valuation.valuationSubring_eq_top_iff,not_not];infer_instance
  | inr b =>
    change (b.val.valuation F).valuationSubring ≠ ⊤
    simp only [ne_eq,Valuation.valuationSubring_eq_top_iff,not_not];infer_instance

omit [Fintype k] in
theorem disjoint_charts (i : HeightOneSpectrum O₀) (j : infinity k F O₁) :
    (i.valuation F).valuationSubring ≠ (j.val.valuation F).valuationSubring := by
  intro e
  have h : algebraMap (Polynomial k) F X ∈ (i.valuation F).valuationSubring := by
    rw [IsScalarTower.algebraMap_apply (Polynomial k) O₀ F]
    exact i.valuation_le_one _
  rw [e] at h
  exact (show 1 < j.val.valuation F (algebraMap (Polynomial k) F X) from j.property).not_ge h

omit [Fintype k] in
theorem basePlace_injective : Function.Injective (basePlace F k) := by
  rintro (a|b) (c|d) h
  · exact congrArg Sum.inl (HeightOneSpectrum.valuationSubring_valuation_injective F h)
  · exact (disjoint_charts F k a d h).elim
  · exact (disjoint_charts F k c b h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (HeightOneSpectrum.valuationSubring_valuation_injective F h))

theorem basePlace_complete (V : ValuationSubring F) (hne : V ≠ ⊤) :
    ∃! i : Point F k, basePlace F k i = V := by
  suffices h : ∃ i : Point F k, basePlace F k i = V by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,hi,fun j hj => basePlace_injective F k (hj.trans hi.symm)⟩
  by_cases hx : algebraMap (Polynomial k) F X ∈ V
  · obtain ⟨i,h⟩ := affine_center F k V hne hx
    exact ⟨Sum.inl i,h⟩
  · obtain ⟨j,h⟩ := reciprocal_center F k V hne ((V.mem_or_inv_mem _).resolve_left hx)
    rw [← h] at hx
    exact ⟨Sum.inr ⟨j,show 1 < j.valuation F (algebraMap (Polynomial k) F X) from lt_of_not_ge hx⟩,h⟩

omit [Fintype k] in
theorem restricts (i : Point F k) (x : F) :
    algebraMap F (AlgebraicClosure F) x ∈ charts k F O₁ i ↔ x ∈ basePlace F k i := by
  cases i with
  | inl a => exact Classical.choose_spec (extend_place F (a.valuation F).valuationSubring) x
  | inr b => exact Classical.choose_spec (extend_place F (b.val.valuation F).valuationSubring) x
#print axioms basePlace_complete
#print axioms restricts
end DanusWeil.Places
