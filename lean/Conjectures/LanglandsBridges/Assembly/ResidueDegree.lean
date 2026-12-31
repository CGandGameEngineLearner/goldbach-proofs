import Conjectures.LanglandsBridges.Assembly.Centers
open IsDedekindDomain IsLocalRing
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F]
attribute [local instance] Ideal.Quotient.field
section
variable (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
theorem residue_iso (i : HeightOneSpectrum R) :
    Nonempty ((R ⧸ i.asIdeal) ≃+* ResidueField (i.valuation F).valuationSubring) := by
  let V := (i.valuation F).valuationSubring
  let j : R →+* V := (algebraMap R F).codRestrict V.toSubring (fun a => i.valuation_le_one a)
  let l := (residue V).comp j
  have h (x : R) (hx : x ∈ i.asIdeal) : l x = 0 := by
    change residue V (j x) = 0
    rw [residue_eq_zero_iff]
    exact (Valuation.mem_maximalIdeal_iff F (i.valuation F)).mpr
      ((i.valuation_lt_one_iff_mem _).mpr hx)
  let f := Ideal.Quotient.lift i.asIdeal l h
  let m := Ideal.Quotient.mk i.asIdeal
  refine ⟨RingEquiv.ofBijective f ⟨f.injective,?_⟩⟩
  intro y
  obtain ⟨x,rfl⟩ := residue_surjective y
  obtain ⟨a,b,hb⟩ := i.exists_primeCompl_mul_eq_of_integer x.val x.property
  refine ⟨m a / m b.val,?_⟩
  have hn : m b.val ≠ 0 := fun e => b.property ((Ideal.Quotient.eq_zero_iff_mem).mp e)
  rw [map_div₀,div_eq_iff ((map_ne_zero_iff f f.injective).mpr hn)]
  change residue V (j a) = residue V x * residue V (j b.val)
  rw [← map_mul]
  exact congrArg (residue V) (Subtype.ext hb.symm)

variable [Algebra k R] [Algebra.FiniteType k R]
theorem residue_count (i : HeightOneSpectrum R) :
    Nat.card (ResidueField (i.valuation F).valuationSubring) = Fintype.card k ^ residueDegree k R i ∧
    0 < residueDegree k R i := by
  have : Algebra.FiniteType k (R ⧸ i.asIdeal) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : Module.Finite k (R ⧸ i.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  obtain ⟨e⟩ := residue_iso F R i
  refine ⟨?_,Module.finrank_pos⟩
  rw [← Nat.card_congr e.toEquiv,Module.natCard_eq_pow_finrank (K := k),Nat.card_eq_fintype_card]
  rfl
end

variable [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
  [IsScalarTower (Polynomial k) (RatFunc k) F]
  [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F]
attribute [local instance] Atlas.ring Atlas.dedekind Atlas.algebra Atlas.fractions Atlas.constants Atlas.ft
attribute [local instance] constants finiteType
local notation "O₁" => (Atlas.R (reciprocalChart k F))
theorem degree_card (i : Point F k) :
    Nat.card (ResidueField (basePlace F k i)) = Fintype.card k ^ localDegree k F O₁ i ∧
    0 < localDegree k F O₁ i := by
  cases i with
  | inl a => exact residue_count k F (FunctionField.ringOfIntegers k F) a
  | inr b => exact residue_count k F O₁ b.val
#print axioms degree_card
end DanusWeil.Places
