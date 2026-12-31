import Conjectures.Liuxiv.FunctionFieldPrincipalDegree
import Conjectures.Liuxiv.FunctionFieldPoleGrowth

/-!
# Idele class degree and unramified twists on double quotients

Jihao Liu, liuxiv:2612.0205v2, Set-up 2.1(7),(8), p. 9.
We use the degree theorem for principal ideles. Neither of the two
subgroups defining a double quotient has to be normal.
-/
noncomputable section
namespace Liuxiv.FunctionFieldIdeleClassDegree

open Module IntermediateField FunctionFieldPrincipalDegree FunctionFieldPoleGrowth
open FunctionFieldIdeleDivisor FunctionFieldIdeleDegree PrincipalAdeleDiscreteness
variable {k F : Type*} [Field k] [Field F] [Algebra k F] [Algebra (RatFunc k) F]
variable (h : IsGlobalFunctionField k F) (x : Fˣ)

theorem poles_degree_eq (ht : Transcendental k x.val) :
    weighted (poles h x) = (finrank k⟮x.val⟯ F : ℤ) :=
  (exact_degrees h x ht).2

theorem weighted_principal : weighted (principalDivisor h x) = 0 :=
  degree_principal h x

theorem poles_weight_eq_zeros :
    weighted (poles h x) = weighted (poles h x⁻¹) := by
  have he := weighted_principal h x
  rw [principal_eq, map_sub, sub_eq_zero] at he
  exact he.symm

theorem principal_eq_zero_iff :
    principalDivisor h x = 0 ↔ x ∈ Set.range (constantUnits k F) := by
  rw [principalDivisor, divisor_eq_zero_iff, principal_unit_integral_iff]

theorem sum_orders :
    ∑ w ∈ (principalDivisor h x).support, (w.degree : ℤ) * principalDivisor h x w = 0 :=
  weighted_principal h x

theorem product_formula {C : Type*} [CommGroup C] (c : C) :
    ∏ w ∈ (principalDivisor h x).support,
      c ^ ((w.degree : ℤ) * principalDivisor h x w) = 1 := by
  have hp (s : Finset (GlobalFunctionFieldPlace k F)) (a : GlobalFunctionFieldPlace k F → ℤ) :
      ∏ w ∈ s, c ^ a w = c ^ (∑ w ∈ s, a w) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, zpow_add]
  rw [hp, sum_orders, zpow_zero]

theorem twist_principal {C : Type*} [Group C] (c : C) :
    twist h c (diagonalUnitsEmbedding h x) = 1 := by
  rw [twist_apply, degree_principal, zpow_zero]

theorem degree_translate (a : (FunctionFieldAdeleRing k F)ˣ) :
    degree h (a * diagonalUnitsEmbedding h x) = degree h a := by
  rw [degree_mul, degree_principal, add_zero]


theorem principal_le_ker : principalIdeles h ≤ (degreeHom h).ker := by
  rintro _ ⟨u, rfl⟩
  exact congrArg Multiplicative.ofAdd (degree_principal h u)

def classDegree : ((FunctionFieldAdeleRing k F)ˣ ⧸ principalIdeles h) →* Multiplicative ℤ :=
  QuotientGroup.lift _ (degreeHom h) (principal_le_ker h)

theorem classDegree_mk (a : (FunctionFieldAdeleRing k F)ˣ) :
    (classDegree h (QuotientGroup.mk' (principalIdeles h) a)).toAdd = degree h a := rfl

theorem classDegree_locallyConstant : IsLocallyConstant (classDegree h) := by
  intro U
  apply (QuotientGroup.isQuotientMap_mk (principalIdeles h)).isOpen_preimage.mp
  exact ((degree_locallyConstant h).comp Multiplicative.ofAdd) U

theorem classDegree_range :
    (classDegree h).range = (degreeHom h).range := by
  ext z
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
    exact ⟨b, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨QuotientGroup.mk' _ a, rfl⟩

theorem ratFunc_classDegree_surjective (k : Type*) [Field k] [Finite k] :
    Function.Surjective (classDegree (ratFunc_isGlobalFunctionField k inferInstance)) := by
  intro n
  obtain ⟨a, ha⟩ := ratFunc_degree_surjective k n.toAdd
  exact ⟨QuotientGroup.mk' _ a, Multiplicative.toAdd.injective ha⟩

variable {C : Type*} [Group C] (c : C)

def classTwist : ((FunctionFieldAdeleRing k F)ˣ ⧸ principalIdeles h) →* C :=
  QuotientGroup.lift _ (twist h c) (by
    rintro _ ⟨u, rfl⟩
    rw [MonoidHom.mem_ker, twist_apply, degree_principal, zpow_zero])

theorem classTwist_apply (a : (FunctionFieldAdeleRing k F)ˣ ⧸ principalIdeles h) :
    classTwist h c a = c ^ (classDegree h a).toAdd := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  rfl

theorem classTwist_mk (a : (FunctionFieldAdeleRing k F)ˣ) :
    classTwist h c (QuotientGroup.mk' (principalIdeles h) a) = twist h c a := rfl

theorem classTwist_locallyConstant : IsLocallyConstant (classTwist h c) := by
  intro U
  apply (QuotientGroup.isQuotientMap_mk (principalIdeles h)).isOpen_preimage.mp
  exact twist_locallyConstant h c U


theorem classTwist_unique (ψ : ((FunctionFieldAdeleRing k F)ˣ ⧸ principalIdeles h) →* C)
    (hp : IsLocallyConstant ψ)
    (he : ∀ a, ψ (QuotientGroup.mk' (principalIdeles h) a) = twist h c a) :
    ψ = classTwist h c :=
  (class_twist h c).unique ⟨hp, he⟩ ⟨classTwist_locallyConstant h c, classTwist_mk h c⟩

open FunctionFieldUnramifiedCharacter

variable {A ι : Type*} [Group A] (φ : ι → A →* (FunctionFieldAdeleRing k F)ˣ)
variable (R : Subgroup A) (hr : ∀ i a, a ∈ R → φ i a ∈ principalIdeles h)

include hr in
theorem rational_le_ker : R ≤ (degreeVector h φ).ker := by
  intro a ha
  apply (mem_degreeVector_ker h φ a).mpr
  intro i
  obtain ⟨y, hy⟩ := hr i a ha
  rw [← hy]
  exact degree_principal h y

variable [Fintype ι] {L : Type*} [Field L] (z : ι → Lˣ)

include hr in
theorem chi_trivial : R ≤ (chi h φ z).ker :=
  (rational_le_ker h φ R hr).trans (trivial_on_ker h φ z)

include hr in
theorem chi_invariant (a b : A) (ha : a ∈ R) :
    chi h φ z (a * b) = chi h φ z b := by
  rw [map_mul, show chi h φ z a = 1 from chi_trivial h φ R hr z ha, one_mul]

include hr in
theorem chi_descends [R.Normal] :
    ∃! χ : A ⧸ R →* Lˣ, χ.comp (QuotientGroup.mk' R) = chi h φ z := by
  refine ⟨QuotientGroup.lift _ _ (chi_trivial h φ R hr z), rfl, ?_⟩
  intro χ hχ
  apply QuotientGroup.monoidHom_ext
  exact hχ

theorem split_trivial (u : ι → Fˣ) :
    chi h (coordinate k F ι) z (fun i => diagonalUnitsEmbedding h (u i)) = 1 := by
  apply trivial_on_ker h (coordinate k F ι) z
  exact (mem_degreeVector_ker h _ _).mpr fun i => degree_principal h (u i)


variable [TopologicalSpace A] (hc : ∀ i, Continuous (φ i))
variable (K : Subgroup A) (hk : IsCompact (K : Set A))

include hr hc hk in
theorem chi_double_invariant (r a b : A) (ha : r ∈ R) (hb : b ∈ K) :
    chi h φ z (r * a * b) = chi h φ z a := by
  rw [map_mul, chi_invariant h φ R hr z r a ha, chi_compact h φ hc z K hk hb, mul_one]

include hr hc hk in
theorem descends_double :
    ∃! f : DoubleCoset.Quotient (R : Set A) K → Lˣ, ∀ a, f (DoubleCoset.mk R K a) = chi h φ z a := by
  have well : ∀ a b, (DoubleCoset.setoid (R : Set A) K) a b → chi h φ z a = chi h φ z b := by
    intro a b hab
    obtain ⟨r, hr', y, hy, rfl⟩ := DoubleCoset.rel_iff.mp hab
    exact (chi_double_invariant h φ R hr z hc K hk r a y hr' hy).symm
  refine ⟨Quotient.lift (chi h φ z) well, fun _ => rfl, ?_⟩
  intro f hf
  funext q
  exact Quotient.inductionOn q hf

end Liuxiv.FunctionFieldIdeleClassDegree
end
