import New.Congruences.BrumerStark.PrimeStabilizer
import New.Congruences.BrumerStark.SelmerToClassDual
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.StrongBrumerStarkOfRayClass

/-!
# The strong Brumer–Stark statement from the Fitting ideal of the Selmer module of the layer field

The last link of the odd-prime chain for `ERH.DasguptaKakdeOddInput`: Corollary 3.6 of
Dasgupta–Kakde (*Ann. of Math.* 197 (2023)) for the fields `H_b = layerField ℓ E b`. The theorem
`New.OddPart.StrongBrumerStarkStatement.of_fitt_selmer` deduces
`New.OddPart.StrongBrumerStarkStatement ℓ E b` from the membership of the Stickelberger polynomial
in the Fitting ideal over `ℤ_ℓ[X]` of `ℤ_ℓ ⊗ Sel_Σ^T(H_b)⁻` modulo `X ^ m - 1`, where `Σ_H` is the
set of the primes of `H_b` over `ℓ`, `T_H` the set of those over `𝔮`, the minus part is the
quotient by `1 + c`, and `X` acts as `1 ⊗ g`. That membership is Theorem 3.3 of the source for
`H_b / E⁺` (for the fields of the application `H_b / E⁺` is ramified only over `ℓ`, so
`Σ′ = T`); it is NOT proved here or anywhere in the project. It is recorded as the named
proposition `New.OddPart.SelmerFittingStatement ℓ E b`;
`ERH.dasguptaKakdeOddInput_of_selmerFittingStatement` deduces `ERH.DasguptaKakdeOddInput k`
from it.

Ingredients: `New.BrumerStark.fitt_selMinus_le_of_classProj` (erh-28: Lemma 3.1 of the source on
minus parts), the map `κ` from the minus characters of the ray class group to the bounded
ray-class dual, with its span and intertwining properties (`New.OddPart.SelmerLayer`, first part
of this file; written by erh-3 as checker files and taken over here on lead-e's instruction of
27 November 2026, board thread 1891), the class field theory dictionary
(`LayerClassDuality.lean`, carbon-26), the conjugation of `H_b` in every embedding
(`layerField_embedding_conj`, erh-18) and `StrongBrumerStarkStatement.of_fitt_rayClass`
(erh-11).

The equivariance of the isomorphism between idèle classes and divisor classes of `H_b`
(`divisorToRay_twist`) is carbon-26's
`ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut`.
-/

open Polynomial NumberField New New.OddPart New.BrumerStark
open scoped TensorProduct

/-! ### The map `κ` from ray class characters to the bounded dual, and the transfer -/

namespace New.OddPart.SelmerLayer

/-- Odd order of the selected character suffices for halving, even at an even full modulus. -/
theorem halfOdd {A : Type*} [AddCommGroup A] (x : A) {k : ℕ} (hk : Odd k) (hx : k • x = 0) :
    ∃ u : ℕ, (2 * u) • x = x := by
  obtain ⟨s, hs⟩ := hk
  refine ⟨s + 1, ?_⟩
  rw [show 2 * (s + 1) = k + 1 by omega, add_nsmul, hx, zero_add, one_nsmul]

/-- The full modulus has enough prime-to-ℓ torsion as well as the requested ℓ-primary depth. -/
theorem fullModulus {H : Type*} [Field H] [NumberField H] {S' : Set (FinPlace H)}
    (hS' : S'.Finite) {ℓ : ℕ} (hℓ : ℓ.Prime) (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ t : ℕ, 0 < t ∧ (ℓ ^ B).Coprime t ∧
      ∀ d : divisorsOff H S', (ℓ ^ B * t) • d ∈ principalDivisors H S' := by
  obtain ⟨m, hm0, hm, -⟩ := exists_dual_rayClass_injection (H := H) hS'
  let B := max B₀ (m.factorization ℓ)
  let t := m / ℓ ^ (m.factorization ℓ)
  have hprod : ℓ ^ (m.factorization ℓ) * t = m := Nat.ordProj_mul_ordCompl_eq_self m ℓ
  have hdiv : m ∣ ℓ ^ B * t := by
    rw [← hprod]
    exact Nat.mul_dvd_mul_right (pow_dvd_pow ℓ (le_max_right _ _)) t
  refine ⟨B, le_max_left _ _, t, Nat.ordCompl_pos ℓ hm0.ne', (Nat.coprime_ordCompl hℓ hm0.ne').pow_left B, ?_⟩
  obtain ⟨v, hv⟩ := hdiv
  intro d
  rw [hv, mul_nsmul]
  exact (principalDivisors H S').nsmul_mem (hm d) _

def includePrimary {k t : ℕ} (ht : k.Coprime t) : ZMod k →+ ZMod (k * t) :=
  (ZMod.chineseRemainder ht).symm.toAddEquiv.toAddMonoidHom.comp ((AddMonoidHom.id _).prod 0)

def projectPrimary {k t : ℕ} (ht : k.Coprime t) : ZMod (k * t) →+ ZMod k :=
  (AddMonoidHom.fst _ _).comp (ZMod.chineseRemainder ht).toAddEquiv.toAddMonoidHom

@[simp] theorem project_include {k t : ℕ} (ht : k.Coprime t) (x : ZMod k) :
    projectPrimary ht (includePrimary ht x) = x := by
  change ((ZMod.chineseRemainder ht) ((ZMod.chineseRemainder ht).symm (x, 0))).1 = x
  rw [RingEquiv.apply_symm_apply]

/-- The split target of the native finite-depth characters at O = ℤℓ. -/
noncomputable def boundedCoeff (ℓ : ℕ) [New.ThePrime ℓ] (B : ℕ) :
    (Unit → New.QuotSpan ((ℓ : ℤ_[ℓ]) ^ B)) ≃+ ZMod (ℓ ^ B) :=
  (AddEquiv.funUnique Unit _).trans
    (((Ideal.quotEquivOfEq (PadicInt.ker_toZModPow B).symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow B)))).toAddEquiv)

section Layer

variable {ℓ b : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E New.Ω] {𝔮 : FinPlace (maximalRealSubfield E)}
local notation "H" => layerField ℓ E b
local notation "T" => layerPlacesAbove ℓ E b 𝔮

noncomputable def divisorToRay :
    divisorsOff H T →+ Additive (New.IdeleRayClassGroup H ∅ T) :=
  (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).symm.toAddMonoidHom.comp
    (QuotientAddGroup.mk' _)


end Layer

section RayCharacters

variable {ℓ b B : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] {𝔮 : FinPlace (maximalRealSubfield E)}
local notation "Zp" => ℤ_[ℓ]
local notation "M" => rayClassDualMinus ℓ E Zp b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

local notation "H" => layerField ℓ E b
local notation "T" => layerPlacesAbove ℓ E b 𝔮
local notation "D" => divisorsOff H T
local notation "R" => Additive (New.IdeleRayClassGroup H ∅ T)
local notation "πD" => divisorToRay (b := b) (𝔮 := 𝔮)
local notation "invR(" g ")" => MulEquiv.toAdditive (galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
  (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮))

theorem divisorToRay_surjective : Function.Surjective πD :=
  (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).symm.surjective.comp
    (QuotientAddGroup.mk'_surjective _)

theorem divisorToRay_zero {d : D} (hd : d ∈ principalDivisors H T) : πD d = 0 := by
  change (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).symm
    (QuotientAddGroup.mk d) = 0
  rw [(QuotientAddGroup.eq_zero_iff d).2 hd, map_zero]

variable {A : Type*} [Group A] [MulSemiringAction A (layerField ℓ E b)]
    [StablePrimes A (layerPlacesAbove ℓ E b 𝔮)] (c : A)
    {t : ℕ} (ht : (ℓ ^ B).Coprime t)
local notation "Cminus" => minusChars H T (ℓ ^ B * t) c
local notation "K" => Unit → New.QuotSpan ((ℓ : Zp) ^ B)

/-- Restriction to actual class characters permits descent through principal divisors before
comparison with the native coefficients. -/
noncomputable def descend (χ : Cminus) : R →+ K :=
  (boundedCoeff ℓ B).symm.toAddMonoidHom.comp ((projectPrimary ht).comp
    ((QuotientAddGroup.lift _ χ.1 (fun d hd ↦ AddMonoidHom.mem_ker.2 (χ.2.1 d hd))).comp
      (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).toAddMonoidHom))

theorem descend_apply (χ : Cminus) (d : D) :
    descend c ht χ (πD d) = (boundedCoeff ℓ B).symm (projectPrimary ht (χ.1 d)) := by
  unfold descend divisorToRay
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]
  rfl

variable (hs : ∀ d : divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮),
  divisorToRay (divOffAct (layerPlacesAbove ℓ E b 𝔮) c⁻¹ d) =
    (starRayClassAut b (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)).toAdditive
      (divisorToRay d))

/-- Descend an anti-invariant divisor character to the native ray module and project to the
chosen primary coefficient. -/
noncomputable def nativeKappa : Cminus →+ M where
  toFun χ := ⟨descend c ht χ, fun z ↦ by
    obtain ⟨d, rfl⟩ := divisorToRay_surjective z
    rw [← hs, descend_apply, descend_apply]
    change (boundedCoeff ℓ B).symm (projectPrimary ht (charAct T c χ.1 d)) = _
    rw [χ.2.2, AddMonoidHom.neg_apply, map_neg, map_neg]⟩
  map_zero' := Subtype.ext (AddMonoidHom.ext fun z ↦ by
    obtain ⟨d, rfl⟩ := divisorToRay_surjective z
    rw [descend_apply]
    simp)
  map_add' x y := Subtype.ext (AddMonoidHom.ext fun z ↦ by
    obtain ⟨d, rfl⟩ := divisorToRay_surjective z
    change descend c ht (x + y) (πD d) = descend c ht x (πD d) + descend c ht y (πD d)
    rw [descend_apply, descend_apply, descend_apply]
    rw [← map_add, ← map_add]
    rfl)

/-- Every native ray character has an eligible lift via the odd primary CRT factor of the full
modulus. These characters span the ray dual over the coefficient ring. -/
theorem nativeKappa_span (hℓ : ℓ ≠ 2) :
    Submodule.span Zp (nativeKappa c ht hs '' {χ | ∃ u : ℕ, (2 * u) • χ = χ}) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let j := (includePrimary ht).comp ((boundedCoeff ℓ B).toAddMonoidHom.comp (x.1.comp πD))
  let χ : Cminus := ⟨j, fun d hd ↦ by simp [j, divisorToRay_zero hd], by
    ext d
    change includePrimary ht ((boundedCoeff ℓ B) (x.1 (πD (divOffAct T c⁻¹ d)))) = -_
    rw [hs, x.2, map_neg, map_neg]
    rfl⟩
  have hχ : ℓ ^ B • χ = 0 := by
    apply Subtype.ext
    ext d
    change ℓ ^ B • includePrimary ht (boundedCoeff ℓ B (x.1 (πD d))) = 0
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  apply Submodule.subset_span
  refine ⟨χ, halfOdd χ ((Fact.out : ℓ.Prime).odd_of_ne_two hℓ).pow hχ, ?_⟩
  refine Subtype.ext (AddMonoidHom.ext fun z ↦ ?_)
  obtain ⟨d, rfl⟩ := divisorToRay_surjective z
  change descend c ht χ (πD d) = _
  rw [descend_apply]
  change (boundedCoeff ℓ B).symm (projectPrimary ht (includePrimary ht (boundedCoeff ℓ B _))) = _
  rw [project_include, AddEquiv.symm_apply_apply]
  rfl

theorem nativeKappa_intertwines (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (a : A) (g : Gal(New.Ω / E)) (ha : ∀ d : D, πD (divOffAct T a⁻¹ d) = invR(g) (πD d))
    (χ χ' : Cminus) (h : χ'.1 = charAct T a χ.1) :
    nativeKappa c ht hs χ' = rayClassDualMinusGal h𝔮 g (nativeKappa c ht hs χ) := by
  refine Subtype.ext (AddMonoidHom.ext fun z ↦ ?_)
  obtain ⟨d, rfl⟩ := divisorToRay_surjective z
  change descend c ht χ' (πD d) = descend c ht χ (invR(g) (πD d))
  rw [← ha, descend_apply, descend_apply, h, charAct_apply]

include ht hs in
/-- Transfer the Selmer Fitting ideal using the conjugation and generator actions on ray classes. -/
theorem nativeFittingTransfer (S : Set (FinPlace H)) [StablePrimes A S]
    (hn0 : 0 < ℓ ^ B * t) (hn : ∀ d : D, (ℓ ^ B * t) • d ∈ principalDivisors H T)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1)
    (hℓ : ℓ ≠ 2) (h𝔮 : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal)
    (a : A) (ha : a * c = c * a) (g : Gal(New.Ω / E))
    (hg : ∀ d : D, πD (divOffAct T a⁻¹ d) = invR(g) (πD d)) (m : ℕ)
    [Module.Finite Zp[X] (Module.AEval' (tensorEnd Zp (Sel.minusAct S T c a ha)))]
    [Module.Finite Zp[X] (Module.AEval' (rayClassDualMinusGal (O := Zp) (b := b) (B := B) h𝔮 g))] :
    New.Selmer.fitt Zp[X] (Module.AEval' (tensorEnd Zp (Sel.minusAct S T c a ha))) ⊔
        Ideal.span {(X ^ m - 1 : Zp[X])} ≤
      New.Selmer.fitt Zp[X] (Module.AEval' (rayClassDualMinusGal (O := Zp) (b := b) (B := B) h𝔮 g)) ⊔
        Ideal.span {(X ^ m - 1 : Zp[X])} :=
  sup_le_sup_right (fitt_selMinus_le_of_classProj hn0 hn c hc hc2 a ha _ (nativeKappa c ht hs)
    (nativeKappa_intertwines c ht hs h𝔮 a g hg) (nativeKappa_span c ht hs hℓ)) _

end RayCharacters

end New.OddPart.SelmerLayer

/-! ### The layer field: the two automorphisms, the equivariance, and the theorem -/

open IsDedekindDomain New.OddPart.SelmerLayer

namespace New.OddPart

section General

variable {H : Type*} [Field H] [NumberField H]

omit [NumberField H] in
/-- A set of primes stable under inverse images by `σ` is stable under the action of `σ`. -/
lemma primeAct_mem_iff_of_comap {T : Set (FinPlace H)} (σ : RingAut H)
    (hT : ∀ w, w ∈ T ↔ w.comap (σ : H ≃+* H).toRingHom ∈ T) (w : FinPlace H) :
    New.BrumerStark.primeAct σ w ∈ T ↔ w ∈ T := by
  have h := hT (New.BrumerStark.primeAct σ w)
  rw [primeAct_ringAut_comap] at h
  exact h

end General

section Layer

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

/-- The automorphism `twistAutLayerField b g ε` of `H_b`, as an element of the group of the
automorphisms that preserve the primes over `ℓ` and the primes over `𝔮`. -/
noncomputable def layerTwistAut (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (g : Gal(New.Ω / E)) (ε : Bool) :
    primeStab (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮) :=
  ⟨twistAutLayerField b g ε, mem_primeStab_of_forall
    (primeAct_mem_iff_of_comap _ (placesDividing_stable_twist b g ε))
    (primeAct_mem_iff_of_comap _ (layerPlacesAbove_stable_twist b g ε 𝔮))⟩

lemma layerTwistAut_conj_mul_self (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    layerTwistAut (ℓ := ℓ) b 𝔮 1 true * layerTwistAut b 𝔮 1 true = 1 := by
  refine Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_)
  change New.cmConj ((1 : Gal(New.Ω / E)) • New.cmConj ((1 : Gal(New.Ω / E)) • (z : New.Ω))) = z
  rw [one_smul, one_smul, New.cmConj_cmConj]

lemma layerTwistAut_mul_conj (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (g : Gal(New.Ω / E)) :
    layerTwistAut (ℓ := ℓ) b 𝔮 g false * layerTwistAut b 𝔮 1 true =
      layerTwistAut b 𝔮 1 true * layerTwistAut b 𝔮 g false :=
  Subtype.ext (twistAutLayerField_commute_star b (twistAutLayerField b g false))

lemma layerTwistAut_inv_false (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E))
    (g : Gal(New.Ω / E)) :
    (layerTwistAut (ℓ := ℓ) b 𝔮 g false)⁻¹ = layerTwistAut b 𝔮 g⁻¹ false := by
  refine inv_eq_of_mul_eq_one_left (Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_))
  change g⁻¹ • (g • (z : New.Ω)) = z
  rw [inv_smul_smul]

/-- **The divisor-to-idèle class map is equivariant**: the class of the divisor `σ d` is the
image of the class of `d` under the automorphism of the idèle ray class group induced by
`σ = twistAutLayerField b g ε`. -/
lemma divisorToRay_twist (b : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) (g : Gal(New.Ω / E))
    (ε : Bool) (d : divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮)) :
    divisorToRay (divOffAct (layerPlacesAbove ℓ E b 𝔮) (layerTwistAut b 𝔮 g ε) d) =
      (twistRayClassAut b g ε (empty_stable_twist b g ε)
        (layerPlacesAbove_stable_twist b g ε 𝔮)).toAdditive (divisorToRay d) := by
  refine (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).injective ?_
  rw [ideleRayClassGroupEmptyEquivBrumerStark_twistRayClassAut g ε (finite_layerPlacesAbove b 𝔮)
    (layerPlacesAbove_stable_twist b g ε 𝔮)]
  change (ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮))
      ((ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).symm
        (QuotientAddGroup.mk _)) =
    brumerStarkRayClassAut (twistAutLayerField b g ε) (layerPlacesAbove_stable_twist b g ε 𝔮)
      ((ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮))
        ((ideleRayClassGroupEmptyEquivBrumerStark (finite_layerPlacesAbove b 𝔮)).symm
          (QuotientAddGroup.mk d)))
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, brumerStarkRayClassAut_mk]
  rfl

/-- **The keystone statement for the layer field** (Theorem 3.3 of Dasgupta–Kakde, *Ann. of
Math.* 197 (2023), for `H_b / E⁺`, in the form in which it is used): for the data of
`StrongBrumerStarkStatement`, a generator `g` of `Gal(H_b / E)` of order `m` and the integers
`θ`, the Stickelberger polynomial `∑ (θ(g^i, +) - θ(g^i, -)) X^i` lies in the Fitting ideal over
`ℤ_ℓ[X]` of `ℤ_ℓ ⊗ Sel_Σ^T(H_b)⁻` (`Σ_H` the primes over `ℓ`, `T_H` the primes over `𝔮`, minus
part the quotient by `1 + c`, `X` acting as `1 ⊗ g`), modulo `X ^ m - 1`.

This is a STATEMENT, not a theorem: no proof of it exists in this project (the source proves it
with group-ring valued Hilbert modular forms and their Galois representations, §§6–9). -/
def SelmerFittingStatement (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) : Prop :=
  ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
        (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
        (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
        ∀ [Module.Finite (ℤ_[ℓ])[X] (Module.AEval' (tensorEnd ℤ_[ℓ]
          (Sel.minusAct (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
            (layerTwistAut b 𝔮 1 true) (layerTwistAut b 𝔮 g false)
            (layerTwistAut_mul_conj b 𝔮 g))))],
        (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
            θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ) : (ℤ_[ℓ])[X]) ∈
          New.Selmer.fitt (ℤ_[ℓ])[X] (Module.AEval' (tensorEnd ℤ_[ℓ]
            (Sel.minusAct (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
              (layerTwistAut b 𝔮 1 true) (layerTwistAut b 𝔮 g false)
              (layerTwistAut_mul_conj b 𝔮 g)))) ⊔
            Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}

/-- **The strong Brumer–Stark statement from the Fitting ideal of the Selmer module of `H_b`**
(Corollary 3.6 of Dasgupta–Kakde for the layer field). `h` is the membership of the Stickelberger
polynomial in the Fitting ideal over `ℤ_ℓ[X]` of `ℤ_ℓ ⊗ Sel_Σ^T(H_b)⁻`, modulo `X ^ m - 1`
(Theorem 3.3 of the source for `H_b / E⁺`; not proved in this project). -/
theorem StrongBrumerStarkStatement.of_fitt_selmer {b : ℕ}
    (h : ℓ ≠ 2 → ∀ η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ, IsRelSymbol ℓ E η →
      ∀ (𝔮 : FinPlace (maximalRealSubfield E)) (q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ),
        (((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b))) →
        (((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal) →
        (∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
          Module.finrank ℚ (maximalRealSubfield E) + 1 < r) →
      ∀ (z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ), (∀ p, IsDirichletValue (classCoeff ℓ η b p) 0 (z p)) →
      ∀ (θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ),
        (∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) →
      ∀ (g : Gal(New.Ω / E)) (m : ℕ), 0 < m →
        (∀ x : Gal(New.Ω / E), ∃ i : ℕ, (g ^ i)⁻¹ * x ∈ New.OddPart.layerKer ℓ E b) →
        (∀ i : ℕ, g ^ i ∈ New.OddPart.layerKer ℓ E b ↔ m ∣ i) →
        ∀ [Module.Finite (ℤ_[ℓ])[X] (Module.AEval' (tensorEnd ℤ_[ℓ]
          (Sel.minusAct (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
            (layerTwistAut b 𝔮 1 true) (layerTwistAut b 𝔮 g false)
            (layerTwistAut_mul_conj b 𝔮 g))))],
        (∑ i : Fin m, C (((θ (layerClass ℓ E b (g ^ (i : ℕ)) false) -
            θ (layerClass ℓ E b (g ^ (i : ℕ)) true) : ℤ)) : ℤ_[ℓ]) * X ^ (i : ℕ) : (ℤ_[ℓ])[X]) ∈
          New.Selmer.fitt (ℤ_[ℓ])[X] (Module.AEval' (tensorEnd ℤ_[ℓ]
            (Sel.minusAct (New.placesDividing (layerField ℓ E b) ℓ) (layerPlacesAbove ℓ E b 𝔮)
              (layerTwistAut b 𝔮 1 true) (layerTwistAut b 𝔮 g false)
              (layerTwistAut_mul_conj b 𝔮 g)))) ⊔
            Ideal.span {(X ^ m - 1 : (ℤ_[ℓ])[X])}) :
    StrongBrumerStarkStatement ℓ E b := by
  refine StrongBrumerStarkStatement.of_fitt_rayClass
    fun hℓ η hη 𝔮 q₀ hq1 hq2 hr h𝔮 z hz θ hθ B₀ ↦ ?_
  have hprime : ℓ.Prime := Fact.out
  have : NeZero ℓ := ⟨hprime.ne_zero⟩
  obtain ⟨B, hB, t, ht0, hcop, hn⟩ := fullModulus (H := layerField ℓ E b)
    (finite_layerPlacesAbove b 𝔮) hprime B₀
  refine ⟨B, hB, fun g m hm hgen hord ↦ ?_⟩
  intro _
  -- finiteness of the Selmer side
  have hfinQ := finite_brumerStark_rayClassGroup (H := layerField ℓ E b)
    (finite_layerPlacesAbove b 𝔮)
  have hSfin : (New.placesDividing (layerField ℓ E b) ℓ \ layerPlacesAbove ℓ E b 𝔮).Finite :=
    (New.finite_natCast_mem (K := layerField ℓ E b) ℓ).subset Set.sdiff_subset
  have hfinSel := Sel.finite_aeval_minus hSfin (layerTwistAut b 𝔮 1 true)
    (layerTwistAut b 𝔮 g false) (layerTwistAut_mul_conj b 𝔮 g) ℤ_[ℓ]
  have hmem := h hℓ η hη 𝔮 q₀ hq1 hq2 hr z hz θ hθ g m hm hgen hord
  -- the two representative identities, from the equivariance of the divisor-to-idèle map
  have hc2 := layerTwistAut_conj_mul_self (ℓ := ℓ) b 𝔮
  have hcinv : (layerTwistAut (ℓ := ℓ) b 𝔮 1 true)⁻¹ = layerTwistAut b 𝔮 1 true :=
    inv_eq_of_mul_eq_one_left hc2
  have hs : ∀ d : divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮),
      divisorToRay (divOffAct (layerPlacesAbove ℓ E b 𝔮) (layerTwistAut b 𝔮 1 true)⁻¹ d) =
        (starRayClassAut b (empty_stable_twist b 1 true)
          (layerPlacesAbove_stable_twist b 1 true 𝔮)).toAdditive (divisorToRay d) := by
    intro d
    rw [hcinv]
    exact divisorToRay_twist b 𝔮 1 true d
  have hg : ∀ d : divisorsOff (layerField ℓ E b) (layerPlacesAbove ℓ E b 𝔮),
      divisorToRay (divOffAct (layerPlacesAbove ℓ E b 𝔮) (layerTwistAut b 𝔮 g false)⁻¹ d) =
        (MulEquiv.toAdditive (galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
          (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮))) (divisorToRay d) := by
    intro d
    rw [layerTwistAut_inv_false]
    exact divisorToRay_twist b 𝔮 g⁻¹ false d
  exact nativeFittingTransfer (layerTwistAut b 𝔮 1 true) hcop hs
    (New.placesDividing (layerField ℓ E b) ℓ) (Nat.mul_pos (pow_pos hprime.pos B) ht0) hn
    (fun φ x ↦ layerField_embedding_conj b φ x) hc2 hℓ h𝔮 (layerTwistAut b 𝔮 g false)
    (layerTwistAut_mul_conj b 𝔮 g) g hg m hmem

/-- The strong Brumer–Stark statement from the keystone statement on the Selmer module. -/
theorem StrongBrumerStarkStatement.of_selmerFittingStatement {b : ℕ}
    (h : SelmerFittingStatement ℓ E b) : StrongBrumerStarkStatement ℓ E b :=
  StrongBrumerStarkStatement.of_fitt_selmer h

end Layer

end New.OddPart

/-- **The odd input `ERH.DasguptaKakdeOddInput k` from the keystone statement on the Selmer
modules of the layer fields** (Corollary 3.6 of Dasgupta–Kakde for the tower). -/
theorem ERH.dasguptaKakdeOddInput_of_selmerFittingStatement (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k]
    (h : ∀ (P : New.Parameters k) (s ℓ : ℕ) [New.ThePrime ℓ], ℓ ≠ 2 → ∀ b : ℕ,
      New.OddPart.SelmerFittingStatement ℓ (P.E s) b) :
    ERH.DasguptaKakdeOddInput k :=
  fun P s ℓ _ hℓ b ↦
    New.OddPart.StrongBrumerStarkStatement.of_selmerFittingStatement (h P s ℓ hℓ b)
