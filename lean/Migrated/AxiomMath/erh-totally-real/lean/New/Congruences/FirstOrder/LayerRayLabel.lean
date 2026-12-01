import New.Congruences.FirstOrder.LayerCharacterValues
import New.BrumerStark.EisensteinConductor

/-!
# The label homomorphism on the narrow ray class group of the layer

For the layer `H_b = E(μ_{ℓ^b})` over `F = E⁺` an ideal `I` of `F` prime to `ℓ` and to the primes
ramified in `E` has a label `(N I mod ℓ^b, η(I)) ∈ (ℤ/ℓ^b)ˣ × {±1}` — its Artin symbol in
`Gal(H_b/F)`, read through the cyclotomic character and the sign on `E`. Let `m` be a modulus such
that every character `(χ, a)` of the label group gives a narrow ray class character modulo `m`
(`New.OddPart.exists_layer_rayClassCharacter`). This file proves that the label factors through
the narrow ray class group modulo `m`:

* `labelChar_injective`: the characters `(χ, a)` separate the labels;
* `IsRelSymbol.idealLabel`, `idealLabel_spec`, `labelChar_idealLabel`: the label of an ideal;
* `idealLabel_eq_of_rayIdealClass_eq`: ideals in the same narrow ray class modulo `m` have the
  same label (no reciprocity law is used beyond the fact that the `(χ, a)` are ray class
  characters);
* `layerRayLabel : RayIdealClass F m hm →* (ℤ/ℓ^b)ˣ × {±1}` and `layerRayLabel_eq`: the
  homomorphism, with value the label on the class of an ideal;
* `rayWeight_labelChar_comp`: the ray class character `(χ, a)` is `labelChar χ a ∘ layerRayLabel`.

For `ERH.DasguptaKakdeOddInput`: this is the homomorphism `π` from the ray class group to the
group of the layer through which the characters of the family of the Ribet test factor
(`ERH.DKRibet.CofinalRibetTest.cuspidal`), at the full level `m`; fields `theta`, `analytic` of
`RibetLayerPresentation`.
-/

open NumberField DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient

namespace New.OddPart

/-- **The characters `(χ, a)` separate the labels.** -/
theorem labelChar_injective {ℓ b : ℕ} [NeZero (ℓ ^ b)] {s t : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (h : ∀ (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ), labelChar χ a s = labelChar χ a t) :
    s = t := by
  have h2 : s.2 = t.2 := by
    have h1 := h 1 1
    simp only [labelChar_apply, MulChar.one_apply_coe, one_mul, pow_one] at h1
    exact Units.ext (Int.cast_injective h1)
  have h1 : s.1 = t.1 := by
    by_contra hne
    have hu : ((s.1 * t.1⁻¹ : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) ≠ 1 := fun h' ↦
      hne (mul_inv_eq_one.1 (Units.ext h'))
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (ZMod (ℓ ^ b)) ℂ hu
    have h0 := h χ 0
    simp only [labelChar_apply, pow_zero, mul_one] at h0
    refine hχ ?_
    rw [Units.val_mul, map_mul, h0, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      map_one]
  exact Prod.ext h1 h2

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ℓ : ℕ} [New.ThePrime ℓ]
  {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}

local notation "F" => maximalRealSubfield E

open scoped Classical in
/-- The label `(N I mod ℓ^b, η(I))` of an ideal on which the relative symbol does not vanish
(and `1` on the other ideals). -/
noncomputable def IsRelSymbol.idealLabel (hη : IsRelSymbol ℓ E η) (b : ℕ) (I : Ideal (𝓞 F)) :
    (ZMod (ℓ ^ b))ˣ × ℤˣ :=
  if h : I ≠ ⊥ ∧ η I ≠ 0 then (hη.exists_class_of_ne_zero b h.1 h.2).choose else 1

lemma IsRelSymbol.idealLabel_spec (hη : IsRelSymbol ℓ E η) (b : ℕ) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥)
    (hηI : η I ≠ 0) :
    (((hη.idealLabel b I).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (Ideal.absNorm I : ZMod (ℓ ^ b)) ∧
      (((hη.idealLabel b I).2 : ℤˣ) : ℤ) = η I := by
  have h : I ≠ ⊥ ∧ η I ≠ 0 := ⟨hI, hηI⟩
  rw [IsRelSymbol.idealLabel, dite_eq_left h]
  exact (hη.exists_class_of_ne_zero b h.1 h.2).choose_spec

lemma IsRelSymbol.labelChar_idealLabel (hη : IsRelSymbol ℓ E η) (b : ℕ)
    (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (hηI : η I ≠ 0) :
    labelChar χ a (hη.idealLabel b I) =
      χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a := by
  obtain ⟨h1, h2⟩ := hη.idealLabel_spec b hI hηI
  rw [labelChar_apply, h1, h2]

/-- The label is multiplicative on the ideals on which the symbol does not vanish. -/
lemma IsRelSymbol.idealLabel_mul (hη : IsRelSymbol ℓ E η) (b : ℕ) {I J : Ideal (𝓞 F)}
    (hI : I ≠ ⊥) (hηI : η I ≠ 0) (hJ : J ≠ ⊥) (hηJ : η J ≠ 0) :
    hη.idealLabel b (I * J) = hη.idealLabel b I * hη.idealLabel b J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have hηIJ : η (I * J) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero hηI hηJ
  obtain ⟨h1, h2⟩ := hη.idealLabel_spec b hIJ hηIJ
  obtain ⟨i1, i2⟩ := hη.idealLabel_spec b hI hηI
  obtain ⟨j1, j2⟩ := hη.idealLabel_spec b hJ hηJ
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [h1, Prod.fst_mul, Units.val_mul, i1, j1, map_mul, Nat.cast_mul]
  · rw [h2, Prod.snd_mul, Units.val_mul, i2, j2, map_mul]

lemma IsRelSymbol.idealLabel_top (hη : IsRelSymbol ℓ E η) (b : ℕ) :
    hη.idealLabel b (⊤ : Ideal (𝓞 F)) = 1 := by
  have h0 : η (⊤ : Ideal (𝓞 F)) = 1 := by rw [← Ideal.one_eq_top, map_one]
  obtain ⟨h1, h2⟩ := hη.idealLabel_spec b (I := ⊤) top_ne_bot (by rw [h0]; exact one_ne_zero)
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · rw [h1, Ideal.absNorm_top, Nat.cast_one]
    rfl
  · rw [h2, h0]
    rfl

section Modulus

variable {b : ℕ} {m : Ideal (𝓞 (maximalRealSubfield E))} (hm : m ≠ ⊥)
  (hsup : ∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ≠ ⊥ → (I ⊔ m = ⊤ ↔ η I ≠ 0))
  (hρ : ∀ (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ),
    ∃ ρ : RayClassCharacter (maximalRealSubfield E) m, ∀ I : Ideal (𝓞 (maximalRealSubfield E)), ρ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
      else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a)

include hsup hρ in
/-- **Ideals in the same narrow ray class modulo `m` have the same label.** -/
theorem IsRelSymbol.idealLabel_eq_of_rayIdealClass_eq (hη : IsRelSymbol ℓ E η)
    {I J : Ideal (𝓞 F)} {g : RayIdealClass F m hm} (hI : rayIdealClass F m hm I = some g)
    (hJ : rayIdealClass F m hm J = some g) : hη.idealLabel b I = hη.idealLabel b J := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hgood : ∀ {K : Ideal (𝓞 F)}, rayIdealClass F m hm K = some g →
      ¬(K = ⊥ ∨ K ⊔ m ≠ ⊤) := fun {K} hK h ↦ by
    rw [rayIdealClass_eq_none F m hm K h] at hK
    exact Option.some_ne_none g hK.symm
  have hI' := hgood hI
  have hJ' := hgood hJ
  have hIb : I ≠ ⊥ := fun h ↦ hI' (Or.inl h)
  have hJb : J ≠ ⊥ := fun h ↦ hJ' (Or.inl h)
  have hηI : η I ≠ 0 := (hsup I hIb).1 (not_not.1 fun h ↦ hI' (Or.inr h))
  have hηJ : η J ≠ 0 := (hsup J hJb).1 (not_not.1 fun h ↦ hJ' (Or.inr h))
  refine labelChar_injective fun χ a ↦ ?_
  obtain ⟨ρ, hρ'⟩ := hρ χ a
  obtain ⟨ψ, hψ, -⟩ := rayCharacterDescent F m hm ρ
  have hIJ : ρ I = ρ J := by rw [hψ I, hψ J, hI, hJ]
  rw [hη.labelChar_idealLabel b χ a hIb hηI, hη.labelChar_idealLabel b χ a hJb hηJ]
  rw [hρ' I, hρ' J, ite_eq_right hI', ite_eq_right hJ'] at hIJ
  exact hIJ

/-- An integral ideal in a given narrow ray class. -/
noncomputable def rayClassRep (g : RayIdealClass F m hm) : Ideal (𝓞 F) :=
  (exists_integral_inverse_rayIdealClass F m hm g⁻¹).choose

omit [IsCMField E] in
lemma rayIdealClass_rayClassRep (g : RayIdealClass F m hm) :
    rayIdealClass F m hm (rayClassRep hm g) = some g := by
  have h := (exists_integral_inverse_rayIdealClass F m hm g⁻¹).choose_spec.2.2
  exact h.trans (congrArg some (inv_inv g))

/-- **The label homomorphism** from the narrow ray class group modulo `m` to
`(ℤ/ℓ^b)ˣ × {±1}`: the class of an ideal `I` goes to `(N I mod ℓ^b, η(I))`. -/
noncomputable def IsRelSymbol.layerRayLabel (hη : IsRelSymbol ℓ E η) :
    RayIdealClass F m hm →* (ZMod (ℓ ^ b))ˣ × ℤˣ where
  toFun g := hη.idealLabel b (rayClassRep hm g)
  map_one' := by
    have h1 : rayIdealClass F m hm (⊤ : Ideal (𝓞 F)) = some 1 := by simp
    rw [hη.idealLabel_eq_of_rayIdealClass_eq hm hsup hρ (rayIdealClass_rayClassRep hm 1) h1,
      hη.idealLabel_top]
  map_mul' g h := by
    have hg := rayIdealClass_rayClassRep hm g
    have hh := rayIdealClass_rayClassRep hm h
    have hgh : rayIdealClass F m hm (rayClassRep hm g * rayClassRep hm h) = some (g * h) := by
      rw [rayIdealClass_mul, hg, hh]
      rfl
    have hgood : ∀ {K : Ideal (𝓞 F)} {k : RayIdealClass F m hm},
        rayIdealClass F m hm K = some k → K ≠ ⊥ ∧ η K ≠ 0 := fun {K k} hK ↦ by
      have h' : ¬(K = ⊥ ∨ K ⊔ m ≠ ⊤) := fun h ↦ by
        rw [rayIdealClass_eq_none F m hm K h] at hK
        exact Option.some_ne_none k hK.symm
      have hKb : K ≠ ⊥ := fun h ↦ h' (Or.inl h)
      exact ⟨hKb, (hsup K hKb).1 (not_not.1 fun h ↦ h' (Or.inr h))⟩
    rw [hη.idealLabel_eq_of_rayIdealClass_eq hm hsup hρ (rayIdealClass_rayClassRep hm (g * h)) hgh,
      hη.idealLabel_mul b (hgood hg).1 (hgood hg).2 (hgood hh).1 (hgood hh).2]

/-- The label homomorphism on the class of an ideal is the label of the ideal. -/
theorem IsRelSymbol.layerRayLabel_eq (hη : IsRelSymbol ℓ E η) {I : Ideal (𝓞 F)}
    {g : RayIdealClass F m hm} (hI : rayIdealClass F m hm I = some g) :
    hη.layerRayLabel hm hsup hρ g = hη.idealLabel b I :=
  hη.idealLabel_eq_of_rayIdealClass_eq hm hsup hρ (rayIdealClass_rayClassRep hm g) hI

/-- **The ray class character `(χ, a)` is the character `(χ, a)` of the label group composed
with the label homomorphism.** -/
theorem IsRelSymbol.rayWeight_labelChar_comp (hη : IsRelSymbol ℓ E η)
    (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) (I : Ideal (𝓞 F)) :
    New.BrumerStark.rayWeight ((labelChar χ a).comp (hη.layerRayLabel hm hsup hρ)) I =
      if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0
        else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a := by
  by_cases h : I = ⊥ ∨ I ⊔ m ≠ ⊤
  · rw [ite_eq_left h]
    simp [New.BrumerStark.rayWeight, rayIdealClass_eq_none F m hm I h]
  · rw [ite_eq_right h]
    have hIb : I ≠ ⊥ := fun h' ↦ h (Or.inl h')
    have hcop : I ⊔ m = ⊤ := not_not.1 fun h' ↦ h (Or.inr h')
    have hηI : η I ≠ 0 := (hsup I hIb).1 hcop
    have hI := rayIdealClass_eq_some F m hm I hIb hcop
    simp only [New.BrumerStark.rayWeight, MonoidHom.coe_mk, OneHom.coe_mk, hI, Option.map_some,
      Option.getD_some, MonoidHom.comp_apply]
    rw [hη.layerRayLabel_eq hm hsup hρ hI, hη.labelChar_idealLabel b χ a hIb hηI]

end Modulus

end New.OddPart
