import New.Congruences.FirstOrder.OddClasses

/-!
# Character sums of the zeta values of the layer classes

For the layer `H_b = E(μ_{ℓ^b})` over `F = E⁺` the classes are labelled by
`p ∈ (ℤ/ℓ^b)ˣ × {±1}` (`New.OddPart.classCoeff ℓ η b p` is the indicator of the ideals of class
`p`). A character of the label group is a pair `(χ, a)`: a Dirichlet character modulo `ℓ^b` and a
sign exponent. This file proves that the `(χ, a)`-combination of the values at `k` of the partial
zeta functions is the value at `k` of the `L`-series with coefficients `χ(N I) · η(I)^a`:

* `sum_mul_classCoeff`, `sum_mul_classCoeff_of_eq_zero`: the pointwise identity;
* `isDirichletValue_sum_mul_classCoeff`: linearity;
* `isDirichletValue_char_sum`, `sum_char_mul_value_eq`: `∑_p χ(p.1) · p.2^a · z p = w`.

For `ERH.DasguptaKakdeOddInput`: first step of the comparison of the Stickelberger element of the
layer (`D.thetaSharp`, depleted at every prime over `ℓ`) with the element depleted only at the
level of the Hilbert family (`thetaValue`), field `analytic` of `RibetLayerPresentation`.
-/

open NumberField

namespace New.OddPart

/-- The character `(χ, a)` of the label group `(ℤ/ℓ^b)ˣ × {±1}`: a Dirichlet character modulo
`ℓ^b` and a sign exponent. -/
def labelChar {ℓ b : ℕ} (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) :
    (ZMod (ℓ ^ b))ˣ × ℤˣ →* ℂ where
  toFun t := χ ((t.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) * (((t.2 : ℤˣ) : ℤ) : ℂ) ^ a
  map_one' := by simp
  map_mul' s t := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, map_mul, Int.cast_mul, mul_pow]
    ring

lemma labelChar_apply {ℓ b : ℕ} (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ)
    (t : (ZMod (ℓ ^ b))ˣ × ℤˣ) :
    labelChar χ a t = χ ((t.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) * (((t.2 : ℤˣ) : ℤ) : ℂ) ^ a :=
  rfl

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {ℓ : ℕ} [New.ThePrime ℓ]
  {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}

omit [IsCMField E] in
/-- The class coefficients at an ideal of class `p₀` pick out the term `p₀`. -/
theorem sum_mul_classCoeff (b : ℕ) (f : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ)
    {I : Ideal (𝓞 (maximalRealSubfield E))} (p₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ)
    (h₁ : ((p₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (Ideal.absNorm I : ZMod (ℓ ^ b)))
    (h₂ : ((p₀.2 : ℤˣ) : ℤ) = η I) :
    ∑ p, f p * classCoeff ℓ η b p I = f p₀ := by
  classical
  rw [Finset.sum_eq_single p₀]
  · have h : η I = ((p₀.2 : ℤˣ) : ℤ) ∧
        (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) :=
      ⟨h₂.symm, h₁.symm⟩
    simp only [classCoeff, h, and_self, ↓reduceIte, mul_one]
  · intro p _ hp
    have h : ¬(η I = ((p.2 : ℤˣ) : ℤ) ∧
        (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))) := by
      rintro ⟨ha, hb⟩
      exact hp (Prod.ext (Units.ext (hb.symm.trans h₁.symm)) (Units.ext (ha.symm.trans h₂.symm)))
    simp only [classCoeff, h, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ p₀) h

omit [IsCMField E] in
/-- The class coefficients vanish at an ideal on which the relative symbol vanishes. -/
theorem sum_mul_classCoeff_of_eq_zero (b : ℕ) (f : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ)
    {I : Ideal (𝓞 (maximalRealSubfield E))} (hI : η I = 0) :
    ∑ p, f p * classCoeff ℓ η b p I = 0 := by
  classical
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have h : ¬(η I = ((p.2 : ℤˣ) : ℤ) ∧
      (Ideal.absNorm I : ZMod (ℓ ^ b)) = ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b))) := by
    rintro ⟨ha, -⟩
    exact Units.ne_zero p.2 (ha.symm.trans hI)
  simp only [classCoeff, h, ↓reduceIte, mul_zero]

omit [IsCMField E] in
/-- Linearity of the values in the class. -/
theorem isDirichletValue_sum_mul_classCoeff (b : ℕ) (f : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ) {k : ℂ}
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ} (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) k (z p)) :
    IsDirichletValue (fun I ↦ ∑ p, f p * classCoeff ℓ η b p I) k (∑ p, f p * z p) :=
  IsDirichletValue.sum Finset.univ fun p _ ↦ (hz p).const_mul (f p)

/-- The `L`-series with coefficients `χ(N I) · η(I)^a` (zero where `η` vanishes) has a value at
`k`: the `(χ, a)`-combination of the partial zeta values. -/
theorem isDirichletValue_char_sum (hη : IsRelSymbol ℓ E η) (b : ℕ)
    (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) {k : ℂ}
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ} (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) k (z p))
    {c : Ideal (𝓞 (maximalRealSubfield E)) → ℂ}
    (hc : ∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ≠ ⊥ → c I =
      if η I = 0 then 0 else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a) :
    IsDirichletValue c k (∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) * (((p.2 : ℤˣ) : ℤ) : ℂ) ^ a * z p) := by
  refine (isDirichletValue_sum_mul_classCoeff b
    (fun p ↦ χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) * (((p.2 : ℤˣ) : ℤ) : ℂ) ^ a) hz).congr
    fun I hI ↦ ?_
  rw [hc I hI]
  by_cases hηI : η I = 0
  · rw [sum_mul_classCoeff_of_eq_zero b _ hηI]
    exact (ite_eq_left hηI).symm
  · obtain ⟨p₀, h₁, h₂⟩ := hη.exists_class_of_ne_zero b hI hηI
    rw [sum_mul_classCoeff b _ p₀ h₁ h₂, h₁, h₂]
    simp only [hηI, ↓reduceIte]

/-- **The `(χ, a)`-combination of the partial zeta values is the value of the twisted
`L`-series** with coefficients `χ(N I) · η(I)^a` (zero where `η` vanishes). -/
theorem sum_char_mul_value_eq (hη : IsRelSymbol ℓ E η) (b : ℕ)
    (χ : DirichletCharacter ℂ (ℓ ^ b)) (a : ℕ) {k : ℂ} (hk : k ≠ 1)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ} (hz : ∀ p, IsDirichletValue (classCoeff ℓ η b p) k (z p))
    {c : Ideal (𝓞 (maximalRealSubfield E)) → ℂ}
    (hc : ∀ I : Ideal (𝓞 (maximalRealSubfield E)), I ≠ ⊥ → c I =
      if η I = 0 then 0 else χ (Ideal.absNorm I : ZMod (ℓ ^ b)) * ((η I : ℤ) : ℂ) ^ a)
    {w : ℂ} (hw : IsDirichletValue c k w) :
    ∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ,
      χ ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) * (((p.2 : ℤˣ) : ℤ) : ℂ) ^ a * z p = w :=
  IsDirichletValue.unique hk (isDirichletValue_char_sum hη b χ a hz hc) hw

end New.OddPart
