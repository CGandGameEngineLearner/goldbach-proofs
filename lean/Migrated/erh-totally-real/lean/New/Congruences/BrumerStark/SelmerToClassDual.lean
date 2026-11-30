import New.Congruences.BrumerStark.ClassDualProjection
import New.Congruences.BrumerStark.FittingTransfer
import New.Congruences.BrumerStark.SelmerFinite
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# From the Fitting ideal of the Selmer module to that of the dual of the ray class group

The proof of Corollary 3.6 of Dasgupta–Kakde (*Ann. of Math.* 197 (2023)): the surjection
`Sel_Σ^T(H)⁻ ↠ Cl^T(H)^{∨,-}` of Lemma 3.1 gives
`Fitt(Sel_Σ^T(H)_p⁻) ⊆ Fitt(Cl^T(H)_p^{∨,-})`. For `ERH.DasguptaKakdeOddInput`: this is the step
from the keystone theorem (a statement on the Selmer module) to
`New.OddPart.StrongBrumerStarkStatement` (a statement on characters of the ray class group).

* `Sel.Minus S S' c`: the minus part `Sel_Σ^{Σ′}(H) / (1 + c)`, an abelian group;
  `Sel.minusAct S S' c g hg`: the action on it of an element `g` commuting with `c`;
* `Sel.finite_minus`, `Sel.finite_aeval_minus`: the minus part is finitely generated, and
  `O ⊗ Sel⁻` is a finitely generated `O[X]`-module (so its Fitting ideal is defined);
* `minusChars H S' n c`: the minus part of the dual of the ray class group (characters of the
  divisors with values in `ℤ/n` vanishing on the principal divisors, with `c χ = -χ`);
  `classProjMinus`: `classProj` with values in it;
* `fitt_selMinus_le_of_classProj`: let `N` be an `O`-module with an endomorphism `ν`, and
  `κ : minusChars H T' n c →+ N` an additive map that intertwines the action of `g` with `ν` and
  such that the images of the characters on which `2` is invertible span `N` over `O`. Then

  `Fitt_{O[X]}(O ⊗ Sel_Σ^T(H)⁻) ⊆ Fitt_{O[X]}(N)`,

  `X` acting as `1 ⊗ g` on the left and as `ν` on the right.

In the application `O = ℤ_ℓ`, `N` is `New.OddPart.layerCharsMinus` on `inertiaAwayFrom E 𝔮` with
`ν = layerMinusConj g`, and `κ` is reduction of the values to `ℤ/ℓ^B` followed by the class field
theory dictionary (`LayerClassDuality.lean` of the main tree).
-/

open Polynomial TensorProduct IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]

section

variable (S S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S] [StablePrimes G S']

/-- Shrinking the depletion set to `S_∞` commutes with the action of `G`. -/
lemma Sel.shrink_smul (g : G) (y : Sel H S S') :
    Sel.shrink (Set.empty_subset S) S' (g • y) = g • Sel.shrink (Set.empty_subset S) S' y := by
  obtain ⟨φ, rfl⟩ := Sel.mk_surjective S S' y
  rfl

/-- `(1 + c) Sel_Σ^{Σ′}(H)`. -/
noncomputable def Sel.plusRange (c : G) : AddSubgroup (Sel H S S') :=
  (AddMonoidHom.id _ + Sel.act S S' c).range

/-- **The minus part of the Selmer module**, `Sel_Σ^{Σ′}(H) / (1 + c)`. -/
abbrev Sel.Minus (c : G) : Type _ := Sel H S S' ⧸ Sel.plusRange S S' c

/-- The action on the minus part of an element commuting with `c`. -/
noncomputable def Sel.minusAct (c g : G) (hg : g * c = c * g) :
    Sel.Minus S S' c →+ Sel.Minus S S' c :=
  QuotientAddGroup.map _ _ (Sel.act S S' g) (by
    rintro _ ⟨y, rfl⟩
    refine AddSubgroup.mem_comap.2 ⟨g • y, ?_⟩
    change g • y + c • g • y = g • (y + c • y)
    rw [smul_add, ← mul_smul, ← mul_smul, hg])

/-- The minus part of the Selmer module is a finitely generated abelian group. -/
theorem Sel.finite_minus {S S' : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S]
    [StablePrimes G S'] (hS : (S \ S').Finite)
    [Finite (divisorsOff H S' ⧸ principalDivisors H S')] (c : G) :
    Module.Finite ℤ (Sel.Minus S S' c) := by
  have := Sel.finite (H := H) hS
  exact Module.Finite.of_surjective
    (QuotientAddGroup.mk' (Sel.plusRange S S' c)).toIntLinearMap
    (QuotientAddGroup.mk'_surjective _)

/-- `O ⊗ Sel_Σ^{Σ′}(H)⁻`, with `X` acting as `1 ⊗ g`, is a finitely generated `O[X]`-module: its
Fitting ideal is defined. -/
theorem Sel.finite_aeval_minus {S S' : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S]
    [StablePrimes G S'] (hS : (S \ S').Finite)
    [Finite (divisorsOff H S' ⧸ principalDivisors H S')] (c g : G) (hg : g * c = c * g)
    (O : Type) [CommRing O] :
    Module.Finite O[X] (Module.AEval' (tensorEnd O (Sel.minusAct S S' c g hg))) := by
  have := Sel.finite_minus (H := H) hS c
  infer_instance

end

variable (H) in
/-- **The minus part of the dual of the ray class group**: the characters of the divisors prime
to `Σ′` with values in `ℤ/n` that vanish on the principal divisors and on which `c` acts as
`-1`. -/
def minusChars (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (n : ℕ) (c : G) :
    AddSubgroup (divisorsOff H S' →+ ZMod n) where
  carrier := {χ | (∀ p ∈ principalDivisors H S', χ p = 0) ∧ charAct S' c χ = -χ}
  zero_mem' := ⟨fun _ _ ↦ rfl, by rw [map_zero, neg_zero]⟩
  add_mem' := fun h₁ h₂ ↦ ⟨fun p hp ↦ by
    rw [AddMonoidHom.add_apply, h₁.1 p hp, h₂.1 p hp, add_zero], by
    rw [map_add, h₁.2, h₂.2, neg_add]⟩
  neg_mem' := fun h ↦ ⟨fun p hp ↦ by rw [AddMonoidHom.neg_apply, h.1 p hp, neg_zero], by
    rw [map_neg, h.2]⟩

/-- The projection of the Selmer module, with values in the minus part of the dual of the ray
class group. -/
noncomputable def classProjMinus {S' : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S']
    {n : ℕ} (hn0 : 0 < n) (hn : ∀ d : divisorsOff H S', n • d ∈ principalDivisors H S') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1) :
    Sel H ∅ S' →+ minusChars H S' n c :=
  (classProj hn0 hn c hc).codRestrict _ fun y ↦
    ⟨fun _ hp ↦ classProj_apply_of_mem hn0 hn c hc y hp, charAct_classProj hn0 hn c hc hc2 y⟩

/-- **`Fitt(Sel_Σ^T(H)⁻ ⊗ O) ⊆ Fitt(N)` for a module `N` spanned by the odd minus characters of
the ray class group** (the proof of Corollary 3.6 of the source, with `N` the dual of the ray
class group with coefficients in `O`). The map `κ` is defined on the minus part of the dual of
the ray class group; `hκ` says that it intertwines the action of `g` with `ν`; `hspan` that the
images of the characters on which `2` is invertible span `N`. -/
theorem fitt_selMinus_le_of_classProj {S T' : Set (HeightOneSpectrum (𝓞 H))} [StablePrimes G S]
    [StablePrimes G T'] {n : ℕ} (hn0 : 0 < n)
    (hn : ∀ d : divisorsOff H T', n • d ∈ principalDivisors H T') (c : G)
    (hc : ∀ (φ : H →+* ℂ) (x : H), φ (c • x) = starRingEnd ℂ (φ x)) (hc2 : c * c = 1)
    (g : G) (hg : g * c = c * g) {O : Type} [CommRing O] {N : Type*} [AddCommGroup N]
    [Module O N] (ν : N →ₗ[O] N) (κ : minusChars H T' n c →+ N)
    (hκ : ∀ χ χ' : minusChars H T' n c,
      (χ' : divisorsOff H T' →+ ZMod n) = charAct T' g (χ : divisorsOff H T' →+ ZMod n) →
        κ χ' = ν (κ χ))
    (hspan : Submodule.span O (κ '' {χ | ∃ u : ℕ, (2 * u) • χ = χ}) = ⊤)
    [Module.Finite O[X] (Module.AEval' (tensorEnd O (Sel.minusAct S T' c g hg)))]
    [Module.Finite O[X] (Module.AEval' ν)] :
    New.Selmer.fitt O[X] (Module.AEval' (tensorEnd O (Sel.minusAct S T' c g hg))) ≤
      New.Selmer.fitt O[X] (Module.AEval' ν) := by
  let j₀ : Sel H S T' →+ N :=
    κ.comp ((classProjMinus hn0 hn c hc hc2).comp (Sel.shrink (Set.empty_subset S) T'))
  let j : Sel.Minus S T' c →+ N := QuotientAddGroup.lift _ j₀ (by
    rintro _ ⟨y, rfl⟩
    refine AddMonoidHom.mem_ker.2 ?_
    change κ (classProjMinus hn0 hn c hc hc2 (Sel.shrink (Set.empty_subset S) T' (y + c • y))) = 0
    have h0 : classProjMinus hn0 hn c hc hc2 (Sel.shrink (Set.empty_subset S) T' (y + c • y)) =
        0 := by
      refine Subtype.ext ?_
      change classProj hn0 hn c hc (Sel.shrink (Set.empty_subset S) T' (y + c • y)) = 0
      rw [map_add, Sel.shrink_smul, map_add, classProj_conj hn0 hn c hc hc2, add_neg_cancel]
    rw [h0, map_zero])
  refine fitt_tensor_le_of_span (Sel.minusAct S T' c g hg) ν j (fun a ↦ ?_) ?_
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective a
    refine hκ (classProjMinus hn0 hn c hc hc2 (Sel.shrink (Set.empty_subset S) T' y))
      (classProjMinus hn0 hn c hc hc2 (Sel.shrink (Set.empty_subset S) T' (g • y))) ?_
    change classProj hn0 hn c hc (Sel.shrink (Set.empty_subset S) T' (g • y)) =
      charAct T' g (classProj hn0 hn c hc (Sel.shrink (Set.empty_subset S) T' y))
    rw [Sel.shrink_smul, classProj_smul hn0 hn c hc g hg]
  · rw [eq_top_iff, ← hspan]
    refine Submodule.span_mono ?_
    rintro _ ⟨χ, ⟨u, hu⟩, rfl⟩
    have hu' : (2 * u) • (χ : divisorsOff H T' →+ ZMod n) = χ := congrArg Subtype.val hu
    obtain ⟨y', hy'⟩ := exists_classProj_eq_of_minus hn0 hn c hc χ χ.2.1 χ.2.2 u hu'
    obtain ⟨y, rfl⟩ := Sel.shrink_surjective (Set.empty_subset S) T' y'
    refine ⟨QuotientAddGroup.mk y, ?_⟩
    change κ (classProjMinus hn0 hn c hc hc2 (Sel.shrink (Set.empty_subset S) T' y)) = κ χ
    exact congrArg κ (Subtype.ext hy')

end New.BrumerStark
