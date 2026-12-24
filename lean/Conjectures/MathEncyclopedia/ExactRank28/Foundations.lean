import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- DedekindZetaZeroFree.Arithmetic.RayClasses.Character
section
namespace DedekindZetaZeroFree

noncomputable section
open scoped NumberField Classical

structure RayClassCharacter (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) where
  toFun : Ideal (𝓞 F) → ℂ
  map_mul' : ∀ I J, toFun (I * J) = toFun I * toFun J
  map_top' : toFun ⊤ = 1
  eq_zero_iff' : ∀ I, toFun I = 0 ↔ (I = ⊥ ∨ I ⊔ 𝔪 ≠ ⊤)
  map_span' : ∀ α : 𝓞 F, α ≠ 0 → α - 1 ∈ 𝔪 → (∀ φ : F →+* ℝ, 0 < φ (α : F)) →
    toFun (Ideal.span {α}) = 1

instance (F : Type) [Field F] [NumberField F] (𝔪 : Ideal (𝓞 F)) :
    CoeFun (RayClassCharacter F 𝔪) (fun _ => Ideal (𝓞 F) → ℂ) :=
  ⟨RayClassCharacter.toFun⟩

def RayClassCharacter.IsPrimitive {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ 𝔣 : Ideal (𝓞 F), 𝔪 < 𝔣 → ∃ α : 𝓞 F, α ≠ 0 ∧ α - 1 ∈ 𝔣 ∧ (∀ φ : F →+* ℝ, 0 < φ (α : F)) ∧
    Ideal.span {α} ⊔ 𝔪 = ⊤ ∧ η (Ideal.span {α}) ≠ 1

def RayClassCharacter.IsPrincipal {F : Type} [Field F] [NumberField F] {𝔪 : Ideal (𝓞 F)}
    (η : RayClassCharacter F 𝔪) : Prop :=
  ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I ⊔ 𝔪 = ⊤ → η I = 1

structure QuadraticHeckeFamily (F : Type) [Field F] [NumberField F] (𝔠 : Ideal (𝓞 F)) where
  cond : Ideal (𝓞 F) → Ideal (𝓞 F)
  χ : (𝔞 : Ideal (𝓞 F)) → RayClassCharacter F (cond 𝔞)
  primitive : ∀ 𝔞, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → cond 𝔞 ≠ ⊥ ∧ (χ 𝔞).IsPrimitive
  quadratic : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → (χ 𝔞) 𝔟 ^ 3 = (χ 𝔞) 𝔟
  G : Type
  instGroup : Group G
  instFinite : Finite G
  cls : Ideal (𝓞 F) → G
  cls_top : cls ⊤ = 1
  cls_mul : ∀ 𝔞 𝔟, 𝔞 ⊔ 𝔠 = ⊤ → 𝔟 ⊔ 𝔠 = ⊤ → cls (𝔞 * 𝔟) = cls 𝔞 * cls 𝔟
  C : G → G → ℂ
  C_sq : ∀ g h, C g h ^ 2 = 1
  reciprocity : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ → 𝔞 ⊔ 𝔟 = ⊤ →
    (χ 𝔞) 𝔟 = (χ 𝔟) 𝔞 * C (cls 𝔞) (cls 𝔟)
  product_primitive : ∀ 𝔞 𝔟, Squarefree 𝔞 → 𝔞 ⊔ 𝔠 = ⊤ → Squarefree 𝔟 → 𝔟 ⊔ 𝔠 = ⊤ →
    𝔞 ⊔ 𝔟 = ⊤ → cls 𝔞 = cls 𝔟 →
    ∃ ψ : RayClassCharacter F (𝔞 * 𝔟), ψ.IsPrimitive ∧
      ∀ 𝔫, 𝔫 ⊔ (cond 𝔞 * cond 𝔟) = ⊤ → ψ 𝔫 = (χ 𝔞) 𝔫 * (starRingEnd ℂ) ((χ 𝔟) 𝔫)

end

end DedekindZetaZeroFree
end

-- BachClassGroup.Upstream
section
noncomputable section

namespace New

open NumberField
open scoped NumberField Classical

def IsEntireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
  ∀ s : ℂ, 1 < s.re →
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)

def entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) : ℂ → ℂ :=
  if h : ∃ L : ℂ → ℂ, IsEntireRayHeckeL k χ L then h.choose else 0

abbrev FinPlace (E : Type*) [Field E] : Type _ :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 E)

abbrev FinPlace.q {E : Type*} [Field E] [NumberField E] (w : FinPlace E) : ℕ :=
  w.asIdeal.absNorm

lemma finite_finPlacesAbove (k : Type) [Field k] [NumberField k] {p : ℕ} (hp : p.Prime) :
    {w : FinPlace k | (p : 𝓞 k) ∈ w.asIdeal}.Finite := by
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hfin : ((UniqueFactorizationMonoid.normalizedFactors
      (Ideal.span {(p : 𝓞 k)})).toFinset : Set (Ideal (𝓞 k))).Finite :=
    Finset.finite_toSet _
  refine (hfin.preimage (fun a _ b _ h ↦ IsDedekindDomain.HeightOneSpectrum.ext h)).subset ?_
  intro w hw
  have hdvd : w.asIdeal ∣ Ideal.span {(p : 𝓞 k)} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)
  have hne : Ideal.span {(p : 𝓞 k)} ≠ 0 := by simp [hp0]
  obtain ⟨q, hq_mem, hq_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hne w.irreducible hdvd
  have h_eq : q = w.asIdeal := (associated_iff_eq.1 hq_assoc).symm
  subst h_eq
  exact Multiset.mem_toFinset.2 hq_mem

def finPlacesAbove (k : Type) [Field k] [NumberField k] (p : ℕ) : Finset (FinPlace k) :=
  if hp : p.Prime then (finite_finPlacesAbove k hp).toFinset else ∅

def vonMangoldtRay (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (n : ℕ) : ℂ :=
  if n = 0 then 0 else
    ∑ 𝔮 ∈ finPlacesAbove k n.minFac,
      if ∃ j : ℕ, j ≠ 0 ∧ 𝔮.q ^ j = n then
        (χ 𝔮.asIdeal) ^ (Nat.log 𝔮.q n) * (Real.log 𝔮.q : ℂ)
      else 0

end New

namespace ERH

open Complex NumberField Finset Filter Topology
open scoped Classical

def IsEvenRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m → χ (Ideal.span {α}) = 1

def IsOddRayChar {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  ∀ α : 𝓞 k, α ≠ 0 → α - 1 ∈ m →
    χ (Ideal.span {α}) = if 0 < Algebra.norm ℤ α then 1 else -1

def IsUniformSign {k : Type} [Field k] [NumberField k] {m : Ideal (𝓞 k)}
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) : Prop :=
  IsEvenRayChar χ ∨ IsOddRayChar χ

end ERH
end
end

-- Elkies28.Upstream
section

end

-- DedekindZetaZeroFree.LFunctions.Dedekind.GammaFactors
section
namespace DedekindZetaZeroFree.AbelianQuotient

noncomputable section

def zetaGammaFactor (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (s / 2)) *
    Complex.Gammaℝ s ^ NumberField.InfinitePlace.nrRealPlaces K *
    Complex.Gammaℂ s ^ NumberField.InfinitePlace.nrComplexPlaces K

def zetaGammaReciprocal (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (((|NumberField.discr K| : ℤ) : ℂ) ^ (-s / 2)) *
    (Complex.Gammaℝ s)⁻¹ ^ NumberField.InfinitePlace.nrRealPlaces K *
    (Complex.Gammaℂ s)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K

end

end DedekindZetaZeroFree.AbelianQuotient
end

-- BachClassGroup.Interfaces
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

section Defs

variable (K : Type) [Field K] [NumberField K]

def absDiscr : ℝ := |(NumberField.discr K : ℝ)|

def smallPrimeClasses (B : ℝ) : Set (ClassGroup (𝓞 K)) :=
  {c | ∃ P : (Ideal (𝓞 K))⁰, (P : Ideal (𝓞 K)).IsPrime ∧
      (Ideal.absNorm (P : Ideal (𝓞 K)) : ℝ) ≤ B ∧ ClassGroup.mk0 P = c}

def GeneratedBySmallPrimes (B : ℝ) : Prop :=
  Subgroup.closure (smallPrimeClasses K B) = ⊤

def trivChar : RayClassCharacter K ⊤ where
  toFun I := if I = ⊥ then 0 else 1
  map_mul' I J := by
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp [hI, hJ, this]
  map_top' := by simp
  eq_zero_iff' I := by simp
  map_span' α hα _ _ := by simp [hα]

def TrivialOnSmallPrimes (χ : RayClassCharacter K ⊤) (B : ℝ) : Prop :=
  ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → (Ideal.absNorm P : ℝ) ≤ B → χ P = 1

structure IsCompletedL (χ : RayClassCharacter K ⊤) (Λ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ Λ
  functional_equation : ∃ W : ℂ, ‖W‖ = 1 ∧ ∀ s : ℂ, conj (Λ (1 - conj s)) = W * Λ s
  eq_series : ∀ s : ℂ, 1 < s.re →
    Λ s = (if χ.IsPrincipal then s * (s - 1) else 1) * AbelianQuotient.zetaGammaFactor K s *
      ∑' I : Ideal (𝓞 K), χ I * (I.absNorm : ℂ) ^ (-s)

end Defs

structure CriticalLineClass (ξ : ℂ → ℂ) : Prop where
  differentiable : Differentiable ℂ ξ
  functional_equation : ∃ W : ℂ, ‖W‖ = 1 ∧ ∀ s : ℂ, conj (ξ (1 - conj s)) = W * ξ s
  ne_zero : ∀ s : ℂ, s.re ≠ 1 / 2 → ξ s ≠ 0
  ratio_growth : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ c < (2 : ℝ), ∃ B : ℝ,
    (fun s : ℂ => ξ (s - δ) / ξ (s + δ)) =O[Bornology.cobounded ℂ ⊓ 𝓟 {s : ℂ | 1 / 2 < s.re}]
      fun s => Real.exp (B * ‖s‖ ^ c)
  ratio_real : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖ξ ((x : ℂ) - δ) / ξ ((x : ℂ) + δ)‖
  growth_real : ∃ (C : ℝ) (k : ℕ), ∀ σ : ℝ, 2 ≤ σ → ‖ξ ((σ : ℂ) + 2)‖ ≤ C * σ ^ k * ‖ξ σ‖

def ZeroSumPositivity (ξ : ℂ → ℂ) : Prop :=
  ∀ (F : Finset ℂ) (s : ℂ), 1 / 2 < s.re →
    ∑ ρ ∈ F, (analyticOrderNatAt ξ ρ : ℝ) * (1 / (s - ρ)).re ≤ (logDeriv ξ s).re

def PartialFractions (ξ : ℂ → ℂ) : Prop :=
  (∀ s : ℂ, 1 / 2 < s.re →
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℝ) * (1 / (s - ρ)).re) (logDeriv ξ s).re) ∧
  (∀ s s₁ : ℂ, 1 / 2 < s.re → 1 / 2 < s₁.re →
    HasSum (fun ρ : ℂ => (analyticOrderNatAt ξ ρ : ℂ) * (1 / (s - ρ) - 1 / (s₁ - ρ)))
      (logDeriv ξ s - logDeriv ξ s₁))

def PositivityThm : Prop := ∀ ξ : ℂ → ℂ, CriticalLineClass ξ → ZeroSumPositivity ξ

def AffineLemma : Prop :=
  ∀ G : ℂ → ℂ, Differentiable ℂ G → (∀ s : ℂ, 1 / 2 < s.re → 0 ≤ (G s).re) →
    (∀ s : ℂ, s.re < 1 / 2 → (G s).re ≤ 0) →
    ∃ α β : ℝ, 0 ≤ α ∧ ∀ s : ℂ, G s = α * (s - 1 / 2) + β * Complex.I

def PartialFractionsThm : Prop :=
  ∀ ξ : ℂ → ℂ, CriticalLineClass ξ → ZeroSumPositivity ξ → PartialFractions ξ

def GammaRatioBound : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ C : ℝ, ∀ s : ℂ, 1 / 2 ≤ s.re →
    ‖Complex.Gammaℝ (s - δ) / Complex.Gammaℝ (s + δ)‖ ≤ C

def DigammaBound : Prop :=
  (logDeriv Complex.Gammaℝ (3 / 2 : ℂ)).re ≤
    -(Real.log Real.pi + Real.eulerMascheroniConstant) / 2

def kern (a : ℝ) (w : ℂ) (u : ℝ) : ℂ :=
  (Complex.exp (w * u) - Complex.exp (-(a * u)) * (1 + (w + a) * u)) / (w + a) ^ 2

def kernReg (a : ℝ) (ρ : ℂ) (u : ℝ) : ℂ :=
  kern a ρ u - u * Complex.exp (-(a * u)) / (1 + a - ρ)

def ExplicitFormula : Prop :=
  ∀ (a : ℝ) (c : ℕ → ℂ) (m₁ m₂ : ℂ → ℕ) (S₁ S₂ : ℂ → ℂ), 0 < a →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable c s) →
    (∀ ρ : ℂ, m₁ ρ ≠ 0 → ρ.re = 1 / 2) → (∀ ρ : ℂ, m₂ ρ ≠ 0 → ρ.re = 1 / 2) →
    Summable (fun ρ : ℂ => (m₁ ρ : ℝ) / ‖ρ + a‖ ^ 2) →
    Summable (fun ρ : ℂ => (m₂ ρ : ℝ) / ‖ρ + a‖ ^ 2) →
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun ρ : ℂ => (m₁ ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) (S₁ s - S₁ (1 + a))) →
    (∀ s : ℂ, 1 < s.re →
      HasSum (fun ρ : ℂ => (m₂ ρ : ℂ) * (1 / (s - ρ) - 1 / (1 + a - ρ))) (S₂ s - S₂ (1 + a))) →
    (∀ s : ℂ, 1 < s.re → LSeries c s = 1 / s + 1 / (s - 1) - S₁ s + S₂ s) →
    ∀ u : ℝ, 0 ≤ u →
      Summable (fun ρ : ℂ => (m₁ ρ : ℂ) * kernReg a ρ u) ∧
      Summable (fun ρ : ℂ => (m₂ ρ : ℂ) * kernReg a ρ u) ∧
      ∑ n ∈ Finset.Icc 1 ⌊Real.exp u⌋₊,
          c n * (((n : ℝ) ^ a * Real.exp (-(a * u)) * (u - Real.log n) : ℝ) : ℂ) =
        kern a 0 u + kern a 1 u - ∑' ρ : ℂ, (m₁ ρ : ℂ) * kernReg a ρ u
          + ∑' ρ : ℂ, (m₂ ρ : ℂ) * kernReg a ρ u
          + (S₂ (1 + a) - S₁ (1 + a)) * ((u * Real.exp (-(a * u)) : ℝ) : ℂ)

section Interfaces

variable (K : Type) [Field K] [NumberField K]

def EvenCharFactors : Prop :=
  ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ →
    ∃ ψ : ClassGroup (𝓞 K) →* ℂˣ, ∀ I : (Ideal (𝓞 K))⁰,
      χ (I : Ideal (𝓞 K)) = (ψ (ClassGroup.mk0 I) : ℂ)

def ExistsCharOfNotGenerated : Prop :=
  ∀ B : ℝ, ¬ GeneratedBySmallPrimes K B →
    ∃ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ ∧ ¬ χ.IsPrincipal ∧
      TrivialOnSmallPrimes K χ B

def MinkowskiRange : Prop :=
  ∀ B : ℝ, (4 / Real.pi) ^ InfinitePlace.nrComplexPlaces K *
      ((Module.finrank ℚ K).factorial / (Module.finrank ℚ K : ℝ) ^ Module.finrank ℚ K) *
      Real.sqrt (absDiscr K) ≤ B → GeneratedBySmallPrimes K B

def SmallDiscrCase : Prop :=
  ∀ [NumberField.IsTotallyReal K], 2 ≤ Module.finrank ℚ K → absDiscr K ≤ 144 →
    GeneratedBySmallPrimes K (6 * Real.log (absDiscr K) ^ 2)

def DegreeOneCase : Prop :=
  Module.finrank ℚ K = 1 → ∀ B : ℝ, GeneratedBySmallPrimes K B

def ThetaPackage : Prop :=
  ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ∃ Λ : ℂ → ℂ, IsCompletedL K χ Λ

def CompletedLZeros : Prop :=
  ∀ [NumberField.IsTotallyReal K] (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, IsCompletedL K χ Λ →
      New.IsEntireRayHeckeL K χ (New.entireRayHeckeL K χ) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (if χ.IsPrincipal then s else 1) *
        AbelianQuotient.zetaGammaFactor K s * New.entireRayHeckeL K χ s) ∧
      (∀ s : ℂ, s.re ≠ 1 / 2 → Λ s ≠ 0)

def CompletedLCriticalLineClass : Prop :=
  ∀ [NumberField.IsTotallyReal K] (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, IsCompletedL K χ Λ → CriticalLineClass Λ

def VonMangoldtFacts : Prop :=
  (∀ n : ℕ, 0 ≤ (New.vonMangoldtRay K (trivChar K) n).re ∧
    (New.vonMangoldtRay K (trivChar K) n).im = 0) ∧
  (∀ χ : RayClassCharacter K ⊤, (∀ I : Ideal (𝓞 K), ‖χ I‖ ≤ 1) → ∀ n : ℕ,
    ‖New.vonMangoldtRay K χ n‖ ≤ (New.vonMangoldtRay K (trivChar K) n).re) ∧
  (∀ (χ : RayClassCharacter K ⊤) (B : ℝ), TrivialOnSmallPrimes K χ B → ∀ n : ℕ, (n : ℝ) ≤ B →
    New.vonMangoldtRay K χ n = New.vonMangoldtRay K (trivChar K) n)

def LogDerivCompletedL : Prop :=
  ∀ [NumberField.IsTotallyReal K] (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ∀ Λ : ℂ → ℂ, IsCompletedL K χ Λ → ∀ s : ℂ, 1 < s.re →
      LSeriesHasSum (New.vonMangoldtRay K χ) s
        ((if χ.IsPrincipal then 1 / s + 1 / (s - 1) else 0) +
          ((Real.log (absDiscr K) : ℂ) / 2 +
            (Module.finrank ℚ K : ℂ) * logDeriv Complex.Gammaℝ s) - logDeriv Λ s)

def BachInequality : Prop :=
  ∀ [NumberField.IsTotallyReal K] (χ : RayClassCharacter K ⊤), ERH.IsEvenRayChar χ →
    ¬ χ.IsPrincipal → ∀ x : ℝ, 1 ≤ x → TrivialOnSmallPrimes K χ x →
      4 / 9 * x ≤ 4 / 9 / Real.sqrt x +
        (Real.sqrt x + 1 / Real.sqrt x) *
          (Real.log (absDiscr K) -
            (Module.finrank ℚ K : ℝ) * (Real.log Real.pi + Real.eulerMascheroniConstant) + 8 / 3) +
        Real.log x / Real.sqrt x * (Real.log (absDiscr K) + 16 / 3)

def NoBadChar : Prop :=
  BachInequality K → ∀ [NumberField.IsTotallyReal K], 2 ≤ Module.finrank ℚ K →
    144 < absDiscr K → ∀ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ → ¬ χ.IsPrincipal →
      ¬ TrivialOnSmallPrimes K χ (6 * Real.log (absDiscr K) ^ 2)

end Interfaces

end Bach
end
end

-- BachClassGroup.Assembly
section
noncomputable section

open NumberField Filter Topology DedekindZetaZeroFree
open scoped NumberField ComplexConjugate nonZeroDivisors Classical

namespace Bach

variable (K : Type) [Field K] [NumberField K]

theorem smallPrimeClasses_mono' {B B' : ℝ} (h : B ≤ B') :
    smallPrimeClasses K B ⊆ smallPrimeClasses K B' := by
  rintro c ⟨P, hP, hN, rfl⟩
  exact ⟨P, hP, hN.trans h, rfl⟩

theorem GeneratedBySmallPrimes.mono' {B B' : ℝ} (h : B ≤ B')
    (hB : GeneratedBySmallPrimes K B) : GeneratedBySmallPrimes K B' := by
  unfold GeneratedBySmallPrimes at hB ⊢
  exact top_le_iff.mp (hB ▸ Subgroup.closure_mono (smallPrimeClasses_mono' K h))

theorem generatedBySmallPrimes_six_of_interfaces [NumberField.IsTotallyReal K]
    (hA2 : ExistsCharOfNotGenerated K) (hB2 : SmallDiscrCase K) (hB3 : DegreeOneCase K)
    (hI : BachInequality K) (hC : NoBadChar K) :
    GeneratedBySmallPrimes K (6 * Real.log (absDiscr K) ^ 2) := by
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with h1 | h2
  · exact hB3 (by omega) _
  · rcases le_or_gt (absDiscr K) 144 with hd | hd
    · exact hB2 h2 hd
    · by_contra hne
      obtain ⟨χ, hχ, hnp, htriv⟩ := hA2 _ hne
      exact hC hI h2 hd χ hχ hnp htriv

theorem generatedBySmallPrimes_twelve_of_interfaces [NumberField.IsTotallyReal K]
    (hA2 : ExistsCharOfNotGenerated K) (hB2 : SmallDiscrCase K) (hB3 : DegreeOneCase K)
    (hI : BachInequality K) (hC : NoBadChar K) :
    GeneratedBySmallPrimes K (12 * Real.log (absDiscr K) ^ 2) := by
  refine GeneratedBySmallPrimes.mono' K ?_
    (generatedBySmallPrimes_six_of_interfaces K hA2 hB2 hB3 hI hC)
  nlinarith [sq_nonneg (Real.log (absDiscr K))]

end Bach
end
end

-- BachClassGroup.ClassChar
section
noncomputable section

open NumberField DedekindZetaZeroFree
open scoped NumberField nonZeroDivisors Classical

namespace Bach

section Sanity

variable (K : Type) [Field K] [NumberField K]

theorem absDiscr_pos : 0 < absDiscr K :=
  abs_pos.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero K))

theorem trivChar_apply (I : Ideal (𝓞 K)) : trivChar K I = if I = ⊥ then 0 else 1 := rfl

theorem trivChar_bot : trivChar K ⊥ = 0 := by simp [trivChar_apply]

variable {K} in
theorem trivChar_apply_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : trivChar K I = 1 := by
  simp [trivChar_apply, hI]

theorem trivChar_isPrincipal : (trivChar K).IsPrincipal :=
  fun _ hI _ => trivChar_apply_of_ne_bot hI

theorem trivChar_isEven : ERH.IsEvenRayChar (trivChar K) :=
  fun α hα _ => trivChar_apply_of_ne_bot (by simpa using hα)

theorem trivChar_trivialOnSmallPrimes (B : ℝ) : TrivialOnSmallPrimes K (trivChar K) B :=
  fun _ _ hP _ => trivChar_apply_of_ne_bot hP

variable {K}

theorem mem_smallPrimeClasses {B : ℝ} {c : ClassGroup (𝓞 K)} :
    c ∈ smallPrimeClasses K B ↔
      ∃ (P : Ideal (𝓞 K)) (hP : P ≠ ⊥), P.IsPrime ∧ (Ideal.absNorm P : ℝ) ≤ B ∧
        ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩ = c := by
  constructor
  · rintro ⟨P, hPp, hPn, rfl⟩
    exact ⟨P, mem_nonZeroDivisors_iff_ne_zero.1 P.2, hPp, hPn, rfl⟩
  · rintro ⟨P, hP, hPp, hPn, rfl⟩
    exact ⟨⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩, hPp, hPn, rfl⟩

theorem mk0_mem_smallPrimeClasses {B : ℝ} {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP : P ≠ ⊥)
    (hPn : (Ideal.absNorm P : ℝ) ≤ B) :
    ClassGroup.mk0 ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩ ∈ smallPrimeClasses K B :=
  mem_smallPrimeClasses.2 ⟨P, hP, hPp, hPn, rfl⟩

theorem smallPrimeClasses_mono {B B' : ℝ} (h : B ≤ B') :
    smallPrimeClasses K B ⊆ smallPrimeClasses K B' := by
  rintro c ⟨P, hPp, hPn, rfl⟩
  exact ⟨P, hPp, hPn.trans h, rfl⟩

theorem GeneratedBySmallPrimes.mono {B B' : ℝ} (h : B ≤ B')
    (hB : GeneratedBySmallPrimes K B) : GeneratedBySmallPrimes K B' := by
  unfold GeneratedBySmallPrimes at hB ⊢
  exact top_le_iff.1 (hB ▸ Subgroup.closure_mono (smallPrimeClasses_mono h))

end Sanity

section Char

variable {K : Type} [Field K] [NumberField K]

theorem char_bot (χ : RayClassCharacter K ⊤) : χ ⊥ = 0 :=
  (χ.eq_zero_iff' ⊥).2 (Or.inl rfl)

theorem char_ne_zero (χ : RayClassCharacter K ⊤) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : χ I ≠ 0 := by
  intro h
  rcases (χ.eq_zero_iff' I).1 h with h | h
  · exact hI h
  · exact h (by simp)

theorem char_eq_zero_iff (χ : RayClassCharacter K ⊤) {I : Ideal (𝓞 K)} : χ I = 0 ↔ I = ⊥ :=
  ⟨fun h => by_contra fun hI => char_ne_zero χ hI h, fun h => h ▸ char_bot χ⟩

theorem char_mul (χ : RayClassCharacter K ⊤) (I J : Ideal (𝓞 K)) : χ (I * J) = χ I * χ J :=
  χ.map_mul' I J

theorem char_top (χ : RayClassCharacter K ⊤) : χ ⊤ = 1 := χ.map_top'

theorem even_span {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ) {α : 𝓞 K}
    (hα : α ≠ 0) : χ (Ideal.span {α}) = 1 :=
  hχ α hα Submodule.mem_top

theorem isEven_iff {χ : RayClassCharacter K ⊤} :
    ERH.IsEvenRayChar χ ↔ ∀ α : 𝓞 K, α ≠ 0 → χ (Ideal.span {α}) = 1 :=
  ⟨fun hχ _ hα => even_span hχ hα, fun h α hα _ => h α hα⟩

theorem even_eq_of_mk0_eq {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    {I J : (Ideal (𝓞 K))⁰} (h : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    χ (I : Ideal (𝓞 K)) = χ (J : Ideal (𝓞 K)) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 h
  have key := congrArg χ.toFun hxy
  have e1 := char_mul χ (Ideal.span {x}) (I : Ideal (𝓞 K))
  have e2 := char_mul χ (Ideal.span {y}) (J : Ideal (𝓞 K))
  rw [even_span hχ hx, one_mul] at e1
  rw [even_span hχ hy, one_mul] at e2
  exact e1.symm.trans (key.trans e2)

def charUnits (χ : RayClassCharacter K ⊤) : (Ideal (𝓞 K))⁰ →* ℂˣ where
  toFun I := Units.mk0 (χ (I : Ideal (𝓞 K))) (char_ne_zero χ (mem_nonZeroDivisors_iff_ne_zero.1 I.2))
  map_one' := Units.ext (by
    show χ (1 : Ideal (𝓞 K)) = 1
    rw [Ideal.one_eq_top]; exact char_top χ)
  map_mul' I J := Units.ext (by
    show χ ((I : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))) = χ (I : Ideal (𝓞 K)) * χ (J : Ideal (𝓞 K))
    exact char_mul χ _ _)

@[simp] theorem charUnits_coe (χ : RayClassCharacter K ⊤) (I : (Ideal (𝓞 K))⁰) :
    ((charUnits χ I : ℂˣ) : ℂ) = χ (I : Ideal (𝓞 K)) := rfl

def classCharFun (χ : RayClassCharacter K ⊤) (c : ClassGroup (𝓞 K)) : ℂˣ :=
  charUnits χ (ClassGroup.mk0_surjective c).choose

theorem classCharFun_mk0 {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : (Ideal (𝓞 K))⁰) : classCharFun χ (ClassGroup.mk0 I) = charUnits χ I :=
  Units.ext (even_eq_of_mk0_eq hχ (ClassGroup.mk0_surjective (ClassGroup.mk0 I)).choose_spec)

def classChar (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ) :
    ClassGroup (𝓞 K) →* ℂˣ where
  toFun := classCharFun χ
  map_one' := by
    have h := classCharFun_mk0 hχ 1
    rwa [map_one, map_one] at h
  map_mul' c d := by
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    obtain ⟨J, rfl⟩ := ClassGroup.mk0_surjective d
    rw [← map_mul, classCharFun_mk0 hχ, classCharFun_mk0 hχ, classCharFun_mk0 hχ, map_mul]

theorem classChar_mk0 {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : (Ideal (𝓞 K))⁰) :
    ((classChar χ hχ (ClassGroup.mk0 I) : ℂˣ) : ℂ) = χ (I : Ideal (𝓞 K)) :=
  congrArg Units.val (classCharFun_mk0 hχ I)

theorem classChar_mk0' {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ((classChar χ hχ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) = χ I :=
  classChar_mk0 hχ _

theorem norm_monoidHom_units_eq_one {G : Type*} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) :
    ‖((ψ g : ℂˣ) : ℂ)‖ = 1 := by
  have h : ((ψ g : ℂˣ) : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one h Nat.card_pos.ne'

def ofClassCharFun (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : Ideal (𝓞 K)) : ℂ :=
  if h : I = ⊥ then 0 else
    ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 h⟩) : ℂˣ) : ℂ)

theorem ofClassCharFun_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ofClassCharFun ψ ⊥ = 0 := by
  simp [ofClassCharFun]

theorem ofClassCharFun_of_ne_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ofClassCharFun ψ I =
      ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) := by
  simp [ofClassCharFun, hI]

theorem ofClassCharFun_coe (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : (Ideal (𝓞 K))⁰) :
    ofClassCharFun ψ (I : Ideal (𝓞 K)) = ((ψ (ClassGroup.mk0 I) : ℂˣ) : ℂ) :=
  ofClassCharFun_of_ne_bot ψ (mem_nonZeroDivisors_iff_ne_zero.1 I.2)

def ofClassChar (ψ : ClassGroup (𝓞 K) →* ℂˣ) : RayClassCharacter K ⊤ where
  toFun := ofClassCharFun ψ
  map_mul' I J := by
    by_cases hI : I = ⊥
    · subst hI; simp [ofClassCharFun_bot]
    by_cases hJ : J = ⊥
    · subst hJ; simp [ofClassCharFun_bot]
    have e := ofClassCharFun_coe ψ
      (⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩ * ⟨J, mem_nonZeroDivisors_iff_ne_zero.2 hJ⟩)
    rw [map_mul, map_mul, Units.val_mul] at e
    rw [ofClassCharFun_of_ne_bot ψ hI, ofClassCharFun_of_ne_bot ψ hJ]
    exact e
  map_top' := by
    have e := ofClassCharFun_coe ψ 1
    rw [map_one, map_one, Units.val_one] at e
    rw [← Ideal.one_eq_top]
    exact e
  eq_zero_iff' I := by
    by_cases hI : I = ⊥
    · subst hI; simp [ofClassCharFun_bot]
    · rw [ofClassCharFun_of_ne_bot ψ hI]
      simp [hI]
  map_span' α hα _ _ := by
    have h : Ideal.span {α} ≠ ⊥ := by simpa using hα
    rw [ofClassCharFun_of_ne_bot ψ h,
      (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.2 h)).2 ⟨⟨α, rfl⟩⟩,
      map_one, Units.val_one]

theorem ofClassChar_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ofClassChar ψ ⊥ = 0 :=
  ofClassCharFun_bot ψ

theorem ofClassChar_apply_of_ne_bot (ψ : ClassGroup (𝓞 K) →* ℂˣ) {I : Ideal (𝓞 K)}
    (hI : I ≠ ⊥) :
    ofClassChar ψ I =
      ((ψ (ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.2 hI⟩) : ℂˣ) : ℂ) :=
  ofClassCharFun_of_ne_bot ψ hI

theorem ofClassChar_coe (ψ : ClassGroup (𝓞 K) →* ℂˣ) (I : (Ideal (𝓞 K))⁰) :
    ofClassChar ψ (I : Ideal (𝓞 K)) = ((ψ (ClassGroup.mk0 I) : ℂˣ) : ℂ) :=
  ofClassCharFun_coe ψ I

theorem ofClassChar_isEven (ψ : ClassGroup (𝓞 K) →* ℂˣ) : ERH.IsEvenRayChar (ofClassChar ψ) := by
  intro α hα _
  have h : Ideal.span {α} ≠ ⊥ := by simpa using hα
  rw [ofClassChar_apply_of_ne_bot ψ h,
    (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_iff_ne_zero.2 h)).2 ⟨⟨α, rfl⟩⟩,
    map_one, Units.val_one]

theorem classChar_ofClassChar (ψ : ClassGroup (𝓞 K) →* ℂˣ) :
    classChar (ofClassChar ψ) (ofClassChar_isEven ψ) = ψ := by
  ext c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  rw [classChar_mk0, ofClassChar_coe]

theorem ofClassChar_classChar_apply {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (I : Ideal (𝓞 K)) : ofClassChar (classChar χ hχ) I = χ I := by
  by_cases hI : I = ⊥
  · subst hI; rw [ofClassChar_bot, char_bot]
  · rw [ofClassChar_apply_of_ne_bot _ hI, classChar_mk0' hχ hI]

theorem isPrincipal_iff_classChar_eq_one {χ : RayClassCharacter K ⊤}
    (hχ : ERH.IsEvenRayChar χ) : χ.IsPrincipal ↔ classChar χ hχ = 1 := by
  constructor
  · intro h
    ext c
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    rw [classChar_mk0]
    exact h _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp)
  · intro h I hI _
    rw [← classChar_mk0' hχ hI, h]
    rfl

theorem trivialOnSmallPrimes_iff {χ : RayClassCharacter K ⊤} (hχ : ERH.IsEvenRayChar χ)
    (B : ℝ) : TrivialOnSmallPrimes K χ B ↔
      ∀ c ∈ Subgroup.closure (smallPrimeClasses K B), classChar χ hχ c = 1 := by
  constructor
  · intro h c hc
    have hle : Subgroup.closure (smallPrimeClasses K B) ≤ (classChar χ hχ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨P, hPp, hPn, rfl⟩
      refine MonoidHom.mem_ker.2 (Units.ext ?_)
      rw [classChar_mk0]
      exact h _ hPp (mem_nonZeroDivisors_iff_ne_zero.1 P.2) hPn
    exact MonoidHom.mem_ker.1 (hle hc)
  · intro h P hPp hP hPn
    rw [← classChar_mk0' hχ hP,
      h _ (Subgroup.subset_closure (mk0_mem_smallPrimeClasses hPp hP hPn))]
    rfl

theorem isPrincipal_of_generatedBySmallPrimes {χ : RayClassCharacter K ⊤}
    (hχ : ERH.IsEvenRayChar χ) {B : ℝ} (hB : GeneratedBySmallPrimes K B)
    (h : TrivialOnSmallPrimes K χ B) : χ.IsPrincipal := by
  rw [isPrincipal_iff_classChar_eq_one hχ]
  ext c
  have hc : c ∈ Subgroup.closure (smallPrimeClasses K B) := by
    unfold GeneratedBySmallPrimes at hB
    rw [hB]; exact Subgroup.mem_top c
  rw [(trivialOnSmallPrimes_iff hχ B).1 h c hc]
  rfl

theorem exists_char_of_not_mem {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) {g : G}
    (hg : g ∉ H) : ∃ ψ : G →* ℂˣ, (∀ h ∈ H, ψ h = 1) ∧ ψ g ≠ 1 := by
  have hne : (QuotientGroup.mk g : G ⧸ H) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G ⧸ H) ℂ hne
  refine ⟨φ.comp (QuotientGroup.mk' H), fun h hh => ?_, hφ⟩
  show φ (QuotientGroup.mk h) = 1
  rw [(QuotientGroup.eq_one_iff h).2 hh, map_one]

end Char

section Main

variable (K : Type) [Field K] [NumberField K]

theorem evenCharFactors : EvenCharFactors K :=
  fun χ hχ => ⟨classChar χ hχ, fun I => (classChar_mk0 hχ I).symm⟩

variable {K}

theorem evenChar_norm_eq_one (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : ‖χ I‖ = 1 := by
  rw [← classChar_mk0' hχ hI]
  exact norm_monoidHom_units_eq_one _ _

theorem evenChar_norm_le_one (χ : RayClassCharacter K ⊤) (hχ : ERH.IsEvenRayChar χ)
    (I : Ideal (𝓞 K)) : ‖χ I‖ ≤ 1 := by
  by_cases hI : I = ⊥
  · subst hI; rw [char_bot, norm_zero]; exact zero_le_one
  · exact (evenChar_norm_eq_one χ hχ hI).le

theorem exists_evenChar_of_not_mem (H : Subgroup (ClassGroup (𝓞 K))) {g : ClassGroup (𝓞 K)}
    (hg : g ∉ H) :
    ∃ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ ∧
      (∀ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I ∈ H → χ (I : Ideal (𝓞 K)) = 1) ∧
      (∀ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = g → χ (I : Ideal (𝓞 K)) ≠ 1) := by
  obtain ⟨ψ, hψH, hψg⟩ := exists_char_of_not_mem H hg
  refine ⟨ofClassChar ψ, ofClassChar_isEven ψ, fun I hI => ?_, fun I hI h => ?_⟩
  · rw [ofClassChar_coe, hψH _ hI, Units.val_one]
  · rw [ofClassChar_coe, hI] at h
    exact hψg (Units.ext h)

variable (K)

theorem existsCharOfNotGenerated : ExistsCharOfNotGenerated K := by
  intro B hB
  obtain ⟨g, hg⟩ : ∃ g, g ∉ Subgroup.closure (smallPrimeClasses K B) := by
    by_contra hcon
    exact hB ((Subgroup.eq_top_iff' _).2 fun x => by_contra fun hx => hcon ⟨x, hx⟩)
  obtain ⟨χ, hχ, hH, hχg⟩ := exists_evenChar_of_not_mem _ hg
  refine ⟨χ, hχ, fun hprin => ?_, fun P hPp hP hPn => ?_⟩
  · obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective g
    exact hχg I hI (hprin _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp))
  · exact hH ⟨P, mem_nonZeroDivisors_iff_ne_zero.2 hP⟩
      (Subgroup.subset_closure (mk0_mem_smallPrimeClasses hPp hP hPn))

theorem exists_nonprincipal_even_iff :
    (∃ χ : RayClassCharacter K ⊤, ERH.IsEvenRayChar χ ∧ ¬ χ.IsPrincipal) ↔
      Nontrivial (ClassGroup (𝓞 K)) := by
  constructor
  · rintro ⟨χ, hχ, hnp⟩
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    refine hnp ((isPrincipal_iff_classChar_eq_one hχ).2 ?_)
    ext c
    rw [Subsingleton.elim c 1, map_one]
    rfl
  · intro hnt
    obtain ⟨g, hg⟩ := exists_ne (1 : ClassGroup (𝓞 K))
    obtain ⟨χ, hχ, -, hχg⟩ := exists_evenChar_of_not_mem (⊥ : Subgroup (ClassGroup (𝓞 K)))
      (g := g) (by simpa using hg)
    refine ⟨χ, hχ, fun hprin => ?_⟩
    obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective g
    exact hχg I hI (hprin _ (mem_nonZeroDivisors_iff_ne_zero.1 I.2) (by simp))

end Main

end Bach
end
end

-- BachClassGroup.Minkowski
section
noncomputable section

open NumberField Module
open scoped NumberField nonZeroDivisors

namespace Bach

variable (K : Type) [Field K] [NumberField K]

theorem mk0_mem_closure_of_absNorm_le (B : ℝ) (I : Ideal (𝓞 K)) :
    ∀ hI : I ∈ (Ideal (𝓞 K))⁰, (Ideal.absNorm I : ℝ) ≤ B →
      ClassGroup.mk0 ⟨I, hI⟩ ∈ Subgroup.closure (smallPrimeClasses K B) := by
  refine UniqueFactorizationMonoid.induction_on_prime
    (P := fun I : Ideal (𝓞 K) => ∀ hI : I ∈ (Ideal (𝓞 K))⁰, (Ideal.absNorm I : ℝ) ≤ B →
      ClassGroup.mk0 ⟨I, hI⟩ ∈ Subgroup.closure (smallPrimeClasses K B)) I ?_ ?_ ?_
  · intro hI
    exact absurd rfl (mem_nonZeroDivisors_iff_ne_zero.1 hI)
  · intro J hu hJ _
    have htop : J = ⊤ := Ideal.isUnit_iff.1 hu
    subst htop
    have h1 : (⟨⊤, hJ⟩ : (Ideal (𝓞 K))⁰) = 1 := Subtype.ext Ideal.one_eq_top.symm
    rw [h1, map_one]
    exact one_mem _
  · intro a p ha hp ih hI hB
    have hpm : p ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 hp.ne_zero
    have ham : a ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.2 ha
    have hNp : (1 : ℝ) ≤ Ideal.absNorm p := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨p, hpm⟩)
    have hNa : (1 : ℝ) ≤ Ideal.absNorm a := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨a, ham⟩)
    have hmul : (Ideal.absNorm (p * a) : ℝ) = Ideal.absNorm p * Ideal.absNorm a := by
      rw [map_mul, Nat.cast_mul]
    rw [hmul] at hB
    have hprod := mul_nonneg (sub_nonneg.2 hNp) (sub_nonneg.2 hNa)
    have hpB : (Ideal.absNorm p : ℝ) ≤ B := by nlinarith
    have haB : (Ideal.absNorm a : ℝ) ≤ B := by nlinarith
    have hsplit : (⟨p * a, hI⟩ : (Ideal (𝓞 K))⁰) = ⟨p, hpm⟩ * ⟨a, ham⟩ := Subtype.ext rfl
    rw [hsplit, map_mul]
    exact mul_mem
      (Subgroup.subset_closure ⟨⟨p, hpm⟩, Ideal.isPrime_of_prime hp, hpB, rfl⟩) (ih ham haB)

theorem minkowskiRange : MinkowskiRange K := by
  intro B hB
  refine eq_top_iff.2 fun C _ => ?_
  obtain ⟨I, rfl, hI⟩ := exists_ideal_in_class_of_norm_le C
  have hIB : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ B := by
    refine hI.trans (le_trans (le_of_eq ?_) hB)
    rw [absDiscr]
    ring
  exact mk0_mem_closure_of_absNorm_le K B I.1 I.2 hIB

theorem two_mul_factorial_le_pow (n : ℕ) (hn : 2 ≤ n) : 2 * n.factorial ≤ n ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    calc 2 * (n + 1).factorial = (n + 1) * (2 * n.factorial) := by
          rw [Nat.factorial_succ]; ring
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by ring

theorem smallDiscrCase : SmallDiscrCase K := by
  intro _ hn hD
  apply minkowskiRange K
  rw [NumberField.IsTotallyReal.nrComplexPlaces_eq_zero K, pow_zero, one_mul]
  have hD3 : (3 : ℝ) ≤ absDiscr K := by
    have h3 : (3 : ℤ) ≤ |discr K| := abs_discr_gt_two (K := K) (by omega)
    rw [absDiscr, ← Int.cast_abs]
    exact_mod_cast h3
  have hlog : 1 ≤ Real.log (absDiscr K) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_three
    linarith
  have hsqrt : Real.sqrt (absDiscr K) ≤ 12 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, le_trans hD (by norm_num)⟩
  generalize Module.finrank ℚ K = n at hn ⊢
  have hn0 : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < n)) n
  have hfac : (n.factorial : ℝ) / (n : ℝ) ^ n ≤ 1 / 2 := by
    rw [div_le_iff₀ hn0]
    have h2 : (2 : ℝ) * n.factorial ≤ (n : ℝ) ^ n := by
      exact_mod_cast two_mul_factorial_le_pow n hn
    linarith
  calc (n.factorial : ℝ) / (n : ℝ) ^ n * Real.sqrt (absDiscr K)
      ≤ 1 / 2 * 12 := mul_le_mul hfac hsqrt (Real.sqrt_nonneg _) (by norm_num)
    _ = 6 * 1 ^ 2 := by norm_num
    _ ≤ 6 * Real.log (absDiscr K) ^ 2 := by gcongr

theorem isPrincipalIdealRing_of_finrank_eq_one (h : Module.finrank ℚ K = 1) :
    IsPrincipalIdealRing (𝓞 K) := by
  have hbij : Function.Bijective (algebraMap ℚ K) :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h
  let e : ℚ ≃+* K := RingEquiv.ofBijective (algebraMap ℚ K) hbij
  let e' : 𝓞 ℚ ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv e
  exact IsPrincipalIdealRing.of_surjective (Rat.ringOfIntegersEquiv.symm.trans e')
    (Rat.ringOfIntegersEquiv.symm.trans e').surjective

theorem degreeOneCase : DegreeOneCase K := by
  intro h B
  have hpid := isPrincipalIdealRing_of_finrank_eq_one K h
  refine eq_top_iff.2 fun C _ => ?_
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective C
  have h1 : ClassGroup.mk0 I = 1 :=
    (ClassGroup.mk0_eq_one_iff I.2).2 (hpid.principal _)
  rw [h1]
  exact one_mem _

end Bach
end
end

-- BachClassGroup.Numerics
section
noncomputable section

open NumberField DedekindZetaZeroFree

namespace Bach

lemma exp_four_lt : Real.exp 4 < 144 := by
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4]
  calc Real.exp 1 ^ 4 ≤ 2.72 ^ 4 := pow_le_pow_left₀ h0 h1.le 4
    _ < 144 := by norm_num

lemma log_pi_gt : (1.1 : ℝ) < Real.log Real.pi := by
  rw [Real.lt_log_iff_exp_lt Real.pi_pos]
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h11 : Real.exp (1.1 : ℝ) ^ 10 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hlt : Real.exp (1.1 : ℝ) ^ 10 < Real.pi ^ 10 := by
    rw [h11]
    calc Real.exp 1 ^ 11 ≤ 2.72 ^ 11 := pow_le_pow_left₀ h0 h1.le 11
      _ < 3.14 ^ 10 := by norm_num
      _ ≤ Real.pi ^ 10 := pow_le_pow_left₀ (by norm_num) Real.pi_gt_d2.le 10
  exact lt_of_pow_lt_pow_left₀ 10 Real.pi_pos.le hlt

lemma log_le_mul (y : ℝ) (hy : 0 < y) : Real.log y ≤ 0.37 * y := by
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hy hepos)
  rw [Real.log_div hy.ne' hepos.ne', Real.log_exp] at h
  have h2 : y / Real.exp 1 ≤ 0.37 * y := by
    rw [div_le_iff₀ hepos]
    nlinarith
  linarith

theorem numeric_core (L n c : ℝ) (hL : 4 ≤ L) (hn : 2 ≤ n) (hc : 1.6 ≤ c) :
    ¬ (4 / 9 * (6 * L ^ 2) ≤ 4 / 9 / Real.sqrt (6 * L ^ 2) +
        (Real.sqrt (6 * L ^ 2) + 1 / Real.sqrt (6 * L ^ 2)) * (L - n * c + 8 / 3) +
        Real.log (6 * L ^ 2) / Real.sqrt (6 * L ^ 2) * (L + 16 / 3)) := by
  intro hB
  have hx : (0 : ℝ) < 6 * L ^ 2 := by positivity
  set s := Real.sqrt (6 * L ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hx
  have hss : s * s = 6 * L ^ 2 := Real.mul_self_sqrt hx.le

  have hs_up : s ≤ 2.45 * L := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.45 * L by linarith) hs0]
  have hs_lo : 2.44 * L ≤ s := by
    by_contra h
    rw [not_le] at h
    nlinarith [mul_pos (show (0 : ℝ) < 2.44 * L by linarith) hs0]
  have hs976 : (9.76 : ℝ) ≤ s := by linarith
  have ht : 1 / s ≤ 0.103 := by
    rw [div_le_iff₀ hs0]; nlinarith
  have ht0 : 0 < 1 / s := by positivity
  have h3 : 4 / 9 / s ≤ 0.05 := by
    rw [div_le_iff₀ hs0]; nlinarith

  have hnc : 3.2 ≤ n * c := by nlinarith
  have h1 : (s + 1 / s) * (L - n * c + 8 / 3) ≤ (s + 1 / s) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : (s + 1 / s) * (L - 1 / 2) ≤ (2.45 * L + 0.103) * (L - 1 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)

  have hlog : Real.log (6 * L ^ 2) = 2 * Real.log s := by
    rw [← hss, Real.log_mul hs0.ne' hs0.ne']; ring
  have hq : Real.log (6 * L ^ 2) / s ≤ 0.74 := by
    rw [div_le_iff₀ hs0, hlog]
    have := log_le_mul s hs0
    linarith
  have h2 : Real.log (6 * L ^ 2) / s * (L + 16 / 3) ≤ 0.74 * (L + 16 / 3) :=
    mul_le_mul_of_nonneg_right hq (by linarith)
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ L - 4 by linarith) (show (0 : ℝ) ≤ L by linarith)]

variable (K : Type) [Field K] [NumberField K]

theorem noBadChar : NoBadChar K := by
  intro hBach _ hn hD χ hχ hnp htriv
  have hL : 4 ≤ Real.log (absDiscr K) := by
    have hpos : (0 : ℝ) < absDiscr K := by linarith
    have : (4 : ℝ) < Real.log (absDiscr K) := by
      rw [Real.lt_log_iff_exp_lt hpos]
      exact lt_trans exp_four_lt hD
    exact this.le
  have hx1 : (1 : ℝ) ≤ 6 * Real.log (absDiscr K) ^ 2 := by nlinarith
  have hB := hBach χ hχ hnp _ hx1 htriv
  have hn' : (2 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hn
  have hc : (1.6 : ℝ) ≤ Real.log Real.pi + Real.eulerMascheroniConstant := by
    have := log_pi_gt
    have := Real.one_half_lt_eulerMascheroniConstant
    linarith
  exact numeric_core _ _ _ hL hn' hc hB

end Bach
end
end

-- RankBridge.Vertical
section
noncomputable section
open MeasureTheory Filter Set
namespace Bach

def ThetaGrowth (Λ : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 →
    ‖Λ z‖ ≤ C * (‖z‖ + 1)^2

theorem mellin_strip (P : WeakFEPair ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -1/2 ≤ z.re → z.re ≤ 3/2 → ‖P.Λ₀ z‖ ≤ C := by
  let w (s : ℂ) (t : ℝ) := ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖
  have iw (s : ℂ) : Integrable (w s) (volume.restrict (Ioi 0)) := by
    have hi : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • P.f_modif t) (volume.restrict (Ioi 0)) :=
      (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
    exact hi.norm
  let m (t : ℝ) := w (-1/2) t + w (3/2) t
  let B := ∫ t in Ioi (0 : ℝ), m t
  refine ⟨|B| + 1, by positivity, fun z hz hz' => ?_⟩
  refine le_trans (b := B) ?_ ((le_abs_self _).trans (by linarith))
  apply norm_integral_le_of_norm_le ((iw (-1/2)).add (iw (3/2)))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have h : 0 < t := ht
  change w z t ≤ w (-1/2) t + w (3/2) t
  have hpow (s : ℂ) : w s t = t ^ (s.re - 1) * ‖P.f_modif t‖ := by
    simp only [w, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos h,
      Complex.sub_re, Complex.one_re]
  rcases le_total t 1 with h1 | h1
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [hpow, hpow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_ge h h1
    norm_num
    linarith
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [hpow, hpow]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply Real.rpow_le_rpow_of_exponent_le h1
    norm_num
    exact hz'

lemma thetaGrowth_modif (P : WeakFEPair ℂ) : ThetaGrowth P.Λ₀ := by
  obtain ⟨C, hC, hb⟩ := mellin_strip P
  refine ⟨C, hC, fun s hs hs' => (hb s hs hs').trans ?_⟩
  exact le_mul_of_one_le_right hC.le (one_le_pow₀ (by simp))

lemma thetaGrowth_cleared (P : WeakFEPair ℂ) :
    ThetaGrowth (fun s => s * (s - 1) * P.Λ₀ s - (s - 1) * P.f₀ + s * P.g₀) := by
  obtain ⟨C, hC, hb⟩ := mellin_strip P
  refine ⟨C + ‖P.f₀‖ + ‖P.g₀‖, by positivity, fun z hz hz' => ?_⟩
  have hz1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
  have hz0 : ‖z‖ ≤ ‖z‖ + 1 := by linarith
  have h2 := le_self_pow₀ (by simp : 1 ≤ ‖z‖ + 1) (show (2 : ℕ) ≠ 0 by decide)
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  simp only [norm_mul]
  rw [add_mul, add_mul]
  apply add_le_add
  · apply add_le_add
    · rw [mul_comm C, sq]
      exact mul_le_mul (mul_le_mul hz0 hz1 (norm_nonneg _) (by positivity)) (hb z hz hz')
        (norm_nonneg _) (by positivity)
    · rw [mul_comm ‖P.f₀‖]
      exact mul_le_mul_of_nonneg_right (hz1.trans h2) (norm_nonneg _)
  · rw [mul_comm ‖P.g₀‖]
    exact mul_le_mul_of_nonneg_right (hz0.trans h2) (norm_nonneg _)
end Bach
end
end
