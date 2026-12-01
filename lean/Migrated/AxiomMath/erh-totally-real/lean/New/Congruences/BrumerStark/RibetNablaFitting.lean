import New.Congruences.BrumerStark.RibetNablaBaseChange
import New.Congruences.BrumerStark.RibetRelationDeterminants
import Lib.General.Algebra.FittingIdealOfModule

/-! # The ordinary congruence bounds the Fitting ideal of the Ritter–Weiss module

Use the generating columns of DK (128), whose readings are known modulo the actual
congruence, inertia and precision losses. The resulting bound is on the intrinsic
zeroth Fitting ideal, for arbitrary finite presentations of the source. -/

namespace ERH.DKRibet

open LinearMap Submodule TensorProduct New.OddPart.RitterWeiss New.Selmer
open scoped MonoidAlgebra

variable {R T K W J : Type} [CommRing R] [CommRing T] [CommRing K] [CommRing W]
  [Fintype J] [DecidableEq J] [Algebra R T] [Algebra R K] [Algebra R W]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- Theorem 9.10 in the intrinsic Fitting-ideal convention. Any relation on the
ordinary generators gives a relation on their readings in the product of fields
modulo the loss module. It suffices to read individual losses as single columns. -/
theorem fitt_of_ordinary_readings [Module.Finite R V] (φ : T →ₐ[R] W) (jK : T →ₐ[R] K)
    (loss : Set K) (precision target : Ideal R) (u g : J → T) (z : J → K)
    (hφ : ∀ j, φ (g j) = φ (u j)) (hK : Function.Injective jK)
    (hz : ∀ a : K, (∀ j, a * z j = 0) → a = 0) (hp : precision ≤ target)
    (hc : ∀ y : R, φ (∏ j, u j) * algebraMap R W y = 0 → y ∈ target)
    (hloss : ∀ x ∈ loss, ∃ (j : J) (c : T) (e : R),
      e ∈ precision ∧ φ c = φ (u j) * algebraMap R W e ∧ x = jK c * z j)
    (cols : J → V) (hcols : span R (Set.range cols) = ⊤)
    (read : V →ₗ[R] (K ⧸ span R loss))
    (hread : ∀ j, read (cols j) = (span R loss).mkQ (jK (g j) * z j)) :
    fitt R V ≤ target := by
  rw [fitt_eq cols hcols]
  apply (fittingIdeal.mono ?_).trans
    (fittingIdeal_of_ordinary_generators φ jK loss precision target u g z hφ hK hz hp hc hloss)
  intro c h
  have hzero := congrArg read (mem_relations.1 h)
  rw [map_sum, map_zero] at hzero
  simp only [read.map_smul, hread] at hzero
  simp_rw [← (span R loss).mkQ.map_smul] at hzero
  rw [← map_sum] at hzero
  rw [Submodule.mem_comap, LinearMap.sum_apply]
  exact (Submodule.Quotient.mk_eq_zero _).1 hzero

variable {S G Q ι L₀ L₁ G₀ G₁ : Type*} [CommRing S] [Algebra S R]
  [Group G] [CommGroup Q] [Algebra ℤ[Q] S] [Algebra.IsEpi ℤ[Q] S]
  [Module S V] [IsScalarTower S R V]
  [Fintype ι] [DecidableEq ι] [AddCommGroup L₀] [Module S L₀]
  [AddCommGroup L₁] [Module S L₁] [AddCommGroup G₀] [Module S G₀]
  [AddCommGroup G₁] [Module S G₁]

/-- The intrinsic inclusion of DK §9.5 on the specialized Ritter–Weiss module.
The arithmetic hypotheses concern the ray quotient, the local snake values, the ordinary
readings and the annihilator test on the exceptional Hecke operators of Theorem 8.23. -/
theorem fitt_nabla_le_of_ordinary_congruence (P : TateSquare S L₀ L₁ G₀ G₁)
    (π : G →* Q) (hπ : Function.Surjective π) (χ : G →* Sˣ)
    (hχ : ∀ g, algebraMap ℤ[Q] S (MonoidAlgebra.of ℤ Q (π g)) = (χ g : S))
    (H : ι → Subgroup G) (κ : G → V) (lines : ι → V)
    (hk : ∀ g h, κ (g*h) = κ g + (χ g : S) • κ h) (τ : G) (hτ : κ τ = 0)
    (w : Sˣ) (hw : (χ τ : S) - 1 = w)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : S) • (-lines v) - (-lines v))
    (hgen : span R (Set.range κ ∪ Set.range lines) = ⊤)
    (places : ker (onCokernels P) ≃ₗ[S] (∀ v, S ⧸ placeIdeal χ H v))
    (rec : π.ker →* Multiplicative (ker P.glob ⧸ range (onKernels P)))
    (hartin : Function.Surjective rec)
    (heq : ∀ g n, (rec (kernelConjugate π g n)).toAdd = (χ g : S) • (rec n).toAdd)
    (hunr : ∀ n ∈ rec.ker, κ n.val = 0)
    (lift : ι → Nabla P) (hlift : ∀ v, places (placeProjection P (lift v)) = Pi.single v 1)
    (hsnake : ∀ v, ∀ g : H v,
      classInclusion P (rec (kernelCommutator π τ g.val)⁻¹).toAdd =
        (-(w : S)) • (((χ g.val : S) - 1) • lift v))
    [Module.Finite R (R ⊗[S] Nabla P)] (φ : T →ₐ[R] W) (jK : T →ₐ[R] K)
    (loss : Set K) (precision target : Ideal R) (u a : J → T) (z : J → K)
    (hφ : ∀ j, φ (a j) = φ (u j)) (hK : Function.Injective jK)
    (hz : ∀ a : K, (∀ j, a * z j = 0) → a = 0) (hp : precision ≤ target)
    (hc : ∀ y : R, φ (∏ j, u j) * algebraMap R W y = 0 → y ∈ target)
    (hloss : ∀ x ∈ loss, ∃ (j : J) (c : T) (e : R),
      e ∈ precision ∧ φ c = φ (u j) * algebraMap R W e ∧ x = jK c * z j)
    (cols : J → V) (hcols : span R (Set.range cols) = ⊤)
    (read : V →ₗ[R] (K ⧸ span R loss))
    (hread : ∀ j, read (cols j) = (span R loss).mkQ (jK (a j) * z j)) :
    fitt R (R ⊗[S] Nabla P) ≤ target := by
  obtain ⟨β, hβ, _, _⟩ := ribet_nabla_baseChange P π hπ χ hχ H κ lines hk τ hτ w hw hloc hgen
    places rec hartin heq hunr lift hlift hsnake
  have : Module.Finite R V := Module.Finite.of_surjective β hβ
  exact (fitt_le_of_surjective β hβ).trans
    (fitt_of_ordinary_readings φ jK loss precision target u a z hφ hK hz hp hc hloss cols hcols read hread)

end ERH.DKRibet
