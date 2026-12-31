-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.Proofs.RationalPlaces.Main
import GaussianModel.Corollaries.Claims
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewforms.ParameterSteps
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Theorem

open NumberField Filter RamanujanSelberg
open GaussianFoundations LanglandsGroupTheory
open ModelCorollaries.Statement (Corresponds)

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
open GeneralLinearForms.Local
variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : Labels N ℚ) {d : ℕ}

theorem top (z : Z) : z ∈ Λ.group := by
  rw [Subgroup.index_eq_one.1 (Λ.3.trans (Module.finrank_self ℚ))]; trivial

def incl : Λ.group →ₜ* Z := ⟨Λ.group.subtype, continuous_subtype_val⟩
def into : Z →ₜ* Λ.group := ⟨(MonoidHom.id Z).codRestrict _ (top Λ), continuous_id.subtype_mk _⟩

theorem roots_conj (a b : Matrix.unitaryGroup (Fin d) ℂ) : (a * b * a⁻¹).1.charpoly = b.1.charpoly := by
  rw [Submonoid.coe_mul, Matrix.charpoly_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left]

theorem place : ∃ e : Nat.Primes ≃ Pl ℚ, ∀ p, Ideal.absNorm (e p).asIdeal = p ∧ ((p : ℕ) : 𝓞 ℚ) ∈ (e p).asIdeal :=
  GeneralLinearForms.Proofs₂.RationalPlacesDescription.delta_places

theorem corr (ρ : Rep Z d) (β : ℕ → Multiset ℂ) :
    Corresponds Λ (ρ.comp (incl Λ)) (sys β) ↔ ∀ᶠ p in cofinite, (ρ (frob N p)).1.charpoly.roots = β p := by
  obtain ⟨e, he⟩ := place
  have key : ∀ᶠ p in cofinite, ∃ u, Λ.IsFrob (e p) u ∧ (ρ u).1.charpoly = (ρ (frob N p)).1.charpoly := by
    filter_upwards [Λ.cycles] with p hc
    obtain ⟨g, -, hu⟩ := hc _ (isFrobenius_frob N p)
    have m := Maass.Legs.mem_primesAbove.2 (he p).2
    obtain ⟨u, hu, cu⟩ := hu ⟨e p, m⟩
    have one : primeDegree (e p) = 1 := by
      show ArithmeticFunction.cardFactors (Ideal.absNorm (e p).asIdeal) = 1
      rw [(he p).1, ArithmeticFunction.cardFactors_apply_prime p.2]
    rw [one, pow_one] at hu
    refine ⟨u, ⟨cu, p, _, m, (isFrobenius_frob N p).conj (g ⟨e p, m⟩)⁻¹, by rw [one, pow_one, inv_inv, hu]⟩, ?_⟩
    rw [hu, map_mul, map_mul, map_inv, ← roots_conj (ρ (g ⟨e p, m⟩))⁻¹ (ρ (frob N p)), inv_inv]
  constructor
  · intro h
    filter_upwards [key, e.injective.tendsto_cofinite.eventually h] with p ⟨u, f, k⟩ h
    rw [← k]
    exact (h.2 u f).trans (by rw [sys, (he p).1])
  · intro h
    filter_upwards [e.symm.injective.tendsto_cofinite.eventually (key.and h), Λ.eventually_conj (ρ.comp (incl Λ)) (FiniteCoverTheory.Join.lie_unitary d)] with v ⟨⟨u, f, k⟩, h⟩ c
    obtain ⟨p, rfl⟩ := e.surjective v
    rw [e.symm_apply_apply] at f k h
    refine ⟨⟨u, f⟩, fun w fw => ?_⟩
    obtain ⟨g, hg⟩ := c u w f fw
    rw [hg, map_mul, map_mul, map_inv, roots_conj, sys, (he p).1, ← h, ← k]; rfl

end GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
