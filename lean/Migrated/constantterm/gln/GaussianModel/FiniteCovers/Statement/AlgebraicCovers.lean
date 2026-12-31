-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.InfinitePlace.Defs
import GaussianModel.FiniteCovers.Statement.GaloisEigenvalues
import GaussianModel.LanglandsGroup.PrimeLabels.Defs
import GaussianModel.LanglandsGroup.Models.Defs
import GaussianModel.Foundations.Statement.Representations

namespace FiniteCoverTheory.Statement
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter Topology NumberField IsDedekindDomain
open QuaternionForms (WeilReal)
open GaussianFoundations.Motives (Qbar GalQ)
open scoped ComplexConjugate

def Always (P : ∀ {L : Lin} [World L] {Θ : Integers.Theta L} (Z : Flow), Cover Θ Z → (WeilReal →ₜ* Z) → Prop) : Prop :=
  ∀ ⦃L : Lin⦄ [World L] [Integers.Large L] ⦃Θ : Integers.Theta L⦄ ⦃Z : Flow⦄ ⦃N : Cover Θ Z⦄ ⦃ι⦄,
    Equipped L → IsAbsolute N → IsInfinite N ι → P Z N ι

section
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F] {H : Subgroup Z} {d : ℕ}

def HasWeight (ι : WeilReal →ₜ* Z) (ρ : H →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (a : ℕ) : Prop :=
  ∀ g, ∃ h : Fin d → ℕ, (∀ i, h i ≤ a) ∧ ∀ u : ℂˣ, ∃ x : H, x.1 = g * ι (toWeil u) * g⁻¹ ∧
    ‖u.1‖ ^ a * (ρ x).1.trace = ∑ i, u.1 ^ h i * conj u.1 ^ (a - h i)

def HasEigenvalues (Λ : Labels N F) (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).1.charpoly.roots = α v

variable (N) in
def IsGood (p : Nat.Primes) : Prop :=
  ∃ (Ω : Lin) (_ : Tensor Ω) (x : Maass.Legs.CoverPoint N Ω), Z.HasLength x.periods (Real.log p) ∧ ∀ u ∈ x.periods, Z.pos u = 0 → u = 1

def IsAdic (ℓ : ℕ) [Fact ℓ.Prime] (α : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (d a : ℕ) : Prop :=
  ∃ (E : Subfield ℂ) (P : HeightOneSpectrum (𝓞 F) → Polynomial E), NumberField E ∧ (∀ᶠ v in cofinite, (P v).map E.subtype = polynomial α a v) ∧
    ∀ μ : E →+* PadicAlgCl ℓ, ∃ r : GaloisGroup F →ₜ* GL (Fin d) (PadicAlgCl ℓ), ∀ᶠ v in cofinite, HasPolynomial r v ((P v).map μ)

end

namespace Covers

structure Setting : Prop where
  world : ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Equipped L
  closure {L : Lin} [World L] [Integers.Large L] (Θ : Integers.Theta L) : ∃ (Z : Flow) (N : Cover Θ Z), IsAbsolute N
  infinite {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) : Equipped L → ∃ ι, IsInfinite M ι
  good {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) : Z.Lie → ∀ᶠ p in cofinite, IsGood M p
  frobenius {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z} (M : Cover Θ Z) (p) : ∃ θ, IsFrobenius M p θ
  labels : Always fun _ N _ => ∀ (F : Type) [Field F] [NumberField F], Nonempty (Labels N F) ∧ ∀ Λ : Labels N F,
    (∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u) ∧ ∀ (d : ℕ) ρ, ∃ α, HasEigenvalues (d := d) Λ ρ α

def Weil : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ α,
  HasWeight (d := d) ι ρ a → HasEigenvalues Λ ρ α → IsWeil α a

def Artin : Prop := Always fun _ N _ => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d : ℕ) ρ α,
  HasEigenvalues (d := d) Λ ρ α → (Set.range ρ).Finite → IsArtin α d

def OnePrime : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a ℓ : ℕ) [Fact ℓ.Prime] α,
  IsWeil α a → IsAdic ℓ α d a → ∃ ρ, HasWeight (d := d) ι ρ a ∧ HasEigenvalues Λ ρ α

end Covers
end FiniteCoverTheory.Statement
