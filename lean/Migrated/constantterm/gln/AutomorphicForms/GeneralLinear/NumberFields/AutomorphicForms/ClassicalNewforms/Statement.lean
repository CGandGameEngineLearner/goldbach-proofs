-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.FiniteCovers.Statement.ClassicalModularForms

open NumberField Filter Complex CongruenceSubgroup Polynomial
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassForm IsIrreducible)
open scoped MatrixGroups ComplexConjugate Real Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms

inductive ArchimedeanType | hol (w : ℕ) | maass (t : ℝ)
def ArchimedeanType.shifts (e m : ℕ) : ArchimedeanType → Multiset ℂ
  | .hol w => ((Multiset.range ((m + 1) / 2)).bind fun j : ℕ => {((m : ℂ) - 2 * j) * w / 2, ((m : ℂ) - 2 * j) * w / 2 + 1}) + if 2 ∣ m then {((m / 2 % 2 : ℕ) : ℂ)} else 0
  | .maass t => (Multiset.range (m + 1)).map fun j : ℕ => ((e * m % 2 : ℕ) : ℂ) + ((m : ℂ) - 2 * j) * t * I

variable (κ : ArchimedeanType) {N : ℕ} (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (b : ℕ → ℂ)
def roots (p : ℕ) : Multiset ℂ := (X ^ 2 - C (b p) * X + C (χ p)).roots.filter (· ≠ 0)
section
variable {E : Type} [Field E] [NumberField E] {d : ℕ} (r : Gal(E/ℚ) →* GL (Fin d) ℂ) (P : Ideal (𝓞 E))
def lower (i : ℕ) : Subgroup Gal(E/ℚ) := (P ^ (i + 1)).inertia Gal(E/ℚ)
end
def sym (m : ℕ) (β : Multiset ℂ) : Multiset ℂ := (Finset.univ : Finset (Sym β.ToType m)).val.map fun s => (s.1.map (·.1)).prod
end GeneralLinearForms.ClassicalNewforms
