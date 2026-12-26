import Conjectures.Goldbach.Ogp06SquareMobius.Cusp
import Conjectures.Goldbach.Ogp06SquareMobius.Spec.Satake

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Ramanujan.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-! The prime-power estimate for every form from the task, away from a finite set of primes. -/
noncomputable section
namespace OGP.Form
open Spec UpperHalfPlane RamanujanPeterssonNebentypus
variable {N k p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  (f : Form N k χ a)

theorem nonzero {N : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (g : NebentypusCuspForm N k χ) (e : coeffχ g 1 = 1) : g.toCuspForm ≠ 0 := by
  intro h
  change (qExpansion 1 g.toCuspForm).coeff 1 = 1 at e
  rw [h] at e
  change (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 = 1 at e
  simp [qExpansion_zero] at e

include f in
theorem raise (l : k = w+2) (hp : p.Prime) (t : 5*N < p) :
    ∃ (ψ : DirichletCharacter ℂ (5*N)) (g : NebentypusCuspForm (5*N) (w+2) ψ),
      g.toCuspForm ≠ 0 ∧ IsHeckeEigenformAtχ g p (a p) ∧ ψ p = χ p := by
  have c : p.Coprime (5*N) := hp.coprime_iff_not_dvd.mpr (fun h =>
    t.not_ge (Nat.le_of_dvd (by have := f.level;omega) h))
  haveI : NeZero (5*N) := ⟨by have := f.level;omega⟩
  have m : N ∣ 5*N := dvd_mul_left _ _
  have u : (w:ℤ)+2 = (k:ℤ) := by omega
  rw [u]
  refine ⟨DirichletCharacter.changeLevel m χ,restrictNebentypusCuspForm m f.neb,?_,
    isHeckeEigenformAtχ_restrict m f.neb p (a p) c (f.eigen hp),?_⟩
  · apply nonzero
    rw [coeffχ_restrictNebentypusCuspForm,f.coeff,f.one]
  have b := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ m
    (Nat.isCoprime_iff_coprime.mpr c)
  exact_mod_cast b

include f in
theorem ramanujan : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime →
    ∀ n : ℕ, wt k a (p^n) ≤ (n+1:ℝ)^2 := by
  let w := k-2
  have l : k = w+2 := (Nat.sub_add_cancel f.weight).symm
  obtain ⟨Z,j,g⟩ := Geo.labelled_exists f.level
  refine ⟨max (5*N+1) (Z.threshold w),?_⟩
  intro p e hp
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,d⟩ := max_le_iff.mp e
  obtain ⟨ψ,G,n,h,v⟩ := f.raise l hp t
  obtain ⟨A,x,y,b,a₁,a₂,e₁,e₂⟩ := distinguished f.level t G n (a p) h
  rw [v] at e₁ e₂
  exact f.bound_roots g l d t b a₁ a₂ e₁ e₂
end OGP.Form
