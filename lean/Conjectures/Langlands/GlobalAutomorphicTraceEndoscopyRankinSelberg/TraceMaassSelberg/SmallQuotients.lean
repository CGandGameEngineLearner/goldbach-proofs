
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TraceMaassSelberg.Characters


namespace LanglandsAutomorphic.TraceMaassSelberg.Examples
open DihedralGroup

def two : AbelianList Triangle where
  elts := {r 0, sr 0}
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  ab := by decide +kernel

def three : AbelianList Triangle where
  elts := {r 0, r 1, r 2}
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  ab := by decide +kernel

def mirror : AbelianList Square where
  elts := {r 0, sr 0}
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  ab := by decide +kernel

def klein : AbelianList Square where
  elts := {r 0, r 2, sr 0, sr 2}
  one := by decide +kernel
  mul := by decide +kernel
  inv := by decide +kernel
  ab := by decide +kernel

theorem mirror_not_normal : ¬ mirror.lattice.Normal := by
  intro h
  exact (show r 1 * sr 0 * (r 1)⁻¹ ∉ mirror.elts by decide +kernel)
    (h.conj_mem _ (show sr 0 ∈ mirror.elts by decide +kernel) _)

/-- Tables of volumes and all orbital integrals on point masses.
The last two columns in the C₃ table agree even though the Γ-classes differ. -/
theorem triangle_orbits :
    two.size (r 0) = 3 ∧ two.size (sr 0) = 1 ∧
    three.size (r 0) = 2 ∧ three.size (r 1) = 1 ∧ three.size (r 2) = 1 ∧
    ∀ y : Triangle,
      orbitEntry (r 0) y = (if y = r 0 then 1 else 0) ∧
      orbitEntry (sr 0) y = (if sign y = -1 then 1 else 0) ∧
      orbitEntry (r 1) y = (if y = r 1 ∨ y = r 2 then 1 else 0) ∧
      orbitEntry (r 2) y = orbitEntry (r 1) y := by decide +kernel

theorem square_orbits :
    mirror.size (r 0) = 4 ∧ mirror.size (sr 0) = 2 ∧
    klein.size (r 0) = 2 ∧ klein.size (r 2) = 2 ∧
    klein.size (sr 0) = 1 ∧ klein.size (sr 2) = 1 ∧
    ∀ y : Square,
      orbitEntry (r 0) y = (if y = r 0 then 1 else 0) ∧
      orbitEntry (r 2) y = (if y = r 2 then 1 else 0) ∧
      orbitEntry (sr 0) y = (if y = sr 0 ∨ y = sr 2 then 1 else 0) ∧
      orbitEntry (sr 2) y = orbitEntry (sr 0) y := by decide +kernel

open scoped Classical
set_option maxHeartbeats 2000000 in
theorem s3_c2 :
    TableCorrect two triRows ![1,0,1] := by
  apply certify_table _ _ _ triModels <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem s3_c3 :
    TableCorrect three triRows ![1,1,0] := by
  apply certify_table _ _ _ triModels <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem d4_mirror :
    TableCorrect mirror sqRows ![1,0,1,0,1] := by
  apply certify_table _ _ _ sqModels <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem d4_klein :
    TableCorrect klein sqRows ![1,0,1,0,0] := by
  apply certify_table _ _ _ sqModels <;> decide +kernel

set_option maxHeartbeats 2000000 in
/-- Reduction modulo four in the infinite dihedral group. -/
def reduce4 : DihedralGroup 0 →* Square where
  toFun
    | r i => r (ZMod.castHom (dvd_zero 4) (ZMod 4) i)
    | sr i => sr (ZMod.castHom (dvd_zero 4) (ZMod 4) i)
  map_one' := by simp only [one_def, map_zero]
  map_mul' := by rintro (x|x) (y|y) <;> simp

set_option maxHeartbeats 2000000 in
theorem onto4 : Function.Surjective reduce4 := by
  rintro (i|i) <;> obtain ⟨j,rfl⟩ := ZMod.castHom_surjective (dvd_zero 4) i
  · exact ⟨r j,rfl⟩
  · exact ⟨sr j,rfl⟩

set_option maxHeartbeats 2000000 in
noncomputable def latticeQuotient : (DihedralGroup 0 ⧸ reduce4.ker) ≃* Square :=
  QuotientGroup.quotientKerEquivOfSurjective reduce4 onto4

set_option maxHeartbeats 2000000 in
theorem cocompact : reduce4.ker.FiniteIndex := by
  have := Finite.of_injective _ latticeQuotient.injective
  exact Subgroup.finiteIndex_of_finite_quotient

set_option maxHeartbeats 2000000 in
theorem central_and_noncentral :
    (∀ g : Square, g * r 2 = r 2 * g) ∧ (r 1 : Square) * sr 0 ≠ sr 0 * r 1 ∧
    klein.geo (r 2) = 2 ∧ klein.geo (sr 0) = 2 ∧ klein.geo (sr 1) = 0 := by
  decide +kernel

end LanglandsAutomorphic.TraceMaassSelberg.Examples
