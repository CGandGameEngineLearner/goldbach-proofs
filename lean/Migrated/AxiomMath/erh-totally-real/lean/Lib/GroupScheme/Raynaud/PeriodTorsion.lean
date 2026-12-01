import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # The prime torsion of a fractional-ideal period lattice

The I-division classes of a rank-one CM period lattice L form (L/I)/L.
Fractional-ideal cancellation compares this quotient with the residue ring
even when the lattice or the prime is nonprincipal.
-/

noncomputable section

namespace New.Raynaud

open scoped nonZeroDivisors
open FractionalIdeal Submodule

variable {O E V W : Type*} [CommRing O] [IsDedekindDomain O]
  [Field E] [Algebra O E] [IsFractionRing O E]
  [AddCommGroup V] [Module E V] [Module O V] [IsScalarTower O E V]
  [AddCommGroup W] [Module O W]

/-- Multiplication by any nonzero element of I takes an I-torsion lift into
the CM period line. Dividing inside the vector space places the original
lift in that same line. -/
theorem period_torsion_le_range (I : Ideal O) (hI : I ≠ ⊥)
    (v : E →ₗ[E] V) (exp : V →ₗ[O] W) (onto : Function.Surjective exp)
    (line : LinearMap.ker exp ≤ (v.restrictScalars O).range) :
    torsionBySet O W I ≤ (exp.comp (v.restrictScalars O)).range := by
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hne := (IsFractionRing.injective O E).ne hn
  intro x hx
  obtain ⟨z, rfl⟩ := onto x
  have killed := (mem_torsionBySet_iff _ _).mp hx ⟨a, ha⟩
  obtain ⟨c, hc⟩ := line (show a • z ∈ LinearMap.ker exp by simpa using killed)
  refine ⟨(algebraMap O E a)⁻¹ • c, congrArg exp ?_⟩
  change v ((algebraMap O E a)⁻¹ • c) = z
  rw [map_smul, show v c = a • z from hc, ← IsScalarTower.algebraMap_smul E a,
    inv_smul_smul₀ (by simpa using hne)]

/-- The I-torsion, read through the periods of the given map, is a free
rank-one module over O/I. The equivalence is stated O-linearly. -/
def periodTorsionEquiv (I : Ideal O) (hI : I ≠ ⊥)
    (L : FractionalIdeal O⁰ E) (hL : L ≠ 0)
    (p : E →ₗ[O] W) (periods : LinearMap.ker p = L.coeToSubmodule)
    (cover : torsionBySet O W I ≤ p.range) :
    torsionBySet O W I ≃ₗ[O] O ⧸ I := by
  let J : FractionalIdeal O⁰ E := I
  have hJ : J ≠ 0 := coeIdeal_ne_zero.mpr hI
  let D := L / J
  have divides (y : E) : p y ∈ torsionBySet O W I ↔ y ∈ D := by
    rw [mem_torsionBySet_iff, mem_div_iff_of_ne_zero hJ]
    constructor
    · intro hy a ha
      obtain ⟨b, hb, rfl⟩ := (mem_coeIdeal O⁰).mp ha
      change y * (algebraMap O E) b ∈ L.coeToSubmodule
      rw [← periods, LinearMap.mem_ker, mul_comm, ← Algebra.smul_def, map_smul]
      exact hy ⟨b, hb⟩
    · intro hy b
      have hz := hy (algebraMap O E (b : O)) (mem_coeIdeal_of_mem O⁰ b.property)
      change y * (algebraMap O E) (b : O) ∈ L.coeToSubmodule at hz
      simpa [← periods, LinearMap.mem_ker, mul_comm y, ← Algebra.smul_def] using hz
  let read : D →ₗ[O] torsionBySet O W I :=
    (p.comp D.coeToSubmodule.subtype).codRestrict _ fun y ↦ (divides y.val).mpr y.property
  have onto : Function.Surjective read := fun x ↦ by
    obtain ⟨y, hy⟩ := cover x.property
    exact ⟨⟨y, (divides y).mp (hy ▸ x.property)⟩, Subtype.ext hy⟩
  have ker : read.ker = L.coeToSubmodule.comap D.coeToSubmodule.subtype := by
    ext y
    change (read y = 0) ↔ y.val ∈ L.coeToSubmodule
    rw [← Subtype.coe_inj, ← periods]
    rfl
  have inc : L ≤ D := fun x hx ↦ (divides x).mp (by
    change x ∈ L.coeToSubmodule at hx
    rw [← periods, LinearMap.mem_ker] at hx
    simp [hx])
  let oneL : FractionalIdeal O⁰ E := 1
  let ofOrder : O →ₗ[O] oneL :=
    (Algebra.linearMap O E).codRestrict _ fun x ↦ (mem_one_iff O⁰).mpr ⟨x, rfl⟩
  let surj : Function.Surjective ofOrder := fun x ↦ by
    obtain ⟨a, ha⟩ := (mem_one_iff O⁰).mp x.property
    exact ⟨a, Subtype.ext ha⟩
  let red := (J.coeToSubmodule.comap oneL.coeToSubmodule.subtype).mkQ.comp ofOrder
  have kr : red.ker = I := by
    ext a
    change (Submodule.Quotient.mk (ofOrder a) = 0) ↔ a ∈ I
    rw [Submodule.Quotient.mk_eq_zero]
    change algebraMap O E a ∈ J ↔ a ∈ I
    exact ⟨fun ha ↦ by
      obtain ⟨b, hb, he⟩ := (mem_coeIdeal O⁰).mp ha
      exact (IsFractionRing.injective O E he) ▸ hb, mem_coeIdeal_of_mem O⁰⟩
  exact (read.quotKerEquivOfSurjective onto).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ ker ≪≫ₗ
    quotientEquiv D L oneL J (by simp [D, oneL, hJ]) inc coeIdeal_le_one hJ (div_ne_zero hL hJ) ≪≫ₗ
    (red.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp surj)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ kr

end New.Raynaud
