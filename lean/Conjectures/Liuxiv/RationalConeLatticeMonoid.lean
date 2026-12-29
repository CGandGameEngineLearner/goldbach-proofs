import Mathlib.Algebra.Order.Pi
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.WellQuasiOrder

/-!
# Lattice Gordan's Lemma for Rational Polyhedral Cones

This module formalizes the lattice version of Gordan's lemma used in Section 3 (Theorem 3.1,
p. 11) of Jihao Liu, *Global Langlands functoriality over function fields* (liuxiv `2612.0205v1`):

1. For finite index types `ι` and `κ` and an integer matrix `A : Matrix κ ι ℤ`, the set of
   lattice points `{x : ι → ℤ | ∀ j, 0 ≤ A.mulVec x j}` forms a finitely generated additive
   submonoid `coneMonoid A` of `ι → ℤ` (`coneMonoid_fg`). No pointedness, full-rank, or
   nonemptiness assumptions are required.
2. For an arbitrary finite-rank free `ℤ`-module `Λ` and a finite family of integer linear forms
   `ℓ : κ → Λ →ₗ[ℤ] ℤ`, the set `{v : Λ | ∀ j, 0 ≤ ℓ j v}` forms a finitely generated additive
   submonoid `latticeMonoid Λ ℓ` of `Λ` (`latticeMonoid_fg`).
3. Non-triviality checks `coneMonoid_of_isEmpty` and `coneMonoid_one_fin_two` verify both the
   empty-constraint (full lattice, containing lines) and standard positive-orthant cases.
-/

namespace Liuxiv.RationalConeLatticeMonoid

section CoordinateLattice

variable {ι κ : Type*} [Fintype ι]

/-- The additive submonoid of lattice points `x : ι → ℤ` satisfying `0 ≤ A.mulVec x j`
for every constraint index `j : κ`. -/
def coneMonoid (A : Matrix κ ι ℤ) : AddSubmonoid (ι → ℤ) where
  carrier := {x | ∀ j, 0 ≤ A.mulVec x j}
  zero_mem' := by
    intro j
    simp [Matrix.mulVec]
  add_mem' := by
    intro x y hx hy j
    rw [Matrix.mulVec_add, Pi.add_apply]
    exact add_nonneg (hx j) (hy j)

/-- Definitional membership characterization for `coneMonoid`. -/
@[simp]
theorem mem_coneMonoid (A : Matrix κ ι ℤ) (x : ι → ℤ) :
    x ∈ coneMonoid A ↔ ∀ j, 0 ≤ A.mulVec x j :=
  Iff.rfl

private lemma int_toNat_sub_neg_toNat (a : ℤ) :
    (a.toNat : ℤ) - ((-a).toNat : ℤ) = a := by
  omega

/-- Auxiliary left-hand side `ℕ`-linear map for decomposing `A * (x⁺ - x⁻) = s`
into an equation `coneLhs A u = coneRhs A u` over `ℕ`. -/
private def coneLhs (A : Matrix κ ι ℤ) : ((ι ⊕ ι) ⊕ κ → ℕ) →+ (κ → ℕ) where
  toFun u j :=
    ∑ i : ι, ((A j i).toNat * u (.inl (.inl i)) + (-A j i).toNat * u (.inl (.inr i)))
  map_zero' := by
    funext j
    simp
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- Auxiliary right-hand side `ℕ`-linear map incorporating the slack variable `s : κ → ℕ`. -/
private def coneRhs (A : Matrix κ ι ℤ) : ((ι ⊕ ι) ⊕ κ → ℕ) →+ (κ → ℕ) where
  toFun u j :=
    (∑ i : ι, ((-A j i).toNat * u (.inl (.inl i)) + (A j i).toNat * u (.inl (.inr i)))) +
      u (.inr j)
  map_zero' := by
    funext j
    simp
  map_add' u v := by
    funext j
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring

/-- Projection `(x⁺, x⁻, s) ↦ x⁺ - x⁻` from the lifted nonnegative variables to `ι → ℤ`. -/
private def signedProj : ((ι ⊕ ι) ⊕ κ → ℕ) →+ (ι → ℤ) where
  toFun u i := (u (.inl (.inl i)) : ℤ) - (u (.inl (.inr i)) : ℤ)
  map_zero' := by
    funext i
    simp
  map_add' u v := by
    funext i
    simp only [Pi.add_apply, Nat.cast_add]
    ring

private lemma coneLhs_sub_coneRhs_int (A : Matrix κ ι ℤ) (u : (ι ⊕ ι) ⊕ κ → ℕ) (j : κ) :
    (coneLhs A u j : ℤ) - (coneRhs A u j : ℤ) =
      A.mulVec (signedProj u) j - (u (.inr j) : ℤ) := by
  simp only [coneLhs, coneRhs, signedProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Matrix.mulVec, dotProduct, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  have hsum :
      (∑ i : ι, (((A j i).toNat : ℤ) * (u (.inl (.inl i)) : ℤ) +
        ((-A j i).toNat : ℤ) * (u (.inl (.inr i)) : ℤ))) -
      (∑ i : ι, (((-A j i).toNat : ℤ) * (u (.inl (.inl i)) : ℤ) +
        ((A j i).toNat : ℤ) * (u (.inl (.inr i)) : ℤ))) =
      ∑ i : ι, A j i * ((u (.inl (.inl i)) : ℤ) - (u (.inl (.inr i)) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    have hA := int_toNat_sub_neg_toNat (A j i)
    calc
      (((A j i).toNat : ℤ) * (u (.inl (.inl i)) : ℤ) +
          ((-A j i).toNat : ℤ) * (u (.inl (.inr i)) : ℤ)) -
          (((-A j i).toNat : ℤ) * (u (.inl (.inl i)) : ℤ) +
            ((A j i).toNat : ℤ) * (u (.inl (.inr i)) : ℤ))
          = (((A j i).toNat : ℤ) - ((-A j i).toNat : ℤ)) *
              ((u (.inl (.inl i)) : ℤ) - (u (.inl (.inr i)) : ℤ)) := by ring
      _ = A j i * ((u (.inl (.inl i)) : ℤ) - (u (.inl (.inr i)) : ℤ)) := by rw [hA]
  rw [← sub_sub, hsum]

private lemma map_eqLocusM_eq_coneMonoid (A : Matrix κ ι ℤ) :
    ((coneLhs A).eqLocusM (coneRhs A)).map signedProj = coneMonoid A := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [mem_coneMonoid]
    intro j
    have hjeq : coneLhs A u j = coneRhs A u j := congrFun hu j
    have hdiff := coneLhs_sub_coneRhs_int A u j
    have hcast : (coneLhs A u j : ℤ) = (coneRhs A u j : ℤ) := by exact_mod_cast hjeq
    have hmul : A.mulVec (signedProj u) j = (u (.inr j) : ℤ) := by omega
    rw [hmul]
    exact Int.natCast_nonneg _
  · intro hx
    rw [mem_coneMonoid] at hx
    let u : (ι ⊕ ι) ⊕ κ → ℕ
      | .inl (.inl i) => (x i).toNat
      | .inl (.inr i) => (-x i).toNat
      | .inr j => (A.mulVec x j).toNat
    refine ⟨u, ?_, ?_⟩
    · funext j
      have hproj : signedProj u = x := by
        funext i
        exact int_toNat_sub_neg_toNat (x i)
      have hdiff := coneLhs_sub_coneRhs_int A u j
      rw [hproj] at hdiff
      have hslack : (u (.inr j) : ℤ) = A.mulVec x j := Int.toNat_of_nonneg (hx j)
      have hcast : (coneLhs A u j : ℤ) = (coneRhs A u j : ℤ) := by omega
      exact Nat.cast_injective hcast
    · funext i
      exact int_toNat_sub_neg_toNat (x i)

/-- **Gordan's lemma for integer coordinate lattices**: for any integer matrix `A : Matrix κ ι ℤ`,
the additive submonoid `{x : ι → ℤ | ∀ j, 0 ≤ A.mulVec x j}` is finitely generated. -/
theorem coneMonoid_fg [Fintype κ] (A : Matrix κ ι ℤ) : (coneMonoid A).FG := by
  rw [← map_eqLocusM_eq_coneMonoid A]
  exact (AddSubmonoid.fg_eqLocusM (coneLhs A) (coneRhs A)).map signedProj

end CoordinateLattice

section FreeModuleLattice

variable {κ : Type*}

/-- The additive submonoid of a finite-rank free `ℤ`-module `Λ` cut out by a family of
integer linear inequalities `0 ≤ ℓ j v`. -/
def latticeMonoid (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (ℓ : κ → Λ →ₗ[ℤ] ℤ) : AddSubmonoid Λ where
  carrier := {v | ∀ j, 0 ≤ ℓ j v}
  zero_mem' := by
    intro j
    simp
  add_mem' := by
    intro v w hv hw j
    rw [map_add]
    exact add_nonneg (hv j) (hw j)

/-- Definitional membership characterization for `latticeMonoid`. -/
@[simp]
theorem mem_latticeMonoid (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (ℓ : κ → Λ →ₗ[ℤ] ℤ) (v : Λ) :
    v ∈ latticeMonoid Λ ℓ ↔ ∀ j, 0 ≤ ℓ j v :=
  Iff.rfl

/-- **Gordan's lemma for finite-rank free `ℤ`-modules**: for any finite family of linear forms
`ℓ : κ → Λ →ₗ[ℤ] ℤ`, the additive submonoid `{v : Λ | ∀ j, 0 ≤ ℓ j v}` is finitely generated. -/
theorem latticeMonoid_fg [Fintype κ]
    (Λ : Type*) [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (ℓ : κ → Λ →ₗ[ℤ] ℤ) : (latticeMonoid Λ ℓ).FG := by
  let b := Module.Free.chooseBasis ℤ Λ
  let e : Λ ≃ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ Λ → ℤ) := b.equivFun
  let A : Matrix κ (Module.Free.ChooseBasisIndex ℤ Λ) ℤ := fun j i => ℓ j (b i)
  have hmul : ∀ (v : Λ) (j : κ), A.mulVec (e v) j = ℓ j v := by
    intro v j
    calc
      A.mulVec (e v) j
          = ∑ i, ℓ j (b i) * b.repr v i := by
              simp [A, e, Matrix.mulVec, dotProduct, Module.Basis.equivFun_apply]
      _ = ∑ i, b.repr v i • ℓ j (b i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [smul_eq_mul, mul_comm]
      _ = ℓ j (∑ i, b.repr v i • b i) := by
            rw [map_sum]
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [map_smul]
      _ = ℓ j v := by
            rw [b.sum_repr v]
  have hmap : (coneMonoid A).map e.symm.toAddMonoidHom = latticeMonoid Λ ℓ := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_latticeMonoid]
      intro j
      rw [SetLike.mem_coe, mem_coneMonoid] at hx
      change 0 ≤ ℓ j (e.symm x)
      rw [← hmul (e.symm x) j, e.apply_symm_apply]
      exact hx j
    · intro hv
      rw [mem_latticeMonoid] at hv
      refine ⟨e v, ?_, e.symm_apply_apply v⟩
      rw [SetLike.mem_coe, mem_coneMonoid]
      intro j
      rw [hmul v j]
      exact hv j
  rw [← hmap]
  exact (coneMonoid_fg A).map e.symm.toAddMonoidHom

end FreeModuleLattice

section SanityChecks

/-- With no inequalities (`κ = Fin 0`), the cone monoid is the entire lattice `ι → ℤ`
(confirming that non-pointed cones / linear subspaces are allowed). -/
theorem coneMonoid_of_isEmpty {ι : Type*} [Fintype ι] (A : Matrix (Fin 0) ι ℤ) :
    coneMonoid A = ⊤ := by
  ext x
  simp [mem_coneMonoid]

/-- For the `2 × 2` identity matrix, `coneMonoid 1` is generated by the two standard
basis vectors `e₀ = Pi.single 0 1` and `e₁ = Pi.single 1 1`. -/
theorem coneMonoid_one_fin_two :
    coneMonoid (1 : Matrix (Fin 2) (Fin 2) ℤ) =
      AddSubmonoid.closure {Pi.single 0 1, Pi.single 1 1} := by
  apply le_antisymm
  · intro x hx
    rw [mem_coneMonoid] at hx
    have hx0 : 0 ≤ x 0 := by simpa [Matrix.one_mulVec] using hx 0
    have hx1 : 0 ≤ x 1 := by simpa [Matrix.one_mulVec] using hx 1
    have hdecomp :
        x = (x 0).toNat • (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) +
          (x 1).toNat • (Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) := by
      funext j
      fin_cases j <;> simp <;> omega
    rw [hdecomp]
    have h0 : (Pi.single 0 (1 : ℤ) : Fin 2 → ℤ) ∈
        AddSubmonoid.closure ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℤ)) :=
      AddSubmonoid.subset_closure (by simp)
    have h1 : (Pi.single 1 (1 : ℤ) : Fin 2 → ℤ) ∈
        AddSubmonoid.closure ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 2 → ℤ)) :=
      AddSubmonoid.subset_closure (by simp)
    exact add_mem (nsmul_mem h0 _) (nsmul_mem h1 _)
  · rw [AddSubmonoid.closure_le]
    intro x hx
    rw [SetLike.mem_coe, mem_coneMonoid]
    rcases hx with rfl | rfl <;> intro j <;> fin_cases j <;> simp

end SanityChecks

end Liuxiv.RationalConeLatticeMonoid
