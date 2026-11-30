import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Simultaneous separation of the ordinary lines

For DK Proposition 9.3 the desired complex-conjugation fibre is prescribed by a finite
quotient. A finite union of infinite-index stabilizers cannot cover that fibre. CM
lines are already moved throughout the prescribed fibre. -/

namespace ERH.DKRibet

open Matrix
open scoped Pointwise

/-- A fibre of a finite quotient contains an element outside each of a finite list of
infinite-index subgroups. Apply B. H. Neumann's coset-cover lemma to the other fibres
and the bad subgroups, then evaluate the resulting cover at a lift of the prescribed point. -/
theorem exists_in_fiber_avoiding {G Q ι : Type*} [Group G] [Group Q] [Finite Q] [Finite ι]
    (π : G →* Q) (hπ : Function.Surjective π) (q : Q) (H : ι → Subgroup G)
    (hH : ∀ i, ¬(H i).FiniteIndex) : ∃ τ : G, π τ = q ∧ ∀ i, τ ∉ H i := by
  classical
  let I := ι ⊕ {r : Q // r ≠ q}
  let J : I → Subgroup G := Sum.elim H (fun _ ↦ π.ker)
  choose rep hr using hπ
  let a : I → G := Sum.elim (fun _ ↦ 1) (fun r ↦ rep r.val)
  let s := (Set.finite_univ (α := I)).toFinset
  by_contra! covered
  have hall : ⋃ i ∈ s, a i • (J i : Set G) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    by_cases hx : π x = q
    · obtain ⟨i, hi⟩ := covered x hx
      exact ⟨Sum.inl i, by simp [s], by simpa [a,J] using hi⟩
    · refine ⟨Sum.inr ⟨π x,hx⟩, by simp [s], (mem_leftCoset_iff _).2 ?_⟩
      change π ((rep (π x))⁻¹ * x) = 1
      simp [hr]
  have hz := Subgroup.leftCoset_cover_filter_FiniteIndex hall
  have hx : rep q ∈ ⋃ i ∈ s.filter (fun i ↦ (J i).FiniteIndex), a i • (J i : Set G) := hz ▸ Set.mem_univ _
  simp only [Set.mem_iUnion] at hx
  obtain ⟨i,hi,hx⟩ := hx
  cases i with
  | inl i => exact hH i (Finset.mem_filter.1 hi).2
  | inr r =>
    have hh := (mem_leftCoset_iff _).1 hx
    change π ((rep r.val)⁻¹ * rep q) = 1 at hh
    rw [map_mul, map_inv, hr, hr, inv_mul_eq_one] at hh
    exact r.property hh

variable {K G : Type*} [Field K] [Group G]

/-- Stabilizer of a specified line in the two-dimensional representation. The equivalence
on membership makes this definition applicable to arbitrary subspaces as well. -/
def ordinaryLineStabilizer (ρ : G →* GL (Fin 2) K)
    (L : Submodule K (Fin 2 → K)) : Subgroup G where
  carrier := {g | ∀ x, (ρ g).val *ᵥ x ∈ L ↔ x ∈ L}
  one_mem' := by simp
  mul_mem' := by
    intro g h hg hh x
    rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hg, hh]
  inv_mem' := by
    intro g hg x
    have h := hg ((ρ g⁻¹).val *ᵥ x)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
      Units.val_one, Matrix.one_mulVec] at h
    exact h.symm

/-- DK 9.1–9.3, simultaneously for the non-CM and CM representations. The non-CM
input is irreducibility on finite-index subgroups. For the CM forms, the prescribed
complex-conjugation fibre interchanges the two inducing lines. -/
theorem exists_separating_ordinary_element {Q ι : Type*} [Group Q] [Finite Q] [Finite ι]
    (π : G →* Q) (hπ : Function.Surjective π) (q : Q) (ρ : ι → G →* GL (Fin 2) K)
    (L : ι → Submodule K (Fin 2 → K)) (h0 : ∀ i, L i ≠ ⊥) (h1 : ∀ i, L i ≠ ⊤)
    (cm : Set ι) (hcm : ∀ i ∈ cm, ∀ g, π g = q → g ∉ ordinaryLineStabilizer (ρ i) (L i))
    (hirr : ∀ i ∉ cm, ∀ J : Subgroup G, J.FiniteIndex →
      (∀ g ∈ J, ∀ x ∈ L i, ((ρ i) g).val *ᵥ x ∈ L i) → L i = ⊥ ∨ L i = ⊤) :
    ∃ τ : G, π τ = q ∧ ∀ i, τ ∉ ordinaryLineStabilizer (ρ i) (L i) := by
  obtain ⟨τ, ht, havoid⟩ := exists_in_fiber_avoiding π hπ q
    (fun i : {i // i ∉ cm} ↦ ordinaryLineStabilizer (ρ i.val) (L i.val)) (by
      intro i hfin
      exact (hirr i.val i.property _ hfin (fun g hg x hx ↦ (hg x).2 hx)).elim (h0 i) (h1 i))
  refine ⟨τ, ht, fun i ↦ ?_⟩
  by_cases hi : i ∈ cm
  · exact hcm i hi τ ht
  · exact havoid ⟨i, hi⟩

end ERH.DKRibet
