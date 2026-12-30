import InnerUniform
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem distinct_reps (K L : BundleLevel A) :
    ∃ (d : ℕ) (t : Fin d → A), (∀ i, t i ∈ K.group) ∧ (∀ i j, (t i)⁻¹ * t j ∈ L.group → i = j) ∧
      (∀ u ∈ K.group, ∃ i, (t i)⁻¹ * u ∈ L.group) ∧
      ∀ u ∈ K.group, ∃ p : Equiv.Perm (Fin d), ∀ i, (t (p i))⁻¹ * (u * t i) ∈ L.group := by
  let H := L.group.comap K.group.subtype
  let : CompactSpace K.group := isCompact_iff_compactSpace.mp K.compact
  let : Finite (K.group ⧸ H) := H.quotient_finite_of_isOpen (L.op.preimage continuous_subtype_val)
  let e := (Finite.equivFin (K.group ⧸ H)).symm
  let t (i : Fin (Nat.card (K.group ⧸ H))) : K.group := (e i).out
  have ht (i) : (↑(t i) : K.group ⧸ H) = e i := QuotientGroup.out_eq' _
  refine ⟨_,fun i => (t i).val,fun i => (t i).property,?_,?_,?_⟩
  · intro i j h
    apply e.injective
    rw [← ht,← ht j]
    exact QuotientGroup.eq.mpr h
  · intro u hu
    obtain ⟨i,hi⟩ := e.surjective (↑(⟨u,hu⟩ : K.group) : K.group ⧸ H)
    have h := QuotientGroup.eq.mp ((ht i).trans hi)
    exact ⟨i,h⟩
  · intro u hu
    let a : K.group := ⟨u,hu⟩
    let p := e.trans ((MulAction.toPerm a).trans e.symm)
    refine ⟨p,fun i => ?_⟩
    change (t (p i))⁻¹ * (a * t i) ∈ H
    apply QuotientGroup.eq.mp
    rw [ht]
    change e (e.symm (a • e i)) = a • (↑(t i) : K.group ⧸ H)
    rw [ht,Equiv.apply_symm_apply]
