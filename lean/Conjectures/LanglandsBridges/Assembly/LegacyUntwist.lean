import Conjectures.LanglandsBridges.V2LatticeUntwistCusp

namespace LiuGlobalTransfer

/-- Extend the entire character through the discrete degree map. -/
theorem characterByDegrees {A Λ : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup Λ] [IsMulTorsionFree Λ]
    [TopologicalSpace Λ] [DiscreteTopology Λ] (Q Ξ : Subgroup A)
    (hΞ : Ξ ≤ Subgroup.center A) (d : A →* Λ) (hd : Continuous d)
    (hq : Q ≤ d.ker) (hi : Set.InjOn d (Ξ : Set A))
    (χ : ↥(Q ⊔ Ξ) →* ℂˣ) (hχ : ∀ δ : ↥(Q ⊔ Ξ), δ.val ∈ Q → χ δ = 1) :
    ∃ ν : A →* ℂˣ, Continuous ν ∧ (∀ δ : ↥(Q ⊔ Ξ), χ δ = ν δ.val) ∧
      ∀ K : Subgroup A, IsCompact (K : Set A) → ∀ x ∈ K, ν x = 1 := by
  let i : Ξ →* ↥(Q ⊔ Ξ) := Subgroup.inclusion le_sup_right
  obtain ⟨ψ,hψ,compact,_⟩ :=
    Conjectures.LanglandsBridges.V2LatticeUntwistCusp A Λ Unit d Ξ (χ.comp i)
      (fun _ => Q) (fun _ => 0) (fun _ _ => 1) (fun _ _ => 0) hd hi (fun _ => hq)
  have hc : Continuous ψ := continuous_of_discreteTopology
  refine ⟨ψ.comp d, hc.comp hd, ?_, compact⟩
  letI : Ξ.Normal := Subgroup.normal_of_le_center hΞ
  intro δ
  obtain ⟨q,hqQ,z,hz,he⟩ := Subgroup.mem_sup_of_normal_right.mp δ.property
  let q' : ↥(Q ⊔ Ξ) := ⟨q,(show Q ≤ Q ⊔ Ξ from le_sup_left) hqQ⟩
  let z' : Ξ := ⟨z,hz⟩
  have eq : δ = q' * i z' := Subtype.ext he.symm
  have hdz : ψ (d z) = χ (i z') := hψ z'
  have hdq : d q = 1 := hq hqQ
  change χ δ = ψ (d δ.val)
  rw [← he, map_mul d, hdq, one_mul, hdz, eq, map_mul χ, hχ q' hqQ, one_mul]

/-- The modulus condition used by the central quotient reduction. -/
theorem modulusByDegrees {A Λ : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [CommGroup Λ] [IsMulTorsionFree Λ]
    [TopologicalSpace Λ] [DiscreteTopology Λ] (Q Ξ : Subgroup A)
    (hΞ : Ξ ≤ Subgroup.center A) (d : A →* Λ) (hd : Continuous d)
    (hq : Q ≤ d.ker) (hi : Set.InjOn d (Ξ : Set A))
    (χ : ↥(Q ⊔ Ξ) →* ℂˣ) (hχ : ∀ δ : ↥(Q ⊔ Ξ), δ.val ∈ Q → χ δ = 1) :
    ∃ ν : A →* ℂˣ, Continuous ν ∧
      ∀ δ : ↥(Q ⊔ Ξ), ‖(χ δ : ℂ)‖ = ‖(ν δ.val : ℂ)‖ := by
  obtain ⟨ν,cn,ext,_⟩ := characterByDegrees Q Ξ hΞ d hd hq hi χ hχ
  exact ⟨ν,cn,fun δ => by rw [ext δ]⟩

#print axioms characterByDegrees
#print axioms modulusByDegrees
end LiuGlobalTransfer
