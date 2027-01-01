import OrbitFiber
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A : Type} [Group A] (Γ Ξ K : Subgroup A)

theorem stabilizer_card (L : Subgroup A) (hl : L ≤ K) :
    Nat.card (cellStab Γ Ξ L) * (L.comap (cellStab Γ Ξ K).subtype).index =
      Nat.card (cellStab Γ Ξ K) := by
  let B := cellStab Γ Ξ K
  let M := L.comap B.subtype
  let e : M ≃ cellStab Γ Ξ L := {
    toFun := fun x => ⟨x.val.val,x.val.property.1,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1,hl x.property.2⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← Nat.card_congr e]
  exact M.card_mul_index

variable [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

theorem stabilizer_finite (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (U : BundleLevel A) :
    Finite (cellStab Γ Ξ U.group) := by
  let B := Γ ⊔ Ξ
  have h : ((B : Set A) ∩ (U.group : Set A)).Finite :=
    (U.compact.inter_left Subgroup.isClosed_of_discreteTopology).finite
      ((isDiscrete_iff_discreteTopology.mpr hd).mono Set.inter_subset_left)
  exact Set.finite_coe_iff.mpr h

theorem orbit_finite (hd : DiscreteTopology ↥(Γ ⊔ Ξ)) (U : BundleLevel A) (g : A) :
    Finite (orbitFiber Γ Ξ U.group g) := by
  let := stabilizer_finite Γ Ξ hd U
  rcases isEmpty_or_nonempty (orbitFiber Γ Ξ U.group g) with h | ha
  · infer_instance
  · obtain ⟨a⟩ := ha
    exact Finite.of_equiv _ (fiberEquiv Γ Ξ U.group g a)
