import Conjectures.LanglandsBridges.Assembly.Line.Classification

namespace LiuLine
noncomputable section
open Conjectures.LanglandsBridges
open scoped Classical Topology

section
variable {I : Type} (M : I → Type) [∀ i, CommGroup (M i)] [∀ i, TopologicalSpace (M i)]
  [∀ i, IsTopologicalGroup (M i)] (O : ∀ i, Subgroup (M i))
  (v : ∀ i, M i →* Multiplicative ℤ)

theorem character_data (P : Subgroup (Idel M O)) (χ : Idel M O →* ℂˣ)
    (hK : ∀ i, IsOpen (O i : Set (M i)) ∧ (v i).ker = O i)
    (hu : ∀ i, ∃ g, (v i g).toAdd = 1)
    (hp : ∀ x ∈ P, χ x = 1)
    (ht : ∀ x : Idel M O, (∀ i, x i ∈ O i) → χ x = 1) :
    ∃ α : I → ℂˣ, (∀ z ∈ P, (∏ᶠ i, α i ^ (v i (z i)).toAdd) = 1) ∧
      ∀ i g, χ (RestrictedProduct.mulSingle O i g) = α i ^ (v i g).toAdd := by
  choose t h using hu
  let α := fun i => χ (RestrictedProduct.mulSingle O i (t i))
  have hc : IsLocallyConstant χ := by
    have : Fact (∀ i, IsOpen (O i : Set (M i))) := ⟨fun i => (hK i).1⟩
    rw [IsLocallyConstant.iff_exists_open]
    intro g
    have hS : IsOpen {x : Idel M O | ∀ i, x i ∈ O i} :=
      RestrictedProduct.isOpen_forall_mem fun i => (hK i).1
    refine ⟨_, hS.preimage (show Continuous (fun x : Idel M O => g⁻¹ * x) from
      continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
    · change ∀ i, (g⁻¹ * g) i ∈ O i
      rw [inv_mul_cancel]
      exact fun i => (O i).one_mem
    · have hh := ht (g⁻¹ * y) hy
      rw [map_mul, map_inv] at hh
      exact (inv_mul_eq_one.mp hh).symm
  have hv (i) (g) : χ (RestrictedProduct.mulSingle O i g) = α i ^ (v i g).toAdd := by
    let n := (v i g).toAdd
    have hh : g / t i ^ n ∈ O i := by
      rw [← (hK i).2, MonoidHom.mem_ker, map_div, map_zpow]
      change Multiplicative.toAdd ((v i g) / (v i (t i)) ^ n) = (0 : ℤ)
      rw [toAdd_div, toAdd_zpow, h]
      simp [n]
    have he : χ (RestrictedProduct.mulSingle O i (g / t i ^ n)) = 1 := by
      apply ht
      intro j
      by_cases hj : j = i
      · subst j
        rw [RestrictedProduct.mulSingle_eq_same]
        exact hh
      · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
        exact (O j).one_mem
    rw [RestrictedProduct.mulSingle_div, RestrictedProduct.mulSingle_zpow, map_div, map_zpow,
      div_eq_one] at he
    exact he
  refine ⟨α,?_,hv⟩
  have hprod := (ReciprocityRayIdeleObstruction I M O O v Set.univ α P
    (by simp) (fun i => (hK i).2) (fun i => ⟨(hK i).1,(hK i).1⟩) (by simp)).mpr
      ⟨χ,hc,hp,ht,fun i _ => hv i⟩
  intro z hz
  simpa only [Set.mem_univ, ite_true] using
    hprod z hz (fun i hi => (hi (Set.mem_univ i)).elim)

end

variable (k : Type) [Field k] [Fintype k]
local instance (priority := 2000) : DecidableEq (Place k) := Classical.typeDecidableEq _

set_option maxHeartbeats 1200000 in
theorem unramified_character_degree (χ : Ideles k →* ℂˣ)
    (hp : ∀ y, χ (diagonal k y) = 1)
    (ht : ∀ x : Ideles k, (∀ i, x i ∈ K k i) → χ x = 1) :
    ∃! a : ℂˣ, ∀ i g, χ (RestrictedProduct.mulSingle (K k) i g) =
      (a ^ deg k i) ^ (order k i g).toAdd := by
  obtain ⟨α,hP,hχ⟩ := character_data (L k) (K k) (order k) (diagonal k).range χ
    (fun i => ⟨K_open k i,rfl⟩) (exists_uniformizer k) (by rintro z ⟨y,rfl⟩;exact hp y) ht
  have hh := (principal_iff_degree k α).mp (fun x => hP _ ⟨x,rfl⟩)
  refine ⟨α none,fun i g => ?_,?_⟩
  · exact (hχ i g).trans (congrArg (fun a : ℂˣ => a ^ (order k i g).toAdd) (hh i))
  · intro a ha
    obtain ⟨u,hu⟩ := exists_uniformizer k none
    have h := (ha none u).symm.trans (hχ none u)
    rw [hu,zpow_one,zpow_one] at h
    simpa [deg, Option.elim] using h

#print axioms unramified_character_degree

end
end LiuLine
