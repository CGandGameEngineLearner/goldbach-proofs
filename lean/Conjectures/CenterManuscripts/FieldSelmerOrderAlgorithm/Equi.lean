import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Place

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open scoped NNReal Pointwise
namespace Places
variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H J : IntermediateField K (L K)} [NumberField M] [NumberField H] [NumberField J]
  [Normal K H] [Normal K J] {m q D : ℕ} {β : H}
variable {v : Place K}

open Geo
variable {F : Type} [Field F] [NumberField F] [Algebra K F]

lemma stable_partition (K : Type) [Field K] [NumberField K] [Algebra K F]
    (x : Vec F) (hx : x ≠ 0) :
    ∃ c : Vec F, (∀ i j, IsIntegral ℤ (c i * x j)) ∧ ∑ i, c i * x i = 1 ∧
    ∀ (σ τ : GalH K F), σ ∘ x = τ ∘ x → ∀ i, σ (c i) = τ (c i) := by
  let U := IntermediateField.adjoin K (Set.range x)
  haveI : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  haveI : NumberField U := NumberField.of_module_finite K U
  let y : Vec U := fun i => ⟨x i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have hy : y ≠ 0 := fun e => hx (funext fun i => congrArg U.val (congrFun e i))
  obtain ⟨c,hc,he⟩ := partition y hy
  refine ⟨U.val ∘ c,fun i j => ?_,?_,fun σ τ h i => ?_⟩
  · have hi := IsIntegral.map_of_comp_eq (RingHom.id ℤ) U.val.toRingHom
      (by ext;simp) (hc i j)
    rw [map_mul] at hi
    exact hi
  · have hh := congrArg U.val he
    rw [map_sum,map_one] at hh
    simp only [map_mul] at hh
    exact hh
  have h' : σ.toAlgHom.comp U.val = τ.toAlgHom.comp U.val := by
    apply IntermediateField.adjoin_algHom_ext K
    rintro _ ⟨j,rfl⟩;exact congrFun h j
  exact DFunLike.congr_fun h' (c i)

def orbitV (K : Type) [Field K] [Algebra K F] (x : Vec F) : Set (Vec F) :=
  {v | ∃ σ : GalH K F, σ ∘ v = x}

lemma orbit_eq (x : Vec F) (γ : GalH K F) : orbitV K (γ ∘ x) = orbitV K x := by
  ext v
  constructor
  · rintro ⟨σ,hσ⟩
    refine ⟨γ⁻¹ * σ,?_⟩
    funext i
    change γ.symm (σ (v i)) = x i
    exact (congrArg γ.symm (congrFun hσ i)).trans (γ.symm_apply_apply _)
  rintro ⟨σ,rfl⟩
  exact ⟨γ*σ,rfl⟩

lemma matrix (K : Type) [Field K] [NumberField K] [Algebra K F]
    {T : Type} (x : T → Vec F) (hx : ∀ t, x t ≠ 0) :
    ∃ B : T → Rows F, (∀ t, (∀ i j, IsIntegral ℤ (B t i j)) ∧ (∑ i, B t i i) = 1 ∧
      ∀ i, ∃ c : F, B t i = c • x t) ∧
      ∀ (γ : GalH K F) (s t : T), γ ∘ x s = x t → ∀ i j, γ (B s i j) = B t i j := by
  let O := Set.range (fun t => orbitV K (x t))
  have aux (o : O) : ∃ v ∈ o.val, v ≠ 0 := by
    obtain ⟨o,t,rfl⟩ := o
    exact ⟨x t,⟨1,rfl⟩,hx t⟩
  choose v hv hv0 using aux
  choose c hc he hs using fun o => stable_partition K _ (hv0 o)
  let k (t : T) : O := ⟨orbitV K (x t),Set.mem_range_self t⟩
  choose σ hσ using fun t => show ∃ σ : GalH K F, σ ∘ v (k t) = x t from hv (k t)
  let b (t : T) (i : Fin 3) := σ t (c (k t) i)
  refine ⟨fun t i => b t i • x t,fun t => ⟨fun i j => ?_,?_,fun i => ⟨_,rfl⟩⟩,
    fun γ s t h i j => ?_⟩
  · have hi := IsIntegral.map_of_comp_eq (RingHom.id ℤ) (σ t).toAlgHom.toRingHom
      (by ext;simp) (hc (k t) i j)
    rw [map_mul] at hi
    change IsIntegral ℤ (b t i * x t j)
    rw [← hσ t];exact hi
  · change ∑ i, b t i * x t i = 1
    rw [← hσ t]
    have hh := congrArg (σ t) (he (k t))
    rw [map_sum,map_one] at hh
    simp only [map_mul] at hh
    exact hh
  have hf : γ (b s i) = b t i := by
    have e : k s = k t := Subtype.ext (by dsimp only [k];rw [← h,orbit_eq])
    unfold b
    rw [e]
    apply hs (k t) (γ*σ s) (σ t) _ i
    rw [hσ,← h,← hσ s,← e]
    rfl
  change γ (b s i * x s j) = b t i * x t j
  rw [map_mul,hf,show γ (x s j) = x t j from congrFun h j]
end Places

end
end SelOrder
