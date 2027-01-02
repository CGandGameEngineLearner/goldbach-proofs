import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspQuotientVanish
namespace LiuGlobalTransfer.Parabolic
open Form MeasureTheory
set_option maxHeartbeats 6000000
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) (D : Subgroup U)
theorem quotientCover (task : QuotientTask)
    [T2Space A] [SecondCountableTopology A] [Group.IsNilpotent U]
    [DiscreteTopology D] (C : Subgroup A) (hc : IsCompact (C : Set A)) (sub : C ≤ U)
    (cov : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x.val = d.val*c)
    {rat : A → Prop} {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}
    (aut : Automorphic rat f N) (hd : ∀ d ∈ D, rat d.val)
    (avg : CommonAverage (fun a => a ∈ U)) (van : Vanishes f (fun a => a ∈ U)) :
    let : MeasurableSpace (U ⧸ D) := borel _
    ∃ ν : Measure (U ⧸ D), IsProbabilityMeasure ν ∧
      (∀ (u : U) (r : U ⧸ D → U ⧸ D), (∀ z, r (leftPoint U D z) = leftPoint U D (z*u)) →
        ν.map r = ν) ∧
      ∀ g ∈ cyclic f, ∀ x : A, ∃ φ : U ⧸ D → ℂ, IsLocallyConstant φ ∧
        (∀ z, φ (leftPoint U D z) = g (z.val*x)) ∧ (∫ y, φ y ∂ν)=0 := by
  let K := C.comap U.subtype
  have compact : IsCompact (K : Set U) := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    have eq : Subtype.val '' (K : Set U) = (C : Set A) := by
      ext a
      exact ⟨by rintro ⟨u,h,rfl⟩; exact h, fun h => ⟨⟨a,sub h⟩,h,rfl⟩⟩
    rwa [eq]
  let : SecondCountableTopology U := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine quotientVanish U D task ?_ K compact ?_ aut hd avg van
  · intro x
    obtain ⟨n,hn,e⟩ := torsionOfAverage avg x.val x.property
    exact ⟨n,hn,Subtype.ext (by simpa using e)⟩
  · intro x
    obtain ⟨d,hd,c,hc,e⟩ := cov x
    exact ⟨d,hd,⟨c,sub hc⟩,hc,Subtype.ext e⟩
#print axioms quotientCover
end LiuGlobalTransfer.Parabolic
