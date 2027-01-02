import Conjectures.LanglandsBridges.Assembly.LiuV4.CuspLeftQuotient
namespace LiuGlobalTransfer.Parabolic
open Form MeasureTheory
set_option maxHeartbeats 6000000
def QuotientTask : Prop := (
by
  classical
  exact
    ∀ (U : Type) [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
      [T2Space U] [SecondCountableTopology U] [Group.IsNilpotent U],
    (∀ x : U, ∃ n : ℕ, 0 < n ∧ x ^ n = 1) →
    ∀ (D C : Subgroup U), DiscreteTopology D → IsCompact (C : Set U) →
    (∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d * c) →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y]
      [MeasurableSpace Y] [BorelSpace Y] (q : U → Y),
    Continuous q → Function.Surjective q →
    (∀ x y : U, q x = q y ↔ x * y⁻¹ ∈ D) →
    ∀ [MeasurableSpace C] [BorelSpace C] (μ : MeasureTheory.Measure C),
    MeasureTheory.IsProbabilityMeasure μ → MeasureTheory.Measure.IsMulLeftInvariant μ →
    let ν := μ.map (fun c : C => q c.val)
    let inv := fun ρ : MeasureTheory.Measure Y =>
      MeasureTheory.IsProbabilityMeasure ρ ∧
      ∀ (u : U) (r : Y → Y), (∀ x, r (q x) = q (x * u)) → ρ.map r = ρ
    inv ν ∧ (∀ ρ, inv ρ → ρ = ν) ∧
    ∀ f : Y → ℂ, IsLocallyConstant f →
      (∫ y, f y ∂ν) = (∫ c : C, f (q c.val) ∂μ) ∧
      ((∫ y, f y ∂ν) = 0 ↔
        ∃ S : Finset U, S.Nonempty ∧ ∀ x : U, (∑ s ∈ S, f (q (s * x))) = 0))
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    (U : Subgroup A) (D : Subgroup U)
theorem quotientVanish (task : QuotientTask)
    [T2Space U] [SecondCountableTopology U] [Group.IsNilpotent U]
    [DiscreteTopology D] (tors : ∀ x : U, ∃ n : ℕ, 0 < n ∧ x^n=1)
    (C : Subgroup U) (hc : IsCompact (C : Set U))
    (cov : ∀ x : U, ∃ d ∈ D, ∃ c ∈ C, x = d*c)
    {rat : A → Prop} {f : A → ℂ} {N : Submodule ℂ (A → ℂ)}
    (aut : Automorphic rat f N) (hd : ∀ d ∈ D, rat d.val)
    (avg : CommonAverage (fun a => a ∈ U)) (van : Vanishes f (fun a => a ∈ U)) :
    let : MeasurableSpace (U ⧸ D) := borel _
    ∃ ν : Measure (U ⧸ D), IsProbabilityMeasure ν ∧
      (∀ (u : U) (r : U ⧸ D → U ⧸ D), (∀ z, r (leftPoint U D z) = leftPoint U D (z*u)) →
        ν.map r = ν) ∧
      ∀ g ∈ cyclic f, ∀ x : A, ∃ φ : U ⧸ D → ℂ, IsLocallyConstant φ ∧
        (∀ z, φ (leftPoint U D z) = g (z.val*x)) ∧ (∫ y, φ y ∂ν)=0 := by
  classical
  let : MeasurableSpace (U ⧸ D) := borel _
  let : BorelSpace (U ⧸ D) := ⟨rfl⟩
  let : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let : MeasurableSpace C := borel _
  let : BorelSpace C := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts C := default
  have probK : IsProbabilityMeasure (Measure.haarMeasure K) := ⟨Measure.haarMeasure_self (K₀:=K)⟩
  obtain ⟨⟨prob,inv⟩,_,integrals⟩ := task U tors D C inferInstance hc cov (U ⧸ D)
    (leftPoint U D) (leftContinuous U D) (leftSurj U D) (leftFibres U D)
    (Measure.haarMeasure K) probK inferInstance
  refine ⟨_,prob,inv,?_⟩
  intro g hg x
  obtain ⟨φ,lc,ev⟩ := descendVector U D aut hg hd x
  refine ⟨φ,lc,ev,(integrals φ lc).2.mpr ?_⟩
  obtain ⟨S,ne,mem,zero⟩ := vanishesCyclic avg van hg x
  let i : ↥S ↪ U := ⟨fun a => ⟨a.val,mem _ a.property⟩,fun _ _ h => Subtype.ext (congrArg (fun a : U => a.val) h)⟩
  refine ⟨S.attach.map i,?_,?_⟩
  · obtain ⟨a,ha⟩ := ne
    exact ⟨_,Finset.mem_map.mpr ⟨⟨a,ha⟩,Finset.mem_attach _ _,rfl⟩⟩
  intro z
  rw [Finset.sum_map]
  simp_rw [ev]
  change (∑ a ∈ S.attach, g (a.val*z.val*x))=0
  rw [Finset.sum_attach S (fun a => g (a*z.val*x))]
  exact zero z.val z.property
#print axioms quotientVanish
end LiuGlobalTransfer.Parabolic
