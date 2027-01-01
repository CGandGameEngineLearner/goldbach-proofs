import Conjectures.LanglandsBridges.Assembly.DomainTerm
import Conjectures.LanglandsBridges.BridgeV1CompactOpenPeriodDomain
namespace LiuAssembly
open MeasureTheory TopologicalSpace LiuSynthesis Conjectures.LanglandsBridges
open scoped Topology
noncomputable section
set_option maxHeartbeats 4200000

theorem ellipticRight {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [T2Space N]
    [MeasurableSpace N] [BorelSpace N] (he : CompactlyElliptic N)
    (m : Measure N) [m.IsHaarMeasure] : m.IsMulRightInvariant := by
  constructor
  intro g
  obtain ⟨C,hc,ho⟩ := exists_compact_mem_nhds (1 : N)
  obtain ⟨K,hK,sub⟩ := he (insert g C) (hc.insert _)
  have hg : g ∈ K := sub (Set.mem_insert _ _)
  have op : IsOpen (K : Set N) :=
    K.isOpen_of_mem_nhds (Filter.mem_of_superset ho ((Set.subset_insert _ _).trans sub))
  let A : PositiveCompacts N := ⟨⟨K,hK⟩,by
    change (interior (K : Set N)).Nonempty
    rw [op.interior_eq]
    exact ⟨1,K.one_mem⟩⟩
  let u := fun x : N => x*g
  have h : m.map u A = m A := by
    have hu : Continuous u := continuous_id.mul continuous_const
    change m.map u (K : Set N) = m (K : Set N)
    rw [Measure.map_apply hu.measurable op.measurableSet]
    congr 1
    ext x
    exact K.mul_mem_cancel_right hg
  exact (Measure.haarMeasure_unique (m.map u) A).trans (by rw [h]; exact (Measure.haarMeasure_unique m A).symm)

namespace RadicalData
attribute [local instance] localCompact countableBase compact periodMeasurable periodBorel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {Γ : Subgroup G} [DiscreteTopology Γ]

omit [T2Space G] in
theorem separatingOpen (d : RadicalData Γ) [NonarchimedeanGroup d.N] :
    ∃ U : Subgroup d.N, IsOpen (U : Set d.N) ∧ IsCompact (U : Set d.N) ∧
      Γ.subgroupOf d.N ⊓ U = ⊥ := by
  obtain ⟨V,hV,h⟩ := isOpen_induced_iff.mp (isOpen_discrete ({1} : Set Γ))
  have one : (1 : G) ∈ V := show (1 : Γ) ∈ Subtype.val ⁻¹' V by rw [h]; simp
  obtain ⟨C,hc,ho⟩ := exists_compact_mem_nhds (1 : d.N)
  obtain ⟨U,hU⟩ := NonarchimedeanGroup.is_nonarchimedean (G := d.N)
    _ (Filter.inter_mem ((hV.preimage continuous_subtype_val).mem_nhds one) ho)
  refine ⟨U.toSubgroup,U.isOpen,hc.of_isClosed_subset U.isClosed (fun x hx => (hU hx).2),
    eq_bot_iff.mpr ?_⟩
  intro x hx
  have a : (⟨x.val,hx.1⟩ : Γ) ∈ Subtype.val ⁻¹' V := (hU hx.2).1
  rw [h,Set.mem_singleton_iff] at a
  change x = 1
  exact Subtype.ext (congrArg (fun t : Γ => t.val) a)

def HasCompactPeriod (d : RadicalData Γ) : Prop := by
  letI : MeasurableSpace d.N := borel d.N
  letI : BorelSpace d.N := ⟨rfl⟩
  exact ∃ (D : Set d.N) (r : d.N → D) (μ : Measure D),
    IsOpen D ∧ IsCompact D ∧ Continuous r ∧ (∀ t : D, r t.val = t) ∧
    (∀ x, x * (r x).val⁻¹ ∈ Γ.subgroupOf d.N) ∧
    (∀ x y, r x = r y ↔ x*y⁻¹ ∈ Γ.subgroupOf d.N) ∧
    IsProbabilityMeasure μ ∧
    (∀ (e : MulAut d.N), Continuous e → Continuous e.symm →
      (∀ x, e x ∈ Γ.subgroupOf d.N ↔ x ∈ Γ.subgroupOf d.N) → ∀ g : d.N,
      MeasurePreserving (fun t : D => r (e t.val*g)) μ μ) ∧
    (∀ f ∈ locallyConstantQuotient Γ, ∀ g : G,
      (∫ t : D, f (t.val.val*g) ∂μ) = d.period.term f g) ∧
    (∀ (J : Subgroup G) (ho : IsOpen (J : Set G)),
      ∀ f ∈ locallyConstantQuotient Γ, (∀ k ∈ J, ∀ g, f (g*k) = f g) →
      ∀ g : G, (∫ t : D, f (t.val.val*g) ∂μ) = d.average J ho f g)

theorem compactPeriod (d : RadicalData Γ) [NonarchimedeanGroup d.N] : d.HasCompactPeriod := by
  let : MeasurableSpace d.N := borel d.N
  let : BorelSpace d.N := ⟨rfl⟩
  let A := Γ.subgroupOf d.N
  have closed : IsClosed (A : Set d.N) :=
    (show IsClosed (Γ : Set G) from Subgroup.isClosed_of_discreteTopology).preimage continuous_subtype_val
  obtain ⟨U,ho,hc,sep⟩ := d.separatingOpen
  obtain ⟨C,hC,cov⟩ := compactLiftLeft A Set.univ isCompact_univ
  let m : Measure d.N := Measure.haar
  have : m.IsHaarMeasure := by unfold m; infer_instance
  have : m.IsMulRightInvariant := ellipticRight d.elliptic m
  obtain ⟨D,r,μ,op,cp,ct,fix,red,eq,prob,_,right,aut⟩ :=
    BridgeV1CompactOpenPeriodDomain d.N A U C m closed ho hc sep hC (fun x => cov x (Set.mem_univ _))
  have term := d.domainTerm D Subtype.val continuous_subtype_val μ
    (fun g => ⟨_,right g,fun t => red (t.val*g)⟩)
  refine ⟨D,r,μ,op,cp,ct,fix,red,eq,prob,aut,term,?_⟩
  intro J hJ f hf fixJ g
  rw [d.average_eq J hJ f hf fixJ]
  exact term f hf g

#print axioms BridgeV1CompactOpenPeriodDomain
#print axioms compactPeriod
#print axioms ellipticRight
#print axioms separatingOpen
end RadicalData
end
end LiuAssembly
