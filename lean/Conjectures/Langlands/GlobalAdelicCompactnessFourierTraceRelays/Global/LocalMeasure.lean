import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.BorelSection
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Homogeneous

namespace LanglandsBCKit.GlobalInterfaces

/-! On each injectivity chart the quotient measure agrees exactly
with the original measure. Local finiteness and full support follow
without a finite covolume assumption. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory MulOpposite
open scoped Pointwise
variable {G : Type*} [Group G] [MeasurableSpace G] {Γ : Subgroup G}
  [Countable Γ] (s : Section Γ) (ν : Measure G) [ν.IsMulLeftInvariant]

section
variable [MeasurableMul G]

theorem Section.chart {A : Set G} (ha : MeasurableSet A) (hi : Set.InjOn (project Γ) A) :
    s.volume ν (project Γ '' A) = ν A := by
  have eq : project Γ ⁻¹' (project Γ '' A) = ⋃ γ : Γ, γ • A := by
    ext g
    constructor
    · rintro ⟨x,hx,e⟩
      exact Set.mem_iUnion.mpr ⟨⟨_, (projectEq Γ _ _).mp e⟩,
        Set.mem_smul_set.mpr ⟨x,hx,inv_mul_cancel_right _ _⟩⟩
    · intro h
      obtain ⟨γ,hγ⟩ := Set.mem_iUnion.mp h
      obtain ⟨x,hx,rfl⟩ := Set.mem_smul_set.mp hγ
      exact ⟨x,hx,(projectLeft _ γ.property _).symm⟩
  rw [Section.volumeFormula, quotientApply _ _ _ (measurableImage Γ ha), eq, Set.iUnion_inter,
    (s.fundamental ν).measure_eq_tsum A]
  apply measure_iUnion _ (fun γ => (ha.const_smul γ).inter s.domain)
  intro γ δ h
  apply Set.disjoint_left.mpr
  intro g hg he
  obtain ⟨x,hx,ex⟩ := Set.mem_smul_set.mp hg.1
  obtain ⟨y,hy,ey⟩ := Set.mem_smul_set.mp he.1
  change γ.val * x = g at ex
  change δ.val * y = g at ey
  have hxy := congrArg (project Γ) (ex.trans ey.symm)
  rw [projectLeft _ γ.property, projectLeft _ δ.property] at hxy
  obtain rfl := hi hx hy hxy
  exact h (Subtype.ext (mul_right_cancel (ex.trans ey.symm)))

end

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [DiscreteTopology Γ]

theorem Section.locallyFinite [IsLocallyFiniteMeasure ν] : IsLocallyFiniteMeasure (s.volume ν) := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := onto Γ y
  obtain ⟨U,hu,hx,hi⟩ := injectiveNear Γ x
  obtain ⟨V,hv,ho,hm⟩ := ν.exists_isOpen_measure_lt_top x
  have opn : IsOpenMap (project Γ) := QuotientGroup.isOpenMap_coe.comp opHomeomorph.isOpenMap
  refine ⟨_,opn.image_mem_nhds ((hu.inter ho).mem_nhds ⟨hx,hv⟩),?_⟩
  rw [s.chart ν (hu.inter ho).measurableSet (hi.mono Set.inter_subset_left)]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) hm

theorem Section.fullSupport [ν.IsOpenPosMeasure] : (s.volume ν).IsOpenPosMeasure := by
  constructor
  rintro E he ⟨y,hy⟩
  obtain ⟨x,rfl⟩ := onto Γ y
  obtain ⟨U,hu,hx,hi⟩ := injectiveNear Γ x
  have hc : Continuous (project Γ) := QuotientGroup.continuous_mk.comp opHomeomorph.continuous
  have hopen := hu.inter (he.preimage hc)
  have hl := hopen.measure_pos ν ⟨x,hx,hy⟩
  rw [← s.chart ν hopen.measurableSet (hi.mono Set.inter_subset_left)] at hl
  exact (lt_of_lt_of_le hl (measure_mono (Set.image_subset_iff.mpr Set.inter_subset_right))).ne'

end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
