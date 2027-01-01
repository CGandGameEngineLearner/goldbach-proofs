import Cover152
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : Subgroup G} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

open scoped Classical
variable [MeasurableSpace (ModCenter G)] [BorelSpace (ModCenter G)]
    [SecondCountableTopology (ModCenter G)] [T2Space (ModCenter G)] [LocallyCompactSpace (ModCenter G)]
    {μ : Measure (ModCenter G)} [μ.Regular]

theorem tail_small (ho : IsOpen (K : Set G)) {c : ModCenter G → ℝ}
    (hc : MemLp c 2 μ) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ s : Finset G, eLpNorm ((window K s)ᶜ.indicator c) 2 μ ≤ ε := by
  obtain ⟨g,hg,hb,_,_⟩ := hc.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) he
  obtain ⟨s,hs⟩ := cover_compact ho _ hg
  have hm : MeasurableSet (window K s) :=
    (isOpen_biUnion (fun a _ => patch_open ho a)).measurableSet
  refine ⟨s,le_trans (eLpNorm_mono (hc.aestronglyMeasurable.indicator hm.compl) ?_) hb⟩
  intro q
  by_cases h : q ∈ window K s
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),norm_zero]
    exact norm_nonneg _
  have e : g q = 0 := image_eq_zero_of_notMem_tsupport (fun k => h (hs k))
  rw [indicator_of_mem (mem_compl h),Pi.sub_apply,e,sub_zero]

#print axioms tail_small
