import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Transversal

namespace LanglandsBCKit.GlobalInterfaces

/-! The disintegration over a countable discrete fiber, without an
assumed equality of measures. The inverse is measured using the
membership test for the smaller arithmetic subgroup. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic.Transversal

open MeasureTheory
open scoped Pointwise
variable {G C : Type*} [Group G] [MeasurableSpace G] {Γ Δ : Subgroup G}
  (p : Transversal Γ Δ C) (s : Section Γ)

theorem domainUnion :
    Set.range (p.combine s) = ⋃ c : C, p.gamma c • Set.range s.rep := by
  ext g
  constructor
  · rintro ⟨⟨x,c⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨c, Set.mem_smul_set.mpr ⟨s.rep x, ⟨x, rfl⟩, rfl⟩⟩
  · intro h
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp h
    obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hc
    exact ⟨(x,c), rfl⟩

theorem disjoint (c b : C) (h : c ≠ b) :
    Disjoint (p.gamma c • Set.range s.rep) (p.gamma b • Set.range s.rep) := by
  apply Set.disjoint_left.mpr
  intro g hc hb
  obtain ⟨_, ⟨x, rfl⟩, ex⟩ := Set.mem_smul_set.mp hc
  obtain ⟨_, ⟨y, rfl⟩, ey⟩ := Set.mem_smul_set.mp hb
  have eq : p.param s (x,c) = p.param s (y,b) := congrArg (project Δ) (ex.trans ey.symm)
  exact h (congrArg Prod.snd (p.injective s eq))

variable [Countable C] [MeasurableSpace C] [MeasurableSingletonClass C]
  [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSingletonClass G] [Countable Δ]

omit [MeasurableSingletonClass C] in
theorem inverseMeasurable : Measurable (p.equiv s).symm := by
  have h₁ : Measurable (fun y => ((p.equiv s).symm y).1) := by
    intro E hE
    change MeasurableSet ((fun g => ((p.equiv s).symm (project Δ g)).1) ⁻¹' E)
    simp only [p.inverseFirst]
    exact measurableProject Γ hE
  have h₂ : Measurable (fun y => ((p.equiv s).symm y).2) := by
    apply measurable_to_countable
    intro y
    let c := ((p.equiv s).symm y).2
    change MeasurableSet {g : G | ((p.equiv s).symm (project Δ g)).2 = c}
    simp only [p.inverseSecond]
    have hd : MeasurableSet (Δ : Set G) := (Set.countable_coe_iff.mp inferInstance).measurableSet
    exact hd.preimage ((measurable_id.mul (s.measurable.comp (measurableProject Γ)).inv).mul_const
      (p.gamma c)⁻¹)
  exact h₁.prodMk h₂

def coords : Base Γ × C ≃ᵐ Base Δ :=
  ⟨p.equiv s, (measurableProject Δ).comp (((measurable_of_countable p.gamma).comp
    measurable_snd).mul (s.measurable.comp measurable_fst)), p.inverseMeasurable s⟩

def smaller : Section Δ := by
  refine ⟨p.combine s ∘ (p.coords s).symm, (p.equiv s).apply_symm_apply, ?_, ?_⟩
  · exact (((measurable_of_countable p.gamma).comp measurable_snd).mul
      (s.measurable.comp measurable_fst)).comp (p.coords s).symm.measurable
  · rw [Set.range_comp, (p.coords s).symm.surjective.range_eq, Set.image_univ, p.domainUnion]
    exact MeasurableSet.iUnion fun c => s.domain.const_smul (p.gamma c)

theorem smallerApply (x : Base Γ) (c : C) :
    (p.smaller s).rep (p.coords s (x,c)) = p.gamma c * s.rep x := by
  change p.combine s ((p.coords s).symm (p.coords s (x,c))) = _
  rw [MeasurableEquiv.symm_apply_apply]
  rfl

variable (μ : Measure G) [μ.IsMulLeftInvariant]

theorem cell (c : C) {E : Set (Base Δ)} (hE : MeasurableSet E) :
    s.volume μ ((fun x => (x,c)) ⁻¹' ((p.coords s) ⁻¹' E)) =
      μ (project Δ ⁻¹' E ∩ p.gamma c • Set.range s.rep) := by
  have h : MeasurableSet ((fun x => (x,c)) ⁻¹' ((p.coords s) ⁻¹' E)) :=
    (measurable_id.prodMk measurable_const) ((p.coords s).measurable hE)
  rw [Section.volumeFormula, quotientApply _ _ _ h,
    ← measure_preimage_mul μ (p.gamma c) (project Δ ⁻¹' E ∩ p.gamma c • Set.range s.rep),
    Set.preimage_inter]
  have eq : (fun g => p.gamma c * g) ⁻¹' (p.gamma c • Set.range s.rep) = Set.range s.rep := by
    change (fun g => p.gamma c • g) ⁻¹' (p.gamma c • Set.range s.rep) = Set.range s.rep
    rw [Set.preimage_smul, inv_smul_smul]
  rw [eq]
  congr 1
  ext g
  refine and_congr_left ?_
  intro hg
  change project Δ (p.gamma c * s.rep (project Γ g)) ∈ E ↔ project Δ (p.gamma c * g) ∈ E
  rw [s.representative hg]

theorem preserving [SFinite (s.volume μ)] :
    MeasurePreserving (p.coords s) ((s.volume μ).prod Measure.count) ((p.smaller s).volume μ) := by
  refine ⟨(p.coords s).measurable, Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply (p.coords s).measurable hE,
    Measure.prod_apply_symm ((p.coords s).measurable hE), lintegral_count]
  have eq : Set.range (p.smaller s).rep = ⋃ c : C, p.gamma c • Set.range s.rep := by
    change Set.range (p.combine s ∘ (p.coords s).symm) = _
    rw [Set.range_comp, (p.coords s).symm.surjective.range_eq, Set.image_univ, p.domainUnion]
  conv_rhs => unfold Section.volume
  rw [quotientApply _ _ _ hE, eq, Set.inter_iUnion,
    measure_iUnion (fun c b h => (p.disjoint s c b h).mono Set.inter_subset_right
      Set.inter_subset_right) (fun c => (measurableProject Δ hE).inter
        (s.domain.const_smul (p.gamma c)))]
  exact tsum_congr fun c => p.cell s μ c hE

end LanglandsBCGlobal.Automorphic.Transversal
end

end LanglandsBCKit.GlobalInterfaces
