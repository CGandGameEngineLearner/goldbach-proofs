import CenterTransport
namespace ResearchSupport.Defs.Ramanujan.C3.UnitaryTransport
open GroupModel Module MeasureTheory
noncomputable section
variable {A H V W : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {π : A →* End ℂ V} {σ : H →* End ℂ W}

theorem haar_transport [MeasurableSpace A] [BorelSpace A] [MeasurableSpace H] [BorelSpace H]
    (e : A ≃ₜ* H) (μ : Measure A) [μ.IsHaarMeasure] :
    (μ.map e).IsHaarMeasure ∧ MeasurePreserving e.symm (μ.map e) μ := by
  refine ⟨Measure.isHaarMeasure_map μ e.toMonoidHom e.continuous e.surjective
    e.toHomeomorph.map_cocompact.le, e.symm.continuous.measurable, ?_⟩
  rw [Measure.map_map (show Measurable e.symm from e.symm.continuous.measurable)
    (show Measurable e from e.continuous.measurable)]
  simp [Function.comp_def]

theorem forward (hp : SmoothAdmissibleUnitary π) (hs : SmoothAdmissibleUnitary σ)
    (e : A ≃ₜ* H) (K : Subgroup A) (hk : IsCompact (K : Set A)) (ho : IsOpen (K : Set A))
    (T : V →ₗ[ℂ] W) (sur : Function.Surjective T)
    (ht : ∀ a x, T (π a x) = σ (e a) (T x)) (h : TemperedUnitary π) : TemperedUnitary σ := by
  let : MeasurableSpace (A ⧸ Subgroup.center A) := borel _
  let : MeasurableSpace (H ⧸ Subgroup.center H) := borel _
  let : BorelSpace (A ⧸ Subgroup.center A) := ⟨rfl⟩
  let : BorelSpace (H ⧸ Subgroup.center H) := ⟨rfl⟩
  obtain ⟨_,μ,hμ,hb⟩ := h
  obtain ⟨ha,hm⟩ := haar_transport (centerEquiv e) μ
  refine ⟨hs,_,ha,?_⟩
  intro x y _ _
  obtain ⟨v,rfl⟩ := sur x
  obtain ⟨z,hz⟩ := pull_inner hp hs e K hk ho T ht y
  obtain ⟨c,hc,hl⟩ := hb v z (hp.2.1 _) (hp.2.1 _)
  refine ⟨c ∘ (centerEquiv e).symm,?_,fun ε hε => (hl ε hε).comp_measurePreserving hm⟩
  intro b
  obtain ⟨a,rfl⟩ := e.surjective b
  change c (QuotientGroup.mk (e.symm (e a))) = _
  rw [e.symm_apply_apply,hc,← ht,hz]
