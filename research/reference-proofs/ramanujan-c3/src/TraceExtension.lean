import TraceIntegral
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

theorem extend_additive {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [UniformSpace Y] [UniformSpace Z] [IsUniformAddGroup Y] [IsUniformAddGroup Z]
    [CompleteSpace Z] [T2Space Z] (i : X →+ Y) (hd : DenseRange i) (f : X →+ Z)
    (hf : Tendsto f (comap i (𝓝 0)) (𝓝 0)) :
    ∃ g : Y →+ Z, Continuous g ∧ ∀ x, g (i x) = f x := by
  let : UniformSpace X := UniformSpace.comap i inferInstance
  let : IsUniformAddGroup X := IsUniformAddGroup.comap i
  have h : IsUniformInducing i := ⟨rfl⟩
  have hi := h.isDenseInducing hd
  have hc : Continuous f := by
    apply continuous_of_continuousAt_zero f
    rw [ContinuousAt,hi.isInducing.nhds_eq_comap,map_zero,map_zero]
    exact hf
  let g := hi.extend f
  have cg : Continuous g :=
    (uniformContinuous_uniformly_extend h hd (uniformContinuous_addMonoidHom_of_continuous hc)).continuous
  have ge (x : X) : g (i x) = f x := hi.extend_eq hc x
  have gz : g 0 = 0 := by simpa using ge 0
  refine ⟨⟨⟨g,gz⟩,?_⟩,cg,ge⟩
  intro x y
  refine (hd.prodMap hd).induction_on (p := fun z => g (z.1+z.2) = g z.1 + g z.2) (x,y)
    (isClosed_eq (cg.comp (continuous_fst.add continuous_snd))
      ((cg.comp continuous_fst).add (cg.comp continuous_snd))) ?_
  rintro ⟨a,b⟩
  simp only [Prod.map_apply,← map_add i,ge,map_add f]
