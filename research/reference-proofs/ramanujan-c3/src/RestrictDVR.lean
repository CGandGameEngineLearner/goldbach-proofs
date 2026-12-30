import TraceCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology IsDedekindDomain
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

omit [Algebra F E] [FiniteDimensional F E] in
theorem reflect_divides (w : ValuationSubring E) (f : F →+* E)
    (a b : w.comap f) (h : (⟨f a.val,a.property⟩ : w) ∣ ⟨f b.val,b.property⟩) :
    a ∣ b := by
  obtain ⟨c,hc⟩ := h
  have he : f b.val = f a.val * c.val := congrArg Subtype.val hc
  by_cases ha : a.val = 0
  · rw [ha,map_zero,zero_mul] at he
    rw [show b = 0 from Subtype.ext (f.injective (he.trans (map_zero f).symm))]
    exact dvd_zero _
  have hm : b.val / a.val ∈ w.comap f := by
    rw [ValuationSubring.mem_comap,map_div₀,he,mul_div_cancel_left₀ _ ((map_ne_zero f).mpr ha)]
    exact c.property
  exact ⟨⟨_,hm⟩,Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

omit [Algebra F E] [FiniteDimensional F E] in
theorem principal_under (w : Ramanujan.Place E) (f : F →+* E) :
    IsPrincipalIdealRing (w.val.comap f) := by
  let := w.property
  constructor
  intro I
  let g : w.val.comap f →+* w.val := (f.comp (w.val.comap f).subtype).codRestrict
    w.val.toSubring (fun x => x.property)
  let S := {J : Ideal w.val | ∃ x ∈ I, J = Ideal.span {g x}}
  have wf : WellFoundedGT (Ideal w.val) := IsNoetherian.wf inferInstance
  obtain ⟨_,⟨x,hx,rfl⟩,hmax⟩ := wf.has_min S ⟨_,0,I.zero_mem,rfl⟩
  refine ⟨x,le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)⟩
  intro y hy
  apply Ideal.mem_span_singleton.mpr
  apply reflect_divides w.val f
  change g x ∣ g y
  rcases PreValuationRing.cond (g x) (g y) with ⟨c,h|h⟩
  · exact ⟨c,h.symm⟩
  · by_contra hn
    exact hmax _ ⟨y,hy,rfl⟩ (lt_of_le_not_ge
      (Ideal.span_singleton_le_span_singleton.mpr ⟨c,h.symm⟩) (mt Ideal.span_singleton_le_span_singleton.mp hn))
