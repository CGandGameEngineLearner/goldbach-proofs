import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Transversal
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Fiber

namespace LanglandsBCKit.GlobalInterfaces

/-! Left translations centralizing the rational subgroup preserve its
quotient measure. A compact fiber supplied by such translations has the
normalized product measure in any compatible measurable coordinates. -/

noncomputable section
namespace LanglandsBCGlobal.Automorphic

open MeasureTheory
variable {G : Type*} [Group G] [MeasurableSpace G] {Γ : Subgroup G} (s : Section Γ)
  (μ : Measure G)

theorem Section.sfinite [SFinite μ] : SFinite (s.volume μ) := by
  unfold Section.volume quotientMeasure
  infer_instance

variable (a : G) (comm : ∀ γ ∈ Γ, a * γ = γ * a)

def leftMove (a : G) (comm : ∀ γ ∈ Γ, a * γ = γ * a) : Base Γ → Base Γ :=
  descend Γ (fun g => project Γ (a * g)) (by
    intro γ h g
    rw [← mul_assoc, comm γ h, mul_assoc, projectLeft Γ h])

omit [MeasurableSpace G] in
theorem leftProject (g : G) : leftMove a comm (project Γ g) = project Γ (a * g) := rfl

variable [MeasurableMul G]

theorem measurableLeft : Measurable (leftMove a comm) :=
  fun _ h => measurable_const_mul a (measurableProject Γ h)

variable [Countable Γ] [μ.IsMulLeftInvariant]

theorem leftPreserving : MeasurePreserving (leftMove a comm) (s.volume μ) (s.volume μ) := by
  let e := MeasurableEquiv.mulLeft a
  have h : MeasurePreserving e μ μ := measurePreserving_mul_left _ _
  have ht := (s.fundamental μ).image_of_equiv e.toEquiv h.symm.quasiMeasurePreserving
    (Equiv.refl Γ) (by
      intro γ x
      change a * (γ.val * x) = γ.val * (a * x)
      rw [← mul_assoc, comm γ.val γ.property, mul_assoc])
  change IsFundamentalDomain Γ (e '' Set.range s.rep) μ at ht
  have hr := h.restrict_preimage_emb e.measurableEmbedding (e '' Set.range s.rep)
  rw [Set.preimage_image_eq _ e.injective] at hr
  have hm := (projection Γ μ _).comp hr
  rw [← independent (s.fundamental μ) ht] at hm
  refine ⟨measurableLeft a comm, ?_⟩
  unfold Section.volume quotientMeasure
  rw [Measure.map_map (measurableLeft a comm) (measurableProject Γ)]
  exact hm.map_eq

section

variable {Q Z : Type*} [AddCommGroup Q] [MeasurableSpace Q] [MeasurableAdd₂ Q]
  [MeasurableSpace Z] [SFinite μ]

theorem fiberMeasure (e : Z × Q ≃ᵐ Base Γ) (n : Q → G)
    (central : ∀ t γ, γ ∈ Γ → n t * γ = γ * n t)
    (shift : ∀ z x t, e (z,x+t) = leftMove (n t) (central t) (e (z,x)))
    (ν : Measure Q) [ν.IsAddLeftInvariant] [IsProbabilityMeasure ν] :
    MeasurePreserving e ((Fiber.marginal e (s.volume μ)).prod ν) (s.volume μ) := by
  let _ := s.sfinite μ
  apply Fiber.preserving
  intro t
  have eq : Fiber.shift e t = leftMove (n t) (central t) := by
    funext y
    obtain ⟨⟨z,x⟩, rfl⟩ := e.surjective y
    rw [Fiber.shiftCoords, shift]
  rw [eq]
  exact leftPreserving s μ _ _

end
end LanglandsBCGlobal.Automorphic
end

end LanglandsBCKit.GlobalInterfaces
