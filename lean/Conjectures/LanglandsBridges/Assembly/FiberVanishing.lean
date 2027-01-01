import Conjectures.LanglandsBridges.Assembly.CuspDomain

namespace V1Assembly.TraceRoute
open MeasureTheory

theorem fiberVanishing {G H M Y T V : Type} [Group G] [Group H]
    [MeasurableSpace M] [MeasurableSpace Y] [MeasurableSpace T]
    (m : Measure M) (ν : Measure Y) (κ : Measure T)
    [IsProbabilityMeasure ν] [SigmaFinite κ]
    (π : Y × T → M) (mp : MeasurePreserving π (ν.prod κ) m)
    (r : M → G) (P : Subgroup G) (q : ↥P →* H)
    (W : V → H → ℂ) (f : G → V) (b : ↥P →* ℂˣ)
    (law : ∀ p : ↥P, ∀ g a, W (f (p.val*g)) a = (b p : ℂ) * W (f g) (a * q p))
    (w : Y → H) (period : ∀ v, ZeroPeriod (W v) Y ν w)
    (a : T → G)
    (geom : ∀ x : Y × T, ∃ p : ↥P, r (π x) = p.val * a x.2 ∧ b p = 1 ∧
      ∀ v, W v (q p) = W v (w x.1))
    (g : G) (hi : Integrable (fun t => W (f (r t * g)) 1) m) :
    (∫ t, W (f (r t * g)) 1 ∂m) = 0 := by
  let F := fun t => W (f (r t * g)) 1
  have pull : (∫ t, F t ∂m) = ∫ x, (F ∘ π) x ∂ν.prod κ := by
    rw [← mp.map_eq]
    exact integral_map mp.measurable.aemeasurable
      (by rw [mp.map_eq]; exact hi.aestronglyMeasurable)
  have fiber (t : T) : (∫ y, (F ∘ π) (y,t) ∂ν) = 0 := by
    have eq (y : Y) : (F ∘ π) (y,t) = W (f (a t * g)) (w y * 1) := by
      obtain ⟨p, hp, hb, hw⟩ := geom (y,t)
      change W (f (r (π (y,t)) * g)) 1 = _
      rw [hp, mul_assoc, law, hb, Units.val_one, one_mul, one_mul, hw, mul_one]
    simp_rw [eq]
    exact (period _ 1).2
  change (∫ t, F t ∂m) = 0
  rw [pull, integral_prod_symm _ (mp.integrable_comp_of_integrable hi)]
  exact (integral_congr_ae (Filter.Eventually.of_forall fiber)).trans (integral_zero _ _)

#print axioms fiberVanishing
end V1Assembly.TraceRoute
