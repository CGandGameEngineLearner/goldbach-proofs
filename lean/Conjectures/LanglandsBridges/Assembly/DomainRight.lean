import Conjectures.LanglandsBridges.Assembly.OrbitBase
import Conjectures.LanglandsBridges.BridgeV1LatticeHaarCoordinates
namespace V1Assembly.TraceRoute
open MeasureTheory Conjectures.LanglandsBridges
-- Generalized from the final reduction in BridgeV1LatticeHaarCoordinates.
theorem domainRight {N : Type} [Group N] [TopologicalSpace N] [T2Space N] [IsTopologicalGroup N]
    [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (Γ : Subgroup N) [Countable (↥Γ)] (D : Set N) (μ : Measure D) [IsProbabilityMeasure μ]
    (v : Measure N) [v.IsMulRightInvariant] (e : (↥Γ) × D ≃ᵐ N)
    (he : ∀ g x, e (g,x) = g.val * x.val)
    (hp : MeasurePreserving e (Measure.count.prod μ) v) :
    ∀ a : N, MeasurePreserving (fun x : D => (e.symm (x.val*a)).2) μ μ := by
  intro a
  let T := (e.trans (MeasurableEquiv.mulRight a)).trans e.symm
  have ht : MeasurePreserving T (Measure.count.prod μ) (Measure.count.prod μ) :=
    (MeasurePreserving.symm e hp).comp ((measurePreserving_mul_right v a).comp hp)
  have h0 (x : D) : T (1,x) = e.symm (x.val * a) := by
    change e.symm (e (1,x) * a) = _
    rw [he,Subgroup.coe_one,one_mul]
  have heq (g : Γ) (x : D) : T (g,x) = (g*(T (1,x)).1,(T (1,x)).2) := by
    apply e.injective
    have hf (p : Γ × D) : e (g*p.1,p.2) = g.val * e p := by
      rw [he,Subgroup.coe_mul,mul_assoc]
      exact congrArg (g.val * ·) (he p.1 p.2).symm
    rw [hf,h0]
    change e (e.symm (e (g,x) * a)) = _
    rw [e.apply_symm_apply,e.apply_symm_apply,he,mul_assoc]
  have hj := retile1484 Γ D D μ μ T ht heq
  simpa only [h0] using hj
#print axioms domainRight
end V1Assembly.TraceRoute
