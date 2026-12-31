import Conjectures.LanglandsBridges.Assembly.Core.Radical
open MeasureTheory LiuSynthesis LiuAssembly
namespace V1Assembly
attribute [local instance] periodMeasurable periodBorel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {Γ : Subgroup G}
set_option maxHeartbeats 3000000

theorem periodSum (d : Period Γ) (f : G → ℂ) (hf : f ∈ locallyConstantQuotient Γ) (g : G)
    {K : Type} [Group K] (φ : K →* d.N)
    (sur : Function.Surjective (fun k => (↑(φ k) : PeriodDomain Γ d.N)))
    (S : Subgroup K) [Fintype (K ⧸ S)]
    (fix : ∀ s ∈ S, ∀ k, f ((φ (k*s)).val * g) = f ((φ k).val * g)) :
    (Fintype.card (K ⧸ S) : ℂ) * d.term f g =
      ∑ x : K ⧸ S, f ((φ x.out).val * g) := by
  classical
  let := d.compact
  let := d.prob
  let F (x : K ⧸ S) (y : PeriodDomain Γ d.N) := d.integrand f g ((φ x.out)⁻¹ • y)
  have hval (k : K) : f ((φ (QuotientGroup.mk (s:=S) k).out).val * g) =
      f ((φ k).val * g) := by
    obtain ⟨j,hj⟩ := QuotientGroup.mk_out_eq_mul S k
    rw [hj,fix _ j.property]
  have hsum (y : PeriodDomain Γ d.N) :
      ∑ x, F x y = ∑ x : K ⧸ S, f ((φ x.out).val * g) := by
    obtain ⟨k,rfl⟩ := sur y
    refine Eq.trans ?_ (Equiv.sum_comp (MulAction.toPerm k⁻¹)
      (fun x : K ⧸ S => f ((φ x.out).val * g)))
    apply Finset.sum_congr rfl
    intro x _
    have hq : (MulAction.toPerm k⁻¹) x = (↑(k⁻¹ * x.out) : K ⧸ S) :=
      congrArg (fun a : K ⧸ S => k⁻¹ • a) (Quotient.out_eq x).symm
    change d.integrand f g (↑((φ x.out)⁻¹ * φ k)) = _
    rw [hq,hval,d.integrand_mk f hf]
    simp
  have hi (x : K ⧸ S) : Integrable (F x) d.μ :=
    ((d.integrand_continuous f hf g).comp (continuous_const_smul (φ x.out)⁻¹)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (x : K ⧸ S) : ∫ y, F x y ∂d.μ = d.term f g := by
    have h := d.invariant (φ x.out)⁻¹
    have e := integral_map (μ:=d.μ) h.measurable.aemeasurable (d.integrand_continuous f hf g).aestronglyMeasurable
    rw [h.map_eq] at e
    exact e.symm
  have h := integral_finsetSum (μ:=d.μ) Finset.univ (f:=F) (fun j _ => hi j)
  simpa only [hsum,he,integral_const,probReal_univ,one_smul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] using h.symm
#print axioms periodSum
end V1Assembly
