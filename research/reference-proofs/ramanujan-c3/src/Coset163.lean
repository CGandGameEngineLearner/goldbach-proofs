import LocalAdj163
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {G : Type} [Group G] {F : Horosphere r N}

namespace Iw
variable (A : Iw F G)

variable [TopologicalSpace G] [IsTopologicalGroup G]
  (ho : IsOpen (A.K : Set G)) (hc : IsCompact (A.K : Set G))

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
include ho hc in
theorem coset_integral (f : G ⧸ A.K → ℂ) (s : Finset (G ⧸ A.K))
    (hf : ∀ q ∉ s, f q = 0) :
    (∫ g : G, f ↑g ∂μ) = (μ.real (A.K : Set G) : ℂ) * ∑ q ∈ s, f q := by
  let D := fun q : G ⧸ A.K => (fun g => q.out⁻¹ * g) ⁻¹' (A.K : Set G)
  have hd (q : G ⧸ A.K) (g : G) : g ∈ D q ↔ q = ↑g := by
    change q.out⁻¹ * g ∈ A.K ↔ _
    rw [← QuotientGroup.eq,show (↑q.out : G ⧸ A.K) = q from Quotient.out_eq q]
  have hm (q) : MeasurableSet (D q) :=
    (ho.preimage (continuous_const.mul continuous_id)).measurableSet
  have he (q) : μ (D q) = μ (A.K : Set G) := measure_preimage_mul μ _ _
  let t := fun q => (D q).indicator (fun _ => f q)
  have hp : (fun g : G => f ↑g) = fun g => ∑ q ∈ s, t q g := by
    funext g
    by_cases hg : (↑g : G ⧸ A.K) ∈ s
    · rw [Finset.sum_eq_single_of_mem _ hg]
      · exact (indicator_of_mem ((hd _ g).mpr rfl) (fun _ => f ↑g)).symm
      · exact fun q _ h => indicator_of_notMem (mt (hd q g).mp h) _
    · rw [hf _ hg, Finset.sum_eq_zero]
      exact fun q h => indicator_of_notMem (fun e => hg ((hd q g).mp e ▸ h)) _
  have hi (q) : Integrable (t q) μ := by
    apply (integrable_indicator_iff (hm q)).mpr
    exact integrableOn_const (by rw [he]; exact (hc.measure_lt_top (μ := μ)).ne)
  rw [hp,integral_finsetSum s (fun q _ => hi q),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  dsimp only [t]
  rw [integral_indicator (hm q),setIntegral_const,Complex.real_smul,Measure.real,he]
  rfl
#print axioms coset_integral
