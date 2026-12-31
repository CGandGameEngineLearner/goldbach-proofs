
import Mathlib.Data.Finsupp.Encodable
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.EulerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Partition a principal orbit according to the valuation vector. The
measure input concerns individual compact unit cosets. No infinite product
formula or interchange of a sum with an integral is assumed. -/
noncomputable section
open Filter Topology
namespace LanglandsAutomorphic.TateAndAdjoint

open MeasureTheory
namespace Euler
variable {ι F A K : Type*} [Field F] [CommRing A] [Algebra F A]
  [CommGroup K] [TopologicalSpace K] [MeasurableSpace K] {D : AdelicData F A}
  (M : DegreeModel D K) (μ : Measure K) (χ : K → ℂ) (f : A → ℂ)

abbrev Fiber (deg : (ι →₀ ℤ) → ℤ) (n : ℤ) := ↥(deg ⁻¹' {n})

variable {deg : (ι →₀ ℤ) → ℤ}
  (route : ∀ n : ℤ, K → Fˣ → Fiber deg n) (w : ℂ)

def block (n : ℤ) (d : Fiber deg n) (k : K) :=
  ∑' x : ↥(route n k ⁻¹' {d}),
    (w ^ n * (f ((M.lift n k : A) * algebraMap F A (x.val : F)) * χ k))

omit [MeasurableSpace K] in
theorem partition (hf : f ∈ D.S) (n : ℤ) (k : K) :
    HasSum (fun d => block M χ f route w n d k)
      (w ^ n * (theta F f (M.lift n k) * χ k)) := by
  have h : Summable (fun x : Fˣ => f ((M.lift n k : A) * algebraMap F A (x : F))) :=
    (D.summable hf (M.lift n k)).comp_injective (Units.val_injective (α := F))
  exact ((h.hasSum.mul_right (χ k)).mul_left (w ^ n)).tsum_fiberwise (route n k)

/-- Absolute convergence on each degree and the product measure
normalization on a *single* valuation stratum. -/
structure UnitIntegrals (T : Tensor ι) : Prop where
  measurable : ∀ n d, AEStronglyMeasurable (block M χ f route w n d) μ
  absolute : ∀ n, ∑' d, ∫⁻ k, ‖block M χ f route w n d k‖ₑ ∂μ ≠ ⊤
  compact_integral : ∀ n d, (∫ k, block M χ f route w n d k ∂μ) = T.mass d.val

variable [Countable ι] {T : Tensor ι}

theorem degree_sum (hf : f ∈ D.S) (H : UnitIntegrals M μ χ f route w T) (n : ℤ) :
    w ^ n * M.coefficient μ f χ n = ∑' d : Fiber deg n, T.mass d.val := by
  unfold DegreeModel.coefficient
  rw [← integral_const_mul]
  have e (k : K) := (partition M χ f route w hf n k).tsum_eq
  simp_rw [← e]
  rw [integral_tsum (H.measurable n) (H.absolute n)]
  exact tsum_congr (H.compact_integral n)

theorem euler_product (hf : f ∈ D.S) (H : UnitIntegrals M μ χ f route w T)
    (h : Summable T.mass) {L : ι → ℂ} (hl : ∀ v, HasSum (T.b v) (L v)) :
    HasProd L (∑' n, w ^ n * M.coefficient μ f χ n) := by
  have e := (h.hasSum.tsum_fiberwise deg).tsum_eq
  simp_rw [degree_sum M μ χ f route w hf H]
  rw [e]
  exact T.factorization h.hasSum hl

theorem global_product {z u : ℂ} (hf : f ∈ D.S)
    (H : UnitIntegrals M μ χ f route (z * u ^ M.δ) T) (h : Summable T.mass)
    {L : ι → ℂ} (hl : ∀ v, HasSum (T.b v) (L v)) :
    M.globalZ μ f χ z u = ∏' v, L v := by
  have Hs : HasSum (fun n => (z * u ^ M.δ) ^ n * M.coefficient μ f χ n) (∑' x, T.mass x) :=
    (h.hasSum.tsum_fiberwise deg).congr_fun (degree_sum M μ χ f route _ hf H)
  exact ((M.sum_iff μ f χ z u _).mpr Hs).tsum_eq.trans (T.factorization h.hasSum hl).tprod_eq.symm

end Euler

end LanglandsAutomorphic.TateAndAdjoint

