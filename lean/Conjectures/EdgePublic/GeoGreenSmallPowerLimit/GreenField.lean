import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.GreenPair
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Packing

noncomputable section
namespace GLim.Heat
open MeasureTheory Set Filter Topology Metric
open scoped Real

theorem field_pair_lower {a δ : ℝ} (ha : 0 < a) (hd : 0 < δ) (hd1 : δ ≤ 1)
    {n : ℕ} (x : Fin n → Y) (I : Finset (Fin n)) :
    ((∑ i ∈ I, ∑ j ∈ I, g ((1+δ)*a/2) (dot (x i) (x j))) -
      (I.card:ℝ)^2*Real.exp (-a*δ/2))/(4*a) ≤ ∫ w, field a x I w ^ 2 ∂μ := by
  let p (i j : Fin n) (w : Y) := g a (dot w (x i)) * g a (dot w (x j))
  have hp (i j : Fin n) : Integrable (p i j) μ := by
    apply ci
    unfold p dot g
    fun_prop
  have he (w : Y) : field a x I w ^ 2 = ∑ i ∈ I, ∑ j ∈ I, p i j w := by
    rw [sq,field,Finset.sum_mul]
    simp only [Finset.mul_sum,p]
  simp_rw [he]
  rw [integral_finsetSum I (fun i _ => integrable_finsetSum I (fun j _ => hp i j))]
  have ehr (i : Fin n) : (∫ w, ∑ j ∈ I, p i j w ∂μ) = ∑ j ∈ I, ∫ w, p i j w ∂μ :=
    integral_finsetSum I (fun j _ => hp i j)
  simp_rw [ehr]
  have hl : (∑ i ∈ I, ∑ j ∈ I, (g ((1+δ)*a/2) (dot (x i) (x j)) -
      Real.exp (-a*δ/2))/(4*a)) ≤ ∑ i ∈ I, ∑ j ∈ I, ∫ w, p i j w ∂μ :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_lower ha hd hd1 (x i) (x j)
  simpa only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    sq, mul_assoc] using hl

end GLim.Heat
end
