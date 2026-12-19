module

public import EHP.DerivativeDescentStep
public import EHP.MarkedRootCoefficientMean
public import EHP.Certificates.ConditionalDescentData

@[expose] public section
noncomputable section
open Polynomial Finset Complex
open scoped ENNReal

namespace EHP.Certificates.DescentRadiusBand

/-- Keep the marked-root coefficient estimate on its own interval,
before taking a maximum over all possible marked radii. -/
theorem bound_labeled (b : DescentRadiusBand) {m : ℕ} (hm : 3≤m) (hm' : m≤17)
    (ξ : Fin m → ℂ) (hc : ∑ j, ξ j=0) (i : Fin m) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A))
    (lo : ℚ) (hlo : (lo:ℝ)*A ≤ ‖ξ i‖) (hhi : ‖ξ i‖ ≤ (b.upper:ℝ)*A)
    (hup : 0≤b.upper) (hb : 0≤b.share) (hb' : b.share<1) (hs : 0<b.remaining)
    (hnum : 1≤(m:ℚ)*(b.share/(1+((m-1:ℕ):ℚ)*b.share))*lo+(1-b.share)*b.remaining)
    (j : ℕ) (hj : j≤m) :
    ‖(labeledPolynomial ξ).coeff (m-j)‖≤(b.coefficient m j lo:ℝ)*A^j := by
  cases m with
  | zero => omega
  | succ t =>
    have hu := PeeledRoots.bounds_for_degree (t+1) (by omega) hm' ξ A hA hc hU j hj
    have halloc : 1≤((t:ℚ)+1)*(b.share/(1+(t:ℚ)*b.share))*lo+(1-b.share)*b.remaining := by
      simpa only [Nat.cast_succ,Nat.add_sub_cancel] using hnum
    have ht := peeled_translation_bound (by omega : 0<t) ξ hc i A hA hU
      (PeeledRoots.peeledRow t) (PeeledRoots.bounds_for_degree t (by omega) (by omega))
      lo b.upper b.share b.remaining hlo hhi hup hb hb' hs halloc j hj
    have hmarked := marked_root_coefficient_mean (by omega : 0<t) ξ i A hA
      (peeled_total_radius ξ A hA hc hU) lo b.upper hlo hhi j hj
    simp only [coefficient,Nat.add_sub_cancel,Rat.cast_min,min_mul_of_nonneg _ _ (pow_pos hA j).le]
    exact le_min (le_min hu ht) hmarked

end EHP.Certificates.DescentRadiusBand
