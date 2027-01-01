import Conjectures.EdgePublic.GeoSobolevLogQuadrature.MoveSpike

noncomputable section
namespace GSQ
namespace Move
open MeasureTheory Metric Finset

variable {R W : ℝ} (m : Move R W) {n : ℕ} (x : Fin n → ℂ)

lemma pot_eq (hn : (n:ℝ) = R^2) (c : ℝ) (p : ℂ) :
    pot x R c p = (∑ i, g (x i) p) - ambient R p + (c + R^2*(Real.log R + Real.log 2)) := by
  simp only [pot,hn,g_symm _ p,ambient]
  unfold g
  ring

lemma pot_pair (hn : (n:ℝ) = R^2) (c : ℝ) :
    (∫ p, pot x R c p * m.e p) =
      (∑ i, m.E (x i)) - ∫ p, ambient R p * m.e p := by
  have hg (i : Fin n) (_ : i ∈ univ) :
      Integrable (fun p => g (x i) p * m.e p) :=
    m.e_int (f:=g (x i)) ((g_ok m.hR).row _)
  have h1 := integrable_finsetSum _ hg
  have h2 := m.e_int (f:=ambient R) (ambient_int m.hR)
  have h3 := m.e_integrable.const_mul (c + R^2*(Real.log R + Real.log 2))
  have he (p : ℂ) : pot x R c p * m.e p =
      ((∑ i, g (x i) p * m.e p) - ambient R p * m.e p) +
      (c + R^2*(Real.log R + Real.log 2)) * m.e p := by
    rw [pot_eq x hn c,add_mul,sub_mul,sum_mul]
  have h12 : Integrable (fun p => (∑ i, g (x i) p * m.e p) - ambient R p * m.e p) :=
    h1.sub h2
  simp only [he]
  rw [integral_add h12 h3,integral_sub h1 h2,
    integral_finsetSum _ hg,integral_const_mul,m.e_zero,mul_zero,add_zero]
  rfl

lemma discrete :
    (∑ i, ∑ j, ellDelta m.η W m.y m.l (x i) (x j)) =
      score R x - score R (m.tx ∘ x) + 2 * ((n:ℝ)-1) * (∑ i, m.v (x i)) := by
  simp only [ellDelta,score,v,Function.comp_def,tx,sum_sub_distrib]
  ring

theorem identity (hn : (n:ℝ) = R^2) (c : ℝ) :
    pairVal x R (ellDelta m.η W m.y m.l) =
      score R x - score R (m.tx ∘ x) - 2 * (∑ i, m.v (x i)) +
        2 * (∫ p, pot x R c p * m.e p) + (∑ i, m.ψ (x i)) + nu x R m.ψ := by
  have he : (fun p q => ellDelta m.η W m.y m.l q p) = ellDelta m.η W m.y m.l :=
    funext fun q => funext fun p => m.delta_symm p q
  rw [pair_expand x m.delta_ok,he,m.discrete,m.row_delta_integral,m.pot_pair x hn c,nu]
  simp only [m.row_delta_v,sum_sub_distrib,← mul_sum,hn]
  ring

end Move
end GSQ
