import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Green
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PotSquare
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairConv

noncomputable section
namespace GSQ
open Set MeasureTheory Filter Topology Real Metric

def lapY (H : ℂ → ℂ → ℝ) (p q : ℂ) : ℝ := lap (H p) q
def lapPair (H : ℂ → ℂ → ℝ) (p q : ℂ) : ℝ := lap (fun z => lapY H z q) p

structure GreenPairData (H : ℂ → ℂ → ℝ) (c : ℂ) (D : ℝ) : Prop where
  row : ∀ p, ContDiff ℝ 2 (H p)
  row_zero : ∀ p, Tendsto (H p) (cocompact ℂ) (𝓝 0)
  row_cut : ∀ p q, q ∉ ball c D → lapY H p q = 0
  col : ∀ q, ContDiff ℝ 2 (fun p => lapY H p q)
  col_zero : ∀ q, Tendsto (fun p => lapY H p q) (cocompact ℂ) (𝓝 0)
  col_cut : ∀ p q, p ∉ ball c D → lapPair H p q = 0
  joint : Measurable (Function.uncurry (lapY H))
  bound : ∃ B : ℝ, ∀ p q, ‖lapY H p q‖ ≤ B

namespace Green

variable {n : ℕ} {R D C : ℝ} {c : ℂ} {H : ℂ → ℂ → ℝ}

lemma support_of_ball {f : ℂ → ℝ} (hf : ∀ p, p ∉ ball c D → f p = 0) : HasCompactSupport f := by
  refine (isCompact_closedBall c D).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal ?_ isClosed_closedBall
  exact fun z hz => ball_subset_closedBall (by
    by_contra hn
    exact hz (hf z hn))

lemma row_comp (h : GreenPairData H c D) (p : ℂ) : HasCompactSupport (lap (H p)) :=
  support_of_ball (h.row_cut p)

lemma col_comp (h : GreenPairData H c D) (q : ℂ) :
    HasCompactSupport (lap (fun p => lapY H p q)) :=
  support_of_ball (c := c) (D := D) fun p hp => h.col_cut p q hp

lemma nu_const_mul (x : Fin n → ℂ) (R A : ℝ) (f : ℂ → ℝ) :
    nu x R (fun p => A * f p) = A * nu x R f := by
  simp only [nu, mul_assoc, integral_const_mul, Finset.mul_sum, mul_sub]

lemma nu_integral (x : Fin n → ℂ) (R : ℝ) (K : ℂ → ℂ → ℝ)
    (hk : ∀ p, Integrable (K p))
    (hint : Integrable (fun z : ℂ × ℂ => K z.1 z.2 * rho R z.1) (volume.prod volume)) :
    nu x R (fun p => ∫ q, K p q) = ∫ q : ℂ, nu x R (fun p => K p q) := by
  have hi : Integrable (Function.uncurry (fun p q => K p q * rho R p)) (volume.prod volume) := hint
  have he : (∫ p : ℂ, (∫ q, K p q) * rho R p) =
      ∫ q, ∫ p : ℂ, K p q * rho R p := by
    simpa only [integral_mul_const] using integral_integral_swap hi
  have hs (i : Fin n) (_ : i ∈ Finset.univ) := hk (x i)
  simp only [nu]
  rw [he, integral_sub (integrable_finsetSum _ hs) (by exact hi.integral_prod_right), integral_finsetSum _ hs]

lemma int_weighted (hR : 0 < R) (x : Fin n → ℂ) (C : ℝ)
    (h : GreenPairData H c D)
    (hf : IntegrableOn (fun p => (pot x R C p)^2) (ball c D)) :
    Integrable (fun z : ℂ × ℂ => pot x R C z.2 * lapY H z.1 z.2 * rho R z.1)
      (volume.prod volume) := by
  let F := pot x R C
  let t := ball c D
  have : IsFiniteMeasure (volume.restrict t) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : Integrable (t.indicator fun p => |F p|) :=
    (integrable_indicator_iff measurableSet_ball).mpr (pair_abs_int (F := F) hf)
  obtain ⟨B,hB⟩ := h.bound
  refine (((rho_int hR).mul_prod hi).mul_const B).mono' ?_ ?_
  · exact ((((pot_measurable x R C).comp measurable_snd).mul h.joint).mul
      ((contRho R).measurable.comp measurable_fst)).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    change ‖F z.2 * lapY H z.1 z.2 * rho R z.1‖ ≤
      rho R z.1 * t.indicator (fun p => |F p|) z.2 * B
    by_cases ht : z.2 ∈ t
    · rw [Set.indicator_of_mem ht, norm_mul, norm_mul, Real.norm_of_nonneg (rho_pos R _).le,
        Real.norm_eq_abs (F z.2)]
      calc
        _ = rho R z.1 * |F z.2| * ‖lapY H z.1 z.2‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hB _ _) (mul_nonneg (rho_pos R _).le (abs_nonneg _))
    · rw [Set.indicator_of_notMem ht, h.row_cut _ _ ht]
      simp

end Green

open Green

theorem green_pair {n : ℕ} (x : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hn : (n:ℝ) = R^2)
    (C : ℝ) {H : ℂ → ℂ → ℝ} {c : ℂ} {D : ℝ}
    (h : GreenPairData H c D)
    (hf : IntegrableOn (fun p => (pot x R C p)^2) (ball c D)) :
    (∫ q, ∫ p, pot x R C q * (pot x R C p * lapPair H p q)) =
      (2 * Real.pi)^2 * nu x R (fun p => nu x R (H p)) := by
  let F := pot x R C
  have hrow (p : ℂ) : (∫ q, F q * lapY H p q) = 2 * Real.pi * nu x R (H p) :=
    green_pot x hR hn C (h.row p) (h.row_zero p) (row_comp h p)
  have hcol (q : ℂ) : (∫ p, F p * lapPair H p q) = 2 * Real.pi * nu x R (fun p => lapY H p q) :=
    green_pot x hR hn C (h.col q) (h.col_zero q) (col_comp h q)
  have hs := nu_integral x R (fun p q => F q * lapY H p q)
    (fun p => green_pot_int x R C (h.row p) (row_comp h p)) (int_weighted hR x C h hf)
  simp only [hrow,nu_const_mul] at hs
  change (∫ q, ∫ p, F q * (F p * lapPair H p q)) = _
  simp only [integral_const_mul,hcol]
  rw [show (fun q => F q * (2 * Real.pi * nu x R (fun p => lapY H p q))) =
      (fun q => 2 * Real.pi * (F q * nu x R (fun p => lapY H p q))) from
      funext fun _ => mul_left_comm _ _ _,integral_const_mul,← hs,sq]
  ring

end GSQ
