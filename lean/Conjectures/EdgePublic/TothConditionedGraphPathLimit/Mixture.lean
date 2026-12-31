import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Factors
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Product
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Average
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TV

noncomputable section
namespace GPath
open GPathBridge Filter Topology TothPTL MeasureTheory
open scoped Real
variable {d r : ℕ}

def bound (d : ℕ) (j : J r) := ∏ i, ((j i:ℝ)+1)^(-((d:ℝ)/2))

theorem bound_sum (hd : 3 ≤ d) : Summable (bound (r:=r) d) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  refine TothJBE.summable_pi_prod_fin
    (fun (_ : Fin r) (k : ℕ) => ((k:ℝ)+1)^(-((d:ℝ)/2)))
    (fun _ _ => by positivity) (fun _ => TothGreen.powers (by linarith only [hd']))

theorem weight_pos (z : Fin r → Y d) (j : J r) : 0 < weight z j := by
  apply Finset.prod_pos
  intro i _
  unfold rowWeight
  positivity

theorem denom_pos (hd : 3 ≤ d) (z : Fin r → Y d) : 0 < ∑' j, weight z j := by
  have hs : Summable (weight z) := by
    refine Summable.of_nonneg_of_le (fun j => (weight_pos z j).le) (fun j => ?_) (bound_sum hd)
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold rowWeight; positivity) (fun i _ => ?_)
    unfold rowWeight
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity))
  exact hs.tsum_pos (fun j => (weight_pos z j).le) (fun _ => 0) (weight_pos _ _)

lemma scaled_prod (s : Scene d r) (hv : s.Valid) (R : RWData d) (j : J r) :
    multiplier d r s.β * s.w R j = ∏ i, prob s R i (j i) := by
  have h := zero_lt_one.trans_le hv.1
  unfold multiplier Scene.w prob
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.rpow_mul_natCast h.le,mul_comm (r:ℝ)]
  rfl

lemma w_limit {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop) (R : RWData d) (j : J r)
    {z : Fin r → Y d} (hz : ∀ i a, Tendsto (fun n => (s n).off i a) atTop (𝓝 (z i a))) :
    Tendsto (fun n => multiplier d r (s n).β * (s n).w R j)
      atTop (𝓝 (normal d r * weight z j)) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin r))
    (fun i _ => prob_limit hv hb R i (j i) (hz i))
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h
  exact h.congr' (Eventually.of_forall fun n => (scaled_prod (s n) (hv n) R j).symm)

def mean (s : Scene d r) (R : RWData d) (F : J r → U d r → ℝ) :=
  ∑' j, s.w R j * ∫ ω, s.value R j (F j) ω ∂s.I.μ

def target (κ : Measure (U d r)) (z : Fin r → Y d) (F : J r → U d r → ℝ) :=
  ∑' j, weight z j * expected κ z j (F j)

theorem mixture_limit (hd : 3 ≤ d) (R : RWData d)
    {κ : Measure (W d)} [IsProbabilityMeasure κ] (hκ : IsBridge κ)
    {F : J r → U d r → ℝ} (hF : ∀ j, Test (F j))
    {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop)
    (hh : Tendsto (fun n => (s n).h/(s n).β) atTop (𝓝 0))
    {z : Fin r → Y d} (hz : ∀ i a, Tendsto (fun n => (s n).off i a) atTop (𝓝 (z i a))) :
    Tendsto (fun n => multiplier d r (s n).β * mean (s n) R F)
      atTop (𝓝 (normal d r * target (Multi.joint r κ) z F)) := by
  unfold mean target
  simp only [← tsum_mul_left, ← mul_assoc]
  refine tendsto_tsum_of_dominated_convergence (bound_sum hd) (fun j =>
    (w_limit hv hb R j hz).mul ?_) (Eventually.of_forall fun n j => ?_)
  · exact average_limit hd R (Multi.joint r κ) j (hF j) s hv hb hh
      (fun n => value_meas (s n) R j (F j) (hF j) (hv n))
      (fun hη ω hg => product_limit hd R hκ j (hF j) s hv hb hh hz hη ω hg)
  · have hnn : 0 ≤ ∏ i, prob (s n) R i (j i) :=
      Finset.prod_nonneg fun _ _ => (prob_bound _ (hv n) _ _ _).1
    rw [Real.norm_eq_abs,abs_mul,scaled_prod _ (hv n),abs_of_nonneg hnn]
    refine le_trans (mul_le_of_le_one_right hnn ?_) ?_
    · have ha : ∀ᵐ ω ∂(s n).I.μ, ‖(s n).value R j (F j) ω‖ ≤ 1 :=
        ae_of_all _ fun ω => by simpa using value_bound (s n) R j (hF j) ω
      simpa using norm_integral_le_of_norm_le_const ha
    · exact Finset.prod_le_prod₀ (fun i _ => (prob_bound _ (hv n) _ _ _).1)
        (fun i _ => (prob_bound _ (hv n) _ _ _).2)

end GPath
end
