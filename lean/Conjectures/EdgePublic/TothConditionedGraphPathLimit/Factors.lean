import Conjectures.EdgePublic.TothConditionedGraphPathLimit.FddMass
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared
import Conjectures.EdgePublic.TothJointBridgesEndPieces.MeasureTVExtension

noncomputable section
namespace GPath
open GPathBridge Filter Topology TothPTL
open scoped Real

variable {d r : ℕ}

def rowWeight (z : Y d) (k : ℕ) : ℝ :=
  ((k:ℝ)+1)^(-((d:ℝ)/2)) * Real.exp (-(∑ a, (z a)^2)/(4*((k:ℝ)+1)))

def weight (z : Fin r → Y d) (j : J r) : ℝ := ∏ i, rowWeight (z i) (j i)

def normal (d r : ℕ) : ℝ := ((4*π)^(-((d:ℝ)/2)))^r

def multiplier (d r : ℕ) (β : ℝ) : ℝ := β^((r:ℝ)*((d:ℝ)/2))

def prob (s : Scene d r) (R : RWData d) (i : Fin r) (k : ℕ) : ℝ :=
  s.β^((d:ℝ)/2) * (R.ν {ξ | rwPos R (s.a i) ξ (((k:ℝ)+1)*s.β) = s.b i}).toReal

theorem prob_bound (s : Scene d r) (hv : s.Valid) (R : RWData d) (i : Fin r) (k : ℕ) :
    0 ≤ prob s R i k ∧ prob s R i k ≤ ((k:ℝ)+1)^(-((d:ℝ)/2)) := by
  have hb := zero_lt_one.trans_le hv.1
  unfold prob
  refine ⟨by positivity,?_⟩
  have hk : 0 < (k:ℝ)+1 := by positivity
  have he := TothJBE.rw_prob_eq_kernel R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_law
    (s.a i) (s.b i) (t:=((k:ℝ)+1)*s.β) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (he.le.trans
    (TothGreen.kernel_le (TothGreen.mesh_lower hv.1 k) (s.b i - s.a i))) (by positivity)) ?_
  rw [neg_div, Real.mul_rpow hk.le hb.le, mul_left_comm,
    ← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero, mul_one]

private lemma gauss (v : Y d) (k : ℕ) :
    ((k:ℝ)+1)^(-((d:ℝ)/2)) * ∏ i, Fdd.dens (v i / Real.sqrt ((k:ℝ)+1)) =
      (4*π)^(-((d:ℝ)/2)) * rowWeight v k := by
  simp only [Fdd.dens, div_pow, Real.sq_sqrt (show 0 ≤ (k:ℝ)+1 by positivity),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib,
    ← Real.rpow_mul_natCast (show 0 ≤ 4*π by positivity)]
  unfold rowWeight
  rw [show (-(1:ℝ)/2)*d = -((d:ℝ)/2) by ring, mul_left_comm]
  simp only [neg_div, div_div, mul_comm ((k:ℝ)+1) (4:ℝ)]

theorem prob_limit {s : ℕ → Scene d r} (hv : ∀ n, (s n).Valid)
    (hb : Tendsto (fun n => (s n).β) atTop atTop) (R : RWData d) (i : Fin r) (k : ℕ)
    {v : Y d} (hz : ∀ a, Tendsto (fun n => (s n).off i a) atTop (𝓝 (v a))) :
    Tendsto (fun n => prob (s n) R i k) atTop
      (𝓝 ((4*π)^(-((d:ℝ)/2)) * rowWeight v k)) := by
  let t : ℝ := (k:ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  let g := fun n => (s n).b i - (s n).a i
  have hz' (a) : Tendsto (fun n => (g n a:ℝ) / Real.sqrt (t*(s n).β))
      atTop (𝓝 (v a / Real.sqrt t)) := by
    refine ((hz a).div_const (Real.sqrt t)).congr' (Eventually.of_forall fun n => ?_)
    simp only [g,Pi.sub_apply,Int.cast_sub,Scene.off,Real.sqrt_mul ht.le,div_div]
    rw [mul_comm (Real.sqrt t)]
  rw [← gauss]
  have h := (Fdd.mass_limit R (hb.const_mul_atTop ht) (z:=g)
    (v:=fun a => v a / Real.sqrt t) hz').const_mul (t^(-((d:ℝ)/2)))
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have hβ := zero_lt_one.trans_le (hv n).1
  have hp : 0 < t*(s n).β := mul_pos ht hβ
  have he : (R.ν {ξ | rwPos R ((s n).a i) ξ (t*(s n).β) = (s n).b i}).toReal =
      TothGreen.kernel (t*(s n).β) (g n) :=
    TothJBE.rw_prob_eq_kernel R.Ξ R.ν R.N R.hN_meas R.hN0 R.hN_law _ _ hp
  unfold prob
  change t^(-((d:ℝ)/2)) * (Real.sqrt (t*(s n).β)^d * R.ν.real _) =
    (s n).β^((d:ℝ)/2) * (R.ν {ξ | rwPos R ((s n).a i) ξ (t*(s n).β) = (s n).b i}).toReal
  rw [he,Fdd.mass_eq R hp,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le,
    show (1:ℝ)/2*d = (d:ℝ)/2 by ring, Real.mul_rpow ht.le hβ.le, ← mul_assoc,
    ← mul_assoc, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero, one_mul]

end GPath
end
