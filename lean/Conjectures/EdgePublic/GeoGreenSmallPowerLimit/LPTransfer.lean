import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.ChartBound
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.Asymptotic
import Conjectures.EdgePublic.GeoGreenSmallPowerLimit.PoissonLP

noncomputable section
namespace GLim.Heat
open MeasureTheory Filter Topology Real Tri
open scoped Real SchwartzMap

def rate (v : ℝ) := b*v/(2*π)
lemma rate_pos {v : ℝ} (hv : 0 < v) : 0 < rate v := by
  have := PS.b_pos
  unfold rate
  positivity

def eff (k δ : ℝ) := 4*k*(mass ((2+δ)*k) - exp (-k*δ/2))

lemma eff_limit {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun k => eff k δ) atTop (𝓝 (2/(2+δ))) := by
  have h := ((mass_asymptotic (show 0 < 2+δ by positivity)).sub
    (decay_linear (show 0 < δ/2 by positivity))).const_mul 4
  rw [sub_zero,show 4*(1/(2*(2+δ))) = 2/(2+δ) by field_simp; norm_num] at h
  exact h.congr fun k => by unfold eff; rw [show -k*δ/2 = -(δ/2*k) by ring]; ring

private lemma normalize {n k m p u f e δ : ℝ} (hn : 0 < n) (hk : 0 < k) (hp : 0 ≤ p)
    (hh : (2*f/b+1-u) * (m * (mass ((2+e)*k) - exp (-k*e/2))) -
      (π * (2*(b*n/(4*π))/k) * f / (2*b^2) +
       (m + 2*(b*n/(4*π))/k)*δ) ≤ mass (2*k) * p) :
    (2*f/b+1-u) * (m/n) * eff k e - f/b - (4*k*(m/n) + 2*b/π)*δ ≤ p/n := by
  have hb := PS.b_pos
  have hh' := hh.trans (mul_le_mul_of_nonneg_right (mass_le (by positivity)) hp)
  have h := mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 4*k/n)
  unfold eff
  convert h using 1 <;> field_simp <;> ring

namespace Samples
variable {C c v : ℝ} (s : Samples C)

def densityCost (c v : ℝ) (j : ℕ) :=
  pairs (rate v*s.n j) (s.x j) (s.I c j) / s.n j

private lemma patch (hc : 0 < c) (hv : 0 < v) (f : 𝓢(ℂ, ℝ))
    (hr : ∀ x y, ‖x‖ = ‖y‖ → f x = f y) (hf : ∀ z, f z ≤ exp (-v*‖z‖^2))
    (hft : ∀ w, 0 ≤ FT f w) {δ k ε : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (hk : 0 < k) (he : 0 < ε) :
    EventuallyBelow ((2*FT f 0/b+1-f 0)*eff k δ - FT f 0/b - (4*k+2*b/π)*ε)
      (s.densityCost c v) := by
  obtain ⟨R,hR,hp⟩ := LP.lower hr hft he
  have hb := PS.b_pos
  have ht := s.density hc
  have ht' := (((ht.const_mul (2*FT f 0/b+1-f 0)).mul_const (eff k δ)).sub_const
    (FT f 0/b)).sub (((ht.const_mul (4*k)).add_const (2*b/π)).mul_const ε)
  simp only [mul_one] at ht'
  refine EventuallyBelow.of_limit ht' ?_
  filter_upwards [s.large'.eventually (eventually_ge_atTop (R^2*2*π*k/b))] with j hj
  have hn := s.pos j
  let H := √(b*s.n j/(4*π))
  have hH : 0 < H := by unfold H; positivity
  have hH' : H^2 = b*s.n j/(4*π) := sq_sqrt (by positivity)
  have hR' : R ≤ √(2*H^2/k) := by
    rw [le_sqrt hR.le (by positivity),hH']
    change R^2*2*π*k/b ≤ (s.n j:ℝ) at hj
    field_simp at hj ⊢
    linarith
  have h₀ : 0 ≤ 2*FT f 0/b := div_nonneg (mul_nonneg (by norm_num) (hft _)) hb.le
  have hp' := hp _ hR' (s.n j) (s.I c j)
  simp only [sq_sqrt (by positivity : 0 ≤ 2*H^2/k),sub_sub] at hp'
  have h := average_chart hv hH hk hd hd1 hf h₀ (s.x j) (s.I c j) hp'
  rw [show 2*v*H^2 = rate v*s.n j by rw [hH',rate]; ring,hH'] at h
  exact normalize hn hk (Finset.sum_nonneg fun _ _ => field_nonneg _ _ _ _) h

theorem density_lower (hc : 0 < c) (hv : 0 < v) (ha : aux) :
    EventuallyBelow (thetaSum v) (s.densityCost c v) := by
  obtain ⟨f,hr,hf,hft,_,h₀⟩ := aux_poisson ha hv
  let A := 2*FT f 0/b+1-f 0
  have h₁ : thetaSum v = A*(2/(2+0)) - FT f 0/b := by
    unfold A
    rw [add_zero,div_self (by norm_num : (2:ℝ) ≠ 0),mul_one,mul_div_assoc]
    linarith
  rw [h₁]
  have h₂ : Tendsto (fun δ : ℝ => A*(2/(2+δ)) - FT f 0/b) (𝓝[>] 0)
      (𝓝 (A*(2/(2+0)) - FT f 0/b)) := by
    apply ContinuousWithinAt.tendsto
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := norm_num))
  refine EventuallyBelow.close h₂ ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hd hd1
  refine EventuallyBelow.close (((eff_limit hd).const_mul A).sub_const (FT f 0/b)) ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have ht := (tendsto_const_nhds (x := A * eff k δ - FT f 0/b)).sub
    ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (4*k+2*b/π))
  rw [mul_zero,sub_zero] at ht
  refine EventuallyBelow.close ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact s.patch hc hv f hr hf hft hd (le_of_lt hd1) hk he

private lemma power_shift (hc : 0 < c) (hv : 0 < v) {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1)
    (ha : aux) (h : rate v = (1+δ)*c/2) :
    EventuallyBelow (thetaSum v/(16*c) - (1/(2*c))^2/4) (s.power c) := by
  have hl := s.density_lower hc hv ha
  have he := (decay_linear (show 0 < δ*c/2 by positivity)).comp s.large'
  have he' := (tendsto_const_nhds (x := (2:ℝ))).div_atTop cut_large
  have ht := ((((tendsto_const_nhds (x := thetaSum v)).sub he).div_const (16*c)).sub_const
    ((1/(2*c))^2/4)).sub he'
  simp only [sub_zero] at ht
  intro r hr
  obtain ⟨z,hz,hz'⟩ := exists_between hr
  have hz₀ : thetaSum v - (z-r)*(16*c) < thetaSum v := by
    exact sub_lt_self _ (by have := sub_pos.mpr hz; positivity)
  filter_upwards [hl _ hz₀,ht.eventually (lt_mem_nhds hz')] with j hj hj'
  refine lt_of_lt_of_le ?_ (s.pair_bound hc hd hd1 j)
  have heq : (1+δ)*(c*s.n j)/2 = rate v*s.n j := by rw [h]; ring
  rw [heq]
  change z < (thetaSum v - s.n j * exp (-(δ*c/2*s.n j)))/(16*c) -
    (1/(2*c))^2/4 - 2/cutSize j at hj'
  unfold densityCost pairs field at hj
  have he₁ := (div_lt_div_of_pos_right hj (show 0 < 16*c by positivity))
  rw [sub_div, mul_div_cancel_right₀ _ (by positivity : (16:ℝ)*c ≠ 0)] at he₁
  rw [sub_div] at hj' ⊢
  linarith only [hj',he₁]

theorem power_lower (hv : 0 < v) (ha : aux) :
    EventuallyBelow (profile v) (s.power (rate v)) := by
  have hc := rate_pos hv
  have h₀ : profile v = thetaSum ((1+0)*(v/2))/(16*rate v) - (1/(2*rate v))^2/4 := by
    have := PS.b_pos
    rw [add_zero,one_mul,profile,rate]
    field_simp
    ring
  rw [h₀]
  have ht : ContinuousAt (fun δ : ℝ => thetaSum ((1+δ)*(v/2))) 0 :=
    (thetaSum_cont (show 0 < (1+0)*(v/2) by positivity)).comp
      (f := fun δ : ℝ => (1+δ)*(v/2)) (by fun_prop)
  refine EventuallyBelow.close
    ((ht.continuousWithinAt (s := Set.Ioi 0) |>.tendsto.div_const (16*rate v)).sub_const
      ((1/(2*rate v))^2/4)) ?_
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hd hd1
  change 0 < δ at hd
  exact s.power_shift hc (by positivity) hd (le_of_lt hd1) ha (by unfold rate; ring)

end Samples
end GLim.Heat
end
