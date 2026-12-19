module

public import EHP.AnalyticTaylorSeries
public import EHP.ExteriorJacobian

@[expose] public section
noncomputable section

open Complex Filter Metric Set
open scoped Topology

namespace EHP

theorem unit_disk_mul_mem {a t : ℂ} (ha : ‖a‖≤1) (ht : t∈ball (0:ℂ) 1) :
    a*t∈ball (0:ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_mul]
  simpa only [one_mul] using mul_lt_mul' ha ht (norm_nonneg _) (by norm_num : (0:ℝ)<1)

theorem iteratedDeriv_unit_disk_dilation (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (ball (0:ℂ) 1)) (a : ℂ) (ha : ‖a‖≤1) (j : ℕ) :
    iteratedDeriv j (fun t => f (a*t)) 0 = a^j * iteratedDeriv j f 0 := by
  have h0 : (0:ℂ)∈ball 0 1 := mem_ball_self zero_lt_one
  have hdiff : ContDiffOn ℂ j f (ball (0:ℂ) 1) :=
    fun t ht => (hf t ht).contDiffAt.contDiffWithinAt
  have hh := iteratedDerivWithin_comp_const_smul h0 isOpen_ball.uniqueDiffOn hdiff a
    (fun _ ht => unit_disk_mul_mem ha ht)
  rw [mul_zero, iteratedDerivWithin_of_isOpen isOpen_ball h0,
    iteratedDerivWithin_of_isOpen isOpen_ball h0] at hh
  exact hh

/-- If two normalized inverse multipliers first differ by t^n K(t), this
determines the nth coefficient of their derivative square roots. -/
theorem exterior_sqrt_coefficient_of_contact (n : ℕ) (hn : 0<n)
    (g k H J K : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (hk : AnalyticAt ℂ k 0)
    (hH : AnalyticAt ℂ H 0) (hJ : AnalyticAt ℂ J 0) (hK : AnalyticAt ℂ K 0)
    (hH0 : H 0=1) (hJ0 : J 0=1)
    (hsH : (fun t => H t^2) =ᶠ[𝓝 0] exteriorJacobian g)
    (hsJ : (fun t => J t^2) =ᶠ[𝓝 0] exteriorJacobian k)
    (he : (fun t => g t-k t) =ᶠ[𝓝 0] (fun t => t^n*K t)) :
    iteratedDeriv n H 0/(n.factorial:ℂ) - iteratedDeriv n J 0/(n.factorial:ℂ) =
      (1-(n:ℂ))*K 0/2 := by
  let L : ℂ → ℂ := fun t => ((1-(n:ℂ))*K t-t*deriv K t)/(H t+J t)
  have hden : H 0+J 0≠0 := by rw [hH0,hJ0]; norm_num
  have hL : AnalyticAt ℂ L 0 :=
    ((analyticAt_const.mul hK).sub (analyticAt_id.mul hK.deriv)).div (hH.add hJ) hden
  have hnear : ∀ᶠ t in 𝓝 0, H t+J t≠0 := (hH.add hJ).continuousAt.eventually_ne hden
  have hLid : (fun t => H t-J t) =ᶠ[𝓝 0] (fun t => t^n*L t) := by
    filter_upwards [he, he.deriv, hsH, hsJ, hnear, hg.eventually_analyticAt,
      hk.eventually_analyticAt, hK.eventually_analyticAt] with t hval hd hsq₁ hsq₂ hd₀ hgt hkt hKt
    have hd₁ := (hgt.differentiableAt.hasDerivAt.sub hkt.differentiableAt.hasDerivAt).deriv
    have hd₂ := (((hasDerivAt_id t).pow n).mul hKt.differentiableAt.hasDerivAt).deriv
    change deriv (fun w => g w-k w) t = deriv (fun w => w^n*K w) t at hd
    change deriv (fun w => g w-k w) t = deriv g t-deriv k t at hd₁
    rw [hd₁] at hd
    change deriv (fun w : ℂ => w^n*K w) t = _ at hd₂
    rw [hd₂] at hd
    simp only [Pi.pow_apply,id_eq, mul_one] at hd
    have hpower : t*t^(n-1)=t^n := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simp [pow_succ,mul_comm]
    dsimp only [exteriorJacobian] at hsq₁ hsq₂
    dsimp only [L]
    rw [← mul_div_assoc, eq_div_iff hd₀]
    calc
      (H t-J t)*(H t+J t) = H t^2-J t^2 := by ring
      _ = (g t-k t)-t*(deriv g t-deriv k t) := by rw [hsq₁,hsq₂]; ring
      _ = t^n*((1-(n:ℂ))*K t-t*deriv K t) := by
        rw [hval,hd]
        linear_combination -(n:ℂ)*K t*hpower
  have hc := congrArg (PowerSeries.coeff n) (analyticTaylorSeries_congr _ _ hLid)
  rw [analyticTaylorSeries_sub H J hH hJ, map_sub,
    analyticTaylorSeries_mul (fun t : ℂ => t^n) L (analyticAt_id.pow n) hL,
    analyticTaylorSeries_pow (fun t : ℂ => t) analyticAt_id n, analyticTaylorSeries_id] at hc
  have hx := PowerSeries.coeff_X_pow_mul (analyticTaylorSeries L) n 0
  simp only [zero_add, analyticTaylorSeries_coeff_zero] at hx
  rw [hx] at hc
  simpa only [analyticTaylorSeries_coeff, L, zero_mul, sub_zero, hH0,hJ0,
    show (1:ℂ)+1=2 by norm_num] using hc

end EHP
