import Conjectures.TriangleLogSaving.Gr05.Final

-- Adapted from our verified GR05 Far for prefixes as short as N/4.
/- Uses the registry seed EstermannAlmostAllPolylog Vaughan estimate (OpenAI,
openai/math EgyptianFractions, Apache 2.0). The denominator argument and
prime-power correction below adapt that seed's minor arc proof. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace AsymG.WideAux
open Crown
open Conjectures.Goldbach.EstermannAlmostAllPolylog_aux
open OAI.Problem337.Vaughan

private theorem farRat {N d : ℕ} {α : ℝ} {k m : ℕ} (hk : m+1 ≤ k)
    (hα : ∀ (q : ℕ) (a : ℤ), 0 < q → (q:ℝ) ≤ (rack N)^k →
      (rack N)^k < (N:ℝ) * |α*q-(a:ℝ)|) (hd : 0 < d)
    (hd' : (d : ℝ) ≤ rack N) (hT : 1 ≤ rack N) (hsize : rack N ^ m ≤ N)
    (j : ℕ) : ∃ s : ℚ, rack N ^ m ≤ s.den ∧
      (s.den : ℝ) ≤ N / rack N ^ m ∧
      |α + j / (d : ℝ) - s.num / (s.den : ℝ)| ≤ 1 / (s.den : ℝ)^2 := by
  let T := rack N
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have dp : (0 : ℝ) < d := by positivity
  let B := ⌊(N : ℝ) / T^m⌋₊
  have hB : 0 < B := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr hsize)
  obtain ⟨s, hs, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le (α + j / (d : ℝ)) hB
  have qp : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.pos
  have qb : (s.den : ℝ) ≤ B := by exact_mod_cast hq
  rw [Rat.cast_def] at hs
  refine ⟨s, ?_, qb.trans (Nat.floor_le (by positivity)), hs.trans
    (one_div_le_one_div_of_le (by positivity) ?_)⟩
  · by_contra! hsmall
    have hh := hα (s.den*d) (s.num*d-(j:ℤ)*s.den) (Nat.mul_pos s.pos hd) (by
      rw [Nat.cast_mul]
      calc (s.den:ℝ) * d ≤ T^m*T := mul_le_mul hsmall.le hd' dp.le (by positivity)
           _ = T^(m+1) := (pow_succ T m).symm
           _ ≤ T^k := pow_le_pow_right₀ hT hk)
    push_cast at hh
    have eq : α * (s.den * (d : ℝ)) - (s.num*d - (j:ℝ)*s.den) =
        (α + j / (d:ℝ) - s.num / (s.den:ℝ)) * (s.den*d) := by field_simp; ring
    rw [eq, abs_mul, abs_of_pos (mul_pos qp dp)] at hh
    have hb : (N:ℝ) ≤ ((B:ℝ)+1)*T^m :=
      ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one ((N:ℝ)/T^m))).le
    apply hh.not_ge
    calc
      _ ≤ (((B:ℝ)+1)*T^m) * (1 / (((B:ℝ)+1)*s.den) * (s.den*d)) := by gcongr
      _ = T^m*d := by field_simp
      _ ≤ T^m*T := by gcongr
      _ = T^(m+1) := (pow_succ T m).symm
      _ ≤ T^k := pow_le_pow_right₀ hT hk
  · rw [sq]
    gcongr
    linarith

private theorem farNum {x q T L : ℝ} (hx : 0 < x) (ht : 1 ≤ T)
    (hl : 1 ≤ L) (hl' : 2000000 * L^4 ≤ T)
    (hsmall : T^50 ≤ x^(1/5:ℝ)) (hq : T^100 ≤ q) (hu : q ≤ x/T^100) :
    (16200 * L^4 * approximationEnvelope x q + 2 * √x * L) * T^20 ≤ x/30 := by
  have tp : 0 < T := by linarith
  have qp : 0 < q := lt_of_lt_of_le (by positivity) hq
  have h1 : x / √q ≤ x / T^50 := by
    apply div_le_div_of_nonneg_left hx.le (by positivity)
    rw [Real.le_sqrt (by positivity) qp.le, ← pow_mul]
    exact hq
  have h2 : x^(4/5:ℝ) ≤ x / T^50 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc _ ≤ x^(4/5:ℝ) * x^(1/5:ℝ) := by gcongr
         _ = x := by rw [← Real.rpow_add hx]; norm_num
  have h3 : √(x*q) ≤ x / T^50 := by
    rw [Real.sqrt_le_iff, div_pow, ← pow_mul]
    refine ⟨by positivity, ?_⟩
    rw [le_div_iff₀ (by positivity), mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mp hu) hx.le
  have h4 : √x ≤ x / T^50 := by
    apply le_trans _ h2
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le
      ((one_le_pow₀ ht (n := 100)).trans (hq.trans
        (hu.trans (div_le_self hx.le (one_le_pow₀ ht))))) (by norm_num)
  have h5 : L ≤ L^4 := le_self_pow₀ hl (by decide)
  unfold approximationEnvelope
  calc
    _ ≤ (16200 * L^4 * (x/T^50 + x/T^50 + x/T^50) + 2*(x/T^50)*L^4)*T^20 := by gcongr
    _ = x * (48602 * L^4) / T^30 := by field_simp; ring
    _ ≤ x/30 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [le_self_pow₀ ht (show 30 ≠ 0 by decide)]) hx.le
private theorem farBridge (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    let w := fun k : ℕ => if k.Prime then Real.log (k : ℝ) else 0
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ):ℂ)*Complex.I)
    ‖∑ k ∈ Finset.range (n+1), ((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ ≤
      2 * Real.sqrt n * Real.log n := by
  intro w e
  have hnon (k : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt k - w k := by
    by_cases hk : k.Prime <;> simp [w,hk,ArithmeticFunction.vonMangoldt_apply_prime]
  calc
    _ ≤ ∑ k ∈ Finset.range (n+1), ‖((ArithmeticFunction.vonMangoldt k - w k : ℝ):ℂ) * e ((k:ℝ)*t)‖ := norm_sum_le _ _
    _ = ∑ k ∈ Finset.range (n+1), (ArithmeticFunction.vonMangoldt k - w k) := by
      simp only [norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnon _)]
    _ = Chebyshev.psi n - Chebyshev.theta n := by
      rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
      simp [Chebyshev.psi,Chebyshev.theta,w,Finset.sum_filter,Finset.sum_sub_distrib]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hn)

private theorem farPref : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α →
    ∀ d : ℕ, 0 < d → (d:ℝ) ≤ rack N → ∀ j n : ℕ, N ≤ 4*n → n ≤ 15*N →
    ‖∑ z ∈ range (n+1), (pw z : ℂ) * wave (α + j/(d:ℝ)) z‖ * rack N^20 ≤ (N:ℝ)/2 := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := ((isLittleO_log_rpow_rpow_atTop (4:ℝ)
    (by norm_num : (0:ℝ)<1/10000)).comp_tendsto ht).bound
      (by norm_num : (0:ℝ)<1/32000000)
  obtain ⟨M,hM⟩ := eventually_atTop.mp eventually_vonMangoldt_sum_log_bound
  have hT : Tendsto rack atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).comp ht
  filter_upwards [hs, eventually_ge_atTop (4*M), eventually_ge_atTop (16:ℕ), hT.eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2] with N hs hM' hN ht4 hlog
  intro α ha d hd hd' j n hn hn'
  change 2 ≤ log N at hlog
  have hn0 : 1 ≤ n := by omega
  have hp : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have np : (0:ℝ) < n := by positivity
  have hnN : (N:ℝ) ≤ 4*n := by exact_mod_cast hn
  have hn2 : (N:ℝ) ≤ (n:ℝ)^2 := by
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    nlinarith only [hnN,h4]
  have hn15 : (n:ℝ) ≤ 15*N := by exact_mod_cast hn'
  have ht1 : 1 ≤ rack N := Real.one_le_rpow hp (by norm_num)
  have size : rack N^101 ≤ (N:ℝ) := by
    unfold rack
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (1/10000:ℝ)*(↑(101:ℕ)) ≤ 1)).trans (Real.rpow_one _).le
  have small : rack N^50 ≤ (n:ℝ)^(1/5:ℝ) := by
    calc
      _ ≤ (N:ℝ)^(1/10:ℝ) := by
        unfold rack
        rw [← Real.rpow_mul_natCast (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hp (by norm_num)
      _ ≤ ((n:ℝ)^2)^(1/10:ℝ) := Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
      _ = _ := by rw [← Real.rpow_natCast_mul (by positivity)]; norm_num
  have hl : 1 ≤ log n := by
    have h := hlog.trans (Real.log_le_log (by positivity) hn2)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h]
  have hl' : 2000000 * (log n)^4 ≤ rack N := by
    have hh := Real.log_le_log np (show (n:ℝ) ≤ (N:ℝ)^2 by
      nlinarith only [hn15,show (15:ℝ) ≤ N by exact_mod_cast (show 15 ≤ N by omega)])
    rw [Real.log_pow] at hh
    push_cast at hh
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ log n) hh 4
    change ‖(log N)^(4:ℝ)‖ ≤ _ * ‖rack N‖ at hs
    norm_num [abs_of_nonneg (by linarith : 0 ≤ log N), Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ rack N)] at hs
    linarith only [hpow, hs]
  unfold Far at ha
  have hk : 102 ≤ (500:ℕ) := by decide
  generalize (500:ℕ) = k at ha hk
  obtain ⟨s,hq,hu,happ⟩ := farRat (N:=N) (α:=α) (d:=d) (m:=101) (k:=k) hk ha hd hd' ht1 size j
  have hu' : (s.den:ℝ) ≤ n / rack N ^ 100 := by
    refine hu.trans ?_
    rw [show (101:ℕ) = 100+1 by decide, pow_succ, mul_comm, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith only [ht4])).mpr
      (by nlinarith only [hnN,ht4,np])) (pow_nonneg (zero_le_one.trans ht1) 100)
  have hq' := (pow_le_pow_right₀ ht1 (by decide : (100:ℕ) ≤ 101)).trans hq
  have hqn : s.den ≤ n := by
    exact_mod_cast hu'.trans (div_le_self np.le (one_le_pow₀ ht1))
  let t := α + j/(d:ℝ)
  let f (u : ℕ → ℝ) := ∑ z ∈ range (n+1), (u z : ℂ) * wave t z
  have hv := hM n (by omega) t s.num s.den s.pos s.isCoprime_num_den happ hqn
  have eq : f ArithmeticFunction.vonMangoldt = weightedSum (Ioc 0 n)
      (fun k => OAI.Problem337.VaughanBilinear.phase (t*k)) ArithmeticFunction.vonMangoldt := by
    dsimp [f,wave,weightedSum,OAI.Problem337.VaughanBilinear.phase]
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le n)]
    simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,zero_add, Real.fourierChar_apply]
  rw [← eq] at hv
  have err : ‖f ArithmeticFunction.vonMangoldt - f pw‖ ≤ 2 * √n * log n := by
    simpa only [f, pw, wave, ← sum_sub_distrib, ← sub_mul, ← Complex.ofReal_sub,
      mul_comm t] using farBridge n hn0 t
  have tri := norm_sub_le (f ArithmeticFunction.vonMangoldt) (f ArithmeticFunction.vonMangoldt - f pw)
  rw [sub_sub_cancel] at tri
  exact (mul_le_mul_of_nonneg_right (tri.trans (add_le_add hv err))
    (pow_nonneg (zero_le_one.trans ht1) 20)).trans
      ((farNum np ht1 hl hl' small hq' hu').trans (by linarith only [hn15]))

private def phFar (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * (2 * Real.pi * Complex.I))

private theorem farChar (d : ℕ) (hd : 0 < d) (x : ℤ) :
    ∑ j ∈ range d, phFar (x / (d:ℝ)) ^ j = if (d:ℤ) ∣ x then (d:ℂ) else 0 := by
  have dp : (0:ℝ) < d := by positivity
  have one (t : ℝ) : phFar t = 1 ↔ ∃ k : ℤ, t = k := by
    rw [phFar, Complex.exp_eq_one_iff]
    refine exists_congr fun k => ?_
    have hn : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [mul_left_inj' hn]
    norm_cast
  have iffD : phFar (x / (d:ℝ)) = 1 ↔ (d:ℤ) ∣ x := by
    rw [one, dvd_def]
    refine exists_congr fun k => ?_
    rw [div_eq_iff dp.ne', mul_comm]
    norm_cast
  split_ifs with h
  · simp [iffD.mpr h]
  rw [geom_sum_eq (mt iffD.mp h)]
  have hp : phFar (x / (d:ℝ)) ^ d = phFar x := by
    unfold phFar
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    have : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [hp, (one x).mpr ⟨x,rfl⟩, sub_self, zero_div]

private theorem farId (s : Finset ℕ) (α : ℝ) (d : ℕ) (hd : 0 < d) (b : ℤ) :
    (d:ℂ) * (∑ z ∈ s.filter (fun (z : ℕ) => (d:ℤ) ∣ (z:ℤ)+b), (pw z : ℂ) * wave α z) =
    ∑ j ∈ range d, phFar (b / (d:ℝ)) ^ j *
      ∑ z ∈ s, (pw z : ℂ) * wave (α + j/(d:ℝ)) z := by
  rw [sum_filter, mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm (s := range d)]
  refine sum_congr rfl fun z _ => ?_
  calc
    _ = (∑ j ∈ range d, phFar (((z:ℤ)+b : ℤ) / (d:ℝ)) ^ j) * ((pw z:ℂ) * wave α z) := by
      rw [farChar d hd]
      split <;> simp
    _ = _ := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_left_comm _ (pw z : ℂ), mul_left_comm (phFar (b / (d:ℝ)) ^ j) (pw z : ℂ)]
      apply congrArg ((pw z : ℂ) * ·)
      unfold phFar wave
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      push_cast
      apply congrArg Complex.exp
      ring

theorem farWide : ∀ᶠ N : ℕ in atTop, ∀ α : ℝ, Far N α → ∀ lo hi : ℕ, N ≤ 2*lo → hi ≤ 15*N → ∀ (d : ℕ) (b : ℤ), 0 < d → (d:ℝ) ≤ rack N →
  ‖∑ z ∈ (Icc lo hi).filter (fun (z : ℕ) => (d:ℤ) ∣ (z:ℤ)+b), (pw z : ℂ) * wave α z‖ * (rack N)^20 ≤ N := by
  filter_upwards [farPref, eventually_ge_atTop (4:ℕ)] with N pref hN
  intro α hα l u hl hu d b hd hd'
  specialize pref α
  generalize Far N α = F at pref hα
  by_cases hlu : l ≤ u
  · have dp : (0:ℝ) < d := by positivity
    have ht : 0 ≤ rack N ^ 20 := by positivity
    have bound (j : ℕ) :
        ‖phFar (b / (d:ℝ)) ^ j *
          ∑ z ∈ Icc l u, (pw z : ℂ) * wave (α + j/(d:ℝ)) z‖ * rack N^20 ≤ N := by
      have he (t : ℝ) : ‖phFar t‖ = 1 := by
        unfold phFar
        rw [← mul_assoc, Complex.norm_exp]
        simp
      rw [norm_mul, norm_pow, he, one_pow, one_mul]
      have eq : Icc l u = Ico l (u+1) := by ext; simp
      rw [eq, sum_Ico_eq_sub _ (by omega)]
      have low := pref hα d hd hd' j (l-1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ l)] at low
      apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) ht).trans
      rw [add_mul]
      exact (add_le_add (pref hα d hd hd' j u (by omega) hu) low).trans (by linarith)
    apply le_of_mul_le_mul_left _ dp
    rw [← mul_assoc, ← Complex.norm_natCast (n:=d), ← norm_mul, farId _ _ d hd b]
    apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) ht).trans
    rw [sum_mul]
    exact (sum_le_sum (s := range d) (fun j _ => bound j)).trans (by simp)
  · simp [Icc_eq_empty_of_lt (lt_of_not_ge hlu)]

end AsymG.WideAux
