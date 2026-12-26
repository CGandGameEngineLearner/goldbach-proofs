import Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Oscillation

noncomputable section
open Finset Filter
open scoped Classical
namespace BH01.Meter

private lemma meter_d2 (H : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (fun y : ℝ => H/y)) x = 2*H/x^3 := by
  have hd : deriv (fun y : ℝ => H/y) = fun y => -H/y^2 :=
    funext fun _ => deriv_const_div_id H
  rw [hd, deriv_const_div (d := fun y : ℝ => y^2) (-H) (by fun_prop) (by positivity),
    ((hasDerivAt_id' x).fun_pow 2).deriv]
  norm_num
  field_simp

private lemma meter_deriv_bounds {H L x : ℝ} (hL : 0 < L) (hx : L ≤ x) (hx' : x ≤ 4*L) :
    (Real.sqrt (|H|/L)/(8*L))^2 ≤ |deriv (deriv (fun y : ℝ => H/y)) x| ∧
      |deriv (deriv (fun y : ℝ => H/y)) x| ≤ 128*(Real.sqrt (|H|/L)/(8*L))^2 := by
  have hp := hL.trans_le hx
  rw [meter_d2 H hp, abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : 0 < x^3), div_pow, Real.sq_sqrt (by positivity)]
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hp.le hx' 3))
    calc
      _ = |H| / (4*L)^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith only [abs_nonneg H]) (by positivity)
  · refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hL.le hx 3)).trans_eq ?_
    ring

private lemma meter_cast_sum (H : ℝ) (a b : ℕ) :
    (∑ l ∈ Ioc a b, eAlt (H/l)) =
      ∑ l ∈ Ioc (a:ℤ) (b:ℤ), eAlt (H/l) := by
  refine sum_nbij' (fun l : ℕ => (l:ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_Ioc] at *
    exact_mod_cast hn
  · intro l hl
    rw [mem_Ioc] at *
    omega
  · intro n _
    simp
  · intro l hl
    rw [mem_Ioc] at hl
    omega
  · intro n _
    norm_cast

private lemma meter_raw :
    ∃ C : ℝ, 0 < C ∧ ∀ (L H : ℝ) (a b : ℕ), 0 < L → 0 < |H| →
      L ≤ a → (b:ℝ) ≤ 4*L →
      ‖∑ l ∈ Ioc a b, eAlt (H/l)‖ ≤
        C * (64*Real.sqrt (|H|/L) + 8*L / Real.sqrt (|H|/L)) := by
  obtain ⟨C,hC,hv⟩ :=
    Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum
  refine ⟨C,hC,?_⟩
  intro L H a b hL hH ha hb
  by_cases hab : a < b
  · have ha' : L ≤ ((a:ℤ):ℝ) := by exact_mod_cast ha
    have hb' : ((b:ℤ):ℝ) ≤ 4*L := by exact_mod_cast hb
    have hpos : 0 < Real.sqrt (|H|/L) := by positivity
    have hs : 0 < Real.sqrt (|H|/L)/(8*L) := by positivity
    have hint : (a:ℤ) < b := by exact_mod_cast hab
    have hc : ContDiffOn ℝ 2 (fun y : ℝ => H/y) (Set.Icc ((a:ℤ):ℝ) ((b:ℤ):ℝ)) := by
      refine contDiffOn_const.div contDiffOn_id ?_
      intro z hz
      exact (hL.trans_le (ha'.trans hz.1)).ne'
    have h := hv a b hint _ 128 (pow_pos hs 2) (by norm_num) (fun y => H/y) hc
      (fun z hz => meter_deriv_bounds hL (ha'.trans hz.1) (hz.2.trans hb'))
    rw [meter_cast_sum]
    refine h.trans ?_
    rw [Real.sqrt_sq hs.le]
    have hl : (((b:ℤ)-a:ℤ):ℝ) ≤ 4*L := by
      rw [Int.cast_sub]
      linarith only [hb',ha',hL]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc
      _ ≤ 128*(4*L)*(Real.sqrt (|H|/L)/(8*L)) + 1/(Real.sqrt (|H|/L)/(8*L)) :=
        by exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hl (by norm_num)) hs.le) le_rfl
      _ = _ := by field_simp; ring
  · rw [Ioc_eq_empty hab, sum_empty, norm_zero]
    positivity

def Recip (C : ℝ) : Prop :=
  ∀ (L H s : ℝ) (a b : ℕ), 0 < L → 0 < s → L ≤ a → (b:ℝ) ≤ 4*L →
    1 ≤ 256*(|H|/L)*s^2 → |H|/L ≤ 256*(L*s)^2 →
    ‖∑ l ∈ Ioc a b, eAlt (H/l)‖ ≤ C*L*s

lemma recip_exists : ∃ C : ℝ, 0 < C ∧ Recip C := by
  obtain ⟨C,hC,h⟩ := meter_raw
  refine ⟨1152*C,by positivity,?_⟩
  intro L H s a b hL hs ha hb hlo hhi
  have hp : 0 < |H| := by
    by_contra! hn
    rw [le_antisymm hn (abs_nonneg H)] at hlo
    norm_num at hlo
  have hf : 0 < |H|/L := by positivity
  have hi : Real.sqrt (|H|/L) ≤ 16*(L*s) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by linarith only [hhi]⟩
  have hl : 1 ≤ 16*s*Real.sqrt (|H|/L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hf.le]
    linarith only [hlo]
  have hd : 8*L/Real.sqrt (|H|/L) ≤ 128*(L*s) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hl hL.le]
  refine (h L H a b hL hp ha hb).trans ?_
  rw [show 1152*C*L*s = C*(1152*(L*s)) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [hi,hd]) hC.le

end BH01.Meter
end

noncomputable section
open Finset Filter
open scoped Classical
namespace BH01.Meter

lemma meter_freq {x D : ℝ} {h : ℕ} (hx : 1 ≤ x) (hd : x^(49/100:ℝ) ≤ D)
    (hd' : D ≤ x^(7/10:ℝ)) (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ)) :
    x^(3/10:ℝ) ≤ (h:ℝ)*x/D ∧ (h:ℝ)*x/D ≤ x^(53/100:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  constructor
  · rw [le_div_iff₀ hD]
    calc
      _ ≤ x^(3/10:ℝ) * x^(7/10:ℝ) := by gcongr
      _ = x := by rw [← Real.rpow_add hp]; norm_num
      _ ≤ _ := le_mul_of_one_le_left hp.le (by exact_mod_cast hh)
  · rw [div_le_iff₀ hD]
    calc
      _ ≤ x^(1/50:ℝ) * x := by gcongr
      _ = x^(53/100:ℝ)*x^(49/100:ℝ) := by
        rw [← Real.rpow_add hp, ← Real.rpow_add_one hp.ne']
        norm_num
      _ ≤ _ := by gcongr

private lemma mt1_scale {x D : ℝ} {q : ℕ} (hx : 1 ≤ x) (hd : x^(49/100:ℝ) ≤ D)
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ x^(1/5:ℝ)) :
    x^(29/100:ℝ) ≤ 2*(D/(2*q)) := by
  have hp := zero_lt_one.trans_le hx
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc
    _ ≤ x^(29/100:ℝ) * (2*x^(1/5:ℝ)) := by gcongr
    _ = 2*x^(49/100:ℝ) := by
      rw [mul_left_comm, ← Real.rpow_add hp]
      norm_num
    _ ≤ _ := by gcongr

private lemma mt1_floor {D : ℝ} {q a b : ℕ} (hq : 1 ≤ q) (ha : D ≤ a)
    (hb : (b:ℝ) ≤ 2*D) (hl : 1 ≤ D/(2*q)) :
    D/(2*q) ≤ ((a/q:ℕ):ℝ) ∧ ((b/q:ℕ):ℝ) ≤ 4*(D/(2*q)) := by
  have hq' : 0 < (q:ℝ) := by positivity
  have ha' : (a:ℝ) < (q:ℝ) * (((a/q:ℕ):ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ a hq
  have hb' : ((b/q:ℕ):ℝ)*(q:ℝ) ≤ b := by exact_mod_cast Nat.div_mul_le_self b q
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  constructor <;> linarith only [hl,ha,ha',hb,hb']

private lemma mt1_cost {x F L : ℝ} (hx : 1 ≤ x) (hL : x^(29/100:ℝ) ≤ 2*L)
    (hf : x^(3/10:ℝ) ≤ F) (hf' : F ≤ x^(53/100:ℝ)) :
    1 ≤ 256*(2*F)*(x^(-1/40:ℝ))^2 ∧ 2*F ≤ 256*(L*x^(-1/40:ℝ))^2 := by
  have hp := zero_lt_one.trans_le hx
  have hs : 0 < x^(-1/40:ℝ) := by positivity
  have hlo : 1 ≤ x^(3/10:ℝ)*(x^(-1/40:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    exact Real.one_le_rpow hx (by norm_num)
  have hhi : x^(53/100:ℝ) = (x^(29/100:ℝ)*x^(-1/40:ℝ))^2 := by
    rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le]
    norm_num
  constructor
  · linarith only [hlo,mul_le_mul_of_nonneg_right hf (sq_nonneg (x^(-1/40:ℝ)))]
  · have H := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hL hs.le) 2
    linarith only [hf',hhi,H,sq_nonneg (L*x^(-1/40:ℝ))]

lemma single_I {C x D : ℝ} {a b h q : ℕ} (hC : 0 < C) (hc : Recip C)
    (hx : 1 ≤ x) (hx' : 2 ≤ x^(29/100:ℝ))
    (hd : x^(49/100:ℝ) ≤ D) (hd' : D ≤ x^(7/10:ℝ))
    (ha : D ≤ a) (hb : (b:ℝ) ≤ 2*D)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ))
    (hq : 1 ≤ q) (hq' : (q:ℝ) ≤ x^(1/5:ℝ)) :
    ‖∑ l ∈ Ioc (a/q) (b/q), eAlt ((h:ℝ)*x/((q*l:ℕ):ℝ))‖ ≤
      C*D*x^(-1/40:ℝ)/q := by
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hs := mt1_scale hx hd hq hq'
  obtain ⟨hl,hu⟩ := mt1_floor hq ha hb (by linarith only [hx',hs])
  obtain ⟨hf,hf'⟩ := meter_freq hx hd hd' hh hh'
  obtain ⟨hlo,hhi⟩ := mt1_cost hx hs hf hf'
  have he : |(h:ℝ)*x/q| / (D/(2*q)) = 2*((h:ℝ)*x/D) := by
    rw [abs_of_pos (by positivity)]
    field_simp
  rw [← he] at hlo hhi
  have hbound := hc _ _ _ _ _ (by positivity) (by positivity) hl hu hlo hhi
  simp only [Nat.cast_mul, div_mul_eq_div_div]
  refine hbound.trans ?_
  have ht : 0 < C * D * x^(-1/40:ℝ)/q := by positivity
  linarith only [ht, show C*(D/(2*q))*x^(-1/40:ℝ) = (C*D*x^(-1/40:ℝ)/q)/2 by ring]

private lemma mt1_harmonic_nat (n : ℕ) :
    (∑ i ∈ Icc 1 n, 1/(i:ℝ)) ≤ 1 + Real.log n := by
  simpa only [one_div, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log n

private lemma mt1_log_le {x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hn : 1 ≤ n)
    (hle : (n:ℝ) ≤ x) : 1 + Real.log n ≤ 101*x^(1/100:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have h1 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/100)
  have h2 := (Real.log_le_log (by positivity) hle).trans
    (Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ) < 1/100))
  linarith only [h1,h2]

private lemma mt1_harmonic {x : ℝ} (hx : 1 ≤ x) :
    (∑ i ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, 1/(i:ℝ)) ≤ 101*x^(1/100:ℝ) := by
  let n := ⌊x^(1/5:ℝ)⌋₊
  have hn : 1 ≤ n := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx (by norm_num))
  have hle : (n:ℝ) ≤ x :=
    (Nat.floor_le (by positivity : 0 ≤ x^(1/5:ℝ))).trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _))
  exact (mt1_harmonic_nat n).trans (mt1_log_le hx hn hle)

lemma first_aggregate {C x D : ℝ} {a b h : ℕ} (hC : 0 < C) (hc : Recip C)
    (hx : 1 ≤ x) (hx' : 2 ≤ x^(29/100:ℝ))
    (hd : x^(49/100:ℝ) ≤ D) (hd' : D ≤ x^(7/10:ℝ))
    (ha : D ≤ a) (hb : (b:ℝ) ≤ 2*D)
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ)) (w : ℕ → ℝ)
    (hw : ∀ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, |w q| ≤ x^(1/5000:ℝ)) :
    ‖∑ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, ∑ l ∈ Ioc (a/q) (b/q),
        (w q:ℂ) * eAlt ((h:ℝ)*x/((q*l:ℕ):ℝ))‖ ≤
      101*C*D*x^(-74/5000:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  let K := x^(1/5000:ℝ) * (C*D*x^(-1/40:ℝ))
  have hK : 0 < K := by unfold K; positivity
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, K * (1/(q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq0,hq1⟩ := mem_Icc.mp hq
      have hq2 := (Nat.le_floor_iff (by positivity)).mp hq1
      have h := single_I hC hc hx hx' hd hd' ha hb hh hh' hq0 hq2
      rw [← mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_mul (hw q hq) h (norm_nonneg _) (by positivity)).trans_eq (by unfold K; ring)
    _ ≤ K * (101*x^(1/100:ℝ)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mt1_harmonic hx) hK.le
    _ = _ := by
      unfold K
      rw [show x^(-74/5000:ℝ) = x^(1/5000:ℝ)*x^(-1/40:ℝ)*x^(1/100:ℝ) by
        rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num]
      ring

end BH01.Meter

namespace BH01

theorem meter_plain :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (a b h : ℕ),
      x^(49/100:ℝ) ≤ D → D ≤ x^(7/10:ℝ) → D ≤ a → (b:ℝ) ≤ 2*D →
      1 ≤ h → (h:ℝ) ≤ x^(1/50:ℝ) →
      ‖∑ l ∈ Ioc a b, eAlt ((h:ℝ)*x/l)‖ ≤ D*x^(-1/50:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Meter.recip_exists
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 29/100)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/200)).eventually (eventually_ge_atTop C)]
    with x hx hx' hC' D a b h hd hd' ha hb hh hh'
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hv := Meter.single_I hC hc hx hx' hd hd' ha hb hh hh' (le_refl 1)
    (by simpa using Real.one_le_rpow hx (show (0:ℝ) ≤ 1/5 by norm_num))
  simp only [Nat.div_one,one_mul,Nat.cast_one,div_one] at hv
  refine hv.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC' hD.le) (by positivity)).trans_eq ?_)
  rw [mul_right_comm, ← Real.rpow_add hp]
  norm_num
  ring

theorem meter_one :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (a b h : ℕ) (w : ℕ → ℝ),
      x^(49/100:ℝ) ≤ D → D ≤ x^(7/10:ℝ) → D ≤ a → (b:ℝ) ≤ 2*D →
      1 ≤ h → (h:ℝ) ≤ x^(1/50:ℝ) →
      (∀ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, |w q| ≤ x^(1/5000:ℝ)) →
      ‖∑ q ∈ Icc 1 ⌊x^(1/5:ℝ)⌋₊, ∑ l ∈ Ioc (a/q) (b/q),
        (w q:ℂ) * eAlt ((h:ℝ)*x/((q*l:ℕ):ℝ))‖ ≤ D*x^(-1/100:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Meter.recip_exists
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 29/100)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 24/5000)).eventually (eventually_ge_atTop (101*C))]
    with x hx hx' hC' D a b h w hd hd' ha hb hh hh' hw
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hv := Meter.first_aggregate hC hc hx hx' hd hd' ha hb hh hh' w hw
  refine hv.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC' hD.le) (by positivity)).trans_eq ?_)
  rw [mul_right_comm, ← Real.rpow_add hp]
  norm_num
  ring

end BH01
end

noncomputable section
open Finset
open scoped Classical
namespace BH01.Meter

private lemma mtc_re (z : ℂ) : ‖z‖^2 = (z * star z).re := by
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma mtc_expand (A J : Finset ℕ) (z : ℕ → ℕ → ℂ) :
    (∑ m ∈ A, ‖∑ j ∈ J, z m j‖^2) ≤
      ∑ j ∈ J, ∑ k ∈ J, ‖∑ m ∈ A, z m j * star (z m k)‖ := by
  have he (m : ℕ) : ‖∑ j ∈ J, z m j‖^2 =
      ∑ j ∈ J, ∑ k ∈ J, (z m j * star (z m k)).re := by
    simp only [mtc_re,star_sum,sum_mul,mul_sum,Complex.re_sum]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← Complex.re_sum]
  exact Complex.re_le_norm _

private lemma mtc_cauchy (A T : Finset ℕ) (u : ℕ → ℝ) (z : ℕ → ℕ → ℂ) (W : ℝ)
    (hu : ∀ m ∈ A, |u m| ≤ W) :
    ‖∑ m ∈ A, ∑ l ∈ T, (u m:ℂ) * z m l‖^2 ≤
      ((A.card:ℝ) * T.card * W^2) * ∑ l ∈ T, ∑ m ∈ A, ‖z m l‖^2 := by
  let f := fun p : ℕ × ℕ => |u p.1|
  let g := fun p : ℕ × ℕ => ‖z p.1 p.2‖
  have hf : (∑ p ∈ A ×ˢ T, (f p)^2) ≤ (A.card:ℝ)*T.card*W^2 := by
    calc
      _ ≤ ∑ _p ∈ A ×ˢ T, W^2 := sum_le_sum fun p hp =>
        pow_le_pow_left₀ (abs_nonneg _) (hu p.1 (mem_product.mp hp).1) _
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
  have hg : (∑ p ∈ A ×ˢ T, (g p)^2) = ∑ l ∈ T, ∑ m ∈ A, ‖z m l‖^2 := by
    rw [sum_product, sum_comm]
  have h : ‖∑ m ∈ A, ∑ l ∈ T, (u m:ℂ)*z m l‖ ≤ ∑ p ∈ A ×ˢ T, f p * g p := by
    rw [← sum_product']
    refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun p _ => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,f,g]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
  rw [hg]
  exact mul_le_mul_of_nonneg_right hf (by positivity)

private lemma mtc_row (A J : Finset ℕ) (z : ℕ → ℕ → ℂ) {W C s : ℝ}
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hjs : 1 ≤ (J.card:ℝ)*s)
    (hc : ∀ j ∈ J, ∀ k ∈ J,
      ‖∑ m ∈ A, z m j * star (z m k)‖ ≤
        if k = j then (A.card:ℝ)*W^2 else C*(A.card:ℝ)*W^2*s) :
    (∑ m ∈ A, ‖∑ j ∈ J, z m j‖^2) ≤
      (J.card:ℝ)*((J.card:ℝ)*(1+C)*A.card*W^2*s) := by
  refine (mtc_expand _ _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  calc
    _ ≤ ∑ k ∈ J, ((if k = j then (A.card:ℝ)*W^2 else 0) + C*(A.card:ℝ)*W^2*s) := by
      refine sum_le_sum fun k hk => (hc j hj k hk).trans ?_
      split_ifs
      · exact le_add_of_nonneg_right (by positivity)
      · rw [zero_add]
    _ = (A.card:ℝ)*W^2 + (J.card:ℝ)*(C*(A.card:ℝ)*W^2*s) := by
      rw [sum_add_distrib, sum_ite_eq', ite_eq_left hj, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hjs (show 0 ≤ (A.card:ℝ)*W^2 by positivity)]

lemma shift_sq (A T J : Finset ℕ) (u : ℕ → ℝ) (z : ℕ → ℕ → ℕ → ℂ)
    {W C s : ℝ} (hu : ∀ m ∈ A, |u m| ≤ W)
    (hC : 0 ≤ C) (hs : 0 ≤ s) (hjs : 1 ≤ (J.card:ℝ)*s)
    (hc : ∀ l ∈ T, ∀ j ∈ J, ∀ k ∈ J,
      ‖∑ m ∈ A, z l m j * star (z l m k)‖ ≤
        if k = j then (A.card:ℝ)*W^2 else C*(A.card:ℝ)*W^2*s) :
    ‖∑ m ∈ A, ∑ l ∈ T, (u m:ℂ) * (∑ j ∈ J, z l m j)‖^2 ≤
      (A.card:ℝ)^2 * T.card^2 * J.card^2 * (1+C) * W^4 * s := by
  refine (mtc_cauchy A T u (fun m l => ∑ j ∈ J, z l m j) W hu).trans ?_
  have hb := sum_le_sum (s := T) (fun l hl => mtc_row A J (z l) hC hs hjs (hc l hl))
  rw [sum_const, nsmul_eq_mul] at hb
  exact (mul_le_mul_of_nonneg_left hb (by positivity :
    0 ≤ (A.card:ℝ) * T.card * W^2)).trans_eq (by ring)

end BH01.Meter
end

noncomputable section
open Finset Filter
open scoped Classical
namespace BH01.Meter

structure Spacing (x : ℝ) (N K Q : ℕ) : Prop where
  pos : 1 ≤ Q
  cut : K*Q ≤ 6*N
  diag : 1 ≤ (Q:ℝ)*x^(-1/50:ℝ)
  lo : (N:ℝ) * x^(-1/10:ℝ) ≤ K
  hi : (K:ℝ) * Q ≤ 6*(N:ℝ)*x^(-2/25:ℝ)

lemma spacing_exists {x : ℝ} {N : ℕ} (hx : 1 ≤ x) (hn : x^(1/10:ℝ) ≤ 2*N) :
    ∃ K Q : ℕ, Spacing x N K Q := by
  have hp := zero_lt_one.trans_le hx
  let K := ⌈(N:ℝ) * x^(-1/10:ℝ)⌉₊
  let Q := ⌈x^(1/50:ℝ)⌉₊
  have h1 : 1 ≤ (2*(N:ℝ)) * x^(-1/10:ℝ) := by
    rw [show (-1/10:ℝ) = -(1/10) by ring, Real.rpow_neg hp.le, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr hn
  have h2 := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/50)
  have hlo : (N:ℝ) * x^(-1/10:ℝ) ≤ K := Nat.le_ceil _
  have hq : x^(1/50:ℝ) ≤ Q := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ 3 * ((N:ℝ)*x^(-1/10:ℝ)) := by
    have h : (K:ℝ) < (N:ℝ)*x^(-1/10:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,h1]
  have hq' : (Q:ℝ) ≤ 2 * x^(1/50:ℝ) := by
    have h : (Q:ℝ) < x^(1/50:ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h,h2]
  have hu : (K:ℝ)*Q ≤ 6*(N:ℝ)*x^(-2/25:ℝ) := by
    refine (mul_le_mul hk' hq' (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    rw [show x^(-2/25:ℝ) = x^(-1/10:ℝ)*x^(1/50:ℝ) by rw [← Real.rpow_add hp]; norm_num]
    ring
  refine ⟨K,Q,?_,?_,?_,hlo,hu⟩
  · exact_mod_cast (h2.trans hq)
  · have hx' := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num : (-2/25:ℝ) ≤ 0)
    exact_mod_cast hu.trans (mul_le_of_le_one_right (by positivity) hx')
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [← Real.rpow_add hp]
    norm_num

private lemma mts_index {j k Q : ℕ} (hj : j ∈ range Q) (hk : k ∈ range Q) (hne : k ≠ j) :
    1 ≤ |(k:ℝ)-j| ∧ |(k:ℝ)-j| ≤ Q := by
  have hj' : (j:ℝ) < Q := Nat.cast_lt.mpr (mem_range.mp hj)
  have hk' : (k:ℝ) < Q := Nat.cast_lt.mpr (mem_range.mp hk)
  constructor
  · rcases lt_or_gt_of_ne hne with h|h
    · have h' : (k:ℝ)+1 ≤ j := by exact_mod_cast h
      exact le_trans (by linarith only [h']) (neg_le_abs _)
    · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
      exact le_trans (by linarith only [h']) (le_abs_self _)
  · exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (Nat.cast_nonneg _)).trans hk'.le,
        (sub_le_self _ (Nat.cast_nonneg _)).trans hj'.le⟩

lemma shift_diff {x : ℝ} {N K Q j k l : ℕ} (H : Spacing x N K Q)
    (hj : j ∈ range Q) (hk : k ∈ range Q) (hne : k ≠ j)
    (hn : 0 < l - j*K) (hr : 0 < l - k*K) :
    (N:ℝ)*x^(-1/10:ℝ) ≤ |((l-j*K:ℕ):ℝ) - ((l-k*K:ℕ):ℝ)| ∧
      |((l-j*K:ℕ):ℝ) - ((l-k*K:ℕ):ℝ)| ≤ 6*(N:ℝ)*x^(-2/25:ℝ) := by
  have h1 : j*K ≤ l := by omega
  have h2 : k*K ≤ l := by omega
  have he : |((l-j*K:ℕ):ℝ) - ((l-k*K:ℕ):ℝ)| = (K:ℝ)*|(k:ℝ)-j| := by
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul,
      show (l:ℝ) - j*K - ((l:ℝ) - k*K) = (K:ℝ)*(k-j:ℝ) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [he]
  obtain ⟨hl,hu⟩ := mts_index hj hk hne
  exact ⟨H.lo.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hl),
    (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans H.hi⟩

private lemma mts_scale_eq {P D M N n r : ℝ} (hP : 0 < P)
    (hd : 0 < D) (hm : 0 < M) (hN : 0 < N) (hn : 0 < n) (hr : 0 < r) :
    |P/n-P/r|/M = P/D * (D/(M*N)) * (|n-r|/N) * (N^2/(n*r)) := by
  rw [show P/n-P/r = P*(r-n)/(n*r) by field_simp,
    abs_div, abs_mul, abs_of_pos hP, abs_sub_comm r n, abs_of_pos (by positivity : 0 < n*r)]
  field_simp

private lemma mts_low {x P D M N n r : ℝ} (hx : 0 < x) (hP : 0 < P)
    (hd : 0 < D) (hm : 0 < M) (hN : 0 < N) (hn : 0 < n) (hr : 0 < r)
    (hf : x^(3/10:ℝ) ≤ P/D) (hd' : M*N ≤ 2*D)
    (hn' : n ≤ 2*N) (hr' : r ≤ 2*N)
    (hlo : N*x^(-1/10:ℝ) ≤ |n-r|) :
    x^(1/5:ℝ)/8 ≤ |P/n-P/r|/M := by
  have hl : (1:ℝ)/2 ≤ D/(M*N) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hd'])
  have hl' : x^(-1/10:ℝ) ≤ |n-r|/N := (le_div_iff₀ hN).mpr (by rwa [mul_comm])
  have hl'' : (1:ℝ)/4 ≤ N^2/(n*r) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul hn' hr' hr.le (by positivity)]
  rw [mts_scale_eq hP hd hm hN hn hr]
  calc
    _ = x^(3/10:ℝ)*(1/2)*x^(-1/10:ℝ)*(1/4) := by
      rw [show x^(1/5:ℝ) = x^(3/10:ℝ)*x^(-1/10:ℝ) by rw [← Real.rpow_add hx]; norm_num]
      ring
    _ ≤ _ := by gcongr

private lemma mts_high {x P D M N n r : ℝ} (hx : 0 < x) (hP : 0 < P)
    (hd : 0 < D) (hm : 0 < M) (hN : 0 < N) (hn : N ≤ n) (hr : N ≤ r)
    (hf : P/D ≤ x^(53/100:ℝ)) (hd' : D ≤ 4*M*N)
    (hhi : |n-r| ≤ 6*N*x^(-2/25:ℝ)) :
    |P/n-P/r|/M ≤ 24*x^(9/20:ℝ) := by
  have hn0 := hN.trans_le hn
  have hr0 := hN.trans_le hr
  have hu : D/(M*N) ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hd'])
  have hu' : |n-r|/N ≤ 6*x^(-2/25:ℝ) :=
    (div_le_iff₀ hN).mpr (by linarith only [hhi])
  have hu'' : N^2/(n*r) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [sq]; exact mul_le_mul hn hr hN.le hn0.le)
  rw [mts_scale_eq hP hd hm hN hn0 hr0]
  calc
    _ ≤ x^(53/100:ℝ)*4*(6*x^(-2/25:ℝ))*1 := by gcongr
    _ = _ := by
      rw [show x^(9/20:ℝ) = x^(53/100:ℝ)*x^(-2/25:ℝ) by rw [← Real.rpow_add hx]; norm_num]
      ring

private lemma mts_cost {x F M : ℝ} (hx : 1 ≤ x)
    (hm : x^(49/100:ℝ) ≤ 4*M^2) (hf : x^(1/5:ℝ)/8 ≤ F) (hf' : F ≤ 24*x^(9/20:ℝ)) :
    1 ≤ 256*F*(x^(-1/50:ℝ))^2 ∧ F ≤ 256*(M*x^(-1/50:ℝ))^2 := by
  have hp := zero_lt_one.trans_le hx
  have hlo : 1 ≤ x^(1/5:ℝ)*(x^(-1/50:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    exact Real.one_le_rpow hx (by norm_num)
  have hhi : x^(9/20:ℝ) = x^(49/100:ℝ)*(x^(-1/50:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp]
    norm_num
  constructor
  · linarith only [hlo,mul_le_mul_of_nonneg_right hf (sq_nonneg (x^(-1/50:ℝ)))]
  · linarith only [hf',hhi,mul_le_mul_of_nonneg_right hm (sq_nonneg (x^(-1/50:ℝ))),
      sq_nonneg (M*x^(-1/50:ℝ))]

lemma diff_cost {x D : ℝ} {M N n r h : ℕ}
    (hx : 1 ≤ x) (hd : x^(49/100:ℝ) ≤ D) (hd' : D ≤ x^(7/10:ℝ))
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ))
    (hN : 1 ≤ N) (hNM : N ≤ M)
    (hdlo : D ≤ 4*(M:ℝ)*N) (hdhi : (M:ℝ)*N ≤ 2*D)
    (hn : n ∈ Ioc N (2*N)) (hr : r ∈ Ioc N (2*N))
    (hlo : (N:ℝ)*x^(-1/10:ℝ) ≤ |(n:ℝ)-r|)
    (hhi : |(n:ℝ)-r| ≤ 6*(N:ℝ)*x^(-2/25:ℝ)) :
    1 ≤ 256*(|(h:ℝ)*x/n-(h:ℝ)*x/r|/M)*(x^(-1/50:ℝ))^2 ∧
    |(h:ℝ)*x/n-(h:ℝ)*x/r|/M ≤ 256*((M:ℝ)*x^(-1/50:ℝ))^2 := by
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  have hN' : 0 < (N:ℝ) := by positivity
  have hM' : 0 < (M:ℝ) := by exact_mod_cast (hN.trans hNM)
  have hm : x^(49/100:ℝ) ≤ 4*(M:ℝ)^2 := by
    rw [sq, ← mul_assoc]
    exact hd.trans (hdlo.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNM) (by positivity)))
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  obtain ⟨hl',hu'⟩ := mem_Ioc.mp hr
  have hn0 : (N:ℝ) ≤ n := by exact_mod_cast hl.le
  have hr0 : (N:ℝ) ≤ r := by exact_mod_cast hl'.le
  obtain ⟨hf,hf'⟩ := meter_freq hx hd hd' hh hh'
  refine mts_cost hx hm ?_ ?_
  · exact mts_low hp (by positivity) hD hM' hN' (hN'.trans_le hn0) (hN'.trans_le hr0)
      hf hdhi (by exact_mod_cast hu) (by exact_mod_cast hu') hlo
  · exact mts_high hp (by positivity) hD hM' hN' hn0 hr0 hf' hdlo hhi

end BH01.Meter
end

noncomputable section
open Finset Filter
open scoped Classical
namespace BH01.Meter

def row (P : ℝ) (a b m n : ℕ) : ℂ :=
  if a < m*n ∧ m*n ≤ b then eAlt (P/((m*n:ℕ):ℝ)) else 0

def point (P : ℝ) (a b N : ℕ) (v : ℕ → ℝ) (m n : ℕ) : ℂ :=
  if n ∈ Ioc N (2*N) then (v n:ℂ)*row P a b m n else 0

private lemma mtr_phase (x y : ℝ) : eAlt x * star (eAlt y) = eAlt (x-y) := by
  rw [eAlt, eAlt, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,eAlt]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
  ring

private lemma mtr_term (P : ℝ) (a b m n r : ℕ) :
    row P a b m n * star (row P a b m r) =
    if (a < m*n ∧ m*n ≤ b) ∧ (a < m*r ∧ m*r ≤ b) then
      eAlt ((P/n-P/r)/m) else 0 := by
  by_cases hn : a < m*n ∧ m*n ≤ b
  · by_cases hr : a < m*r ∧ m*r ≤ b
    · simp only [row, ite_eq_left hn, ite_eq_left hr, ite_eq_left (And.intro hn hr),
        mtr_phase, Nat.cast_mul]
      congr 1
      ring
    · simp [row,hr]
  · simp [row,hn]

private lemma mtr_interval (a b M : ℕ) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ((Ioc M (2*M)).filter fun m =>
      (a < m*n ∧ m*n ≤ b) ∧ (a < m*r ∧ m*r ≤ b)) =
      Ioc (max M (max (a/n) (a/r))) (min (2*M) (min (b/n) (b/r))) := by
  ext m
  rw [mem_filter, mem_Ioc, mem_Ioc, ← Nat.div_lt_iff_lt_mul hn, ← Nat.div_lt_iff_lt_mul hr,
    ← Nat.le_div_iff_mul_le hn, ← Nat.le_div_iff_mul_le hr]
  omega

private lemma mtr_sum (P : ℝ) (a b M : ℕ) {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    (∑ m ∈ Ioc M (2*M), row P a b m n * star (row P a b m r)) =
    ∑ m ∈ Ioc (max M (max (a/n) (a/r))) (min (2*M) (min (b/n) (b/r))),
      eAlt ((P/n-P/r)/m) := by
  simp_rw [mtr_term]
  rw [← sum_filter, mtr_interval a b M hn hr]

private lemma mtr_diag {W : ℝ} (hW : 0 ≤ W)
    (P : ℝ) (a b M N : ℕ) (v : ℕ → ℝ) (hv : ∀ n ∈ Ioc N (2*N), |v n| ≤ W) (n : ℕ) :
    ‖∑ m ∈ Ioc M (2*M), point P a b N v m n * star (point P a b N v m n)‖ ≤
      ((Ioc M (2*M)).card:ℝ)*W^2 := by
  have he (m : ℕ) : ‖point P a b N v m n‖ ≤ W := by
    unfold point row
    split_ifs with hn hm
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,eAlt_norm,mul_one]
      exact hv n hn
    · rw [mul_zero,norm_zero]
      exact hW
    · rw [norm_zero]
      exact hW
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun m _ => ?_)
  rw [norm_mul,norm_star,← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (he m) _

private lemma mtr_corr {W R P : ℝ} (hW : 0 ≤ W) (hR : 0 ≤ R)
    {a b M N n r : ℕ} (v : ℕ → ℝ) (hv : ∀ i ∈ Ioc N (2*N), |v i| ≤ W)
    (h : n ∈ Ioc N (2*N) → r ∈ Ioc N (2*N) →
      ‖∑ m ∈ Ioc M (2*M), row P a b m n * star (row P a b m r)‖ ≤ R) :
    ‖∑ m ∈ Ioc M (2*M), point P a b N v m n * star (point P a b N v m r)‖ ≤
      W^2*R := by
  by_cases hn : n ∈ Ioc N (2*N)
  · by_cases hr : r ∈ Ioc N (2*N)
    · have he (m : ℕ) : point P a b N v m n * star (point P a b N v m r) =
          ((v n:ℂ)*star (v r:ℂ)) * (row P a b m n * star (row P a b m r)) := by
        rw [point, point, ite_eq_left hn, ite_eq_left hr, star_mul]
        ring
      simp_rw [he, ← mul_sum]
      rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,sq]
      exact mul_le_mul (mul_le_mul (hv n hn) (hv r hr) (abs_nonneg _) hW)
        (h hn hr) (norm_nonneg _) (by positivity)
    · simp only [point, ite_eq_right hr, star_zero, mul_zero, sum_const_zero, norm_zero]
      positivity
  · simp only [point, ite_eq_right hn, zero_mul, sum_const_zero, norm_zero]
    positivity

lemma shifted_corr {x D C : ℝ} {M N a b h K Q : ℕ}
    (hC : 0 < C) (hc : Recip C) (hx : 1 ≤ x)
    (hd : x^(49/100:ℝ) ≤ D) (hd' : D ≤ x^(7/10:ℝ))
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ))
    (hN : 1 ≤ N) (hNM : N ≤ M)
    (hdlo : D ≤ 4*(M:ℝ)*N) (hdhi : (M:ℝ)*N ≤ 2*D)
    (H : Spacing x N K Q)
    (v : ℕ → ℝ) (hv : ∀ i ∈ Ioc N (2*N), |v i| ≤ x^(1/5000:ℝ))
    (l j k : ℕ) (hj : j ∈ range Q) (hk : k ∈ range Q) :
    ‖∑ m ∈ Ioc M (2*M), point (h*x) a b N v m (l-j*K) *
      star (point (h*x) a b N v m (l-k*K))‖ ≤
      if k = j then ((Ioc M (2*M)).card:ℝ)*(x^(1/5000:ℝ))^2 else
        C*((Ioc M (2*M)).card:ℝ)*(x^(1/5000:ℝ))^2*x^(-1/50:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  by_cases hkj : k = j
  · rw [hkj,ite_eq_left rfl]
    exact mtr_diag (by positivity) _ _ _ _ _ v hv _
  rw [ite_eq_right hkj, Nat.card_Ioc, show 2*M-M=M by omega]
  let n := l-j*K
  let r := l-k*K
  have hM := hN.trans hNM
  have hM' : 0 < (M:ℝ) := by positivity
  rw [show C*(M:ℝ)*(x^(1/5000:ℝ))^2*x^(-1/50:ℝ) =
      (x^(1/5000:ℝ))^2 * (C*(M:ℝ)*x^(-1/50:ℝ)) by ring]
  refine mtr_corr (by positivity) (by positivity) v hv ?_
  intro hn hr
  have hn0 : 0 < n := (Nat.zero_le N).trans_lt (mem_Ioc.mp hn).1
  have hr0 : 0 < r := (Nat.zero_le N).trans_lt (mem_Ioc.mp hr).1
  obtain ⟨hl,hu⟩ := shift_diff H hj hk hkj hn0 hr0
  obtain ⟨hlo,hhi⟩ := diff_cost hx hd hd' hh hh' hN hNM hdlo hdhi hn hr hl hu
  rw [mtr_sum _ _ _ _ hn0 hr0]
  refine hc _ _ _ _ _ hM' (by positivity) ?_ ?_ hlo hhi
  · exact Nat.cast_le.mpr (le_max_left _ _)
  · have hh1 : (min (2*M) (min (b/n) (b/r)) : ℕ) ≤ 4*M :=
      (min_le_left _ _).trans (by omega)
    exact_mod_cast hh1

end BH01.Meter
end

noncomputable section
open Finset Filter
open scoped Classical
namespace BH01.Meter

def bilinear (P : ℝ) (a b M N : ℕ) (u v : ℕ → ℝ) : ℂ :=
  ∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
    if a < m*n ∧ m*n ≤ b then
      (u m:ℂ) * (v n:ℂ) * eAlt (P/((m*n:ℕ):ℝ)) else 0

private lemma mtb_shift (P : ℝ) (a b m N d : ℕ) (u v : ℕ → ℝ) (hd : d ≤ 6*N) :
    (∑ n ∈ Ioc N (2*N), (u m:ℂ)*point P a b N v m n) =
      ∑ l ∈ Icc 1 (8*N), (u m:ℂ)*point P a b N v m (l-d) := by
  let U := (Icc 1 (8*N)).filter fun l => l-d ∈ Ioc N (2*N)
  calc
    _ = ∑ l ∈ U, (u m:ℂ)*point P a b N v m (l-d) := by
      refine sum_nbij' (fun n => n+d) (fun l => l-d) ?_ ?_ ?_ ?_ ?_
      · intro n hn
        refine mem_filter.mpr ⟨mem_Icc.mpr ?_, by simpa only [Nat.add_sub_cancel] using hn⟩
        rw [mem_Ioc] at hn
        omega
      · exact fun l hl => (mem_filter.mp hl).2
      · intro n _
        simp
      · intro l hl
        have hh := (mem_Ioc.mp (mem_filter.mp hl).2).1
        omega
      · intro n _
        simp
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro l hl h'
      have hnot : l-d ∉ Ioc N (2*N) := fun hh => h' (mem_filter.mpr ⟨hl,hh⟩)
      rw [point, ite_eq_right hnot, mul_zero]

private lemma mtb_identity {x : ℝ} {N K Q : ℕ} (H : Spacing x N K Q)
    (P : ℝ) (a b M : ℕ) (u v : ℕ → ℝ) :
    (Q:ℂ) * bilinear P a b M N u v =
      ∑ m ∈ Ioc M (2*M), ∑ l ∈ Icc 1 (8*N),
        (u m:ℂ) * ∑ j ∈ range Q, point P a b N v m (l-j*K) := by
  rw [bilinear, mul_sum]
  refine sum_congr rfl fun m _ => ?_
  calc
    _ = ∑ _j ∈ range Q, ∑ n ∈ Ioc N (2*N), (u m:ℂ)*point P a b N v m n := by
      rw [sum_const,card_range,nsmul_eq_mul]
      refine congrArg ((Q:ℂ)*·) (sum_congr rfl fun n hn => ?_)
      rw [point, ite_eq_left hn, row]
      split_ifs
      · ring
      · rw [mul_zero, mul_zero]
    _ = ∑ j ∈ range Q, ∑ l ∈ Icc 1 (8*N),
        (u m:ℂ)*point P a b N v m (l-j*K) := by
      refine sum_congr rfl fun j hj => mtb_shift P a b m N (j*K) u v ?_
      rw [mul_comm]
      exact (Nat.mul_le_mul_left K (mem_range.mp hj).le).trans H.cut
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

private lemma mtb_cs {x D C : ℝ} {M N h K Q : ℕ}
    (hC : 0 < C) (hc : Recip C) (hx : 1 ≤ x)
    (hd : x^(49/100:ℝ) ≤ D) (hd' : D ≤ x^(7/10:ℝ))
    (hh : 1 ≤ h) (hh' : (h:ℝ) ≤ x^(1/50:ℝ))
    (hN : 1 ≤ N) (hNM : N ≤ M)
    (hdlo : D ≤ 4*(M:ℝ)*N) (hdhi : (M:ℝ)*N ≤ 2*D)
    (H : Spacing x N K Q) (a b : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ j ∈ Ioc M (2*M), |u j| ≤ x^(1/5000:ℝ))
    (hv : ∀ j ∈ Ioc N (2*N), |v j| ≤ x^(1/5000:ℝ)) :
    ‖bilinear (h*x) a b M N u v‖^2 ≤
      64*((M:ℝ)*N)^2*(1+C)*(x^(1/5000:ℝ))^4*x^(-1/50:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  have hQ : 0 < (Q:ℝ) := Nat.cast_pos.mpr H.pos
  have hs := shift_sq (Ioc M (2*M)) (Icc 1 (8*N)) (range Q) u
    (fun l m j => point (h*x) a b N v m (l-j*K))
    hu hC.le (by positivity : 0 ≤ x^(-1/50:ℝ))
    (by rw [card_range]; exact H.diag)
    (fun l _ j hj k hk =>
      shifted_corr hC hc hx hd hd' hh hh' hN hNM hdlo hdhi H v hv l j k hj hk)
  rw [← mtb_identity H, norm_mul, Complex.norm_natCast, mul_pow, Nat.card_Ioc,
    show 2*M-M=M by omega, Nat.card_Icc, Nat.add_sub_cancel,card_range] at hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Q:ℝ)^2)
  refine hs.trans_eq ?_
  push_cast
  ring

private lemma mtb_combine {x D C S U : ℝ}
    (hx : 1 ≤ x) (hD : 0 < D) (hC : 0 < C) (hU : 0 ≤ U) (hu : U ≤ 2*D)
    (hl : 256*(1+C) ≤ x^(1/5000:ℝ))
    (hs : S^2 ≤ 64*U^2*(1+C)*(x^(1/5000:ℝ))^4*x^(-1/50:ℝ)) :
    S ≤ D*x^(-19/2000:ℝ) := by
  have hp := zero_lt_one.trans_le hx
  apply le_of_sq_le_sq _ (by positivity)
  refine hs.trans ?_
  calc
    _ ≤ 64*(2*D)^2*(1+C)*(x^(1/5000:ℝ))^4*x^(-1/50:ℝ) := by gcongr
    _ = (256*(1+C))*D^2*(x^(1/5000:ℝ))^4*x^(-1/50:ℝ) := by ring
    _ ≤ x^(1/5000:ℝ)*D^2*(x^(1/5000:ℝ))^4*x^(-1/50:ℝ) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_comm (x^(1/5000:ℝ)) (D^2), mul_assoc (D^2), mul_assoc (D^2),
        ← Real.rpow_mul_natCast hp.le, ← Real.rpow_mul_natCast hp.le,
        ← Real.rpow_add hp, ← Real.rpow_add hp]
      norm_num

end BH01.Meter

namespace BH01

theorem meter_two :
    ∀ᶠ x : ℝ in atTop, ∀ (D : ℝ) (a b h M N : ℕ) (u v : ℕ → ℝ),
      x^(49/100:ℝ) ≤ D → D ≤ x^(7/10:ℝ) → D ≤ a → (b:ℝ) ≤ 2*D →
      1 ≤ h → (h:ℝ) ≤ x^(1/50:ℝ) →
      1 ≤ N → N ≤ M → x^(1/10:ℝ) ≤ 2*N →
      D ≤ 4*(M:ℝ)*N → (M:ℝ)*N ≤ 2*D →
      (∀ j ∈ Ioc M (2*M), |u j| ≤ x^(1/5000:ℝ)) →
      (∀ j ∈ Ioc N (2*N), |v j| ≤ x^(1/5000:ℝ)) →
      ‖∑ m ∈ Ioc M (2*M), ∑ n ∈ Ioc N (2*N),
        if a < m*n ∧ m*n ≤ b then
          (u m:ℂ) * (v n:ℂ) * eAlt ((h:ℝ)*x/((m*n:ℕ):ℝ)) else 0‖ ≤
        D*x^(-19/2000:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Meter.recip_exists
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5000)).eventually (eventually_ge_atTop (256*(1+C)))]
    with x hx hl D a b h M N u v hd hd' _ _ hh hh' hN hNM hn hdlo hdhi hu hv
  have hp := zero_lt_one.trans_le hx
  have hD : 0 < D := lt_of_lt_of_le (by positivity) hd
  obtain ⟨K,Q,H⟩ := Meter.spacing_exists hx hn
  exact Meter.mtb_combine hx hD hC (by positivity) hdhi hl
    (Meter.mtb_cs hC hc hx hd hd' hh hh' hN hNM hdlo hdhi H a b u v hu hv)

end BH01
end
