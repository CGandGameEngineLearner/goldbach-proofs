import Conjectures.TriangleLogSaving.Gu01

-- Adapted from our GU06 upper bound, using Gu01 by kamyururi.
open Finset Real Filter
open scoped Classical
noncomputable section
namespace ShiftR

def sky (n : ℕ) (l : ℝ) (D : Finset ℤ) := (Finset.range n).filter fun (x : ℕ) =>
    ∀ a ∈ D, l < Real.log (((x:ℤ)+a).natAbs.minFac)

private theorem room (b d C : ℝ) (hb : 0 < b) (ht : b < 1) (hd : 0 < d) (hc : 0 < C) :
    ∀ᶠ L : ℝ in atTop, 300 ≤ L ∧ 1 ≤ L^b ∧ 32*C*log L ≤ L^d ∧
      log L ≤ L^b ∧ 420 * L^b ≤ L := by
  filter_upwards [eventually_ge_atTop (300:ℝ),
    (isLittleO_log_rpow_atTop hd).bound (show 0 < (32*C)⁻¹ by positivity),
    (isLittleO_log_rpow_atTop hb).bound one_pos,
    (tendsto_rpow_atTop (show 0 < 1-b by linarith)).eventually (eventually_ge_atTop 420)]
    with L hl h g w
  have hp : 0 < L := by linarith
  have hl1 : 1 ≤ L := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hl1),
    abs_of_pos (rpow_pos_of_pos hp _), one_mul] at h g
  refine ⟨hl, one_le_rpow hl1 hb.le, (le_inv_mul_iff₀ (by positivity : 0 < 32*C)).mp h, g, ?_⟩
  calc
    _ ≤ L^(1-b)*L^b := mul_le_mul_of_nonneg_right w (by positivity)
    _ = L := by rw [← rpow_add hp, sub_add_cancel, rpow_one]

private theorem calcBound (L N C b d y : ℝ) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12)
    (hb : 0 < b) (ht : b < 1) (hd : 0 < d) (hc : 0 < C)
    (hl : 300 ≤ L) (hb1 : 1 ≤ L^b) (hC : 32*C*log L ≤ L^d)
    (hg : log L ≤ L^b) (hw : 420 * L^b ≤ L) (hn : L/2 ≤ log N)
    (hpN : 0 < N) (hll : log (log (2*N)) ≤ 2*log L) (hl0 : 1 ≤ log (2*N))
    (hy : 0 < y) (hy' : y ≤ exp (L^b)) (hz : L^b ≤ log (y+1)) :
    (4*(2*N)*(C*log (log (2*N))/log (y+1))^k + y^(16*k)) * L^((b-d)*k) ≤ N := by
  have hp : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hlpos := log_nonneg hl0
  have hlog := log_nonneg h1
  have hz' : 0 < log (y+1) := by linarith
  have hbase : C*log (log (2*N))/log (y+1)*L^(b-d) ≤ 1/16 := by
    rw [rpow_sub hp, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have hct : 16*(C*log (log (2*N))) ≤ L^d := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hz (show 0 ≤ L^d by positivity),
      mul_le_mul_of_nonneg_right hct (show 0 ≤ L^b by positivity)]
  rw [add_mul, mul_assoc, rpow_mul_natCast hp.le, ← mul_pow]
  have hpow := pow_le_pow_left₀ (by positivity) hbase k
  have hkR : (k:ℝ) ≤ 12 := by exact_mod_cast hk'
  have htail : y^(16*k)*(L^(b-d))^k ≤ N/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    have hylog := (log_le_iff_le_exp hy).mpr hy'
    apply (log_le_log_iff (by positivity) hpN).mp
    rw [log_mul (by positivity) (by norm_num),
      log_mul (by positivity) (by positivity), log_pow, log_pow, log_rpow hp]
    push_cast
    have ha : (b-d)*log L ≤ L^b := by nlinarith
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      mul_le_mul_of_nonneg_left hylog (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) k)]
  have hsmall := hpow.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
  rw [pow_one] at hsmall
  nlinarith

theorem skies (β : ℝ) (hb : 0 < β) (hu : β < 1) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ n : ℕ, 2^k ≤ n → n ≤ 4^k →
      ∀ D : Finset ℤ, 1 ≤ D.card → D.card ≤ 12 → (∀ a ∈ D, |a| ≤ 4*(n:ℤ)) →
      ((sky n ((k:ℝ)^β) D).card:ℝ) * (k:ℝ)^(β*D.card-ε) ≤ n := by
  obtain ⟨C,hc,N,hN⟩ := SiftGU.tupleSieve
  let d := ε/12
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (room β d C hb hu hd hc)]
    with k hk h n hn hn' D hD hD' ha
  let L := (k:ℝ)
  obtain ⟨hl,hb1,hC,hg,hw⟩ := h
  change 300 ≤ L at hl
  have hp : 0 < L := by linarith
  have hkn : k < n := lt_of_lt_of_le Nat.lt_two_pow_self hn
  have hn0 : 0 < n := by omega
  have ln : L/2 ≤ log n := by
    have a := log_le_log (by positivity : (0:ℝ) < 2^k) (by exact_mod_cast hn : (2:ℝ)^k ≤ n)
    rw [log_pow] at a
    change L*log 2 ≤ _ at a
    nlinarith [Real.log_two_gt_d9]
  have hll : log (log (2*(n:ℝ))) ≤ 2*log L := by
    have a := log_le_log (by positivity : (0:ℝ) < n) (by exact_mod_cast hn' : (n:ℝ) ≤ 4^k)
    rw [log_pow] at a
    change _ ≤ L*log 4 at a
    rw [log_mul (by norm_num) (by positivity)]
    apply (log_le_iff_le_exp (by linarith [Real.log_two_gt_d9])).mpr
    rw [two_mul, exp_add, exp_log hp]
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4), Real.log_two_lt_d9]
  have hh : 144 ≤ log (2*(n:ℝ)) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [Real.log_two_gt_d9]
  let y := ⌊exp (L^β)⌋₊
  have hy : 2 ≤ y := Nat.le_floor (by
    push_cast
    linarith [add_one_le_exp (L^β)])
  have hy' : (y:ℝ) ≤ exp (L^β) := Nat.floor_le (by positivity)
  have hz : L^β ≤ log (y+1) := (le_log_iff_exp_le (by positivity)).mpr
    (Nat.lt_floor_add_one _).le
  have hcard : (D.card:ℝ) ≤ √(log ((2*n:ℕ):ℝ)) := by
    push_cast
    exact (show (D.card:ℝ) ≤ 12 by exact_mod_cast hD').trans
      ((le_sqrt (by norm_num) (by linarith)).mpr (by linarith))
  have hs := hN (2*n) (by omega) D (card_pos.mp hD) hcard
    (fun a hA => by have := ha a hA; omega) y hy (sky n (L^β) D) (by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    refine ⟨by have := mem_range.mp hx; omega, ?_⟩
    intro a hA p hP hdiv
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hP
    have hv := Nat.minFac_le_of_dvd hpr.two_le
      (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv))
    have hm := hv.trans hle
    have hlt := hx' a hA
    have hpos : 0 < (((x:ℤ)+a).natAbs.minFac:ℝ) := by exact_mod_cast Nat.minFac_pos _
    exact (not_lt_of_ge ((log_le_iff_le_exp hpos).mpr
      ((Nat.cast_le.mpr hm).trans hy'))) hlt)
  push_cast at hs
  have hpow : L^(β*D.card-ε) ≤ L^((β-d)*D.card) := by
    apply rpow_le_rpow_of_exponent_le (by linarith)
    unfold d
    nlinarith [show (D.card:ℝ) ≤ 12 by exact_mod_cast hD']
  exact (mul_le_mul hs hpow (by positivity) (by exact (Nat.cast_nonneg _).trans hs)).trans
    (calcBound L n C β d y D.card hD hD' hb hu hd hc hl hb1 hC hg hw ln
      (by positivity) hll (by linarith) (by positivity) hy' hz)

end ShiftR
