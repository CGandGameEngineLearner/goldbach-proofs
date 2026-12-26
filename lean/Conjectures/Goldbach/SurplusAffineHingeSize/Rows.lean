import Conjectures.Goldbach.SurplusAffineHingeSize.RowsRegular

noncomputable section
open Finset Filter
open scoped Classical
namespace SASH
namespace Rows

set_option maxHeartbeats 2500000 in
private lemma cost_bad {N g : ℕ} (hg : 1 ≤ g) (hn : 4 ≤ Real.log N)
    (hl : (Real.log N)/4 ≤ Real.log (N/g:ℕ)) :
    ((N/g:ℕ):ℝ) / (Real.log (N/g:ℕ))^5 ≤ 16 * cost N g := by
  have hφ : (0:ℝ) < g.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hg)
  have hs := Kernel.singular_ge N
  have hT : (0:ℝ) < Real.log N := by linarith
  have ht : (1:ℝ) ≤ Real.log (N/g:ℕ) := by linarith
  have hx : (0:ℝ) < Real.log (N/g:ℕ) := by linarith
  have hu : ((N/g:ℕ):ℝ) ≤ singular N * N / (g.totient:ℝ) := by
    apply (le_div_iff₀ hφ).mpr
    apply le_trans _ (le_mul_of_one_le_left (Nat.cast_nonneg N) hs)
    exact_mod_cast (Nat.mul_le_mul_left (N/g) (Nat.totient_le g)).trans (Nat.div_mul_le_self N g)
  have hlog : 1 / (Real.log (N/g:ℕ))^2 ≤ 16 / (Real.log N)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hT.le (show Real.log N ≤ 4 * Real.log (N/g:ℕ) by linarith) 2]
  calc
    _ ≤ ((N/g:ℕ):ℝ) / (Real.log (N/g:ℕ))^2 :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ ht (by decide))
    _ = ((N/g:ℕ):ℝ) * (1 / (Real.log (N/g:ℕ))^2) := by ring
    _ ≤ (singular N * N / (g.totient:ℝ)) * (16 / (Real.log N)^2) :=
      mul_le_mul hu hlog (by positivity)
        (div_nonneg (mul_nonneg (zero_le_one.trans hs) (Nat.cast_nonneg _)) hφ.le)
    _ = _ := by unfold cost; ring

set_option maxHeartbeats 2500000 in
lemma negligible (ht : TrivialCut) (hl : FloorLarge) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ Real.sqrt N →
      ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
        (∑ n ∈ (rows N g).filter (fun n => n ∈ bad (N/g)), |cut (lx N) n.primeFactors b|) ≤
          C * cost N g := by
  obtain ⟨C,hc,h⟩ := exceptional
  obtain ⟨X₀,hx⟩ := eventually_atTop.mp h
  have htop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨C*16,by positivity,?_⟩
  unfold FloorLarge at hl
  filter_upwards [hl,htop.eventually_ge_atTop 4,htop.eventually_ge_atTop (4*X₀),
    eventually_ge_atTop 2] with N hfloor hlog hbig hN
  intro g hg hgs b hb hb'
  have hl' := hfloor g hg hgs
  have hx' : X₀ ≤ N/g := by
    have hz := Real.log_le_self (Nat.cast_nonneg (N/g) : (0:ℝ) ≤ (N/g:ℕ))
    exact_mod_cast (show (X₀:ℝ) ≤ (N/g:ℕ) by linarith)
  calc
    _ ≤ ∑ n ∈ (rows N g).filter (fun n => n ∈ bad (N/g)), (n.divisors.card:ℝ) := by
      refine sum_le_sum fun n hn => ?_
      exact ht N n hN (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1 b hb hb'
    _ ≤ ∑ n ∈ bad (N/g), (n.divisors.card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (fun _ hn => (mem_filter.mp hn).2)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ C * ((N/g:ℕ):ℝ) / (Real.log (N/g:ℕ))^5 := hx _ hx'
    _ ≤ _ := by
      rw [mul_div_assoc, mul_assoc C 16]
      exact mul_le_mul_of_nonneg_left (cost_bad hg hlog hl') hc.le

end Rows

set_option maxHeartbeats 2500000 in
theorem row_bound (hp : PointBound) (hx : Extraction) (hl : FloorLarge) (ht : TrivialCut) :
    RowBound := by
  intro δ hd hd'
  obtain ⟨A,hA,hp'⟩ := hp δ hd hd'
  obtain ⟨D,hD,hk⟩ := kernel_bound
  obtain ⟨C,hC,hb⟩ := Rows.negligible ht hl
  have htop : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto width atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 0.98)).comp htop
  refine ⟨C + D*(A+A+14),by positivity,?_⟩
  unfold Extraction at hx
  filter_upwards [hp',hx,hk,hb,hw.eventually (ge_mem_nhds (show 0 < δ/2 by positivity)),
    eventually_ge_atTop 3] with N hm hex hker hbad hwidth hn
  intro he g hg hgt b h1 h2
  have hs : (g:ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    exact hgt.trans (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))
  have hln : 0 ≤ lx N g :=
    div_nonneg (Real.log_natCast_nonneg g) (Real.log_natCast_nonneg N)
  have hbad' := hbad g hg hs b (by linarith) (by linarith)
  have hreg := Rows.regular hn hd hd' hwidth h1 h2 hD hm
    (fun m h => hker he g m hg h) (hex g hg hs)
  rw [← sum_filter_add_sum_filter_not (rows N g) (fun n => n ∈ bad (N/g))]
  refine (add_le_add hbad' hreg).trans_eq ?_
  unfold Rows.cost singular
  ring

end SASH
