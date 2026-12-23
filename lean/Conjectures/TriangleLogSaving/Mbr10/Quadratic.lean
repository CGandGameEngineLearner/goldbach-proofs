import Conjectures.TriangleLogSaving.Mbr10.MatrixBound

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBar
open AnalyticNumberTheory.RiemannZeta
noncomputable section
namespace MBR

def bil (K : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :=
  ∑ i ∈ grid K, ∑ j ∈ grid K, w i j*(u i*u j)

theorem bil_mono {K : ℕ} {u : ℕ → ℝ} (hu : ∀ i ∈ grid K, 0 ≤ u i)
    {v w : ℕ → ℕ → ℝ} (h : ∀ i ∈ grid K, ∀ j ∈ grid K, v i j ≤ w i j) :
    bil K v u ≤ bil K w u :=
  sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (h i hi j hj) (mul_nonneg (hu i hi) (hu j hj))

theorem bil_add (K : ℕ) (v w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    bil K (fun i j => v i j + w i j) u = bil K v u + bil K w u := by
  simp only [bil,add_mul,sum_add_distrib]

theorem bil_scale (K : ℕ) (c : ℝ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    bil K (fun i j => c * w i j) u = c * bil K w u := by
  simp only [bil,mul_sum,mul_assoc]

theorem bil_const (K : ℕ) (c : ℝ) (u : ℕ → ℝ) :
    bil K (fun _ _ => c) u = c * ∑ i ∈ grid K, ∑ j ∈ grid K, u i*u j := by
  simp only [bil,mul_sum]

theorem bil_transpose (K : ℕ) (w : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    bil K (fun i j => w j i) u = bil K w u := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (w i j * ·) (mul_comm (u j) (u i))

theorem diff_bil (Z : ZetaZeroEnumeration) {rh : RiemannHypothesis} {C : ℝ}
    (hc : landau rh C) (K : ℕ) {u : ℕ → ℝ} (hu : ∀ i ∈ grid K, 0 ≤ u i) :
    bil K (wdiff Z K) u ≤
    (ht K*(log K+14) + 2*ratioErr C K*K*L K) * energy K u := by
  apply (bil_mono hu (v:=wdiff Z K) (w:=fun i j => small C K i j + small C K j i)
    (fun i hi j hj => wdiff_bound Z hc hi hj)).trans
  rw [bil_add,bil_transpose K (small C K) u]
  have he : bil K (small C K) u = ht K * bil K divPeak u +
      (ratioErr C K * K) * bil K leftGap u := by
    rw [←bil_scale,←bil_scale,←bil_add]
    rfl
  rw [he]
  have ha : 2 * bil K divPeak u ≤ (log K+14)*energy K u := price_ratio _ _
  have hb : bil K leftGap u ≤ L K*energy K u := price_gap _ _
  have hh : 0 ≤ ht K := by unfold ht; positivity
  linarith [mul_le_mul_of_nonneg_left ha hh, mul_le_mul_of_nonneg_left hb
    (mul_nonneg (ratioErr_nn hc.1 K) (Nat.cast_nonneg K))]

theorem plus_bil (Z : ZetaZeroEnumeration) {rh : RiemannHypothesis} {C δ : ℝ}
    (hc : landau rh C) {K : ℕ} (hK : 2 ≤ K) (hd : 0 < δ)
    (h : screened K δ) {u : ℕ → ℝ} (hu : ∀ i ∈ grid K, 0 ≤ u i) :
    bil K (wplus Z K) u ≤
      (ht K + 2*ratioErr C K*K + 6*δ*qTotal*(ht K*log (ht K))) * energy K u := by
  let v := fun i j : ℕ => peak (i*j)
  apply (bil_mono hu (v:=wplus Z K)
    (w:=fun i j => ht K * v i j + 2*(ratioErr C K + shifted K i j))
    (fun i hi j hj => wplus_bound Z hc hi hj)).trans
  rw [bil_add, bil_scale,bil_scale,bil_add K (fun _ _ => ratioErr C K) (shifted K),
    bil_const]
  have ha : bil K v u ≤ energy K u := price_prod _ _
  have hb : bil K (shifted K) u ≤ 3*δ*qTotal*(ht K*log (ht K))*energy K u :=
    shifted_sum hK hd h _ hu
  have hh : 0 ≤ ht K := by unfold ht; positivity
  linarith [mul_le_mul_of_nonneg_left ha hh, mul_le_mul_of_nonneg_left (basic_energy K u)
    (ratioErr_nn hc.1 K)]

theorem log_ht (K : ℕ) : log (ht K) = 2*log K := by
  rw [ht,log_pow,Nat.cast_ofNat]

theorem err_bound {C : ℝ} (hc : 0 < C) :
    ∀ᶠ K : ℕ in atTop, 2*ratioErr C K ≤ (K:ℝ)/1000 := by
  have hv := (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (eventually_ge_atTop ((8*C+414720)*1000))
  filter_upwards [hv,tendsto_natCast_atTop_atTop.eventually eventually_big,
    eventually_ge_atTop 2] with K h1 h2 h3
  change (8*C+414720)*1000 ≤ sqrt K at h1
  obtain ⟨hp,hl⟩ := h2
  have hb : L (ht K)^2 ≤ 4 * sqrt K := by
    unfold L at *
    rw [log_ht]
    nlinarith [log_nonneg hp]
  unfold ratioErr
  nlinarith [mul_le_mul_of_nonneg_left h1 (sqrt_nonneg K),
    mul_le_mul_of_nonneg_left hb hc.le,sq_sqrt (Nat.cast_nonneg K)]

def sieveLevel := (1:ℝ) / (6000*(qTotal+1))

theorem level_pos : 0 < sieveLevel := by
  have := qTotal_nn
  unfold sieveLevel
  positivity

theorem level_bound : 6*sieveLevel*qTotal ≤ 1/1000 := by
  have := qTotal_nn
  unfold sieveLevel
  field_simp
  linarith

theorem both_bil (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∀ᶠ K : ℕ in atTop, screened K sieveLevel →
    ∀ u : ℕ → ℝ, (∀ i ∈ grid K, 0 ≤ u i) →
      bil K (wdiff Z K) u + bil K (wplus Z K) u ≤
        (51/100) * (ht K*log (ht K)) * energy K u := by
  obtain ⟨C,hc⟩ : ∃ C, landau rh C := landau_base rh
  filter_upwards [err_bound hc.1, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 10000),
    eventually_ge_atTop 2] with K h1 h2 hK
  intro hh u hu
  have h3 := diff_bil Z hc K hu
  have h4 := plus_bil Z hc hK level_pos hh hu
  apply (add_le_add h3 h4).trans
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (energy_nn K u)
  change 10000 ≤ log K at h2
  have hpos := ht_pos (show 0 < K by omega)
  have h5 := mul_le_mul_of_nonneg_right level_bound
    (mul_nonneg hpos.le (log_nonneg (ht_gt hK).le))
  have h6 := mul_le_mul_of_nonneg_right h1
    (show 0 ≤ (K:ℝ)*(log K + 2) from mul_nonneg (by positivity) (by linarith))
  rw [log_ht] at h5 ⊢
  have h7 := mul_le_mul_of_nonneg_left h2 hpos.le
  unfold ht at h5 h7 ⊢
  unfold L
  linarith [sq_nonneg (K:ℝ)]

end MBR
end
