import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingGeometry
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingFirstRate
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingRateControl
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.RemainingBootstrap

namespace TothOCW

noncomputable section
open GoodTraj
open scoped Classical

private lemma soft_survival {q : ℝ} (_hq : 0 ≤ q) (hq1 : q ≤ 1) (H : ℕ)
    (hH : (H:ℝ)*q ≤ 1/2) : (1:ℝ)/2 ≤ (1-q)^H := by
  have h (k : ℕ) : 1 - (k:ℝ)*q ≤ (1-q)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.cast_succ]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by linarith))
      linarith only [show 0 ≤ (k:ℝ)*q^2 by positivity]
  linarith only [h H,hH]

set_option maxHeartbeats 850000 in
theorem uniform_rem_rate {d : ℕ} (hd3 : 3 ≤ d) : UniformRemRate (d := d) (by omega) := by
  have hd : 0 < d := by omega
  have hdR : (3:ℝ) ≤ d := by exact_mod_cast hd3
  obtain ⟨mn,A₀,Cpt,hmn,hA₀,hCpt,hnash⟩ := remSegBox_pointwise_nash hd3
  obtain ⟨rf,hm,hc,hflow⟩ := exists_remSliceFlow_package hd3 mn hmn
    (max 1 (Cpt*(12:ℝ)^((d:ℝ)/2))) (le_max_left _ _)
  let C := max (max A₀ rf.A₀_rem) (4*(8*(d:ℝ)*Real.exp 1+1))
  have hCa : max A₀ rf.A₀_rem ≤ C := le_max_left _ _
  have hC1 := hA₀.trans ((le_max_left _ _).trans hCa)
  have hC0 := zero_lt_one.trans_le hC1
  obtain ⟨K₂,hK₂,hsecond⟩ := rem_step2_bound_of_step1 hd3 mn A₀ Cpt hmn hA₀ hCpt hnash
    rf hm hc hflow hCa
  obtain ⟨Z,hZ,hreg⟩ := rem_reg_scale hd3 rf hC1
  let W := K₂ * (4+Z)
  have hW : 0 < W := by unfold W; positivity
  obtain ⟨b,hb,hthr⟩ := rem_threshold (remScaleConstant rf C Z) rf.p₀_rem W rf.hp₀_pos
  have hM : 4 ≤ rf.M_sep := by have := rf.hM_sep; omega
  refine ⟨rf.M_sep,b,W,hM,hb,hW,?_⟩
  intro β hbβ s K
  have hβ1 := hb.le.trans hbβ
  have hβ := zero_lt_one.trans_le hβ1
  let B := β^s
  let A := C*B
  have hβB : β ≤ B := by
    calc
      _ = β^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hβ1 (by unfold s; linarith)
  have hB := hβ.trans_le hβB
  have hB1 := hβ1.trans hβB
  have hBA : B ≤ A := le_mul_of_one_le_left hB.le hC1
  have hCA : C ≤ A := le_mul_of_one_le_right hC0.le hB1
  have hAmax := hCa.trans hCA
  have hA1 := hB1.trans hBA
  have hAsq : Real.sqrt β ≤ A := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hβ1
      (show (1:ℝ)/2 ≤ s by unfold s; linarith)).trans hBA
  let p := B^(-(4:ℝ)/5)
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨hp₀,hscale,hsmall⟩ := hthr B (hbβ.trans hβB)
  have hex := rem_exit_scale (d := d) hβB hB1 (C := C) (le_max_right _ _) K rfl
  have hreg' := hreg B hB1
  refine ⟨W*B⁻¹,by positivity,hsmall,?_,?_⟩
  · rw [Real.rpow_neg hβ.le]
  intro H
  refine ⟨⌈max (100*(A+1)) (2*(H:ℝ))⌉₊,?_⟩
  intro L _ hL hLbig
  have hmax := Nat.le_of_ceil_le hLbig
  have hLA := (le_max_left _ _).trans hmax
  have hLH := (le_max_right _ _).trans hmax
  have hLB : B ≤ (L:ℝ) := by linarith only [hLA,hBA,hA1]
  have hL1 : (1:ℝ) < L := by linarith only [hLA,hA1]
  have hL0 := zero_lt_one.trans hL1
  let q := (L:ℝ)⁻¹
  have hq0 : 0 < q := inv_pos.mpr hL0
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hL1
  let T := max (max 24 (8*(d:ℝ)*β)) (max (240*(K:ℝ)) ((d:ℝ)*(L:ℝ)^d*β*B))
  refine ⟨q,T,hq0.le,hq1.le,soft_survival hq0.le hq1.le H ?_,?_⟩
  · unfold q
    rw [← div_eq_mul_inv,div_le_iff₀ hL0]
    linarith only [hLH]
  intro N hN hNbig hN12 j x y γ
  have hN0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 := (le_max_left _ _).trans hNbig
  have hN2 := (le_max_right _ _).trans hNbig
  have hN24 : 24 ≤ N := by exact_mod_cast ((le_max_left _ _).trans hN1)
  have hNβ := (le_max_right _ _).trans hN1
  have hNK : (K:ℝ) ≤ (N:ℝ)/240 := by linarith only [(le_max_left _ _).trans hN2]
  have hjp : (d:ℝ)*(L:ℝ)^d*β/(N:ℝ) ≤ B⁻¹ := by
    rw [div_le_iff₀ hN0,inv_mul_eq_div,le_div_iff₀ hB]
    exact (le_max_right _ _).trans hN2
  have hNash : RemNash hd3 rf.M_nash A₀ Cpt := by rw [hm]; exact hnash
  have hboot : γ.RemSparse β q p (6*(rf.M_sp:ℝ)) := by
    apply γ.remSparse_continuation hβ hp hq0 hq1.le
    intro q' hqq' hq' hboot' t F hF hs hdis hf
    have h1 := γ.rem_step1_bound (hd3 := hd3) hNash hflow hCpt hc le_rfl hβ1 (hq0.trans_le hqq') hq'
      ((le_max_left _ _).trans hAmax) ((le_max_right _ _).trans hAmax) hAsq hLA
      hNβ hN12 hN24 hNK hp.le hp₀ hboot' t F hF hs hdis hf
    exact h1.trans ((rem_bound_scaled hd3 rf hC1 hZ hβ1 rfl rfl hLB hqq' F hs hex hjp hreg').trans hscale)
  have h2 := hsecond γ le_rfl hN12 (by omega) hβ1 hq0 hq1 hNβ hNK hLA hp.le hp₀ hboot
  have htor := (rem_torus_scale hd3 hB1 hLB (q := q) le_rfl).2
  refine h2.trans ?_
  change K₂ * (_ + β^(-s) + (L:ℝ)^(-(d:ℝ))/q) ≤ K₂ * (4+Z) * B⁻¹
  rw [Real.rpow_neg hβ.le,mul_assoc K₂]
  apply mul_le_mul_of_nonneg_left _ hK₂.le
  dsimp only [B,A,K,p,cutRegular] at hex hjp hreg' htor ⊢
  linarith only [hex,hjp,hreg',htor]
end
end TothOCW
