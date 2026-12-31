import Mathlib
import Conjectures.EdgePublic.TothOptimalConditionalPathWindow.TorusBootstrap

namespace TothOCW.GoodTraj

noncomputable section
open Finset
open scoped Classical

/-- Master bundle of dimension-only constants for punctured remaining-network slice geometry. -/
structure RemFlowConsts (d : ℕ) where
  M_nash : ℕ
  M_obs : ℕ
  Mstar : ℕ
  M_sp : ℕ
  M_sep : ℕ
  p₀_rem : ℝ
  c_rem : ℝ
  C_rem : ℝ
  γ_rem : ℝ
  ξ_rem : ℝ
  A₀_rem : ℝ
  C₀_rem : ℝ
  C_dual : ℝ
  hM_nash : 20 * d + 20 < M_nash
  hM_obs : 20 * d + 20 < M_obs
  hMstar_nash : M_nash ≤ Mstar
  hMstar_obs : M_obs ≤ Mstar
  hM_sp : 2 * d ≤ M_sp
  hM_sep : 2 * Mstar + 32 ≤ M_sep
  hp₀_pos : 0 < p₀_rem
  hp₀_lt1 : p₀_rem < 1
  hc_rem : 0 < c_rem
  hC_rem : 0 < C_rem
  hγ_rem : 0 < γ_rem
  hξ_rem : 0 < ξ_rem
  hA₀_rem : 1 ≤ A₀_rem
  hC₀_rem : 1 ≤ C₀_rem
  hC_dual : 0 < C_dual

def cutRegular {d : ℕ} (rf : RemFlowConsts d) (A p : ℝ) : ℝ :=
  rf.C_rem * A ^ d * p ^ (2*d-1) + rf.C_rem * Real.exp (-rf.c_rem * A ^ rf.ξ_rem)

def cutCost {d : ℕ} (rf : RemFlowConsts d) (A β : ℝ) : ℝ :=
  200 * rf.C_dual * (6 * (rf.M_sp : ℝ)) *
    (A ^ ((1 : ℝ) / 100) * (Real.sqrt β) ^ ((2 : ℝ) - (d : ℝ)) +
     A ^ ((2 : ℝ) - (d : ℝ) + (1 : ℝ) / 100) +
     A ^ ((1 : ℝ) - (d : ℝ) / 2 + (1 : ℝ) / 100))

variable {d L : ℕ} {B A β q : ℝ}

lemma rem_exit_scale (hβ : β ≤ B) (hB : 1 ≤ B)
    {C : ℝ} (hC : 4 * (8*(d:ℝ)*Real.exp 1 + 1) ≤ C)
    (K : ℕ) (hk : K = ⌈(8*(d:ℝ)*Real.exp 1)*B⌉₊) :
    (2:ℝ)^K * Real.exp (4*(d:ℝ)*Real.exp 1*β + (K:ℝ) - C*B) ≤ B⁻¹ := by
  have hB0 : 0 < B := by linarith
  have hK : (K:ℝ) ≤ (8*(d:ℝ)*Real.exp 1)*B + 1 := by
    rw [hk]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h1 : (2:ℝ)^K ≤ Real.exp (K:ℝ) := by
    simpa only [← Real.exp_nat_mul,mul_one] using pow_le_pow_left₀ (by norm_num) h2 K
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  refine le_trans (b := Real.exp (-B)) (Real.exp_le_exp.mpr ?_) ?_
  · have hB1 : 0 ≤ (d:ℝ)*Real.exp 1*B := by positivity
    linarith only [hK,hB,hB1,mul_le_mul_of_nonneg_right hC hB0.le,
      mul_le_mul_of_nonneg_left hβ (show 0 ≤ (d:ℝ)*Real.exp 1 by positivity)]
  · rw [Real.exp_neg]
    exact inv_anti₀ hB0 (by linarith [Real.add_one_le_exp B])

lemma rem_reg_scale (hd3 : 3 ≤ d) (rf : RemFlowConsts d) {C : ℝ} (hC : 1 ≤ C) :
    ∃ H : ℝ, 0 < H ∧ ∀ B : ℝ, 1 ≤ B →
      cutRegular rf (C*B) (B^(-(4:ℝ)/5)) ≤ H * B⁻¹ := by
  obtain ⟨Z,hZ,hz⟩ := exists_C_exp_neg_rpow_le rf.hc_rem rf.hξ_rem (k := 1) (by norm_num)
  have hc := rf.hC_rem
  have hC0 : 0 < C := by linarith
  refine ⟨rf.C_rem * (C^d + Z), by positivity, ?_⟩
  intro B hB
  have hB0 : 0 < B := by linarith
  have hCB := le_mul_of_one_le_left hB0.le hC
  have h1 : B^d * (B^(-(4:ℝ)/5))^(2*d-1) ≤ B⁻¹ := by
    rw [← Real.rpow_natCast B d, ← Real.rpow_natCast _ (2*d-1), ← Real.rpow_mul hB0.le,
      ← Real.rpow_add hB0, ← Real.rpow_neg_one B]
    apply Real.rpow_le_rpow_of_exponent_le hB
    rw [Nat.cast_sub (show 1 ≤ 2*d by omega)]
    push_cast
    have hd : (3:ℝ) ≤ d := by exact_mod_cast hd3
    linarith
  have h2 := hz (C*B) (hB.trans hCB)
  rw [Real.rpow_neg_one] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ hB0 hCB) hZ.le)
  unfold cutRegular
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ rf.C_rem*C^d by positivity),
    mul_le_mul_of_nonneg_left h3 hc.le]

lemma rem_torus_scale (hd3 : 3 ≤ d) (hB : 1 ≤ B) (hL : B ≤ (L:ℝ))
    (hq : (L:ℝ)⁻¹ ≤ q) :
    (L:ℝ) * ((L:ℝ)^(-(d:ℝ))/q) ≤ B⁻¹ ∧ (L:ℝ)^(-(d:ℝ))/q ≤ B⁻¹ := by
  have hL1 := hB.trans hL
  have hL0 : (0:ℝ) < L := by linarith
  have hq0 := (inv_pos.mpr hL0).trans_le hq
  have h1 : (L:ℝ) * ((L:ℝ)^(-(d:ℝ))/q) ≤ B⁻¹ := by
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (inv_pos.mpr hL0) hq) hL0.le) ?_
    rw [div_inv_eq_mul]
    calc
      _ = (L:ℝ)^((1:ℝ)+(-(d:ℝ)+1)) := by
        rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
      _ ≤ (L:ℝ)^(-(1:ℝ)) := Real.rpow_le_rpow_of_exponent_le hL1
        (by have hd : (3:ℝ) ≤ d := by exact_mod_cast hd3
            linarith)
      _ ≤ B⁻¹ := by rw [Real.rpow_neg_one]; exact inv_anti₀ (by linarith) hL
  exact ⟨h1,(le_mul_of_one_le_left (by positivity) hL1).trans h1⟩

lemma rem_sparse_card [NeZero L] (hL : 1 ≤ (L:ℝ)) (rf : RemFlowConsts d)
    (F : Finset (Tor d L)) (h : sparseT (6*(rf.M_sp:ℝ)) F) :
    (F.card:ℝ) ≤ 12*(rf.M_sp:ℝ)*(L:ℝ) := by
  have hx := h 0 L (Nat.cast_nonneg _)
  rw [Finset.filter_eq_self.mpr (fun v _ => rhoT_le_L v 0)] at hx
  have hq := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 1 + L by linarith)
    (by norm_num : (1:ℝ)/100 ≤ 1)
  rw [Real.rpow_one] at hq
  exact hx.trans (by linarith only [mul_le_mul_of_nonneg_left (hq.trans
    (show 1 + (L:ℝ) ≤ 2*L by linarith)) (Nat.cast_nonneg (α := ℝ) rf.M_sp)])


lemma rem_cost_scale (hd3 : 3 ≤ d) (rf : RemFlowConsts d) (hβ1 : 1 ≤ β)
    (hA : β ≤ A) :
    let B := β ^ ((d:ℝ)/2)
    cutCost rf A β / β ≤
      (200*rf.C_dual*(6*(rf.M_sp:ℝ))*3) * (A ^ ((1:ℝ)/100)*B⁻¹) := by
  intro B
  have hd : (3:ℝ) ≤ d := by exact_mod_cast hd3
  have hβ := zero_lt_one.trans_le hβ1
  have hA0 := hβ.trans_le hA
  have hc := rf.hC_dual
  have h1 : (Real.sqrt β)^((2:ℝ)-(d:ℝ)) = β*B⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hβ.le,
      show (1:ℝ)/2*(2-(d:ℝ)) = 1 + -((d:ℝ)/2) by ring,
      Real.rpow_add hβ,Real.rpow_one,Real.rpow_neg hβ.le]
  have h2 : A^((2:ℝ)-(d:ℝ)) ≤ β*B⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos hβ hA (show 2-(d:ℝ) ≤ 0 by linarith)).trans ?_
    rw [← h1,Real.sqrt_eq_rpow,← Real.rpow_mul hβ.le]
    exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith)
  have h3 : A^((1:ℝ)-(d:ℝ)/2) ≤ β*B⁻¹ := by
    refine (Real.rpow_le_rpow_of_nonpos hβ hA (show 1-(d:ℝ)/2 ≤ 0 by linarith)).trans ?_
    rw [Real.rpow_sub hβ,Real.rpow_one,div_eq_mul_inv]
  unfold cutCost
  rw [h1,Real.rpow_add hA0,Real.rpow_add hA0,div_le_iff₀ hβ]
  let a := A^((1:ℝ)/100)
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : a*(β*B⁻¹)+A^((2:ℝ)-(d:ℝ))*a+A^((1:ℝ)-(d:ℝ)/2)*a ≤ 3*(β*B⁻¹*a) := by
    linarith only [mul_le_mul_of_nonneg_right h2 ha,mul_le_mul_of_nonneg_right h3 ha]
  refine le_trans (mul_le_mul_of_nonneg_left ht (by positivity)) ?_
  unfold a
  exact le_of_eq (by ring)

def remScaleConstant (rf : RemFlowConsts d) (C H : ℝ) : ℝ :=
  3*(1+21*(1+H)) + 6*(rf.M_sp:ℝ)*(2*C^((1:ℝ)/100))*rf.C₀_rem +
    192*(200*rf.C_dual*(6*(rf.M_sp:ℝ))*3)*C^((1:ℝ)/100) +
    2*rf.C_dual^2*(12*(rf.M_sp:ℝ))

lemma rem_threshold (D p₀ C : ℝ) (hp₀ : 0 < p₀) :
    ∃ b : ℝ, 1 < b ∧ ∀ B : ℝ, b ≤ B →
      B ^ (-(4:ℝ)/5) ≤ p₀ ∧
      D*(B^((1:ℝ)/100)*B⁻¹) ≤ B^(-(4:ℝ)/5)/2 ∧ 2*(C*B⁻¹) ≤ 1 := by
  let b := max 2 (max (p₀^(-(5:ℝ)/4)) (max ((max 1 (2*D))^((100:ℝ)/19)) (2*C)))
  have hb : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  refine ⟨b,hb,?_⟩
  intro B hB
  have hB0 : 0 < B := by linarith
  have h1 := (le_max_right _ _).trans hB
  have h2 := (le_max_right _ _).trans h1
  refine ⟨?_,?_,?_⟩
  · refine (Real.rpow_le_rpow_of_nonpos (by positivity) ((le_max_left _ _).trans h1)
      (by norm_num : -(4:ℝ)/5 ≤ 0)).trans_eq ?_
    rw [← Real.rpow_mul hp₀.le,show -(5:ℝ)/4 * (-(4:ℝ)/5) = 1 by norm_num, Real.rpow_one]
  · have hu := Real.rpow_le_rpow (by positivity) ((le_max_left _ _).trans h2)
      (by norm_num : (0:ℝ) ≤ 19/100)
    rw [← Real.rpow_mul (by positivity),show (100:ℝ)/19*(19/100) = 1 by norm_num,Real.rpow_one] at hu
    have hv := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hu)
      (show 0 ≤ B^((1:ℝ)/100)*B⁻¹ by positivity)
    rw [← mul_assoc (B ^ ((19:ℝ)/100)),← Real.rpow_add hB0,← Real.rpow_neg_one B,
      ← Real.rpow_add hB0 ((19:ℝ)/100+1/100) (-1),show (19:ℝ)/100+1/100+ -1 = -(4:ℝ)/5 by norm_num] at hv
    rw [← Real.rpow_neg_one B]
    linarith only [hv]
  · rw [← mul_assoc,← div_eq_mul_inv,div_le_one hB0]
    exact (le_max_right _ _).trans h2


set_option maxHeartbeats 450000 in
lemma rem_bound_scaled [NeZero L] (hd3 : 3 ≤ d) (rf : RemFlowConsts d) {C H : ℝ}
    (hC : 1 ≤ C) (hH : 0 < H) (hβ1 : 1 ≤ β)
    (hB : B = β ^ ((d:ℝ)/2)) (hA : A = C*B)
    (hL : B ≤ (L:ℝ)) (hq : (L:ℝ)⁻¹ ≤ q)
    (F : Finset (Tor d L)) (hF : sparseT (6*(rf.M_sp:ℝ)) F)
    {ex jp reg : ℝ} (hex : ex ≤ B⁻¹) (hjp : jp ≤ B⁻¹) (hreg : reg ≤ H * B⁻¹) :
    3*(ex+21*(jp+reg)) +
        6*(rf.M_sp:ℝ)*(1+A)^((1:ℝ)/100)*(rf.C₀_rem*(Real.sqrt β)^(-(d:ℝ))) +
        192 * cutCost rf A β / β + 2*rf.C_dual^2*(F.card:ℝ)*(L:ℝ)^(-(d:ℝ))/q ≤
      remScaleConstant rf C H * (B^((1:ℝ)/100)*B⁻¹) := by
  have hd : (3:ℝ) ≤ d := by exact_mod_cast hd3
  have hβ := zero_lt_one.trans_le hβ1
  have hβB : β ≤ B := by
    rw [hB]
    exact Real.self_le_rpow_of_one_le hβ1 (by linarith)
  have hB1 := hβ1.trans hβB
  have hB0 := hβ.trans_le hβB
  have hC0 := zero_lt_one.trans_le hC
  have hBA : B ≤ A := hA.symm ▸ le_mul_of_one_le_left hB0.le hC
  have hA1 := hB1.trans hBA
  have hL0 := hB0.trans_le hL
  have hq0 := (inv_pos.mpr hL0).trans_le hq
  have hc := rf.hC_dual
  have hc0 := rf.hC₀_rem
  have hsmall : B⁻¹ ≤ B^((1:ℝ)/100)*B⁻¹ :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hB1 (by norm_num))
  have hsum : 3*(ex+21*(jp+reg)) ≤ 3*(1+21*(1+H))*(B^((1:ℝ)/100)*B⁻¹) := by
    refine le_trans (b := 3*(1+21*(1+H))*B⁻¹) ?_
      (mul_le_mul_of_nonneg_left hsmall (by positivity))
    linarith only [hex,hjp,hreg]
  have hpow : (1+A)^((1:ℝ)/100) ≤ 2*C^((1:ℝ)/100)*B^((1:ℝ)/100) := by
    refine (Real.rpow_le_rpow (by positivity) (show 1 + A ≤ 2*A by linarith)
      (by norm_num : (0:ℝ) ≤ 1/100)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by linarith : 0 ≤ A),hA,Real.mul_rpow hC0.le hB0.le,← mul_assoc]
    have ht := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (1:ℝ)/100 ≤ 1)
    rw [Real.rpow_one] at ht
    gcongr
  have hrw : (Real.sqrt β)^(-(d:ℝ)) = B⁻¹ := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hβ.le,show (1:ℝ)/2 * -(d:ℝ) = -((d:ℝ)/2) by ring,
      Real.rpow_neg hβ.le,hB]
  have hdir := mul_le_mul_of_nonneg_right hpow
    (show 0 ≤ 6*(rf.M_sp:ℝ)*rf.C₀_rem*B⁻¹ by positivity)
  have hcost := rem_cost_scale hd3 rf hβ1 (hβB.trans hBA)
  change cutCost rf A β / β ≤ _ * (A^((1:ℝ)/100)*(β^((d:ℝ)/2))⁻¹) at hcost
  rw [← hB,show A^((1:ℝ)/100) = C^((1:ℝ)/100)*B^((1:ℝ)/100) by
    rw [hA,Real.mul_rpow hC0.le hB0.le]] at hcost
  have hm := rem_sparse_card (hB1.trans hL) rf F hF
  have htor : 2*rf.C_dual^2*(F.card:ℝ)*(L:ℝ)^(-(d:ℝ))/q ≤
      2*rf.C_dual^2*(12*(rf.M_sp:ℝ))*(B^((1:ℝ)/100)*B⁻¹) := by
    have hm' := mul_le_mul_of_nonneg_right hm
      (show 0 ≤ 2*rf.C_dual^2*((L:ℝ)^(-(d:ℝ))/q) by positivity)
    have ht := mul_le_mul_of_nonneg_left ((rem_torus_scale hd3 hB1 hL hq).1.trans hsmall)
      (show 0 ≤ 2*rf.C_dual^2*(12*(rf.M_sp:ℝ)) by positivity)
    simp only [div_eq_mul_inv] at hm' ht ⊢
    linarith only [hm',ht]
  unfold remScaleConstant
  rw [hrw]
  simp only [div_eq_mul_inv] at hsum hdir hcost htor ⊢
  linarith only [hsum,hdir,hcost,htor]
end
end TothOCW.GoodTraj
