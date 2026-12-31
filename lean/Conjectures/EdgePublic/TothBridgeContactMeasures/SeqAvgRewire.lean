import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CutSegmentQ26
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
import Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
import Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
import Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep

open scoped BigOperators Classical
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open Conjectures.EdgePublic.TothBridgeContactMeasures.PoissonBridgeLaw
open Conjectures.EdgePublic.TothBridgeContactMeasures.ArcMatrixRewire
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgSplit
open Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgBridgePrep

namespace Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgRewire

noncomputable section

private lemma nat_sq_le_4_two_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    by_cases hm : m ≤ 3
    · interval_cases m <;> norm_num
    · push_cast
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
      have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
      rw [h2m]; nlinarith only [ih, hm4]

private lemma u_q_bell_sq_le {d l : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β) (hk16 : 16 ≤ WindowParamsQ31.k_param d l) :
    PoissonInsertion.seqAvg d l (u_q_param d l)
      (fun n₂ _ => ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2) ≤
      2 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ) := by
  set k := WindowParamsQ31.k_param d l
  set u_q := u_q_param d l
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hu_le_inv : u_q ≤ 1 / Real.sqrt (k : ℝ) := u_q_param_le_inv_sqrt_k hd
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqrtk_ge4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hk16)
  refine (seqAvg_bell_count_sq_le (by omega) hβ hu_pos.le).trans ?_
  have h1 : (u_q / β) ^ 2 ≤ 1 / Real.sqrt (k : ℝ) := by
    have hu1 : u_q / β ≤ 1 / Real.sqrt (k : ℝ) :=
      ((div_le_div_of_nonneg_left hu_pos.le zero_lt_one hβ).trans_eq (div_one u_q)).trans hu_le_inv
    have hle1 : u_q / β ≤ 1 := hu1.trans (by rw [div_le_one hsqrtk_pos]; linarith)
    nlinarith [div_nonneg hu_pos.le (by linarith : (0 : ℝ) ≤ β)]
  have h2 : u_q / (β ^ 2 * (d : ℝ) * (TorusModel.V d l : ℝ)) ≤ 1 / Real.sqrt (k : ℝ) := by
    have hden1 : (1 : ℝ) ≤ β ^ 2 * (d : ℝ) * (TorusModel.V d l : ℝ) := by
      have hV1 : (1 : ℝ) ≤ (TorusModel.V d l : ℝ) := by unfold TorusModel.V; exact_mod_cast Nat.one_le_pow d (l + 3) (by omega)
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      have hβ2 : (1 : ℝ) ≤ β ^ 2 := by nlinarith
      have hβ2d : (1 : ℝ) ≤ β ^ 2 * (d : ℝ) := by nlinarith
      nlinarith
    exact ((div_le_div_of_nonneg_left hu_pos.le zero_lt_one hden1).trans_eq (div_one u_q)).trans hu_le_inv
  have hsum : 1 / Real.sqrt (k : ℝ) + 1 / Real.sqrt (k : ℝ) = 2 / Real.sqrt (k : ℝ) := by ring
  linarith

private lemma geom_term_abs_le {d l : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo η : ℝ}
    (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo)
    (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l))
    (σ : Equiv.Perm (TorusModel.X d l)) :
    let k := WindowParamsQ31.k_param d l
    |((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
      (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
     CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
     (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
      2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)| ≤
    ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((k : ℝ) + 1) + 10 := by
  intro k
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  have hnn : 0 ≤ ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
      (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
     CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
     (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
      2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) := by
    have h1 : 0 ≤ ∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) := by unfold CutSegmentQ26.maxUncut; positivity
    positivity
  rw [abs_of_nonneg hnn]
  have hsw_sum : ∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 ≤ (k : ℝ) := by
    calc _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have h0 : 0 ≤ CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j := by
            unfold CutSegmentQ26.segWeight; positivity
          have h1 : CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ≤ 1 := by
            unfold CutSegmentQ26.segWeight; rw [div_le_one hV_pos, ← CutSegmentQ26.card_inArc]
            exact_mod_cast (Finset.card_le_univ _).trans_eq hcardV
          nlinarith
      _ = (k : ℝ) := by simp
  have hmu1 : CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) ≤ 1 := by
    unfold CutSegmentQ26.maxUncut; rw [div_le_one hV_pos]
    exact_mod_cast Finset.sup_le fun v _ => PoissonBridgeLaw.len_le_V d l σ v
  have hcm1 : CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) ≤ 1 := by
    unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight
    rw [← Finset.sum_div, div_le_one hV_pos]
    have hsum : ∑ j : Fin k, CutSegmentQ26.inLen σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ≤
        TorusModel.V d l := by
      simp_rw [← CutSegmentQ26.card_inArc]
      rw [← Finset.card_biUnion (fun a _ b _ hab => CutSegmentQ26.inArc_disjoint _ _ _ hab)]
      exact (Finset.card_le_univ _).trans_eq hcardV
    exact_mod_cast hsum
  have hcm0 : 0 ≤ CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) := by
    unfold CutSegmentQ26.cutMass CutSegmentQ26.segWeight; exact Finset.sum_nonneg fun _ _ => by positivity
  have habs_cm : |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hSpec.heta_lo, hSpec.heta_hi]
  have hη_sq : (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 ≤ 1 := by
    have : |LocalRateAndBoxQ3.eta_L d l β - η| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hSpec.heta_lo, hSpec.heta_hi]
    rw [← sq_abs]; nlinarith [abs_nonneg (LocalRateAndBoxQ3.eta_L d l β - η)]
  have hinvk : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by have := hSpec.hk_ge16; omega)
  have hL4 : 0 ≤ (Nat.clog 2 (k + 1) : ℝ) ^ 4 := by positivity
  nlinarith

private lemma avg_u_q_trim_sum_le {d l K_cap : ℕ} (hd : 3 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    {c₁ c₂ : ℝ} (hc₁ : |c₁| ≤ 2) (hc₂ : |c₂| ≤ 2)
    (hk16 : 16 ≤ WindowParamsQ31.k_param d l)
    (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l)
    (T : Fin (WindowParamsQ31.k_param d l) → TorusModel.X d l) (hT : Function.Injective T) :
    let u_q := u_q_param d l
    let k := WindowParamsQ31.k_param d l
    TorusModel.avg d l u_q (fun σ_tail =>
      (W_same_cut (endpL d l n₁ f₁ * σ_tail) T hT
        (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c₁) ^ 2) +
    TorusModel.avg d l u_q (fun σ_tail =>
      (W_diff_cut (endpL d l n₁ f₁ * σ_tail) T hT
        (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - c₂) ^ 2) ≤
    3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c₁) ^ 2) +
    3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) T hT (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - c₂) ^ 2) +
    6 * (2 / Real.sqrt (k : ℝ)) +
    6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
  intro u_q k
  have hd1 : 1 ≤ d := by omega
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hbell_bd : PoissonInsertion.seqAvg d l u_q (fun n₂ _ => ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2) ≤
      2 / Real.sqrt (k : ℝ) := u_q_bell_sq_le hd hβ hk16
  have hbell_poly : ∀ n₂ : ℕ, ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 ≤ 4 * (2 : ℝ) ^ n₂ := fun n₂ => by
    have hden1 : (1 : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ) := by
      have hV1 : (1 : ℝ) ≤ (TorusModel.V d l : ℝ) := by unfold TorusModel.V; exact_mod_cast Nat.one_le_pow d (l + 3) (by omega)
      have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by nlinarith
      nlinarith
    have hdiv := (div_le_div_of_nonneg_left (Nat.cast_nonneg n₂) zero_lt_one hden1).trans_eq (div_one _)
    exact (pow_le_pow_left₀ (by positivity) hdiv 2).trans (nat_sq_le_4_two_pow n₂)
  have hgen : ∀ (F : Equiv.Perm (TorusModel.X d l) → (TorusModel.X d l → TorusModel.X d l → ℝ) → ℝ),
      (∀ σ W, (∀ x y, 0 ≤ W x y) → |F σ W| ≤ (∑ x, ∑ y, W x y) + 2) →
      (∀ n₂ (f₂ : Fin n₂ → TorusModel.E d l),
        (F (endpL d l n₁ f₁ * endpL d l n₂ f₂) (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))) ^ 2 ≤
        3 * (F (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁))) ^ 2 +
        3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 +
        3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2) →
      TorusModel.avg d l u_q (fun σ_tail =>
        (F (endpL d l n₁ f₁ * σ_tail) (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))) ^ 2) ≤
      3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
        (F (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁))) ^ 2) +
      3 * (2 / Real.sqrt (k : ℝ)) + 3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := by
    intro F hF htrim
    rw [← seqAvg_endpL_eq_avg]
    set B0 : ℝ := 3 * (16 * (2 : ℝ) ^ n₁) + 12 + 3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2
    have hB0_nn : 0 ≤ B0 := by positivity
    have hR_bd : ∀ n₂ (f₂ : Fin n₂ → TorusModel.E d l),
        |3 * (F (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁))) ^ 2 +
         3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 + 3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2| ≤
          B0 * (2 : ℝ) ^ n₂ := fun n₂ f₂ => by
      rw [abs_of_nonneg (by positivity)]
      have h1 := W_H_push_sq_poly hd1 hβ F hF (n₂ + n₁) (Fin.append f₂ f₁)
      rw [abs_of_nonneg (sq_nonneg _), pow_add] at h1
      have h2 := hbell_poly n₂
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₂ := one_le_pow₀ (by norm_num)
      dsimp only [B0]; nlinarith [sq_nonneg (hopTailMass d l β K_cap n₁ f₁)]
    have hL_bd : ∀ n₂ f₂,
        |(F (endpL d l n₁ f₁ * endpL d l n₂ f₂) (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y))) ^ 2| ≤
          B0 * (2 : ℝ) ^ n₂ := fun n₂ f₂ => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hR_bd n₂ f₂; rw [abs_of_nonneg (by positivity)] at this
      exact (htrim n₂ f₂).trans this
    have hmo := seqAvg_mono_of_pow d l hu_pos.le hB0_nn (by norm_num : (0 : ℝ) ≤ 2) hL_bd hR_bd htrim
    rw [seqAvg_add_of_pow d l u_q hB0_nn (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₂ f₂ => by have := hR_bd n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (hopTailMass d l β K_cap n₁ f₁)])
          (fun n₂ f₂ => by have := hR_bd n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (F (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁))), sq_nonneg ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)))]),
        seqAvg_add_of_pow d l u_q hB0_nn (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₂ f₂ => by have := hR_bd n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))), sq_nonneg (hopTailMass d l β K_cap n₁ f₁)])
          (fun n₂ f₂ => by have := hR_bd n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (F (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁))), sq_nonneg (hopTailMass d l β K_cap n₁ f₁)]),
        PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_const] at hmo
    linarith
  have hs := hgen (fun σ W => W_same_cut σ T hT W - c₁)
    (fun σ W hW => W_same_cut_sub_le σ T hT W hW hc₁)
    (fun n₂ f₂ => W_same_cut_trunc_trim_le (by linarith) n₁ n₂ f₁ f₂ T hT)
  have hd' := hgen (fun σ W => W_diff_cut σ T hT W - c₂)
    (fun σ W hW => W_diff_cut_sub_le σ T hT W hW hc₂)
    (fun n₂ f₂ => W_diff_cut_trunc_trim_le (by linarith) n₁ n₂ f₁ f₂ T hT)
  linarith

private lemma seqAvg_u_q_arcDevH_le {d l K_cap : ℕ} (hd : 3 ≤ d) (hK : 2 ≤ K_cap)
    {β M C_p c_lam_lo η lam mix : ℝ}
    (hβ : 1 ≤ β) (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1) (hlam : |lam| ≤ 1) (hmix : |mix| ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo)
    (hQ25_u : ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
            BoxReconnectQ25.boxInjAvg d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l) (fun t =>
              (1 / ((WindowParamsQ31.k_param d l).factorial : ℝ)) *
                ∑ τ : Equiv.Perm (Fin (WindowParamsQ31.k_param d l)),
                  TorusModel.avg d l (u_q_param d l) (fun σ =>
                    F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                      (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
          TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ))
    (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) :
    let r := WindowParamsQ31.r_param d l
    let k := WindowParamsQ31.k_param d l
    let u_q := u_q_param d l
    PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ => (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2) ≤
      3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) +
      3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 +
      3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l u_q (fun σ_tail =>
            ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
              (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
            CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
            (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
             2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
          3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
            (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2) +
          3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
            (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2) +
          6 * (2 / Real.sqrt (k : ℝ)) +
          6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2)) := by
  intro r k u_q
  have hd1 : 1 ≤ d := by omega
  have hβ_pos : 0 < β := by linarith
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hK2 : (2 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast hK
  have hmix2 : |2 * mix| ≤ 2 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hlam2 : |lam| ≤ 2 := by linarith
  have hws_K : |2 * mix| ≤ (K_cap : ℝ) := by linarith
  have hwd_K : |lam| ≤ (K_cap : ℝ) := by linarith
  have hbell_bd := u_q_bell_sq_le hd hβ hSpec.hk_ge16
  have hbd_L : ∀ n₂ f₂, |(arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2| ≤
      (100000 * (2 : ℝ) ^ n₁) * (2 : ℝ) ^ n₂ := fun n₂ f₂ => by
    have := arcDevH_sq_poly hd1 hβ hη_lo hlam hmix (n₁ + n₂) (Fin.append f₁ f₂); rw [pow_add] at this; linarith
  set C_f1 : ℝ := 3 * (73 * (K_cap : ℝ)) ^ 2 + 12 + 3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2
  have hbd_R : ∀ n₂ (f₂ : Fin n₂ → TorusModel.E d l),
      |3 * (arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam) ^ 2 +
       3 * ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 +
       3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2| ≤ C_f1 * (2 : ℝ) ^ n₂ := fun n₂ f₂ => by
    rw [abs_of_nonneg (by positivity)]
    have h1 : (arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam) ^ 2 ≤
        (73 * (K_cap : ℝ)) ^ 2 := by
      have hnn : 0 ≤ arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam :=
        Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hv⟩ => hv ▸ abs_nonneg _
      exact pow_le_pow_left₀ hnn (arcDevMat_le_of_cap _ _ (Nat.cast_nonneg _) hη_lo hws_K hwd_K
        (W_H_trunc_nonneg d l hβ_pos.le K_cap n₁ f₁) (W_H_trunc_row_le hd1 hβ K_cap n₁ f₁)) 2
    have h2 : ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))) ^ 2 ≤ 4 * (2 : ℝ) ^ n₂ := by
      have hden1 : (1 : ℝ) ≤ β * (d : ℝ) * (TorusModel.V d l : ℝ) := by
        have hV1 : (1 : ℝ) ≤ (TorusModel.V d l : ℝ) := by unfold TorusModel.V; exact_mod_cast Nat.one_le_pow d (l + 3) (by omega)
        have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have hβd : (1 : ℝ) ≤ β * (d : ℝ) := by nlinarith
        nlinarith
      exact (pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_left (Nat.cast_nonneg n₂) zero_lt_one hden1).trans_eq (div_one _)) 2).trans
        (nat_sq_le_4_two_pow n₂)
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₂ := one_le_pow₀ (by norm_num)
    dsimp only [C_f1]; nlinarith [sq_nonneg (73 * (K_cap : ℝ)), sq_nonneg (hopTailMass d l β K_cap n₁ f₁)]
  have hm := seqAvg_mono_of_pow d l hu_pos.le (by positivity : 0 ≤ max (100000 * (2 : ℝ) ^ n₁) C_f1) (by norm_num : (0 : ℝ) ≤ 2)
    (fun n₂ f₂ => (hbd_L n₂ f₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (fun n₂ f₂ => (hbd_R n₂ f₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    (fun n₂ f₂ => arcDevH_append_sq_le hβ_pos n₁ n₂ f₁ f₂)
  rw [seqAvg_add_of_pow d l u_q (by positivity : 0 ≤ C_f1) (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₂ f₂ => by have := hbd_R n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (hopTailMass d l β K_cap n₁ f₁)])
        (fun n₂ f₂ => by have := hbd_R n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam), sq_nonneg ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ)))]),
      seqAvg_add_of_pow d l u_q (by positivity : 0 ≤ C_f1) (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₂ f₂ => by have := hbd_R n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg ((n₂ : ℝ) / (β * (d : ℝ) * (TorusModel.V d l : ℝ))), sq_nonneg (hopTailMass d l β K_cap n₁ f₁)])
        (fun n₂ f₂ => by have := hbd_R n₂ f₂; rw [abs_of_nonneg (by positivity)] at this ⊢; linarith [sq_nonneg (arcDevMat d l (endpL d l n₂ f₂ * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam), sq_nonneg (hopTailMass d l β K_cap n₁ f₁)]),
      PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_const] at hm
  rw [seqAvg_endpL_eq_avg d l u_q (fun σ_tail =>
    (arcDevMat d l (σ_tail * endpL d l n₁ f₁) (W_H_trunc d l β K_cap n₁ f₁) η (2 * mix) lam) ^ 2)] at hm
  have hrew1 := avg_u_q_arcDevMat_trunc_le hd hK hβ hη_lo hη_hi hlam hmix hSpec hQ25_u n₁ f₁
  have htrim_zt : (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l u_q (fun σ_tail =>
            ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
              (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
            CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
            (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
                (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
             2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2) +
            (W_same_cut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
              (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - 2 * mix) ^ 2 +
            (W_diff_cut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
              (fun x y => W_H_trunc d l β K_cap n₁ f₁ ((endpL d l n₁ f₁)⁻¹ x) ((endpL d l n₁ f₁)⁻¹ y)) - lam) ^ 2)) ≤
      (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t =>
        TorusModel.avg d l u_q (fun σ_tail =>
          ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
            (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
          CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
          (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
              (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
           2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
        3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
          (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2) +
        3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
          (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2) +
        6 * (2 / Real.sqrt (k : ℝ)) +
        6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => boxInjAvg_mono fun t => ?_) (by positivity)
    rw [PoissonInsertion.avg_add, PoissonInsertion.avg_add]
    have := avg_u_q_trim_sum_le (K_cap := K_cap) hd hβ hmix2 hlam2 hSpec.hk_ge16 n₁ f₁ (BoxReconnectQ25.shiftedCut t z)
      (BoxReconnectQ25.shiftedCut_injective t z)
    linarith
  nlinarith only [hm, hbell_bd, hrew1, htrim_zt]

private lemma seqAvg_piece_recomb {d l K_cap : ℕ} (hd : 3 ≤ d) {β M C_p c_lam_lo η lam mix : ℝ}
    (hβ : 1 ≤ β) (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1) (hlam : |lam| ≤ 1) (hmix : |mix| ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo)
    (z : TorusModel.X d l)
    (t : BoxReconnectQ25.BoxInj d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l)) :
    let k := WindowParamsQ31.k_param d l
    let u_q := u_q_param d l
    PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ =>
      TorusModel.avg d l u_q (fun σ_tail =>
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
        CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
        (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
      3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
        (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2) +
      3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
        (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2) +
      6 * (2 / Real.sqrt (k : ℝ)) +
      6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2) =
    TorusModel.avg d l β (fun σ =>
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
      CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
      (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
       2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
    3 * PoissonInsertion.seqAvg d l β (fun n f =>
      (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2) +
    3 * PoissonInsertion.seqAvg d l β (fun n f =>
      (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2) +
    6 * (2 / Real.sqrt (k : ℝ)) +
    6 * PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) := by
  intro k u_q
  have hd1 : 1 ≤ d := by omega
  have hmix2 : |2 * mix| ≤ 2 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hlam2 : |lam| ≤ 2 := by linarith
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega))
  have hsqrtk_ge4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hSpec.hk_ge16)
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hu_le_half : u_q ≤ 1 / 2 := (u_q_param_le_inv_sqrt_k hd).trans (by rw [div_le_div_iff₀ hsqrtk_pos (by norm_num)]; linarith)
  have hbu_nn : 0 ≤ β - u_q := by linarith
  set G_cap : ℝ := ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((k : ℝ) + 1) + 10
  set E_u : ℝ := Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * u_q)
  set B_piece : ℝ := G_cap + 100 * E_u + 500 + 20 / Real.sqrt (k : ℝ)
  have hBp_nn : 0 ≤ B_piece := by positivity
  let f1 : ∀ n₁, (Fin n₁ → TorusModel.E d l) → ℝ := fun n₁ f₁ =>
    TorusModel.avg d l u_q (fun σ_tail =>
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
      CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
      (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
       2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2))
  let f2 : ∀ n₁, (Fin n₁ → TorusModel.E d l) → ℝ := fun n₁ f₁ =>
    3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2)
  let f3 : ∀ n₁, (Fin n₁ → TorusModel.E d l) → ℝ := fun n₁ f₁ =>
    3 * PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2)
  let f4 : ∀ n₁, (Fin n₁ → TorusModel.E d l) → ℝ := fun _ _ => 6 * (2 / Real.sqrt (k : ℝ))
  let f5 : ∀ n₁, (Fin n₁ → TorusModel.E d l) → ℝ := fun n₁ f₁ => 6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2
  have h1_nn : ∀ n₁ f, 0 ≤ f1 n₁ f := fun n₁ f => PoissonInsertion.avg_nonneg d l hu_pos.le fun σ => by
    have : 0 ≤ ∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f * σ) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have : 0 ≤ CutSegmentQ26.maxUncut (endpL d l n₁ f * σ) (BoxReconnectQ25.shiftedCut t z) := by unfold CutSegmentQ26.maxUncut; positivity
    positivity
  have h2_nn : ∀ n₁ f, 0 ≤ f2 n₁ f := fun _ _ => mul_nonneg (by norm_num) (by
    unfold PoissonInsertion.seqAvg; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have h3_nn : ∀ n₁ f, 0 ≤ f3 n₁ f := fun _ _ => mul_nonneg (by norm_num) (by
    unfold PoissonInsertion.seqAvg; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have h1_bd : ∀ n₁ f, f1 n₁ f ≤ G_cap := fun n₁ f =>
    ((le_abs_self _).trans (PoissonInsertion.avg_abs_le d l hu_pos.le _)).trans
      (TorusModel.avg_le_const d l u_q G_cap hu_pos.le _ fun σ => geom_term_abs_le hd hη_lo hη_hi hSpec z t _)
  have h2_bd : ∀ n₁ f, f2 n₁ f ≤ 48 * E_u * (2 : ℝ) ^ n₁ := fun n₁ f => by
    have h := seqAvg_pow_exp_bd hu_pos.le (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n₁)
      (fun n₂ f₂ => (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f)) - 2 * mix) ^ 2)
      (fun _ _ => sq_nonneg _)
      (fun n₂ f₂ => by
        have := W_H_push_sq_poly hd1 hβ (fun σ W => W_same_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) W - 2 * mix)
          (fun σ W hW => W_same_cut_sub_le σ _ _ W hW hmix2) (n₂ + n₁) (Fin.append f₂ f)
        rw [abs_of_nonneg (sq_nonneg _), pow_add] at this; linarith)
    dsimp only [f2, E_u]; linarith [le_abs_self (PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f)) - 2 * mix) ^ 2))]
  have h3_bd : ∀ n₁ f, f3 n₁ f ≤ 48 * E_u * (2 : ℝ) ^ n₁ := fun n₁ f => by
    have h := seqAvg_pow_exp_bd hu_pos.le (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n₁)
      (fun n₂ f₂ => (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f)) - lam) ^ 2)
      (fun _ _ => sq_nonneg _)
      (fun n₂ f₂ => by
        have := W_H_push_sq_poly hd1 hβ (fun σ W => W_diff_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) W - lam)
          (fun σ W hW => W_diff_cut_sub_le σ _ _ W hW hlam2) (n₂ + n₁) (Fin.append f₂ f)
        rw [abs_of_nonneg (sq_nonneg _), pow_add] at this; linarith)
    dsimp only [f3, E_u]; linarith [le_abs_self (PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f)) - lam) ^ 2))]
  have htot_bd : ∀ n₁ f, f1 n₁ f + f2 n₁ f + f3 n₁ f + f4 n₁ f + f5 n₁ f ≤ B_piece * (2 : ℝ) ^ n₁ := fun n₁ f => by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₁ := one_le_pow₀ (by norm_num)
    have hEu : 0 ≤ E_u := (Real.exp_pos _).le
    have hGnn : 0 ≤ G_cap := by positivity
    have hGm : G_cap ≤ G_cap * (2 : ℝ) ^ n₁ := le_mul_of_one_le_right hGnn h2ge1
    have h12 : 6 * (2 / Real.sqrt (k : ℝ)) ≤ (20 / Real.sqrt (k : ℝ)) * (2 : ℝ) ^ n₁ := by
      have ha : 6 * (2 / Real.sqrt (k : ℝ)) ≤ 20 / Real.sqrt (k : ℝ) := by
        have hpos : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
        have heq1 : 6 * (2 / Real.sqrt (k : ℝ)) = 12 * (1 / Real.sqrt (k : ℝ)) := by ring
        have heq2 : 20 / Real.sqrt (k : ℝ) = 20 * (1 / Real.sqrt (k : ℝ)) := by ring
        linarith
      exact ha.trans (le_mul_of_one_le_right (by positivity) h2ge1)
    have h5 := hopTailMass_sq_poly hd1 hβ K_cap n₁ f; rw [abs_of_nonneg (sq_nonneg _)] at h5
    have h2p : 0 ≤ (2 : ℝ) ^ n₁ := by positivity
    dsimp only [f4, f5, B_piece]; nlinarith only [h1_bd n₁ f, h2_bd n₁ f, h3_bd n₁ f, h5, hGm, h12, hEu, h2p]
  change PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f => f1 n₁ f + f2 n₁ f + f3 n₁ f + f4 n₁ f + f5 n₁ f) = _
  rw [seqAvg_add_of_pow d l (β - u_q) hBp_nn (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₁ f => by rw [abs_of_nonneg (by linarith [h1_nn n₁ f, h2_nn n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f)])]; linarith [htot_bd n₁ f, (by positivity : 0 ≤ f5 n₁ f)])
        (fun n₁ f => by rw [abs_of_nonneg (by positivity : 0 ≤ f5 n₁ f)]; linarith [htot_bd n₁ f, h1_nn n₁ f, h2_nn n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f)]),
      seqAvg_add_of_pow d l (β - u_q) hBp_nn (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₁ f => by rw [abs_of_nonneg (by linarith [h1_nn n₁ f, h2_nn n₁ f, h3_nn n₁ f])]; linarith [htot_bd n₁ f, (by positivity : 0 ≤ f4 n₁ f), (by positivity : 0 ≤ f5 n₁ f)])
        (fun n₁ f => by rw [abs_of_nonneg (by positivity : 0 ≤ f4 n₁ f)]; linarith [htot_bd n₁ f, h1_nn n₁ f, h2_nn n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f5 n₁ f)]),
      seqAvg_add_of_pow d l (β - u_q) hBp_nn (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₁ f => by rw [abs_of_nonneg (by linarith [h1_nn n₁ f, h2_nn n₁ f])]; linarith [htot_bd n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f), (by positivity : 0 ≤ f5 n₁ f)])
        (fun n₁ f => by rw [abs_of_nonneg (h3_nn n₁ f)]; linarith [htot_bd n₁ f, h1_nn n₁ f, h2_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f), (by positivity : 0 ≤ f5 n₁ f)]),
      seqAvg_add_of_pow d l (β - u_q) hBp_nn (by norm_num : (0 : ℝ) ≤ 2)
        (fun n₁ f => by rw [abs_of_nonneg (h1_nn n₁ f)]; linarith [htot_bd n₁ f, h2_nn n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f), (by positivity : 0 ≤ f5 n₁ f)])
        (fun n₁ f => by rw [abs_of_nonneg (h2_nn n₁ f)]; linarith [htot_bd n₁ f, h1_nn n₁ f, h3_nn n₁ f, (by positivity : 0 ≤ f4 n₁ f), (by positivity : 0 ≤ f5 n₁ f)])]
  dsimp only [f1, f2, f3, f4, f5]
  simp_rw [PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_const]
  have hre0 : PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => TorusModel.avg d l u_q (fun σ_tail =>
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
        CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
        (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
            (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2))) =
      TorusModel.avg d l β (fun σ =>
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
        CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
        (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) := by
    rw [seqAvg_endpL_eq_avg d l (β - u_q) (fun σ₁ => TorusModel.avg d l u_q (fun σ₂ =>
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        (∑ j : Fin k, CutSegmentQ26.segWeight (σ₁ * σ₂) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
      CutSegmentQ26.maxUncut (σ₁ * σ₂) (BoxReconnectQ25.shiftedCut t z) +
      (2 * |CutSegmentQ26.cutMass (σ₁ * σ₂) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
       2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)))]
    have := (PoissonInsertion.avg_split_right d l hbu_nn hu_pos.le (fun σ =>
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
      CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
      (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
       2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2))).symm
    rwa [sub_add_cancel] at this
  have hre1 : PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
        (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2)) =
      PoissonInsertion.seqAvg d l β (fun n f =>
        (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2) := by
    have := seqAvg_recomb_append d l hbu_nn hu_pos.le
      (fun n f => (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2)
      (by norm_num) (W_H_push_sq_poly hd1 hβ _ (fun σ W hW => W_same_cut_sub_le σ _ _ W hW hmix2))
    rwa [add_sub_cancel] at this
  have hre2 : PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
        (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2)) =
      PoissonInsertion.seqAvg d l β (fun n f =>
        (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2) := by
    have := seqAvg_recomb_append d l hbu_nn hu_pos.le
      (fun n f => (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2)
      (by norm_num) (W_H_push_sq_poly hd1 hβ _ (fun σ W hW => W_diff_cut_sub_le σ _ _ W hW hlam2))
    rwa [add_sub_cancel] at this
  rw [hre0, hre1, hre2]

private lemma seqAvg_arcDevH_finish {d l K_cap : ℕ} (hd : 3 ≤ d) (hK : 2 ≤ K_cap)
    {β M C_p c_lam_lo η lam mix : ℝ}
    (hβ : 1 ≤ β) (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo) :
    let r := WindowParamsQ31.r_param d l
    let k := WindowParamsQ31.k_param d l
    let u_q := u_q_param d l
    3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) +
    3 * PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) +
    3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
      ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
        BoxReconnectQ25.boxInjAvg d l r k (fun t =>
          TorusModel.avg d l β (fun σ =>
            ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
              (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
            CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
            (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
             2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
          3 * PoissonInsertion.seqAvg d l β (fun n f =>
            (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2) +
          3 * PoissonInsertion.seqAvg d l β (fun n f =>
            (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2) +
          6 * (2 / Real.sqrt (k : ℝ)) +
          6 * PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2))) ≤
    (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
      (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2) +
       ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) +
       (C_p + 1) / Real.sqrt (k : ℝ) +
       (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 +
       (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
         BoxReconnectQ25.boxInjAvg d l r k (fun t =>
           PoissonInsertion.seqAvg d l β (fun n f =>
             (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
               (W_H_push d l β n f) - 2 * mix) ^ 2)) +
       (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
         BoxReconnectQ25.boxInjAvg d l r k (fun t =>
           PoissonInsertion.seqAvg d l β (fun n f =>
             (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
               (W_H_push d l β n f) - lam) ^ 2))) := by
  intro r k u_q
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := Nat.cast_pos.mpr (TorusModel.V_pos d l)
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := TorusModel.card_X d l
  have hK2 : (2 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast hK
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrtk_ge4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    have h16 : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hSpec.hk_ge16
    calc (4 : ℝ) = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt h16
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hu_le_half : u_q ≤ 1 / 2 := (u_q_param_le_inv_sqrt_k hd).trans (by rw [div_le_div_iff₀ hsqrtk_pos (by norm_num)]; linarith)
  have hbu_nn : 0 ≤ β - u_q := by linarith
  have hconst_z : ∀ c : ℝ, (1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
  have hbc : ∀ c : ℝ, BoxReconnectQ25.boxInjAvg d l r k (fun _ => c) = c :=
    fun c => boxInjAvg_const hSpec.hr_le hSpec.hkr c
  have htail_bd : PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) ≤
      64 * Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2) := by
    have h1 := seqAvg_hopTailMass_sq_le (l := l) hd1 hβ hbu_nn K_cap
    have h2 : Real.exp (2 * (d : ℝ) * (β - u_q)) ≤ Real.exp (2 * (d : ℝ) * β) :=
      Real.exp_le_exp.mpr (by nlinarith [hu_pos])
    exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (by positivity))
  have havg_split : ∀ (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k),
      TorusModel.avg d l β (fun σ =>
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
        CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
        (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) =
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        TorusModel.avg d l β (fun σ =>
          ∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2) +
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * (1 / (k : ℝ)) +
      TorusModel.avg d l β (fun σ => CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z)) +
      2 * TorusModel.avg d l β (fun σ =>
        |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β|) +
      2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 := fun z t => by
    simp only [PoissonInsertion.avg_add, PoissonInsertion.avg_mul_const, TorusModel.avg_const, mul_add]
    ring
  simp_rw [havg_split]
  have hpull : ∀ a b : ℝ, (1 / (TorusModel.V d l : ℝ)) * (a * b) = a * ((1 / (TorusModel.V d l : ℝ)) * b) := fun _ _ => by ring
  simp_rw [boxInjAvg_add, boxInjAvg_mul_const, hbc, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, hpull, hconst_z]
  set S_wsq := (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
    BoxReconnectQ25.boxInjAvg d l r k (fun t =>
      TorusModel.avg d l β (fun σ =>
        ∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2))
  set S_uncut := (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
    BoxReconnectQ25.boxInjAvg d l r k (fun t =>
      TorusModel.avg d l β (fun σ => CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z)))
  set S_mass := (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
    BoxReconnectQ25.boxInjAvg d l r k (fun t =>
      TorusModel.avg d l β (fun σ =>
        |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β|))
  set S_tail := PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2)
  set T_tail := Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2)
  set T_wsq := ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ))
  set T_sqrt := (C_p + 1) / Real.sqrt (k : ℝ)
  set T_eta := (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2
  set T_same := (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
    BoxReconnectQ25.boxInjAvg d l r k (fun t =>
      PoissonInsertion.seqAvg d l β (fun n f =>
        (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2))
  set T_diff := (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
    BoxReconnectQ25.boxInjAvg d l r k (fun t =>
      PoissonInsertion.seqAvg d l β (fun n f =>
        (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2))
  have h1 : (Nat.clog 2 (k + 1) : ℝ) ^ 4 * S_wsq + (Nat.clog 2 (k + 1) : ℝ) ^ 4 * (1 / (k : ℝ)) ≤ T_wsq := by
    rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := hSpec.hwsq; rw [add_div]; linarith
  have h2 : S_uncut ≤ C_p / Real.sqrt (k : ℝ) := hSpec.huncut
  have h3 : S_mass ≤ C_p / Real.sqrt (k : ℝ) := hSpec.hmass
  have htail_bd' : S_tail ≤ 64 * T_tail := by
    have : 64 * Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2) = 64 * T_tail := by dsimp only [T_tail]; ring
    linarith [htail_bd]
  have hCp_nn : 0 ≤ C_p := by
    have h0 : 0 ≤ S_uncut := mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ =>
      PoissonInsertion.avg_nonneg d l (by linarith) fun σ => by unfold CutSegmentQ26.maxUncut; positivity))
    exact (div_nonneg_iff.mp (h0.trans h2)).elim (fun h => h.1) (fun h => by linarith)
  have ht1 : 0 ≤ T_tail := by positivity
  have ht2 : 0 ≤ T_wsq := by positivity
  have ht3 : 0 ≤ T_sqrt := by positivity
  have ht4 : 0 ≤ T_eta := sq_nonneg _
  have ht5 : 0 ≤ T_same := mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by
    unfold PoissonInsertion.seqAvg; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  have ht6 : 0 ≤ T_diff := mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => by
    unfold PoissonInsertion.seqAvg; exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))))
  have hKsq1 : (1 : ℝ) ≤ (K_cap : ℝ) ^ 2 := by nlinarith
  have hKsq_nn : (0 : ℝ) ≤ (K_cap : ℝ) ^ 2 := sq_nonneg _
  have hinv_le_sqrt : 1 / Real.sqrt (k : ℝ) ≤ T_sqrt := div_le_div_of_nonneg_right (by linarith) hsqrtk_pos.le
  have hCp_le_sqrt : C_p / Real.sqrt (k : ℝ) ≤ T_sqrt := div_le_div_of_nonneg_right (by linarith) hsqrtk_pos.le
  have h48 : 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) ≤ 48000 * (K_cap : ℝ) ^ 2 * T_sqrt := by
    have : 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) = 48000 * (K_cap : ℝ) ^ 2 * (1 / Real.sqrt (k : ℝ)) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left hinv_le_sqrt (by positivity)
  have h6 : 3 * (2 / Real.sqrt (k : ℝ)) ≤ 6 * (K_cap : ℝ) ^ 2 * T_sqrt := by
    have : 3 * (2 / Real.sqrt (k : ℝ)) = 6 * (1 / Real.sqrt (k : ℝ)) := by ring
    rw [this]; nlinarith only [hinv_le_sqrt, hKsq1, ht3]
  have h192 : 3 * S_tail ≤ 192 * (K_cap : ℝ) ^ 2 * T_tail := by
    nlinarith only [htail_bd', hKsq1, ht1]
  have hinner_bd :
      (Nat.clog 2 (k + 1) : ℝ) ^ 4 * S_wsq + (Nat.clog 2 (k + 1) : ℝ) ^ 4 * (1 / (k : ℝ)) +
        S_uncut + 2 * S_mass + 2 * T_eta +
        3 * T_same + 3 * T_diff + 6 * (2 / Real.sqrt (k : ℝ)) + 6 * S_tail ≤
      T_wsq + 15 * T_sqrt + 2 * T_eta + 3 * T_same + 3 * T_diff + 384 * T_tail := by
    have h12 : 6 * (2 / Real.sqrt (k : ℝ)) ≤ 12 * T_sqrt := by
      have : 6 * (2 / Real.sqrt (k : ℝ)) = 12 * (1 / Real.sqrt (k : ℝ)) := by ring
      linarith only [this, hinv_le_sqrt]
    linarith only [h1, h2, h3, hCp_le_sqrt, h12, htail_bd']
  have hmul_in :
      3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4 * S_wsq + (Nat.clog 2 (k + 1) : ℝ) ^ 4 * (1 / (k : ℝ)) +
          S_uncut + 2 * S_mass + 2 * T_eta +
          3 * T_same + 3 * T_diff + 6 * (2 / Real.sqrt (k : ℝ)) + 6 * S_tail) ≤
      3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        (T_wsq + 15 * T_sqrt + 2 * T_eta + 3 * T_same + 3 * T_diff + 384 * T_tail) :=
    mul_le_mul_of_nonneg_left hinner_bd (by positivity)
  nlinarith only [h48, h6, h192, hmul_in, ht1, ht2, ht3, ht4, ht5, ht6, hKsq_nn]

/-- Master `H` rewiring reduction: reduces `seqAvg d l β (arcDevH^2)` to:
    - a constant-`K_cap` tail `≤ 10^14 * K_cap^2 * exp(2 d β) / 2^(K_cap / 2)` (independent of `l`),
    - `o_l(1)` window/reconnection error (for fixed `K_cap`),
    - `(eta_L - η)^2`, and
    - untruncated scalar cut-weight `L²` errors `(W_same_cut(W_H_push) - 2*mix)^2`, `(W_diff_cut(W_H_push) - lam)^2`! -/
theorem seqAvg_arcDevH_sq_le {d l K_cap : ℕ} (hd : 3 ≤ d) (hK : 2 ≤ K_cap)
    {β M C_p c_lam_lo η lam mix : ℝ}
    (hβ : 1 ≤ β) (hη_lo : 1 / 8 ≤ η) (hη_hi : η ≤ 1) (hlam : |lam| ≤ 1) (hmix : |mix| ≤ 1)
    (hSpec : WindowParamsQ31.WindowParamsSpec d l hd β M C_p c_lam_lo)
    (hQ25_u : ∀ (F : Equiv.Perm (TorusModel.X d l) → ℝ), (∀ σ, |F σ| ≤ 1) →
        |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
            BoxReconnectQ25.boxInjAvg d l (WindowParamsQ31.r_param d l) (WindowParamsQ31.k_param d l) (fun t =>
              (1 / ((WindowParamsQ31.k_param d l).factorial : ℝ)) *
                ∑ τ : Equiv.Perm (Fin (WindowParamsQ31.k_param d l)),
                  TorusModel.avg d l (u_q_param d l) (fun σ =>
                    F (σ * BoxReconnectQ25.liftPerm (BoxReconnectQ25.shiftedCut t z)
                      (BoxReconnectQ25.shiftedCut_injective t z) τ))) -
          TorusModel.avg d l (u_q_param d l) F| ≤ 3 / Real.sqrt (WindowParamsQ31.k_param d l : ℝ)) :
    let r := WindowParamsQ31.r_param d l
    let k := WindowParamsQ31.k_param d l
    PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) ≤
      (10 ^ 14 : ℝ) * (K_cap : ℝ) ^ 2 *
        (Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2) +
         ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((C_p + 1) / (k : ℝ)) +
         (C_p + 1) / Real.sqrt (k : ℝ) +
         (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2 +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             PoissonInsertion.seqAvg d l β (fun n f =>
               (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
                 (W_H_push d l β n f) - 2 * mix) ^ 2)) +
         (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
           BoxReconnectQ25.boxInjAvg d l r k (fun t =>
             PoissonInsertion.seqAvg d l β (fun n f =>
               (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z)
                 (W_H_push d l β n f) - lam) ^ 2))) := by
  intro r k
  have hd1 : 1 ≤ d := by omega
  have hV_pos : (0 : ℝ) < (TorusModel.V d l : ℝ) := by unfold TorusModel.V; positivity
  have hβ_pos : 0 < β := by linarith
  have hcardV : Fintype.card (TorusModel.X d l) = TorusModel.V d l := by
    simp [TorusModel.X, TorusModel.V, ZMod.card]
  have hK1 : (1 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast (show 1 ≤ K_cap by omega)
  have hK2 : (2 : ℝ) ≤ (K_cap : ℝ) := by exact_mod_cast hK
  have hmix2 : |2 * mix| ≤ 2 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  have hlam2 : |lam| ≤ 2 := by linarith
  have hws_K : |2 * mix| ≤ (K_cap : ℝ) := by linarith
  have hwd_K : |lam| ≤ (K_cap : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by have := hSpec.hk_ge16; omega)
  have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsqrtk_ge4 : (4 : ℝ) ≤ Real.sqrt (k : ℝ) := by
    rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt (by exact_mod_cast hSpec.hk_ge16)
  set u_q : ℝ := u_q_param d l
  have hu_pos : 0 < u_q := u_q_param_pos hd
  have hu_le_half : u_q ≤ 1 / 2 := (u_q_param_le_inv_sqrt_k hd).trans (by rw [div_le_div_iff₀ hsqrtk_pos (by norm_num)]; linarith)
  have hbu_nn : 0 ≤ β - u_q := by linarith
  have hbell_bd := u_q_bell_sq_le hd hβ hSpec.hk_ge16
  have htail_bd : PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) ≤
      64 * Real.exp (2 * (d : ℝ) * β) / (2 : ℝ) ^ (K_cap / 2) :=
    (seqAvg_hopTailMass_sq_le hd1 hβ hbu_nn K_cap).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num)) (by positivity))
  have hconst_z : ∀ c : ℝ, (1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, c = c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, hcardV, nsmul_eq_mul]; field_simp [hV_pos.ne']
  -- Step 1: Time-split `β = (β - u_q) + u_q`:
  have hsplit_β : PoissonInsertion.seqAvg d l β (fun n f => (arcDevH d l β η lam mix n f) ^ 2) =
      PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ =>
        PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ => (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2)) := by
    have h1 := seqAvg_time_split d l hbu_nn hu_pos.le (fun n f => (arcDevH d l β η lam mix n f) ^ 2)
      (by norm_num) (by norm_num) (arcDevH_sq_poly hd1 hβ hη_lo hlam hmix)
    rwa [sub_add_cancel] at h1
  rw [hsplit_β]
  -- Define inner integrand for each `(z, t, n₁, f₁)`:
  let geomAvg (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) : ℝ :=
    TorusModel.avg d l u_q (fun σ_tail =>
      ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
        (∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
      CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z) +
      (2 * |CutSegmentQ26.cutMass (endpL d l n₁ f₁ * σ_tail) (BoxReconnectQ25.shiftedCut t z)
          (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
       2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2))
  let sameAvg (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) : ℝ :=
    PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2)
  let diffAvg (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) : ℝ :=
    PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ =>
      (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2)
  let piece (z : TorusModel.X d l) (t : BoxReconnectQ25.BoxInj d l r k) (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) : ℝ :=
    geomAvg z t n₁ f₁ + 3 * sameAvg z t n₁ f₁ + 3 * diffAvg z t n₁ f₁ + 6 * (2 / Real.sqrt (k : ℝ)) +
      6 * (hopTailMass d l β K_cap n₁ f₁) ^ 2
  let rhs (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l) : ℝ :=
    3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) +
    3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 +
    3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
      ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁))
  -- Step 2: Pointwise inequality for each `(n₁, f₁)`:
  have hinner_f1 : ∀ (n₁ : ℕ) (f₁ : Fin n₁ → TorusModel.E d l),
      PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ => (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2) ≤
        rhs n₁ f₁ :=
    fun n₁ f₁ => seqAvg_u_q_arcDevH_le hd hK hβ hη_lo hη_hi hlam hmix hSpec hQ25_u n₁ f₁
  -- Step 3: Exponential growth bounds for `seqAvg d l (β - u_q)` monotonicity and linearity:
  set G_cap : ℝ := ((Nat.clog 2 (k + 1) : ℝ) ^ 4) * ((k : ℝ) + 1) + 10
  set E_u : ℝ := Real.exp ((d : ℝ) * (TorusModel.V d l : ℝ) * u_q)
  set B_piece : ℝ := G_cap + 100 * E_u + 500 + 20 / Real.sqrt (k : ℝ)
  set B_all : ℝ := max (100000 * E_u)
    (3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) + 3 * 64 +
     3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 * B_piece)
  have hBp_nn : 0 ≤ B_piece := by positivity
  have hBa_nn : 0 ≤ B_all := by positivity
  have hgeom_nn : ∀ z t n₁ f₁, 0 ≤ geomAvg z t n₁ f₁ := fun z t n₁ f₁ =>
    PoissonInsertion.avg_nonneg d l hu_pos.le fun σ => by
      have : 0 ≤ ∑ j : Fin k, CutSegmentQ26.segWeight (endpL d l n₁ f₁ * σ) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have : 0 ≤ CutSegmentQ26.maxUncut (endpL d l n₁ f₁ * σ) (BoxReconnectQ25.shiftedCut t z) := by unfold CutSegmentQ26.maxUncut; positivity
      positivity
  have hsame_nn : ∀ z t n₁ f₁, 0 ≤ sameAvg z t n₁ f₁ := fun z t n₁ f₁ => by
    unfold sameAvg PoissonInsertion.seqAvg
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hdiff_nn : ∀ z t n₁ f₁, 0 ≤ diffAvg z t n₁ f₁ := fun z t n₁ f₁ => by
    unfold diffAvg PoissonInsertion.seqAvg
    exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hgeom_bd : ∀ z t n₁ f₁, |geomAvg z t n₁ f₁| ≤ G_cap := fun z t n₁ f₁ =>
    (PoissonInsertion.avg_abs_le d l hu_pos.le _).trans
      (TorusModel.avg_le_const d l u_q G_cap hu_pos.le _ fun σ => geom_term_abs_le hd hη_lo hη_hi hSpec z t _)
  have hsame_bd : ∀ z t n₁ f₁, |sameAvg z t n₁ f₁| ≤ 16 * E_u * (2 : ℝ) ^ n₁ := fun z t n₁ f₁ => by
    have h1 := seqAvg_pow_exp_bd hu_pos.le (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n₁)
      (fun n₂ f₂ => (W_same_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - 2 * mix) ^ 2)
      (fun _ _ => sq_nonneg _)
      (fun n₂ f₂ => by
        have := W_H_push_sq_poly hd1 hβ (fun σ W => W_same_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) W - 2 * mix)
          (fun σ W hW => W_same_cut_sub_le σ _ _ W hW hmix2) (n₂ + n₁) (Fin.append f₂ f₁)
        rw [abs_of_nonneg (sq_nonneg _), pow_add] at this; linarith)
    dsimp only [sameAvg, E_u]; linarith
  have hdiff_bd : ∀ z t n₁ f₁, |diffAvg z t n₁ f₁| ≤ 16 * E_u * (2 : ℝ) ^ n₁ := fun z t n₁ f₁ => by
    have h1 := seqAvg_pow_exp_bd hu_pos.le (by positivity : 0 ≤ 16 * (2 : ℝ) ^ n₁)
      (fun n₂ f₂ => (W_diff_cut (endpL d l (n₂ + n₁) (Fin.append f₂ f₁)) (BoxReconnectQ25.shiftedCut t z)
        (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β (n₂ + n₁) (Fin.append f₂ f₁)) - lam) ^ 2)
      (fun _ _ => sq_nonneg _)
      (fun n₂ f₂ => by
        have := W_H_push_sq_poly hd1 hβ (fun σ W => W_diff_cut σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) W - lam)
          (fun σ W hW => W_diff_cut_sub_le σ _ _ W hW hlam2) (n₂ + n₁) (Fin.append f₂ f₁)
        rw [abs_of_nonneg (sq_nonneg _), pow_add] at this; linarith)
    dsimp only [diffAvg, E_u]; linarith
  have hpiece_nn : ∀ z t n₁ f₁, 0 ≤ piece z t n₁ f₁ := fun z t n₁ f₁ => by
    dsimp only [piece]; linarith [hgeom_nn z t n₁ f₁, hsame_nn z t n₁ f₁, hdiff_nn z t n₁ f₁,
      div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hsqrtk_pos.le, sq_nonneg (hopTailMass d l β K_cap n₁ f₁)]
  have hpiece_bd : ∀ z t n₁ f₁, |piece z t n₁ f₁| ≤ B_piece * (2 : ℝ) ^ n₁ := fun z t n₁ f₁ => by
    rw [abs_of_nonneg (hpiece_nn z t n₁ f₁)]
    have h1 := hgeom_bd z t n₁ f₁; rw [abs_of_nonneg (hgeom_nn z t n₁ f₁)] at h1
    have h2 := hsame_bd z t n₁ f₁; rw [abs_of_nonneg (hsame_nn z t n₁ f₁)] at h2
    have h3 := hdiff_bd z t n₁ f₁; rw [abs_of_nonneg (hdiff_nn z t n₁ f₁)] at h3
    have h4 := hopTailMass_sq_poly hd1 hβ K_cap n₁ f₁; rw [abs_of_nonneg (sq_nonneg _)] at h4
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₁ := one_le_pow₀ (by norm_num)
    have hEu : 0 ≤ E_u := (Real.exp_pos _).le
    have hGnn : 0 ≤ G_cap := by positivity
    have hGm : G_cap ≤ G_cap * (2 : ℝ) ^ n₁ := le_mul_of_one_le_right hGnn h2ge1
    have h12 : 6 * (2 / Real.sqrt (k : ℝ)) ≤ (20 / Real.sqrt (k : ℝ)) * (2 : ℝ) ^ n₁ := by
      have ha : 6 * (2 / Real.sqrt (k : ℝ)) ≤ 20 / Real.sqrt (k : ℝ) := by
        have hpos : 0 ≤ 1 / Real.sqrt (k : ℝ) := by positivity
        have heq1 : 6 * (2 / Real.sqrt (k : ℝ)) = 12 * (1 / Real.sqrt (k : ℝ)) := by ring
        have heq2 : 20 / Real.sqrt (k : ℝ) = 20 * (1 / Real.sqrt (k : ℝ)) := by ring
        linarith
      exact ha.trans (le_mul_of_one_le_right (by positivity) h2ge1)
    have h2p : 0 ≤ (2 : ℝ) ^ n₁ := by positivity
    dsimp only [piece, B_piece]; nlinarith only [h1, h2, h3, h4, hGm, h12, hEu, h2p]
  have hL_bd : ∀ n₁ f₁, |PoissonInsertion.seqAvg d l u_q (fun n₂ f₂ => (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2)| ≤
      B_all * (2 : ℝ) ^ n₁ := fun n₁ f₁ => by
    have h1 := seqAvg_pow_exp_bd hu_pos.le (by positivity : 0 ≤ 100000 * (2 : ℝ) ^ n₁)
      (fun n₂ f₂ => (arcDevH d l β η lam mix (n₁ + n₂) (Fin.append f₁ f₂)) ^ 2) (fun _ _ => sq_nonneg _)
      (fun n₂ f₂ => by have := arcDevH_sq_poly hd1 hβ hη_lo hlam hmix (n₁ + n₂) (Fin.append f₁ f₂); rw [abs_of_nonneg (sq_nonneg _), pow_add] at this; linarith)
    have hle : 100000 * E_u ≤ B_all := le_max_left _ _
    have : 100000 * (2 : ℝ) ^ n₁ * E_u ≤ B_all * (2 : ℝ) ^ n₁ := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n₁]
    exact h1.trans this
  have havg_zt_bd : ∀ n₁ f₁, |(1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁)| ≤
      B_piece * (2 : ℝ) ^ n₁ := fun n₁ f₁ => by
    have hnn : 0 ≤ (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hpiece_nn z t n₁ f₁))
    rw [abs_of_nonneg hnn]
    calc _ ≤ (1 / (TorusModel.V d l : ℝ)) * ∑ _z : TorusModel.X d l, (B_piece * (2 : ℝ) ^ n₁) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (by positivity)
          have := boxInjAvg_mono (fun t => (le_abs_self _).trans (hpiece_bd z t n₁ f₁))
          rwa [boxInjAvg_const hSpec.hr_le hSpec.hkr] at this
      _ = B_piece * (2 : ℝ) ^ n₁ := hconst_z _
  have hR_bd : ∀ n₁ f₁, |rhs n₁ f₁| ≤ B_all * (2 : ℝ) ^ n₁ := fun n₁ f₁ => by
    have hnn_zt : 0 ≤ (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hpiece_nn z t n₁ f₁))
    rw [abs_of_nonneg (by dsimp only [rhs]; positivity)]
    have h1 := havg_zt_bd n₁ f₁; rw [abs_of_nonneg hnn_zt] at h1
    have h2 := hopTailMass_sq_poly hd1 hβ K_cap n₁ f₁; rw [abs_of_nonneg (sq_nonneg _)] at h2
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n₁ := one_le_pow₀ (by norm_num)
    have hle : 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) + 3 * 64 +
        3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 * B_piece ≤ B_all := le_max_right _ _
    have hconst_m : 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) ≤
        (3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ))) * (2 : ℝ) ^ n₁ :=
      le_mul_of_one_le_right (by positivity) h2ge1
    have hK2p : 0 ≤ 3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 := by positivity
    have h2p : 0 ≤ (2 : ℝ) ^ n₁ := by positivity
    dsimp only [rhs]; nlinarith only [h1, h2, hconst_m, hle, hK2p, h2p]
  -- Step 4: Integrate `hinner_f1` over `seqAvg d l (β - u_q)` and evaluate `seqAvg (β - u_q) rhs`!
  have hmo := seqAvg_mono_of_pow d l hbu_nn hBa_nn (by norm_num : (0 : ℝ) ≤ 2) hL_bd hR_bd hinner_f1
  have hseq_piece : ∀ z t, PoissonInsertion.seqAvg d l (β - u_q) (piece z t) =
      TorusModel.avg d l β (fun σ =>
        ((Nat.clog 2 (k + 1) : ℝ) ^ 4) *
          (∑ j : Fin k, CutSegmentQ26.segWeight σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) j ^ 2 + 1 / (k : ℝ)) +
        CutSegmentQ26.maxUncut σ (BoxReconnectQ25.shiftedCut t z) +
        (2 * |CutSegmentQ26.cutMass σ (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) - LocalRateAndBoxQ3.eta_L d l β| +
         2 * (LocalRateAndBoxQ3.eta_L d l β - η) ^ 2)) +
      3 * PoissonInsertion.seqAvg d l β (fun n f =>
        (W_same_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - 2 * mix) ^ 2) +
      3 * PoissonInsertion.seqAvg d l β (fun n f =>
        (W_diff_cut (endpL d l n f) (BoxReconnectQ25.shiftedCut t z) (BoxReconnectQ25.shiftedCut_injective t z) (W_H_push d l β n f) - lam) ^ 2) +
      6 * (2 / Real.sqrt (k : ℝ)) +
      6 * PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) :=
    fun z t => seqAvg_piece_recomb (K_cap := K_cap) hd hβ hη_lo hη_hi hlam hmix hSpec z t
  have hseq_rhs : PoissonInsertion.seqAvg d l (β - u_q) rhs =
      3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) +
      3 * PoissonInsertion.seqAvg d l (β - u_q) (fun n₁ f₁ => (hopTailMass d l β K_cap n₁ f₁) ^ 2) +
      3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l,
          BoxReconnectQ25.boxInjAvg d l r k (fun t => PoissonInsertion.seqAvg d l (β - u_q) (piece z t))) := by
    have hnn_zt : ∀ n₁ f₁, 0 ≤ (1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁) :=
      fun n₁ f₁ => mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hpiece_nn z t n₁ f₁))
    have hzt_sc : ∀ n₁ f₁, 0 ≤ 3 * (10 ^ 10 : ℝ) * (K_cap : ℝ) ^ 2 *
        ((1 / (TorusModel.V d l : ℝ)) * ∑ z : TorusModel.X d l, BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁)) :=
      fun n₁ f₁ => mul_nonneg (by positivity) (hnn_zt n₁ f₁)
    have hhead_nn : ∀ n₁ f₁, 0 ≤ 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)) +
        3 * (hopTailMass d l β K_cap n₁ f₁) ^ 2 := fun _ _ => by positivity
    dsimp only [rhs]
    rw [seqAvg_add_of_pow d l (β - u_q) hBa_nn (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₁ f₁ => by
            have hr := hR_bd n₁ f₁; dsimp only [rhs] at hr
            rw [abs_of_nonneg (add_nonneg (hhead_nn n₁ f₁) (hzt_sc n₁ f₁))] at hr
            rw [abs_of_nonneg (hhead_nn n₁ f₁)]; linarith [hzt_sc n₁ f₁])
          (fun n₁ f₁ => by
            have hr := hR_bd n₁ f₁; dsimp only [rhs] at hr
            rw [abs_of_nonneg (add_nonneg (hhead_nn n₁ f₁) (hzt_sc n₁ f₁))] at hr
            rw [abs_of_nonneg (hzt_sc n₁ f₁)]; linarith [hhead_nn n₁ f₁]),
        seqAvg_add_of_pow d l (β - u_q) hBa_nn (by norm_num : (0 : ℝ) ≤ 2)
          (fun n₁ f₁ => by
            have hr := hR_bd n₁ f₁; dsimp only [rhs] at hr
            rw [abs_of_nonneg (add_nonneg (hhead_nn n₁ f₁) (hzt_sc n₁ f₁))] at hr
            rw [abs_of_nonneg (by positivity)]; linarith [hzt_sc n₁ f₁, sq_nonneg (hopTailMass d l β K_cap n₁ f₁)])
          (fun n₁ f₁ => by
            have hr := hR_bd n₁ f₁; dsimp only [rhs] at hr
            rw [abs_of_nonneg (add_nonneg (hhead_nn n₁ f₁) (hzt_sc n₁ f₁))] at hr
            rw [abs_of_nonneg (by positivity)]
            linarith [hzt_sc n₁ f₁, (by positivity : 0 ≤ 3 * (16000 * (K_cap : ℝ) ^ 2 / Real.sqrt (k : ℝ)) + 3 * (2 / Real.sqrt (k : ℝ)))]),
        PoissonInsertion.seqAvg_const, PoissonInsertion.seqAvg_mul_const,
        PoissonInsertion.seqAvg_mul_const, PoissonInsertion.seqAvg_mul_const]
    congr 1; congr 1; congr 1
    rw [seqAvg_fin_sum_of_pow d l (β - u_q) (Finset.univ : Finset (TorusModel.X d l))
      (fun z n₁ f₁ => BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁))
      hBp_nn (by norm_num : (0 : ℝ) ≤ 2) (fun z _ n₁ f₁ => by
        have hnn : 0 ≤ BoxReconnectQ25.boxInjAvg d l r k (fun t => piece z t n₁ f₁) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => hpiece_nn z t n₁ f₁)
        rw [abs_of_nonneg hnn]
        have := boxInjAvg_mono (fun t => (le_abs_self _).trans (hpiece_bd z t n₁ f₁))
        rwa [boxInjAvg_const hSpec.hr_le hSpec.hkr] at this)]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold BoxReconnectQ25.boxInjAvg
    rw [PoissonInsertion.seqAvg_mul_const,
      seqAvg_fin_sum_of_pow d l (β - u_q) (Finset.univ : Finset (BoxReconnectQ25.BoxInj d l r k))
        (fun t n₁ f₁ => piece z t n₁ f₁) hBp_nn (by norm_num : (0 : ℝ) ≤ 2) (fun t _ => hpiece_bd z t)]
  refine hmo.trans ?_
  rw [hseq_rhs]
  simp_rw [hseq_piece]
  exact seqAvg_arcDevH_finish hd hK hβ hSpec

end

end Conjectures.EdgePublic.TothBridgeContactMeasures.SeqAvgRewire
