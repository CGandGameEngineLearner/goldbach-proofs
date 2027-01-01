import Conjectures.EdgePublic.GeoSobolevLogQuadrature.SpecCap

noncomputable section
namespace GSQ
open GCV

def SpecCapEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → GeoLogCrit.S 2,
    CapScale.Opt 0 x → ∀ t : ℝ, 0 < t → t ≤ 1/8 → 1 ≤ Real.sqrt n * t →
    GCV.energy x (cap t) ≤ C * (Real.sqrt n * t) ^ (-(1:ℝ)/8)

variable {n J : ℕ}

lemma spec_band_weight (x : Fin n → GeoLogCrit.S 2) (hj : 1 ≤ J)
    (f : ℝ → ℝ) (hf : GCV.Test f)
    (hcoef : ∀ k ∈ Finset.Ico J (2*J), (1 / (8*(J:ℝ)))^2/32 ≤ cf k f) :
    (∑ k ∈ Finset.Ico J (2*J), weight x k) ≤
      4194304 * (J:ℝ)^4 * energy x f := by
  have hp : (0:ℝ) < J := by exact_mod_cast hj
  have eq : 4194304 * (J:ℝ)^4 * ((1 / (8*(J:ℝ)))^2/32)^2 = 1 := by
    field_simp
    norm_num
  have sub : Finset.Ico J (2*J) ⊆ Finset.Ico 1 (2*J+1) := by
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨hj.trans h₁,by omega⟩
  have hw := (Finset.sum_le_sum_of_subset_of_nonneg (f:=fun k => weight x k * (cf k f)^2)
    sub (fun k _ _ => mul_nonneg (weight_nn x k) (sq_nonneg _))).trans (bess x f hf (2*J))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by positivity :
    (0:ℝ) ≤ 4194304 * (J:ℝ)^4))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k hk
  calc
    _ = 4194304 * (J:ℝ)^4 * (weight x k * ((1/(8*(J:ℝ)))^2/32)^2) := by
      rw [mul_left_comm,eq,mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (hcoef _ hk) 2) (weight_nn x k)) (by positivity)

lemma spec_band_data (h : SpecCapEnergy) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → GeoLogCrit.S 2, CapScale.Opt 0 x →
      ∀ J : ℕ, 1 ≤ J →
      let r := 8*(J:ℝ)/Real.sqrt (n:ℝ)
      (∑ k ∈ Finset.Ico J (2*J), weight x k) ≤
        C * (J:ℝ)^4 * (if r < 1 then r ^ ((1:ℝ)/8) else r ^ (-(2:ℝ))) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := smooth_energy
  refine ⟨4194304 * (A+B),by positivity,?_⟩
  intro n hn x hx J hj r
  have hj' : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have hp : (0:ℝ) < J := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr : 0 < r := by unfold r; positivity
  let t := 1/(8*(J:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/8 := by
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < 8*(J:ℝ))]
    linarith
  have hk (k) (h : k ∈ Finset.Ico J (2*J)) : (k:ℝ)*t ≤ 1/4 := by
    have hb' : (k:ℝ) < 2*(J:ℝ) := by exact_mod_cast (Finset.mem_Ico.mp h).2
    unfold t
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 8*(J:ℝ))]
    linarith
  have hid : Real.sqrt n * t = r⁻¹ := by
    unfold r t
    rw [inv_div]
    ring
  split
  · rename_i hr1
    have hcoef (k) (h : k ∈ Finset.Ico J (2*J)) : t^2/32 ≤ cf k (cap t) :=
      le_trans (by linarith [sq_nonneg t]) (spec_cap_cf k ht ht' (hk k h))
    have he := hA n hn x hx t ht ht' (by rw [hid]; exact one_le_inv₀ hr |>.mpr hr1.le)
    rw [hid,Real.inv_rpow hr.le,show -(1:ℝ)/8 = -((1:ℝ)/8) by ring,Real.rpow_neg hr.le,inv_inv] at he
    refine (spec_band_weight x hj _ (spec_cap_test ht) hcoef).trans ?_
    have he' := he.trans (mul_le_mul_of_nonneg_right
      (show A ≤ A+B by linarith) (by positivity))
    exact (mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ 4194304 * (J:ℝ)^4)).trans_eq
      (by ring)
  · have hcoef (k) (h : k ∈ Finset.Ico J (2*J)) : t^2/32 ≤ cf k (smoothK t) :=
      P_smooth k (hj.trans (Finset.mem_Ico.mp h).1) t ht ((hk k h).trans (by norm_num))
    have he := (hB n hn x hx t ht (by linarith)).trans
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le)
    have hh : (n:ℝ)*t^2 = r ^ (-(2:ℝ)) := by
      rw [Real.rpow_neg hr.le,Real.rpow_two,← inv_pow,← hid,mul_pow,Real.sq_sqrt hn'.le]
    rw [hh] at he
    refine (spec_band_weight x hj _ (test_smooth t) hcoef).trans ?_
    have he' := he.trans (mul_le_mul_of_nonneg_right
      (show B ≤ A+B by linarith) (by positivity))
    exact (mul_le_mul_of_nonneg_left he' (by positivity : (0:ℝ) ≤ 4194304 * (J:ℝ)^4)).trans_eq
      (by ring)

end GSQ
