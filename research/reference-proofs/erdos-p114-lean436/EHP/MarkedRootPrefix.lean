module

public import EHP.MarkedRootEnergy
public import EHP.RootEnergyConstant

@[expose] public section
noncomputable section

open Complex Set
open scoped ENNReal

namespace EHP

/-- For any marked subset, bound the sum of the radii by the energy.
Choosing the roots of largest modulus gives the prefix bound of
the manuscript. -/
theorem marked_root_prefix {m : ℕ} (hm : 2≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (s : Finset (Fin m)) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (A : ℝ) (hA : 0≤A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    (∑ i ∈ s, ‖ξ i‖) ≤ A*((m:ℝ)+(s.card:ℝ)-2)/(sᶜ.card:ℝ) := by
  classical
  let t := sᶜ
  let v : ℂ := (t.card:ℂ)⁻¹*(∑ j ∈ t, ξ j)
  let y (i : Fin m) := ξ i-v
  have hk : (0:ℝ)<t.card := by exact_mod_cast Finset.card_pos.mpr ht
  have hkC : (t.card:ℂ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ht).ne'
  have hmR : (2:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0<(m:ℝ) := by linarith
  have hms : (s.card:ℂ)+(t.card:ℂ)=m := by exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin m)
  have htv : (t.card:ℂ)*v=∑ j ∈ t, ξ j := by dsimp [v]; rw [mul_inv_cancel_left₀ hkC]
  have hsc : (∑ i ∈ s, ξ i)= -((t.card:ℂ)*v) := by
    rw [htv]
    exact eq_neg_of_add_eq_zero_left ((s.sum_add_sum_compl ξ).trans hc)
  have hy : (∑ i ∈ s, y i)= -(m:ℂ)*v := by
    simp only [y,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hsc,←hms]
    ring
  let P := ∑ i ∈ s, ‖ξ i‖
  let Y := ∑ i ∈ s, ‖y i‖
  let D := ∑ i ∈ s, ∑ j ∈ t, ‖ξ i-ξ j‖
  have hD : 0≤D := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  have hC : 0<2*equalPairConstant/(m:ℝ) :=
    div_pos (mul_pos (by norm_num) ((by norm_num : (0:ℝ)<913/1000).trans equalPairConstant_gt)) hm₀
  have hh := (marked_root_energy_lower s hs ht ξ).trans hU
  change ENNReal.ofReal ((2*equalPairConstant/(m:ℝ))*D)≤_ at hh
  have hcross := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hD),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg) hA)] at hcross
  have hDA : D≤(m:ℝ)*A := by
    apply (mul_le_mul_iff_right₀ hC).mp
    convert hcross using 1; field_simp
  have hyi (i : Fin m) : (t.card:ℝ)*‖y i‖≤∑ j ∈ t, ‖ξ i-ξ j‖ := by
    have hid : (∑ j ∈ t, (ξ i-ξ j))=(t.card:ℂ)*y i := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,←htv]
      dsimp only [y]
      ring
    have h := norm_sum_le t (fun j => ξ i-ξ j)
    rw [hid,norm_mul] at h
    simpa using h
  have hY : (t.card:ℝ)*Y≤D := by
    dsimp only [Y,D]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => hyi i)
  have hpi (i : Fin m) (hi : i∈s) :
      (m:ℝ)*‖ξ i‖≤((m:ℝ)-2)*‖y i‖+Y := by
    have he := Finset.sum_erase_add s y hi
    rw [hy] at he
    have hid : (m:ℂ)*ξ i=((m:ℂ)-1)*y i-(∑ j ∈ s.erase i, y j) := by
      rw [eq_sub_of_add_eq he]
      dsimp only [y]
      ring
    have hn := norm_sub_le (((m:ℂ)-1)*y i) (∑ j ∈ s.erase i, y j)
    rw [←hid,norm_mul,norm_mul,show (m:ℂ)-1=(((m:ℝ)-1:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0≤(m:ℝ)-1)] at hn
    have hn' : (m:ℝ)*‖ξ i‖≤((m:ℝ)-1)*‖y i‖+‖∑ j ∈ s.erase i, y j‖ := by simpa using hn
    have ha := Finset.sum_erase_add s (fun j => ‖y j‖) hi
    change _+_=Y at ha
    linarith only [hn',norm_sum_le (s.erase i) y,ha]
  have hP := Finset.sum_le_sum hpi
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hP
  change (m:ℝ)*P≤((m:ℝ)-2)*Y+(s.card:ℝ)*Y at hP
  have hcoef : 0≤(m:ℝ)+(s.card:ℝ)-2 := by linarith only [hmR,Nat.cast_nonneg (α:=ℝ) s.card]
  apply (le_div_iff₀ hk).mpr
  apply (mul_le_mul_iff_right₀ hm₀).mp
  change (m:ℝ)*(P*(t.card:ℝ))≤_
  calc
    _ ≤ ((m:ℝ)+(s.card:ℝ)-2)*((t.card:ℝ)*Y) := by
      nlinarith only [mul_le_mul_of_nonneg_right hP hk.le]
    _ ≤ ((m:ℝ)+(s.card:ℝ)-2)*((m:ℝ)*A) := mul_le_mul_of_nonneg_left (hY.trans hDA) hcoef
    _ = _ := by ring

end EHP
