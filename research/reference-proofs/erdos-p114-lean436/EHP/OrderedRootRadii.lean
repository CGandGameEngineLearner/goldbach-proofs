module

public import EHP.CenteredFirstAbsoluteMoment
public import EHP.MarkedRootPrefix
public import EHP.RadiiPowerMajorant

@[expose] public section
noncomputable section

open Finset
open scoped ENNReal

namespace EHP

/-- Bounds on individual radii and all real moments of the root-counting
measure. The labels need not be sorted and roots may repeat. -/
theorem ordered_root_radii {m : ℕ} (hm : 5≤m) (ξ : Fin m → ℂ)
    (hc : ∑ i, ξ i=0) (A : ℝ) (hA : 0<A)
    (hU : weightedRootEnergy ξ (fun _ => 1)≤ENNReal.ofReal (2*equalPairConstant*A)) :
    let S := 1000*A/433
    let D := (S+A)/((m:ℝ)-1)
    (∀ i, ‖ξ i‖≤A) ∧ ∀ q : ℝ, 1≤q → ∑ i, ‖ξ i‖^q ≤ A^q+(S-A)*D^(q-1) := by
  let S := 1000*A/433
  let D := (S+A)/((m:ℝ)-1)
  let b (i : Fin m) := ‖ξ i‖
  have hb (i) : 0≤b i := norm_nonneg _
  have hc₀ : 0<equalPairConstant := lt_trans (by norm_num : (0:ℝ)<913/1000) equalPairConstant_gt
  have hmul : 0<2*equalPairConstant := mul_pos (by norm_num) hc₀
  have hbound : 0≤2*equalPairConstant*A := (mul_pos hmul hA).le
  have hmax (i) : b i≤A := by
    have h := (centered_root_sharp_radius (by omega : 2≤m) ξ hc i).trans hU
    exact (mul_le_mul_iff_right₀ hmul).mp ((ENNReal.ofReal_le_ofReal_iff hbound).mp h)
  have hcent := centered_weighted_first_absolute_moment ξ (fun _ => 1) (fun _ => by norm_num)
    (by simpa only [one_smul] using hc)
  simp only [one_mul] at hcent
  have hfirst := (ENNReal.ofReal_le_ofReal_iff hbound).mp (hcent.trans hU)
  have hfirst' : Real.sqrt 3/2*(∑ i, b i) ≤ 2*A := by
    apply (mul_le_mul_iff_right₀ hc₀).mp
    change equalPairConstant*(Real.sqrt 3/2*(∑ i, ‖ξ i‖))≤equalPairConstant*(2*A)
    linarith only [hfirst]
  have hsqrt : (433/250:ℝ)<Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have htotal : ∑ i, b i≤S := by
    dsimp only [S]
    linarith only [hfirst',mul_le_mul_of_nonneg_right hsqrt.le
      (show 0≤∑ i, b i from Finset.sum_nonneg (fun i _ => hb i))]
  have hmR : (5:ℝ)≤m := by exact_mod_cast hm
  have hm₀ : 0<(m:ℝ)-1 := by linarith only [hmR]
  have hS : 0<S := by dsimp only [S]; positivity
  have hD : 0<D := div_pos (add_pos hS hA) hm₀
  have hDA : D<A := by
    apply (div_lt_iff₀ hm₀).mpr
    dsimp only [S]
    nlinarith only [mul_le_mul_of_nonneg_right hmR hA.le,hA]
  have hDS : D*((m:ℝ)-1)=S+A := div_mul_cancel₀ _ hm₀.ne'
  let s := univ.filter (fun i => D<b i)
  have hmem (i) : i∈s ↔ D<b i := by simp [s]
  have hexid : ∑ i, max (b i-D) 0 = (∑ i∈s, b i)-(s.card:ℝ)*D := by
    calc
      _ = ∑ i∈s, max (b i-D) 0 := (Finset.sum_subset (Finset.subset_univ s) (by
        intro i _ hi
        exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (hmem _).mpr hi))))).symm
      _ = ∑ i∈s, (b i-D) := Finset.sum_congr rfl (fun i hi =>
        max_eq_left (sub_nonneg.mpr ((hmem _).mp hi).le))
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hexcess : ∑ i, max (b i-D) 0 ≤ A-D := by
    rw [hexid]
    by_cases hs : s.Nonempty
    · have hcount : (1:ℝ)≤s.card := by exact_mod_cast Finset.card_pos.mpr hs
      suffices hpre : (∑ i∈s, b i) ≤ A+((s.card:ℝ)-1)*D by linarith only [hpre]
      by_cases hcase : S≤A+((s.card:ℝ)-1)*D
      · exact ((Finset.sum_le_univ_sum_of_nonneg (fun i => hb i)).trans htotal).trans hcase
      · have hsc : (s.card:ℝ)+(sᶜ.card:ℝ)=m := by exact_mod_cast s.card_add_card_compl.trans (Fintype.card_fin m)
        have hwide : 2*A<(sᶜ.card:ℝ)*D := by
          have he : (sᶜ.card:ℝ)=(m:ℝ)-s.card := by linarith only [hsc]
          rw [he]
          linarith only [hDS,lt_of_not_ge hcase]
        have ht : 0<(sᶜ.card:ℝ) := by
          by_contra! h
          linarith only [mul_nonpos_of_nonpos_of_nonneg h hD.le,hwide,hA]
        have hcomp : sᶜ.Nonempty := Finset.card_pos.mp (by exact_mod_cast ht)
        apply (marked_root_prefix (by omega : 2≤m) ξ hc s hs hcomp A hA.le hU).trans
        apply (div_le_iff₀ ht).mpr
        rw [←hsc]
        linarith only [mul_le_mul_of_nonneg_right hwide.le (sub_nonneg.mpr hcount)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      simpa using hDA.le
  exact ⟨hmax, fun q hq => sum_rpow_of_total_and_excess b S A D q hD hDA hq hb hmax htotal hexcess⟩

end EHP
