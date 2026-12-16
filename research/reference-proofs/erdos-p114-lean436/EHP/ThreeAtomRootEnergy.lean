module

public import EHP.SharpPairRootEnergy
public import EHP.ThreeDirectionMoment
public import EHP.RootWeightDecomposition

@[expose] public section
noncomputable section

open Complex Real Set
open scoped ENNReal

namespace EHP

private def rootDirection (z : ℂ) : ℂ := ‖z‖⁻¹ • z

private theorem norm_rootDirection {z : ℂ} (hz : z≠0) : ‖rootDirection z‖=1 := by
  simp [rootDirection,hz]

private theorem rootDirection_scale {z : ℂ} (hz : z≠0) : ‖z‖ • rootDirection z=z := by
  rw [rootDirection,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

private theorem equal_radial_mass_pair {v w : ℂ} (hv : v≠0) (hw : w≠0)
    (s : ℝ) (hs : 0≤s) :
    ENNReal.ofReal (equalPairConstant*s*‖rootDirection v-rootDirection w‖) ≤
      weightedRootEnergy (![v,w] : Fin 2 → ℂ) (![s/‖v‖,s/‖w‖] : Fin 2 → ℝ) := by
  rcases hs.eq_or_lt with he|hs₀
  · rw [←he]; simp
  have hv₀ := norm_pos_iff.mpr hv
  have hw₀ := norm_pos_iff.mpr hw
  have hsum := add_pos hv₀ hw₀
  have hscale : (s/‖v‖)*(s/‖w‖)/(s/‖v‖+s/‖w‖)=s/(‖v‖+‖w‖) := by
    field_simp [hs₀.ne',hv₀.ne',hw₀.ne',hsum.ne', (add_pos (div_pos hs₀ hv₀) (div_pos hs₀ hw₀)).ne']; ring
  have hp := sharp_two_atom_root_energy (s/‖v‖) (s/‖w‖) (div_pos hs₀ hv₀) (div_pos hs₀ hw₀) v w
  rw [hscale] at hp
  have hc := scaled_unit_chord ‖v‖ ‖w‖ hv₀.le hw₀.le _ _ (norm_rootDirection hv) (norm_rootDirection hw)
  rw [rootDirection_scale hv,rootDirection_scale hw] at hc
  apply le_trans _ hp
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (2*equalPairConstant*(s/(‖v‖+‖w‖)))*((‖v‖+‖w‖)*(‖rootDirection v-rootDirection w‖/2)) := by
      field_simp [hsum.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (mul_nonneg (mul_nonneg (by norm_num) equalPairConstant_nonneg)
      (div_nonneg hs hsum.le))

/-- Three positive atoms with barycenter zero. The directions may be
collinear and the atoms need not be distinct. -/
theorem three_atom_centered_first_moment (ξ : Fin 3 → ℂ) (w : Fin 3 → ℝ)
    (hw : ∀ i, 0<w i) (hξ : ∀ i, ξ i≠0) (hc : ∑ i, w i • ξ i=0) :
    ENNReal.ofReal ((Real.sqrt 3/2)*equalPairConstant*(∑ i, w i*‖ξ i‖))≤
      weightedRootEnergy ξ w := by
  let r (i : Fin 3) := w i*‖ξ i‖
  let u (i : Fin 3) := rootDirection (ξ i)
  let S := ∑ i, r i
  let B (i : Fin 3) := (S-2*r i)/2
  have hr (i) : 0<r i := mul_pos (hw i) (norm_pos_iff.mpr (hξ i))
  have hu (i) : ‖u i‖=1 := norm_rootDirection (hξ i)
  have hc' : (∑ i, r i • u i)=0 := by
    have he (i) : r i • u i=w i • ξ i := by
      change (w i*‖ξ i‖) • rootDirection (ξ i)=_
      rw [mul_smul,rootDirection_scale (hξ i)]
    simp_rw [he]; exact hc
  obtain ⟨hn,hm⟩ := three_direction_first_moment r u hr hu hc'
  have hnB (i) : 0≤B i := div_nonneg (hn i) (by norm_num)
  let f (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]
  let v (i : Fin 3) : Fin 2 → ℝ := ![B i/‖ξ (i+1)‖,B i/‖ξ (i+2)‖]
  let weight (i : Fin 3) := indexWeights (f i) (v i)
  have hv (i : Fin 3) (j : Fin 2) : 0≤v i j := by
    fin_cases j <;> simp only [v] <;>
      exact div_nonneg (hnB i) (norm_nonneg _)
  have hwg (i j) : 0≤weight i j := Finset.sum_nonneg (fun k _ => by
    split_ifs <;> first | exact hv i k | exact le_rfl)
  have hmass (j : Fin 3) : ∑ i, weight i j=w j := by
    have hnorm : ∀ i, ‖ξ i‖≠0 := fun i => norm_ne_zero_iff.mpr (hξ i)
    fin_cases j <;> norm_num [weight,indexWeights,v,f,Fin.sum_univ_two,Fin.sum_univ_three,B,S,r] <;>
      field_simp [hnorm] <;> ring
  have hpair (i : Fin 3) :
      ENNReal.ofReal (equalPairConstant*B i*‖u (i+1)-u (i+2)‖)≤weightedRootEnergy ξ (weight i) := by
    dsimp only [weight]
    rw [weightedRootEnergy_indexWeights]
    have he : ξ ∘ f i = (![ξ (i+1),ξ (i+2)] : Fin 2 → ℂ) := by funext j; fin_cases j <;> rfl
    rw [he]
    exact equal_radial_mass_pair (hξ _) (hξ _) _ (hnB i)
  have hactual : Real.sqrt 3/2*equalPairConstant*S ≤
      ∑ i, equalPairConstant*B i*‖u (i+1)-u (i+2)‖ := by
    calc
      _ = equalPairConstant*(Real.sqrt 3/2*S) := by ring
      _ ≤ equalPairConstant*(∑ i, (S-2*r i)*(‖u (i+1)-u (i+2)‖/2)) :=
        mul_le_mul_of_nonneg_left hm equalPairConstant_nonneg
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [B]
        ring
  change ENNReal.ofReal (Real.sqrt 3/2*equalPairConstant*S)≤_
  apply (ENNReal.ofReal_le_ofReal hactual).trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
    (mul_nonneg equalPairConstant_nonneg (hnB i)) (norm_nonneg _))]
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hpair i)).trans
  have h := weightedRootEnergy_finset_sum ξ Finset.univ weight (fun j _ i => hwg j i)
  simpa only [hmass] using h

end EHP
