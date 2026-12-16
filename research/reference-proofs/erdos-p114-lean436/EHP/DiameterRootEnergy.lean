module

public import EHP.UnequalPairRootEnergy
public import EHP.AnchoredTriangleDefect
public import EHP.RootEnergyBridge

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal

namespace EHP

theorem anchored_root_energy_scaled {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) (hij : i ≠ j) :
    let t : ℝ := ((m : ℝ)-2)/2
    (∑ k ∈ (Finset.univ.erase i).erase j,
      (weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
       weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ))) ≤
      ENNReal.ofReal ((m : ℝ)-2)*weightedRootEnergy ξ (fun _ => 1) := by
  dsimp only
  let t : ℝ := ((m : ℝ)-2)/2
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hw (k : Fin 2) : 0 ≤ (![t,1] : Fin 2 → ℝ) k := by fin_cases k <;> simp [ht]
  let s := (Finset.univ.erase i).erase j
  let f (k l : Fin m) (z : ℂ) := weightedRootDefect
    (![ξ k, ξ l] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z
  have hfn (k l : Fin m) (z : ℂ) : 0 ≤ f k l z := weightedRootDefect_nonneg _ _ hw z
  have hfm (k l : Fin m) : Measurable (fun z => ENNReal.ofReal (f k l z)) :=
    ENNReal.measurable_ofReal.comp (measurable_weightedRootDefect _ _)
  have hsumM (k : Fin m) : Measurable (fun z =>
      ENNReal.ofReal (f k i z)+ENNReal.ofReal (f k j z)) := by
    simpa only [Pi.add_apply] using! (hfm k i).add (hfm k j)
  have he : (∑ k ∈ s,
      (weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
       weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ))) =
      (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ,
        ∑ k ∈ s, ENNReal.ofReal (f k i z+f k j z) := by
    simp_rw [ENNReal.ofReal_add (hfn _ _ _) (hfn _ _ _)]
    rw [lintegral_finsetSum _ (fun k _ => hsumM k)]
    simp_rw [lintegral_add_left (hfm _ i), Finset.mul_sum, mul_add]
    rfl
  change (∑ k ∈ s, _) ≤ _
  rw [he]
  calc
    _ ≤ (ENNReal.ofReal Real.pi)⁻¹ * ∫⁻ z : ℂ,
        ENNReal.ofReal (((m : ℝ)-2)*weightedRootDefect ξ (fun _ => 1) z) := by
      gcongr
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => add_nonneg (hfn k i _) (hfn k j _))]
      exact ENNReal.ofReal_le_ofReal (anchored_root_defect hm ξ i j hij _)
    _ = _ := by
      simp_rw [ENNReal.ofReal_mul (by linarith : 0 ≤ (m : ℝ)-2)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold weightedRootEnergy
      ring

theorem root_energy_distance_lower {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) :
    let t : ℝ := ((m : ℝ)-2)/2
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖ξ i-ξ j‖) ≤
      weightedRootEnergy ξ (fun _ => 1) := by
  dsimp only
  by_cases hij : i = j
  · subst j
    simp
  let t : ℝ := ((m : ℝ)-2)/2
  let C : ℝ := 2*t/(1+t+Real.sqrt t)
  let s := (Finset.univ.erase i).erase j
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp [t]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hs : (s.card : ℝ) = (m : ℝ)-2 := by
    dsimp [s]
    rw [card_two_erase i j hij, Nat.cast_sub (by omega)]
    norm_num
  have hpoint (k : Fin m) : ENNReal.ofReal (C*‖ξ i-ξ j‖) ≤
      weightedRootEnergy (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) +
      weightedRootEnergy (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) := by
    have hdist : ‖ξ i-ξ j‖ ≤ ‖ξ k-ξ i‖+‖ξ k-ξ j‖ := by
      calc
        _ = ‖(ξ i-ξ k)+(ξ k-ξ j)‖ := by congr 1; ring
        _ ≤ ‖ξ i-ξ k‖+‖ξ k-ξ j‖ := norm_add_le _ _
        _ = _ := by rw [norm_sub_rev (ξ i) (ξ k)]
    calc
      _ ≤ ENNReal.ofReal (C*(‖ξ k-ξ i‖+‖ξ k-ξ j‖)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdist hC)
      _ = ENNReal.ofReal (C*‖ξ k-ξ i‖)+ENNReal.ofReal (C*‖ξ k-ξ j‖) := by
        rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := add_le_add (unequal_pair_root_energy_lower t ht _ _)
        (unequal_pair_root_energy_lower t ht _ _)
  have hsum := (Finset.sum_le_sum (fun k (_ : k ∈ s) => hpoint k)).trans
    (anchored_root_energy_scaled hm ξ i j hij)
  have he : (∑ _k ∈ s, ENNReal.ofReal (C*‖ξ i-ξ j‖)) =
      ENNReal.ofReal ((m : ℝ)-2)*ENNReal.ofReal (C*‖ξ i-ξ j‖) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← hs]
    simp
  rw [he] at hsum
  have hk : 0 < (m : ℝ)-2 := by linarith
  have h := mul_le_mul_left hsum (ENNReal.ofReal ((m : ℝ)-2))⁻¹
  rw [mul_comm _ (ENNReal.ofReal ((m : ℝ)-2))⁻¹,
    mul_comm _ (ENNReal.ofReal ((m : ℝ)-2))⁻¹,
    ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hk)) ENNReal.ofReal_ne_top,
    one_mul, one_mul] at h
  exact h

theorem polynomial_angular_root_distance_bound (P : ℂ[X]) (hp : P.Monic)
    (hm : 3 ≤ P.natDegree) (ξ : Fin P.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) (i j : Fin P.natDegree) :
    let t : ℝ := ((P.natDegree : ℝ)-2)/2
    ENNReal.ofReal ((2*t/(1+t+Real.sqrt t))*‖ξ i-ξ j‖) ≤
      (ENNReal.ofReal Real.pi)⁻¹ *
        ∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
          ENNReal.ofReal (affineLineDeficit P 0 (Complex.exp ((φ : ℂ)*Complex.I))) := by
  dsimp only
  rw [angular_mean_eq_weightedRootEnergy P hp (by omega) ξ hξ]
  exact root_energy_distance_lower hm ξ i j

end EHP
