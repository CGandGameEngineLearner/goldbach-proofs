module

public import EHP.WeightedRootEnergy

@[expose] public section

noncomputable section

namespace EHP

theorem anchored_triangle_defect {ι : Type*} (s : Finset ι) (v : ι → ℂ) (a b : ℂ) :
    let t : ℝ := (s.card : ℝ)/2
    (∑ j ∈ s, ((t*‖v j‖+‖a‖-‖t • v j+a‖) +
      (t*‖v j‖+‖b‖-‖t • v j+b‖))) ≤
      (s.card : ℝ) * ((∑ j ∈ s, ‖v j‖)+‖a‖+‖b‖-‖(∑ j ∈ s, v j)+a+b‖) := by
  dsimp only
  let t : ℝ := (s.card : ℝ)/2
  have he : (∑ j ∈ s, ((t • v j+a)+(t • v j+b))) =
      (s.card : ℝ) • ((∑ j ∈ s, v j)+a+b) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Complex.real_smul]
    simp only [← Finset.mul_sum]
    dsimp [t]
    push_cast
    ring
  have h : ‖∑ j ∈ s, ((t • v j+a)+(t • v j+b))‖ ≤
      ∑ j ∈ s, (‖t • v j+a‖+‖t • v j+b‖) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => norm_add_le _ _))
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)] at h
  change (∑ j ∈ s, ((t*‖v j‖+‖a‖-‖t • v j+a‖) +
    (t*‖v j‖+‖b‖-‖t • v j+b‖))) ≤ _
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul] at h ⊢
  dsimp [t] at *
  nlinarith

theorem sum_two_erase {m : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin m → A) (i j : Fin m) (hij : i ≠ j) :
    (∑ k ∈ (Finset.univ.erase i).erase j, f k)+f i+f j = ∑ k, f k := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i := by simp [Ne.symm hij]
  calc
    _ = ((∑ k ∈ (Finset.univ.erase i).erase j, f k)+f j)+f i := by ac_rfl
    _ = _ := by rw [Finset.sum_erase_add _ _ hj,
      Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem card_two_erase {m : ℕ} (i j : Fin m) (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = m-2 := by
  have hj : j ∈ (Finset.univ : Finset (Fin m)).erase i := by simp [Ne.symm hij]
  rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]
  omega

theorem anchored_root_defect {m : ℕ} (hm : 3 ≤ m) (ξ : Fin m → ℂ)
    (i j : Fin m) (hij : i ≠ j) (z : ℂ) :
    let t : ℝ := ((m : ℝ)-2)/2
    (∑ k ∈ (Finset.univ.erase i).erase j,
      (weightedRootDefect (![ξ k, ξ i] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z +
       weightedRootDefect (![ξ k, ξ j] : Fin 2 → ℂ) (![t,1] : Fin 2 → ℝ) z)) ≤
      ((m : ℝ)-2)*weightedRootDefect ξ (fun _ => 1) z := by
  dsimp only
  have hs : ((((Finset.univ.erase i).erase j).card : ℕ) : ℝ) = (m : ℝ)-2 := by
    rw [card_two_erase i j hij, Nat.cast_sub (by omega)]
    norm_num
  have h := anchored_triangle_defect ((Finset.univ.erase i).erase j)
    (fun k => 1/(z-ξ k)) (1/(z-ξ i)) (1/(z-ξ j))
  dsimp only at h
  rw [hs, sum_two_erase _ i j hij, sum_two_erase _ i j hij] at h
  simpa only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_mul, one_smul] using h

end EHP
