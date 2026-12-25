import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesRead

/-!
Forms built from the lines (direction (2) of Lemma lines24): `H R i = Π_{h ∈ R \ i} L_h`,
their values at intersections, homogeneity.
-/

namespace SurfaceCore

open MvPolynomial

noncomputable section

/-- Product of the other lines of `R`. -/
def Hf (R : Finset ℕ) (i : ℕ) : P3 := ∏ h ∈ R.erase i, Lf h

theorem Lf_ipt_left (a b : ℕ) : eval (ipt a b) (Lf a) = 0 := by rw [Lf_ipt]; ring
theorem Lf_ipt_right (a b : ℕ) : eval (ipt a b) (Lf b) = 0 := by rw [Lf_ipt]; ring

theorem Hf_zero (R : Finset ℕ) (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (i : ℕ) :
    eval (ipt a b) (Hf R i) = 0 := by
  rw [Hf, map_prod]
  by_cases hai : a = i
  · subst hai
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩) (Lf_ipt_right a b)
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai, ha⟩) (Lf_ipt_left a b)

theorem Hf_other (R : Finset ℕ) (w j : ℕ) (hw : w ∈ R) (i : ℕ) (hi : i ≠ w) :
    eval (ipt w j) (Hf R i) = 0 := by
  rw [Hf, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hi, hw⟩) (Lf_ipt_left w j)

theorem Hf_self (R : Finset ℕ) (w j : ℕ) :
    eval (ipt w j) (Hf R w) = ∏ h ∈ R.erase w, (mh w - mh h) * (mh j - mh h) :=
  eval_prod_Lf _ w j

theorem sum_Hf_eval (R : Finset ℕ) (c : ℕ → ℤ) (w j : ℕ) (hw : w ∈ R) :
    eval (ipt w j) (∑ i ∈ R, C (c i) * Hf R i) =
      c w * ∏ h ∈ R.erase w, (mh w - mh h) * (mh j - mh h) := by
  rw [map_sum, Finset.sum_eq_single w]
  · rw [map_mul, eval_C, Hf_self]
  · intro i _ hi; rw [map_mul, Hf_other R w j hw i hi, mul_zero]
  · intro h; exact absurd hw h

theorem sum_Hf_zero (R : Finset ℕ) (c : ℕ → ℤ) (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    eval (ipt a b) (∑ i ∈ R, C (c i) * Hf R i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero (fun i _ => by rw [map_mul, Hf_zero R a b ha hb hab i, mul_zero])

theorem Lf_homog (h : ℕ) : (Lf h).IsHomogeneous 1 := by
  have h1 : (X 1 : P3).IsHomogeneous 1 := isHomogeneous_X ℤ 1
  have h2 : (C (mh h) * X 0 : P3).IsHomogeneous 1 := isHomogeneous_C_mul_X (mh h) 0
  have h3 : (C (mh h ^ 2) * X 2 : P3).IsHomogeneous 1 := isHomogeneous_C_mul_X (mh h ^ 2) 2
  exact (h1.sub h2).add h3

theorem Hf_homog (R : Finset ℕ) (i : ℕ) : (Hf R i).IsHomogeneous (R.erase i).card := by
  unfold Hf
  have := IsHomogeneous.prod (R.erase i) Lf (fun _ => 1) (fun h _ => Lf_homog h)
  simpa using this

theorem sum_Hf_homog (R : Finset ℕ) (c : ℕ → ℤ) (n : ℕ) (hR : ∀ i ∈ R, (R.erase i).card = n) :
    (∑ i ∈ R, C (c i) * Hf R i).IsHomogeneous n := by
  refine IsHomogeneous.sum _ _ _ (fun i hi => ?_)
  have := (isHomogeneous_C (Fin 3) (c i)).mul (Hf_homog R i)
  rwa [zero_add, hR i hi] at this

end

end SurfaceCore
