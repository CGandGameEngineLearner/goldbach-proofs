import Lib.CM.Colmez.DegreeTransport

/-!
# The degree of a lattice when the Gram determinants of a period family are rescaled

For a period family `(P, κ)` (`HermFam.ofPeriods`) the Gram determinant of a frame of `#ι` vectors
is `κ ^ g |det P|² |det σ(v)|²`, a positive real number (`gram_det_ofPeriods_re_pos`). If a second
family `(P', κ')` has `κ' ^ g |det P'|² = c_σ · κ ^ g |det P|²` at every embedding, with `c_σ > 0`,
then the degree of a full lattice changes by `−(Σ_σ log c_σ) / (2 [K : ℚ])`
(`deg_ofPeriods_of_det_mul`). erh-14's `deg_ofPeriods_eq_of_det` is the case `c = 1`. Use: the
isogeny formula for the Faltings height (`c_σ` is the index of the period lattices).
-/

noncomputable section

namespace New.Arakelov

open NumberField Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Gram determinant of a period family on `#ι` linearly independent vectors has positive real
part (it is `κ ^ g |det P|² |det σ(v)|²`). -/
lemma gram_det_ofPeriods_re_pos (P : (K →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (K →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) (σ : K →+* ℂ) {n : ℕ} {v : Fin n → ι → K}
    (hv : LinearIndependent K v) (e : Fin n ≃ ι) :
    0 < ((HermFam.ofPeriods P hP κ hκ).gram σ v).det.re := by
  have h_sq (x : ℂ) : star x * x = ((Complex.normSq x : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  -- the square matrix of the images of the frame is invertible
  have hD : ((embMatrix σ v).submatrix id e.symm).det ≠ 0 := by
    have h_inj : Function.Injective ((embMatrix σ v).submatrix id e.symm).mulVec := by
      intro x y hxy
      have h1 (x : ι → ℂ) : ((embMatrix σ v).submatrix id e.symm).mulVec x =
          (embMatrix σ v).mulVec (x ∘ e) := by
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
        exact (Fintype.sum_equiv e (fun j ↦ embMatrix σ v k j * x (e j))
          (fun i ↦ embMatrix σ v k (e.symm i) * x i) (fun j ↦ by simp)).symm
      rw [h1, h1] at hxy
      have h2 := embMatrix_mulVec_injective σ hv hxy
      funext i
      simpa using congrFun h2 (e.symm i)
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 h_inj) |>.ne_zero
  rw [gram_det_ofPeriods P hP κ hκ σ v e, h_sq, h_sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_pos (mul_pos (pow_pos (hκ σ) _) (Complex.normSq_pos.2 (hP σ)))
    (Complex.normSq_pos.2 hD)

/-- **The degree under a rescaling of the Gram determinants.** If
`κ' ^ g |det P'|² = c_σ · κ ^ g |det P|²` with `c_σ > 0` at every embedding, the degree of a
lattice all of whose frames have `#ι` vectors changes by `−(Σ_σ log c_σ) / (2 [K : ℚ])`. -/
theorem deg_ofPeriods_of_det_mul [NumberField K] {P P' : (K →+* ℂ) → Matrix ι ι ℂ}
    (hP : ∀ σ, (P σ).det ≠ 0) (hP' : ∀ σ, (P' σ).det ≠ 0) {κ κ' : (K →+* ℂ) → ℝ}
    (hκ : ∀ σ, 0 < κ σ) (hκ' : ∀ σ, 0 < κ' σ) (c : (K →+* ℂ) → ℝ) (hc : ∀ σ, 0 < c σ)
    (hdet : ∀ σ, (κ' σ : ℂ) ^ Fintype.card ι * (star (P' σ).det * (P' σ).det) =
      (c σ : ℂ) * ((κ σ : ℂ) ^ Fintype.card ι * (star (P σ).det * (P σ).det)))
    {E : Submodule (𝓞 K) (ι → K)} (hE : E.FG)
    (hfull : ∀ {r : ℕ} (v : Fin r → ι → K), IsFrame K E v → r = Fintype.card ι) :
    deg (HermFam.ofPeriods P' hP' κ' hκ') E =
      deg (HermFam.ofPeriods P hP κ hκ) E - (∑ σ, Real.log (c σ)) / (2 * finrank ℚ K) := by
  obtain ⟨v, hv⟩ := exists_isFrame E hE
  have hr := hfull v hv
  let e : Fin (latRank K E) ≃ ι := (finCongr hr).trans (Fintype.equivFin ι).symm
  have h_gram (σ : K →+* ℂ) : ((HermFam.ofPeriods P' hP' κ' hκ').gram σ v).det =
      (c σ : ℂ) * ((HermFam.ofPeriods P hP κ hκ).gram σ v).det := by
    rw [gram_det_ofPeriods P' hP' κ' hκ' σ v e, gram_det_ofPeriods P hP κ hκ σ v e, hdet σ]
    ring
  have h_log (σ : K →+* ℂ) : Real.log ((HermFam.ofPeriods P' hP' κ' hκ').gram σ v).det.re =
      Real.log (c σ) + Real.log ((HermFam.ofPeriods P hP κ hκ).gram σ v).det.re := by
    rw [h_gram σ, Complex.re_ofReal_mul,
      Real.log_mul (hc σ).ne' (gram_det_ofPeriods_re_pos P hP κ hκ σ hv.2.1 e).ne']
  rw [arakelovDegree_eq_degreeOfFamily _ hE hv, arakelovDegree_eq_degreeOfFamily _ hE hv]
  unfold degreeOfFamily
  rw [Finset.sum_congr rfl fun σ _ ↦ h_log σ, Finset.sum_add_distrib]
  ring

end New.Arakelov
