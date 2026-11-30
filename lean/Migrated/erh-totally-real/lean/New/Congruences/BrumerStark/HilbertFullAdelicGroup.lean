import New.Congruences.BrumerStark.HilbertArchimedeanLift
import Lib.ClassField.Global.QuadraticHeckeFamily
import New.BrumerStark.EisensteinPeriodCoefficient

/-!
# Rational invariance on all real components of Hilbert GL₂

A rational matrix moves every real sign component to the positive component.
Rational invariance of the positive lift proves that the choice of matrix has
no effect on the value.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

/-- Diagonal action of a rational matrix on the real frames. -/
def hilbertRealTranslate (γ : GL₂ F) (x : V → GL₂ ℝ) (v : V) : GL₂ ℝ :=
  GeneralLinearGroup.map (realEmb F v) γ * x v

omit [NumberField F] [IsTotallyReal F] in
private theorem translate_mul (γ δ : GL₂ F) (x : V → GL₂ ℝ) :
    hilbertRealTranslate (γ*δ) x = hilbertRealTranslate γ (hilbertRealTranslate δ x) := by
  funext v; simp [hilbertRealTranslate, mul_assoc]

omit [NumberField F] [IsTotallyReal F] in
private theorem det_translate (γ : GL₂ F) (x : V → GL₂ ℝ) (v : V) :
    (hilbertRealTranslate γ x v).det.val = realEmb F v γ.det.val * (x v).det.val := by
  simp [hilbertRealTranslate, GeneralLinearGroup.map_det]

/-- Weak approximation supplies a rational matrix moving any real frame to the positive component. -/
theorem hilbert_exists_positive_translate (x : V → GL₂ ℝ) :
    ∃ γ : GL₂ F, ∀ v, 0 < (hilbertRealTranslate γ x v).det.val := by
  let places := EisensteinCusp.realPlaceEmbedding (F := F)
  let ε (v : V) : ℤˣ := if 0 < (x v).det.val then 1 else -1
  obtain ⟨a, ha⟩ := exists_sign_eq_real (fun σ ↦ ε (places.symm σ))
  let γ : GL₂ F := diagGL ![a,1]
  have hdet : γ.det = a := by apply Units.ext; simp [γ, GeneralLinearGroup.val_det_apply]
  refine ⟨γ, fun v ↦ ?_⟩
  rw [det_translate, hdet]
  have hv := ha (places v)
  rw [places.symm_apply_apply] at hv
  change 0 < (ε v : ℝ) * realEmb F v a.val at hv
  by_cases hvx : 0 < (x v).det.val
  · rw [show ε v = 1 from ite_eq_left hvx] at hv
    exact mul_pos (by simpa using hv) hvx
  · rw [show ε v = -1 from ite_eq_right hvx] at hv
    exact mul_pos_of_neg_of_neg (by simpa using hv)
      (lt_of_le_of_ne (le_of_not_gt hvx) (x v).det.ne_zero)

variable {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- The Hilbert vector on the full real and finite adelic group. -/
def hilbertFullGroupValue (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) : ℂ :=
  let γ := (hilbert_exists_positive_translate x).choose
  hilbertGroupValue H hN (hilbertRealTranslate γ x) (rat γ * g)

private theorem same_translated_value (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (α δ : GL₂ F)
    (hα : ∀ v, 0 < (hilbertRealTranslate α x v).det.val)
    (hδ : ∀ v, 0 < (hilbertRealTranslate δ x v).det.val) :
    hilbertGroupValue H hN (hilbertRealTranslate α x) (rat α * g) =
      hilbertGroupValue H hN (hilbertRealTranslate δ x) (rat δ * g) := by
  have hre : hilbertRealTranslate (δ * α⁻¹) (hilbertRealTranslate α x) = hilbertRealTranslate δ x := by
    rw [← translate_mul, inv_mul_cancel_right]
  have hfe : rat (δ * α⁻¹) * (rat α * g) = rat δ * g := by
    rw [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]
  have htr (v : V) : 0 < realEmb F v (δ * α⁻¹).det.val := by
    have hpos := hδ v
    rw [← hre, det_translate] at hpos
    exact pos_of_mul_pos_left hpos (hα v).le
  have he := hilbertGroupValue_rational H hN (δ*α⁻¹) htr (hilbertRealTranslate α x) hα (rat α*g)
  change hilbertGroupValue H hN (hilbertRealTranslate (δ*α⁻¹) (hilbertRealTranslate α x)) _ = _ at he
  rw [hre, hfe] at he
  exact he.symm

private theorem value_of_positive_translate (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (δ : GL₂ F)
    (hδ : ∀ v, 0 < (hilbertRealTranslate δ x v).det.val) :
    hilbertFullGroupValue H hN x g = hilbertGroupValue H hN (hilbertRealTranslate δ x) (rat δ * g) :=
  same_translated_value H hN x g _ δ (hilbert_exists_positive_translate x).choose_spec hδ

/-- On the positive real group the extension agrees with the normalized lift. -/
theorem hilbertFullGroupValue_positive (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) (g : GL₂ (𝔸f F)) :
    hilbertFullGroupValue H hN x g = hilbertGroupValue H hN x g := by
  have he : hilbertRealTranslate (1 : GL₂ F) x = x := by funext v; simp [hilbertRealTranslate]
  have hpos : ∀ v, 0 < (hilbertRealTranslate (1 : GL₂ F) x v).det.val := he.symm ▸ hx
  simpa only [he, map_one, one_mul] using value_of_positive_translate H hN x g 1 hpos

/-- Left translation by any rational matrix fixes the full adelic form, including
matrices with mixed determinant signs at the real embeddings. -/
theorem hilbertFullGroupValue_rational (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (δ : GL₂ F) (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) :
    hilbertFullGroupValue H hN (fun v ↦ GeneralLinearGroup.map (realEmb F v) δ * x v) (rat δ * g) =
      hilbertFullGroupValue H hN x g := by
  change hilbertFullGroupValue H hN (hilbertRealTranslate δ x) (rat δ * g) = _
  obtain ⟨γ, hγ⟩ := hilbert_exists_positive_translate (hilbertRealTranslate δ x)
  rw [value_of_positive_translate H hN (hilbertRealTranslate δ x) (rat δ * g) γ hγ,
    value_of_positive_translate H hN x g (γ*δ) (translate_mul γ δ x ▸ hγ),
    translate_mul, map_mul, mul_assoc]

/-- Right Γ₁ invariance holds on every real sign component. -/
theorem hilbertFullGroupValue_level (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g t : GL₂ (𝔸f F)) (ht : t ∈ hilbertFrameLevel N ![0,1]) :
    hilbertFullGroupValue H hN x (g*t) = hilbertFullGroupValue H hN x g := by
  dsimp only [hilbertFullGroupValue]
  rw [← mul_assoc, hilbertGroupValue_level H hN _ _ _ ht]

/-- The full vector is nonzero: the positive affine section reaches every point of
the Hilbert tube, on the same finite frame as the nonzero marked evaluation. -/
theorem hilbertFullGroupValue_nonzero (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥) :
    ∃ x g, hilbertFullGroupValue H hN x g ≠ 0 := by
  obtain ⟨g, z, hz, h⟩ := (hilbertOrdinaryAdelicForm_cuspidal H hN).1
  let x (v : V) := (z v).re
  let y (v : V) := Units.mk0 (z v).im (hz v).ne'
  have hy (v : V) : 0 < (y v).val := hz v
  have he : (fun v ↦ (x v : ℂ) + Complex.I * (y v).val) = z := by
    funext v
    change ((z v).re : ℂ) + Complex.I * (z v).im = z v
    rw [mul_comm Complex.I, Complex.re_add_im]
  refine ⟨hilbertRealAffine y x, g, fun h0 ↦ h ?_⟩
  rw [hilbertFullGroupValue_positive H hN _ (fun v ↦ (hilbertRealAffine_det y x v).symm ▸ hy v) g] at h0
  have hv := hilbertGroupValue_affine_frame H hN x y hy g
  rwa [he, h0, zero_div, eq_comm] at hv

/-- The full vector has the parallel compact weight k at every real embedding. -/
theorem hilbertFullGroupValue_rotation (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (θ : V → ℝ) :
    hilbertFullGroupValue H hN (fun v ↦ x v * hilbertRotation (θ v)) g =
      Complex.exp (Complex.I * k * ∑ v, (θ v : ℂ)) * hilbertFullGroupValue H hN x g := by
  obtain ⟨γ, hγ⟩ := hilbert_exists_positive_translate x
  let X := hilbertRealTranslate γ x
  have htr : hilbertRealTranslate γ (fun v ↦ x v * hilbertRotation (θ v)) =
      fun v ↦ X v * hilbertRotation (θ v) := by funext v; exact (mul_assoc ..).symm
  have hpos (v : V) : 0 < (hilbertRealTranslate γ (fun w ↦ x w * hilbertRotation (θ w)) v).det.val := by
    rw [htr]
    simpa only [map_mul, Units.val_mul, hilbertRotation_det, mul_one] using! hγ v
  rw [value_of_positive_translate H hN _ g γ hpos, value_of_positive_translate H hN x g γ hγ, htr]
  exact hilbertGroupValue_rotation H hN X hγ _ θ

end ERH.DKRibet
