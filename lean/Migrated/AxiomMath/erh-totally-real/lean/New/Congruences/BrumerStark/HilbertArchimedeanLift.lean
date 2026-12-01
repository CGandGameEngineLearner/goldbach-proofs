import New.Congruences.BrumerStark.HilbertAdelicComponents
import New.BrumerStark.HilbertOrdinaryCuspNumberField
import Lib.Adelic.Adeles.IdeleModulus

/-!
# The normalized Hilbert form on real and finite GL₂ frames

The real automorphy factor is the product of the lower-row denominators at i.
The determinant factor includes the finite idele modulus; the product formula
then gives invariance under the diagonal rational positive group.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix UpperHalfPlane
open scoped Classical nonZeroDivisors UpperHalfPlane

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))
local notation "arch" => fun (γ : GL₂ F) (v : V) ↦ GeneralLinearGroup.map (realEmb F v) γ

private def archPoint (x : V → GL₂ ℝ) (v : V) : ℂ := num (x v) Complex.I / denom (x v) Complex.I

private def archDen (x : V → GL₂ ℝ) : ℂ := ∏ v, denom (x v) Complex.I

omit [NumberField F] [IsTotallyReal F] in
private theorem archPoint_mem {x : V → GL₂ ℝ} (hx : ∀ v, 0 < (x v).det.val) :
    archPoint x ∈ hilbertTube V := by
  intro v
  change 0 < (num (x v) Complex.I / denom (x v) Complex.I).im
  rw [moebius_im]
  exact div_pos (mul_pos (hx v) (by simp)) (normSq_denom_pos _ (by simp))

private def frameModulus (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) : ℝ :=
  (∏ v, (x v).det.val) * finIdeleAbs g.det

private theorem modulus_rational (γ : GL₂ F) (hγ : ∀ v, 0 < realEmb F v γ.det.val)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) :
    frameModulus (fun v ↦ arch γ v * x v) (rat γ * g) = frameModulus x g := by
  unfold frameModulus
  simp only [map_mul, Units.val_mul, GeneralLinearGroup.map_det, Units.coe_map, MonoidHom.coe_ofClass,
    Finset.prod_mul_distrib]
  rw [prod_realEmb_eq_abs_norm F hγ]
  change _ * _ * (finIdeleAbs (principalIdele γ.det) * _) = _
  rw [finIdeleAbs_principalIdele, Rat.cast_inv]
  have hn : ((|Algebra.norm ℚ γ.det.val| : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr γ.det.ne_zero)
  field_simp

variable {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}

/-- The adelic lift in arithmetic Fourier normalization, on positive real frames. -/
def hilbertGroupValue (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) : ℂ :=
  ((frameModulus x g ^ ((k : ℝ) / 2) : ℝ) : ℂ) * archDen x ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN g (archPoint x)

omit [IsTotallyReal F] in
/-- At a positive real frame the holomorphic parameter and the archimedean weight
factor are common to every finite translate. Only its determinant modulus changes. -/
theorem hilbertGroupValue_finite_factor (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) :
    ∃ z ∈ hilbertTube V, ∃ C : ℂ, ∀ g : GL₂ (𝔸f F),
      hilbertGroupValue H hN x g = C * ((finIdeleAbs g.det ^ ((k : ℝ)/2) : ℝ) : ℂ) *
        hilbertOrdinaryAdelicForm H hN g z := by
  refine ⟨archPoint x, archPoint_mem hx,
    ((((∏ v, (x v).det.val) ^ ((k : ℝ)/2)) : ℝ) : ℂ) * archDen x ^ (-(k : ℤ)), fun g ↦ ?_⟩
  rw [hilbertGroupValue, frameModulus, Real.mul_rpow (Finset.prod_nonneg fun v _ ↦ (hx v).le)
    (show 0 < finIdeleAbs g.det from ideleAbs_pos).le, Complex.ofReal_mul]
  ring

/-- The determinant normalization and the marked form give rational left invariance. -/
theorem hilbertGroupValue_rational (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (γ : GL₂ F) (hγ : ∀ v, 0 < realEmb F v γ.det.val) (x : V → GL₂ ℝ)
    (hx : ∀ v, 0 < (x v).det.val) (g : GL₂ (𝔸f F)) :
    hilbertGroupValue H hN (fun v ↦ arch γ v * x v) (rat γ*g) = hilbertGroupValue H hN x g := by
  have hγ' (v : V) : 0 < (arch γ v).det.val := by simpa [GeneralLinearGroup.map_det] using hγ v
  have he : archPoint (fun v ↦ arch γ v * x v) = hilbertMobius (realEmb F) γ (archPoint x) := by
    funext v
    let G := arch γ v
    let τ : ℍ := ⟨Complex.I, by simp⟩
    have hgx : 0 < (G * x v).det.val := by simpa [G] using mul_pos (hγ' v) (hx v)
    have e := congrArg (fun t : ℍ ↦ (t : ℂ)) (mul_smul G (x v) τ)
    rw [coe_smul_of_det_pos hgx, coe_smul_of_det_pos (hγ' v), coe_smul_of_det_pos (hx v)] at e
    exact e
  have hden : archDen (fun v ↦ arch γ v * x v) =
      (∏ v, chartVec (realEmb F) (archPoint x) (γ.val 1 0) (γ.val 1 1) v) * archDen x := by
    calc
      _ = ∏ v, denom (arch γ v) (archPoint x v) * denom (x v) Complex.I :=
        Finset.prod_congr rfl fun v _ ↦ denom_cocycle _ _ (by simp : Complex.I.im ≠ 0)
      _ = _ := Finset.prod_mul_distrib
  obtain ⟨-, c, hlev, -⟩ := H.2.2.choose_spec.1
  unfold hilbertGroupValue hilbertOrdinaryAdelicForm
  rw [modulus_rational γ hγ, hden, he, hilbertAdelicValue_rational hlev hN γ g (archPoint_mem hx), mul_zpow]
  ring

omit [IsTotallyReal F] in
private theorem integral_det_modulus {t : GL₂ (𝔸f F)} (ht : t ∈ intGL (Fin 2) (Ô F)) :
    finIdeleAbs t.det = 1 := by
  obtain ⟨k, rfl⟩ := ht
  apply ideleAbs_finIdeleIncl_eq_one
  rw [idelesUnitOff_empty, GeneralLinearGroup.map_det]
  exact ⟨k.det.val.prop, k.det⁻¹.val.prop⟩

omit [IsTotallyReal F] in
/-- The finite modulus is one on the whole marked level; hence the normalized
group vector has the same Γ₁ invariance as the lattice evaluation. -/
theorem hilbertGroupValue_level (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g t : GL₂ (𝔸f F)) (ht : t ∈ hilbertFrameLevel N ![0,1]) :
    hilbertGroupValue H hN x (g*t) = hilbertGroupValue H hN x g := by
  obtain ⟨-, c, hlev, -⟩ := H.2.2.choose_spec.1
  simp only [hilbertGroupValue, frameModulus, map_mul, integral_det_modulus ht.1, mul_one,
    hilbertOrdinaryAdelicForm, hilbertAdelicValue_mul hlev hN g t ht]

/-- The real affine frame acts on i by x + i y, with lower-row denominator one. -/
def hilbertRealAffine {ι : Type} (y : ι → ℝˣ) (x : ι → ℝ) (v : ι) : GL₂ ℝ :=
  GeneralLinearGroup.upperRightHom (x v) * diagGL ![y v,1]

private theorem affine_matrix {ι : Type} (y : ι → ℝˣ) (x : ι → ℝ) (v : ι) :
    (hilbertRealAffine y x v).val = !![(y v).val,x v;0,1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hilbertRealAffine, Matrix.mul_apply, Fin.sum_univ_two]

/-- The real affine section has the prescribed determinant at each embedding. -/
theorem hilbertRealAffine_det {ι : Type} (y : ι → ℝˣ) (x : ι → ℝ) (v : ι) :
    (hilbertRealAffine y x v).det.val = (y v).val := by
  simp [GeneralLinearGroup.val_det_apply, affine_matrix, det_fin_two]

omit [IsTotallyReal F] in
/-- Dividing off the positive determinant factor recovers the holomorphic evaluation
at the point x + i y on the original finite frame g. -/
theorem hilbertGroupValue_affine_frame (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → ℝ) (y : V → ℝˣ) (hy : ∀ v, 0 < (y v).val) (g : GL₂ (𝔸f F)) :
    hilbertGroupValue H hN (hilbertRealAffine y x) g /
      ((((∏ v, (y v).val) * finIdeleAbs g.det) ^ ((k : ℝ)/2) : ℝ) : ℂ) =
      hilbertOrdinaryAdelicForm H hN g (fun v ↦ (x v : ℂ) + Complex.I * (y v).val) := by
  have he : archPoint (hilbertRealAffine y x) = fun v ↦ (x v : ℂ) + Complex.I * (y v).val := by
    funext v
    simp [archPoint, num, denom, affine_matrix, add_comm, mul_comm]
  have hden : archDen (hilbertRealAffine y x) = 1 := by simp [archDen, denom, affine_matrix]
  have hpos : 0 < ((∏ v, (y v).val) * finIdeleAbs g.det) ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos (mul_pos (Finset.prod_pos fun v _ ↦ hy v)
    (show 0 < finIdeleAbs g.det from ideleAbs_pos)) ((k : ℝ) / 2)
  simp only [hilbertGroupValue, frameModulus, hilbertRealAffine_det, he, hden, _root_.one_zpow,
    mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

omit [IsTotallyReal F] in
/-- On diagonal finite frames the modulus is the finite idele norm of u. -/
theorem hilbertGroupValue_affine (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → ℝ) (y : V → ℝˣ) (hy : ∀ v, 0 < (y v).val) (u : (𝔸f F)ˣ) :
    hilbertGroupValue H hN (hilbertRealAffine y x) (diagGL ![u,1]) /
      ((((∏ v, (y v).val) * finIdeleAbs u) ^ ((k : ℝ)/2) : ℝ) : ℂ) =
      hilbertOrdinaryAdelicForm H hN (diagGL ![u,1]) (fun v ↦ (x v : ℂ) + Complex.I * (y v).val) := by
  have hd : (diagGL ![u,1]).det = u := by apply Units.ext; simp [GeneralLinearGroup.val_det_apply]
  simpa only [hd] using hilbertGroupValue_affine_frame H hN x y hy (diagGL ![u,1])

/-- Rotation by θ in the maximal compact subgroup, in the convention of the
infinitesimal generator E₀₁ − E₁₀. -/
def hilbertRotation (θ : ℝ) : GL₂ ℝ :=
  GeneralLinearGroup.mkOfDetNeZero !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] (by
    simp [det_fin_two]
    nlinarith [Real.sin_sq_add_cos_sq θ])

theorem hilbertRotation_det (θ : ℝ) : (hilbertRotation θ).det.val = 1 := by
  simp [hilbertRotation, GeneralLinearGroup.val_det_apply, det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem rotation_denom (θ : ℝ) :
    denom (hilbertRotation θ) Complex.I = Complex.exp (-((θ : ℂ)) * Complex.I) := by
  rw [Complex.exp_mul_I]
  simp [denom, hilbertRotation, add_comm]

private theorem rotation_point (θ : ℝ) :
    num (hilbertRotation θ) Complex.I / denom (hilbertRotation θ) Complex.I = Complex.I := by
  apply (div_eq_iff (denom_ne_zero_of_im _ (by simp : Complex.I.im ≠ 0))).mpr
  change (Real.cos θ : ℂ) * Complex.I + Real.sin θ =
    Complex.I * (((-Real.sin θ : ℝ) : ℂ) * Complex.I + Real.cos θ)
  rw [Complex.ofReal_neg]
  linear_combination (Real.sin θ : ℂ) * Complex.I_sq

omit [IsTotallyReal F] in
/-- On the positive component the weight-k vector transforms by its exact compact character. -/
theorem hilbertGroupValue_rotation (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) (g : GL₂ (𝔸f F)) (θ : V → ℝ) :
    hilbertGroupValue H hN (fun v ↦ x v * hilbertRotation (θ v)) g =
      Complex.exp (Complex.I * k * ∑ v, (θ v : ℂ)) * hilbertGroupValue H hN x g := by
  let τ : ℍ := ⟨Complex.I, by simp⟩
  have hr (v : V) : 0 < (hilbertRotation (θ v)).det.val := (hilbertRotation_det _).symm ▸ zero_lt_one
  have hfix (v : V) : hilbertRotation (θ v) • τ = τ := by
    apply UpperHalfPlane.coe_injective
    rw [coe_smul_of_det_pos (hr v)]
    exact rotation_point _
  have hpt : archPoint (fun v ↦ x v * hilbertRotation (θ v)) = archPoint x := by
    funext v
    have h := congrArg (fun z : ℍ ↦ (z : ℂ)) (mul_smul (x v) (hilbertRotation (θ v)) τ)
    rw [hfix, coe_smul_of_det_pos (hx v), coe_smul_of_det_pos (by simpa using mul_pos (hx v) (hr v))] at h
    exact h
  have hden : archDen (fun v ↦ x v * hilbertRotation (θ v)) =
      archDen x * Complex.exp (∑ v, (-(θ v : ℂ)) * Complex.I) := by
    simp only [archDen, denom_cocycle _ _ (by simp : Complex.I.im ≠ 0), rotation_point,
      Finset.prod_mul_distrib]
    simp only [rotation_denom, Complex.exp_sum]
  have hmod : frameModulus (fun v ↦ x v * hilbertRotation (θ v)) g = frameModulus x g := by
    simp only [frameModulus, map_mul, Units.val_mul, hilbertRotation_det, mul_one]
  have hw : Complex.exp (∑ v, (-(θ v : ℂ)) * Complex.I) ^ (-(k : ℤ)) =
      Complex.exp (Complex.I * k * ∑ v, (θ v : ℂ)) := by
    rw [_root_.zpow_neg, zpow_natCast, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    ring
  rw [hilbertGroupValue, hpt, hmod, hden, mul_zpow, hw, hilbertGroupValue]
  ring

end ERH.DKRibet
