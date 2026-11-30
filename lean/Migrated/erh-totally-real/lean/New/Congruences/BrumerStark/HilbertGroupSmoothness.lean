import New.Congruences.BrumerStark.HilbertFullAdelicGroup
import Lib.General.Analysis.HolomorphicIntegrals
import Mathlib.Analysis.Matrix.Normed

/-!
# Real smoothness of the localized Hilbert group vector

Near a given invertible real frame, one rational matrix makes all determinants positive
throughout a neighborhood. There the normalized vector is the composition of the marked
holomorphic form with the fractional linear map, times smooth determinant and weight factors.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Filter
open scoped Classical Topology ContDiff Matrix.Norms.Elementwise

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "GL₂" => GL (Fin 2)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

/-- The real matrix chart of a group function, extended by zero outside GL₂. -/
def hilbertMatrixChart {S : Type*} (f : (S → GL₂ ℝ) → ℂ) (X : S → M₂) : ℂ :=
  if h : ∀ v, IsUnit (X v) then f (fun v ↦ (h v).unit) else 0

/-- The matrix chart agrees with its function on the invertible locus. -/
theorem hilbertMatrixChart_units {S : Type*} (f : (S → GL₂ ℝ) → ℂ) (x : S → GL₂ ℝ) :
    hilbertMatrixChart f (fun v ↦ (x v).val) = f x := by
  simp [hilbertMatrixChart, fun v ↦ (x v).isUnit]

/-- Complex coordinate of a real matrix row against the vector (i,1). -/
def hilbertRowValue {S : Type*} (X : S → M₂) (v : S) (i : Fin 2) : ℂ :=
  (X v i 0 : ℂ) * Complex.I + (X v i 1 : ℂ)

/-- Matrix-coordinate formula for the normalized vector on the positive real component. -/
def hilbertPositiveChart (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) (X : V → M₂) : ℂ :=
  ((((∏ v, (X v).det) * finIdeleAbs g.det) ^ ((k : ℝ) / 2) : ℝ) : ℂ) *
    (∏ v, hilbertRowValue X v 1) ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN g (fun v ↦ hilbertRowValue X v 0 / hilbertRowValue X v 1)

omit [IsTotallyReal F] in
private theorem smooth_positive (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) :
    ContDiffAt ℝ ∞ (hilbertPositiveChart H hN g) (fun v ↦ (x v).val) := by
  let X : V → M₂ := fun v ↦ (x v).val
  let Z (T : V → M₂) (v : V) := hilbertRowValue T v 0 / hilbertRowValue T v 1
  have hden (v : V) : hilbertRowValue X v 1 ≠ 0 :=
    UpperHalfPlane.denom_ne_zero_of_im (x v) (by simp : Complex.I.im ≠ 0)
  have hz : Z X ∈ hilbertTube V := by
    intro v
    change 0 < (UpperHalfPlane.num (x v) Complex.I / UpperHalfPlane.denom (x v) Complex.I).im
    rw [UpperHalfPlane.moebius_im]
    exact div_pos (mul_pos (hx v) (by simp)) (UpperHalfPlane.normSq_denom_pos _ (by simp))
  have hopen : IsOpen (hilbertTube V) := by
    change IsOpen {z : V → ℂ | ∀ v, 0 < (z v).im}
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v ↦ isOpen_lt continuous_const (by fun_prop)
  have ha : AnalyticAt ℂ (hilbertOrdinaryAdelicForm H hN g) (Z X) := by
    apply analyticAt_of_eventually_differentiableAt
    filter_upwards [hopen.mem_nhds hz] with z hz'
    exact (hilbertOrdinaryAdelicForm_all_frames H hN g).1.differentiableAt (hopen.mem_nhds hz')
  have hf : ContDiffAt ℝ ∞ (hilbertOrdinaryAdelicForm H hN g) (Z X) := ha.contDiffAt.restrict_scalars ℝ
  have hrow (v : V) (j : Fin 2) : ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ hilbertRowValue T v j) X := by
    have he (i : Fin 2) : ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ (T v j i : ℂ)) X :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp X (show ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ T v j i) X by fun_prop)
    exact ((he 0).mul contDiffAt_const).add (he 1)
  have hZ : ContDiffAt ℝ ∞ Z X := by
    apply contDiffAt_pi.mpr
    intro v
    simpa only [Z, div_eq_mul_inv, Pi.inv_apply] using! (hrow v 0).mul ((hrow v 1).inv (hden v))
  have hprod : ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ ∏ v, hilbertRowValue T v 1) X := by
    exact contDiffAt_prod fun v _ ↦ hrow v 1
  have hm : ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ (∏ v, (T v).det) * finIdeleAbs g.det) X := by
    simp only [det_fin_two]
    fun_prop
  have hpos : 0 < (∏ v, (X v).det) * finIdeleAbs g.det :=
    mul_pos (Finset.prod_pos fun v _ ↦ hx v) ideleAbs_pos
  have hw : ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ (∏ v, hilbertRowValue T v 1) ^ (-(k : ℤ))) X := by
    simp only [_root_.zpow_neg, zpow_natCast]
    exact (hprod.pow k).inv (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hden v))
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp X (hm.rpow_const_of_ne hpos.ne')).mul hw).mul (hf.comp X hZ)

/-- A fixed rational translate gives the positive-component formula on a neighborhood
of any invertible real frame. This germ also computes all of its right derivatives. -/
theorem hilbertMatrixChart_germ (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) (x : V → GL₂ ℝ) (γ : GL₂ F)
    (hγ : ∀ v, 0 < (hilbertRealTranslate γ x v).det.val) :
    hilbertMatrixChart (fun y ↦ hilbertFullGroupValue H hN y g) =ᶠ[𝓝 (fun v ↦ (x v).val)]
      fun T ↦ hilbertPositiveChart H hN (GeneralLinearGroup.map (algebraMap F (𝔸f F)) γ * g)
        (fun v ↦ (GeneralLinearGroup.map (realEmb F v) γ).val * T v) := by
  let X : V → M₂ := fun v ↦ (x v).val
  let C (v : V) := GeneralLinearGroup.map (realEmb F v) γ
  let trans (T : V → M₂) (v : V) := (C v).val * T v
  let g' := GeneralLinearGroup.map (algebraMap F (𝔸f F)) γ * g
  change _ =ᶠ[𝓝 X] (hilbertPositiveChart H hN g') ∘ trans
  have hopen : IsOpen {T : V → M₂ | ∀ v, 0 < (trans T v).det} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun v ↦ isOpen_lt continuous_const ?_
    simp only [trans, det_mul, det_fin_two]
    fun_prop
  filter_upwards [hopen.mem_nhds (show ∀ v, 0 < (trans X v).det from hγ)] with T hT
  have hu (v : V) : IsUnit (T v) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    have h := (hT v).ne'
    rw [show (trans T v).det = (C v).val.det * (T v).det from det_mul ..] at h
    exact right_ne_zero_of_mul h
  let y (v : V) := (hu v).unit
  have he : (fun v ↦ (y v).val) = T := funext fun v ↦ (hu v).unit_spec
  rw [← he, hilbertMatrixChart_units, ← hilbertFullGroupValue_rational H hN γ y g,
    hilbertFullGroupValue_positive H hN _ (fun v ↦ show 0 < (C v * y v).val.det from
      (congrArg (fun A : V → M₂ ↦ 0 < (trans A v).det) he).mpr (hT v))]
  rfl

/-- The extension to all sign components is infinitely differentiable on the whole
invertible real locus in the matrix chart. -/
theorem hilbertFullGroupValue_contDiffAt (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (g : GL₂ (𝔸f F)) (x : V → GL₂ ℝ) :
    ContDiffAt ℝ ∞ (hilbertMatrixChart (fun y ↦ hilbertFullGroupValue H hN y g)) (fun v ↦ (x v).val) := by
  let X : V → M₂ := fun v ↦ (x v).val
  obtain ⟨γ, hγ⟩ := hilbert_exists_positive_translate x
  let C (v : V) := GeneralLinearGroup.map (realEmb F v) γ
  let trans (T : V → M₂) (v : V) := (C v).val * T v
  let g' := GeneralLinearGroup.map (algebraMap F (𝔸f F)) γ * g
  have hs : ContDiffAt ℝ ∞ (hilbertPositiveChart H hN g') (trans X) := smooth_positive H hN g' _ hγ
  have ht : ContDiffAt ℝ ∞ trans X := by
    apply contDiffAt_pi.mpr
    intro v
    let L : M₂ →L[ℝ] M₂ := (LinearMap.mulLeft ℝ (C v).val).toContinuousLinearMap
    exact L.contDiff.contDiffAt.comp X (show ContDiffAt ℝ ∞ (fun T : V → M₂ ↦ T v) X by fun_prop)
  exact (hs.comp X ht).congr_of_eventuallyEq (hilbertMatrixChart_germ H hN g x γ hγ)

end ERH.DKRibet
