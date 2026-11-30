import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Lib.General.NumberTheory.LatticeCovolumes
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# The complex determinant norm and its dual in Yuan–Zhang, Lemma 2.1

The antiholomorphic form with coefficients w evaluates to ∑ wᵢ conj zᵢ.
Its imaginary part divided by π is the integral covector corresponding to
the periods of the dual torus. The factor π accounts for the (0,1)
projection of a covector with periods in 2πiℤ.
-/

noncomputable section
open New Complex MeasureTheory Module Submodule ZSpan LinearMap
open scoped Classical ComplexConjugate

namespace ERH.Colmez
section Dual
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
variable (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem dualBasis_det {ι : Type*} [Fintype ι] [DecidableEq ι] (b c : Basis ι ℝ V) :
    (B.dualBasis hB b).det (B.dualBasis hB c) = c.det b := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose (c.toMatrix b)]
  congr 1
  ext i j
  rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply]
  have he : B (B.dualBasis hB c j) = c.coord j := by
    apply c.ext
    intro t
    simp [LinearMap.BilinForm.apply_dualBasis_left, Finsupp.single_apply, eq_comm]
  rw [he]
  rfl

theorem dual_covolume_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (b : Basis ι ℤ L) :
    ZLattice.covolume (B.dualSubmodule L) μ =
      μ.real (fundamentalDomain (B.dualBasis hB (b.ofZLatticeBasis ℝ))) := by
  let e := b.ofZLatticeBasis ℝ
  let t := B.dualBasis hB e
  have hd : B.dualSubmodule L = span ℤ (Set.range t) := by
    conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis B hB e
  rw [hd]
  exact ZLattice.covolume_eq_measure_fundamentalDomain _ μ (ZSpan.isAddFundamentalDomain t μ)

include hB in
/-- The covolume of the integral dual times the primal covolume is independent
of the full lattice, for any fixed nondegenerate pairing and any Haar measure. -/
theorem dual_period_volume_product (L M : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology M] [IsZLattice ℝ M] :
    ZLattice.covolume (B.dualSubmodule L) μ * ZLattice.covolume L μ =
      ZLattice.covolume (B.dualSubmodule M) μ * ZLattice.covolume M μ := by
  let b := finBasisOfFinrankEq ℤ L (ZLattice.rank ℝ L)
  let c := finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)
  let e := b.ofZLatticeBasis ℝ
  let t := c.ofZLatticeBasis ℝ
  have hL := ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ)
  have hM := ZLattice.covolume_eq_measure_fundamentalDomain M μ (ZLattice.isAddFundamentalDomain c μ)
  rw [dual_covolume_eq μ B hB L b, dual_covolume_eq μ B hB M c, hL, hM]
  change μ.real (fundamentalDomain (B.dualBasis hB e)) * μ.real (fundamentalDomain e) =
    μ.real (fundamentalDomain (B.dualBasis hB t)) * μ.real (fundamentalDomain t)
  rw [measureReal_fundamentalDomain e μ t,
    measureReal_fundamentalDomain (B.dualBasis hB t) μ (B.dualBasis hB e), dualBasis_det]
  ring

end Dual

variable (ι : Type) [Fintype ι]

/-- The integral duality condition in antiholomorphic coordinates. -/
def hodgePeriodPairing : _root_.LinearMap.BilinForm ℝ (ι → ℂ) :=
  LinearMap.mk₂ ℝ (fun w z : ι → ℂ ↦ (∑ i, (w i * conj (z i)).im) / Real.pi)
    (fun x y z ↦ by simp [add_mul, Finset.sum_add_distrib, add_div])
    (fun c x z ↦ by simp [Complex.real_smul, mul_assoc, ← Finset.mul_sum, mul_div_assoc])
    (fun x y z ↦ by simp [mul_add, Finset.sum_add_distrib, add_div])
    (fun c x z ↦ by simp [Complex.real_smul, mul_left_comm, ← mul_div_assoc, Finset.mul_sum, mul_add])

theorem hodgePeriodPairing_nondegenerate : (hodgePeriodPairing ι).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  ext i
  have h₁ := hx (Pi.single i 1)
  have hI := hx (Pi.single i I)
  have h (z : ℂ) : hodgePeriodPairing ι x (Pi.single i z) = (x i * conj z).im / Real.pi := by
    change (∑ j, (x j * conj ((Pi.single i z : ι → ℂ) j)).im) / _ = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  rw [h, div_eq_zero_iff] at h₁ hI
  exact Complex.ext (by simpa using hI.resolve_right Real.pi_ne_zero)
    (by simpa using h₁.resolve_right Real.pi_ne_zero)

/-- In antiholomorphic coordinates, the period pairing identifies w with the
real covector whose 2πi-multiple has (0,1) part z ↦ Σ wᵢ conj zᵢ. -/
theorem hodgePeriodPairing_projection (w z : ι → ℂ) :
    ∑ i, w i * conj (z i) =
      (Real.pi : ℂ) * I * ((hodgePeriodPairing ι w z : ℂ) + I *
        (hodgePeriodPairing ι w (I • z) : ℂ)) := by
  have hI : hodgePeriodPairing ι w (I • z) = -(∑ i, (w i * conj (z i)).re) / Real.pi := by
    change (∑ i, (w i * conj ((I • z) i)).im) / Real.pi = _
    rw [← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_left_comm]
  rw [hI]
  change ∑ i, w i * conj (z i) = (Real.pi : ℂ) * I *
    (↑((∑ i, (w i * conj (z i)).im) / Real.pi) + I * ↑(_ / Real.pi))
  apply Complex.ext <;> simp [Complex.re_sum, Complex.im_sum, field]

/-- The dual period lattice consists exactly of the antiholomorphic parts of
2πi times integral covectors on the original period lattice. -/
theorem mem_hodgeDualPeriods_iff (L : Submodule ℤ (ι → ℂ)) (w : ι → ℂ) :
    w ∈ (hodgePeriodPairing ι).dualSubmodule L ↔
      ∃ f : Module.Dual ℝ (ι → ℂ), (∀ z ∈ L, ∃ n : ℤ, f z = n) ∧
        ∀ z : ι → ℂ, ∑ i, w i * conj (z i) =
          (Real.pi : ℂ) * I * ((f z : ℂ) + I * (f (I • z) : ℂ)) := by
  constructor
  · intro h
    refine ⟨hodgePeriodPairing ι w, fun z hz ↦ ?_, hodgePeriodPairing_projection ι w⟩
    obtain ⟨a,ha⟩ := Submodule.mem_one.mp (h z hz)
    exact ⟨a, ha.symm⟩
  · rintro ⟨f,hf,he⟩ z hz
    obtain ⟨a,ha⟩ := hf z hz
    apply Submodule.mem_one.mpr
    refine ⟨a,?_⟩
    have h := congrArg Complex.im ((hodgePeriodPairing_projection ι w z).symm.trans (he z))
    simp only [mul_im, mul_re, ofReal_im, ofReal_re, I_re, I_im, zero_mul, mul_zero,
      mul_one, add_zero, zero_add, sub_zero, add_re] at h
    exact ha.symm.trans (mul_left_cancel₀ Real.pi_ne_zero h).symm

abbrev hodgeStandardBasis : Basis (Σ _ : ι, Fin 2) ℝ (ι → ℂ) := Pi.basis fun _ ↦ Complex.basisOneI

private lemma standardBasis_real (i : ι) (r : Fin 2) (z : ι → ℂ) :
    (∑ j, (((hodgeStandardBasis ι ⟨i,r⟩) j) * conj (z j)).re) = ((hodgeStandardBasis ι).repr z ⟨i,r⟩) := by
  change _ = (Complex.basisOneI.repr (z i)) r
  rw [Finset.sum_eq_single i]
  · fin_cases r <;> simp [hodgeStandardBasis, Pi.basis_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  · intro j _ hji
    simp [hodgeStandardBasis, Pi.basis_apply, Pi.single_eq_of_ne hji]
  · simp

def hodgePiIMap : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) := ((Real.pi : ℂ) * I) • LinearMap.id

lemma dual_standardBasis (i) :
    (hodgePeriodPairing ι).dualBasis (hodgePeriodPairing_nondegenerate ι) (hodgeStandardBasis ι) i =
      hodgePiIMap ι (hodgeStandardBasis ι i) := by
  apply LinearMap.ker_eq_bot.mp (hodgePeriodPairing_nondegenerate ι).ker_eq_bot
  apply (hodgeStandardBasis ι).ext
  intro j
  rw [_root_.LinearMap.BilinForm.apply_dualBasis_left]
  change _ = (∑ t, (((Real.pi : ℂ) * I * (hodgeStandardBasis ι i) t) * conj ((hodgeStandardBasis ι j) t)).im) / Real.pi
  have hc (x y : ℂ) : (((Real.pi : ℂ) * I * x) * conj y).im = Real.pi * (x * conj y).re := by
    simp [Complex.mul_im, Complex.mul_re]
    ring
  simp_rw [hc]
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ Real.pi_ne_zero]
  obtain ⟨q,r⟩ := i
  rw [standardBasis_real, Basis.repr_self, Finsupp.single_apply]

/-- In a complex coordinate frame the period covolumes of the torus and its
dual multiply to π^(2g), with g its complex dimension. -/
theorem hodge_dual_covolume (L : Submodule ℤ (ι → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume ((hodgePeriodPairing ι).dualSubmodule L) * ZLattice.covolume L =
      Real.pi ^ (2 * Fintype.card ι) := by
  let b := hodgeStandardBasis ι
  let B := hodgePeriodPairing ι
  let M := span ℤ (Set.range b)
  let t := B.dualBasis (hodgePeriodPairing_nondegenerate ι) b
  have hb : volume.real (fundamentalDomain b) = 1 := by
    simp [Measure.real, b, hodgeStandardBasis, New.volume_fundamentalDomain_pi_basis _ (fun _ ↦ New.volume_fundamentalDomain_basisOneI)]
  have hdu : B.dualSubmodule M = span ℤ (Set.range t) :=
    _root_.LinearMap.BilinForm.dualSubmodule_span_of_basis _ (hodgePeriodPairing_nondegenerate ι) _
  rw [dual_period_volume_product volume B (hodgePeriodPairing_nondegenerate ι) L M, hdu,
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain b volume),
    ZLattice.covolume_eq_measure_fundamentalDomain _ volume (ZSpan.isAddFundamentalDomain t volume),
    measureReal_fundamentalDomain t volume b, hb, mul_one, mul_one]
  have ht : (t : (Σ _ : ι, Fin 2) → (ι → ℂ)) = (hodgePiIMap ι).restrictScalars ℝ ∘ b :=
    funext (dual_standardBasis ι)
  rw [ht, Basis.det_comp, Basis.det_self, mul_one, LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  simp [hodgePiIMap, LinearMap.det_smul, pow_mul, sq]

/-- In a holomorphic frame and its antiholomorphic dual, the squared norms
of arbitrary top forms multiply to the squared absolute determinant pairing.
The form coefficients are taken in the induced determinant frames. -/
theorem hodge_determinant_norm_product (L : Submodule ℤ (ι → ℂ)) [DiscreteTopology L] [IsZLattice ℝ L]
    (a b : ℂ) :
    (‖a‖ ^ 2 * ZLattice.covolume L / Real.pi ^ Fintype.card ι) *
        (‖b‖ ^ 2 * ZLattice.covolume ((hodgePeriodPairing ι).dualSubmodule L) /
          Real.pi ^ Fintype.card ι) = ‖a * conj b‖ ^ 2 := by
  have h := hodge_dual_covolume ι L
  rw [two_mul, pow_add] at h
  rw [norm_mul, Complex.norm_conj, mul_pow]
  field_simp
  linear_combination ‖a‖ ^ 2 * ‖b‖ ^ 2 * h

end ERH.Colmez
