import New.Colmez.WeilRelation
import New.Colmez.PlaneChange

/-!
# Scalars of the local Weil representation: conjugation, squares, scalings

For a finite place `w` of a number field `K`:

* `weilGauss_conj`: `conj (weilGauss d s) = weilGauss d (-s)`;
* `weilGauss_mul_sq`: `weilGauss d (s u²) = |u|⁻¹ weilGauss d s`;
* `map_pi_units_mul`, `integral_pi_units_mul`: the coordinatewise scaling `x ↦ (a i x i)` of
  `K_w^n` scales the Haar measure by `∏ |a i|`;
* `fourierPi_scale`: `ℱ(φ(a ·))(y) = (∏ |a i|)⁻¹ ℱφ(a⁻¹ y)`.

Consumer: the relations of the Weil representation of `SL₂(K_w)` on the Schwartz–Bruhat space
(`New/Colmez/LocalWeilRep.lean`; Yuan–Zhang §6.1, YZZ §2.1.3).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped ComplexConjugate NNReal ENNReal Pointwise

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) {n : Type*} [Fintype n]

lemma gaussInt_conj (s c : (LocField w)ˣ) :
    conj (gaussInt K w s c) = gaussInt K w (-s) c := by
  rw [gaussInt, gaussInt, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  rw [← localAddCharC_neg]
  congr 1
  rw [Units.val_neg]
  ring

variable {K w} in
lemma isGaussLarge_neg {d s c : (LocField w)ˣ} (h : IsGaussLarge K w d s c) :
    IsGaussLarge K w d (-s) c := by
  unfold IsGaussLarge at h ⊢
  have hX : ((d * (twoUnit K w * twoUnit K w * -s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) =
      -((d * (twoUnit K w * twoUnit K w * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, mul_inv_rev, mul_neg,
      neg_mul, inv_neg]
  rw [hX]
  exact neg_mem h

variable {K w} in
/-- **Complex conjugation of the stable Gauss integral.** -/
theorem weilGauss_conj {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s : (LocField w)ˣ) :
    conj (weilGauss K w d s) = weilGauss K w d (-s) := by
  obtain ⟨c, hc⟩ := exists_isGaussLarge K w d s
  rw [← gaussInt_eq_weilGauss hd hc, ← gaussInt_eq_weilGauss hd (isGaussLarge_neg hc),
    gaussInt_conj]

variable {K w} in
/-- **The stable Gauss integral and squares**: `weilGauss d (s u²) = |u|⁻¹ weilGauss d s`. -/
theorem weilGauss_mul_sq {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s u : (LocField w)ˣ) :
    weilGauss K w d (s * u * u) = ((haarMod K w u)⁻¹ : ℝ) * weilGauss K w d s := by
  obtain ⟨c, hc⟩ := exists_isGaussLarge K w d (s * u * u)
  have hc' : IsGaussLarge K w d s (u * c) := by
    unfold IsGaussLarge at hc ⊢
    have hX : twoUnit K w * twoUnit K w * s * (u * c) * (u * c) =
        twoUnit K w * twoUnit K w * (s * u * u) * c * c := by
      ext
      simp only [Units.val_mul]
      ring_nf
    rw [hX]
    exact hc
  rw [← gaussInt_eq_weilGauss hd hc, ← gaussInt_eq_weilGauss hd hc', gaussInt, gaussInt,
    ← integral_indicator (measurableSet_latticeCoset K w 0 c),
    ← integral_indicator (measurableSet_latticeCoset K w 0 (u * c)),
    ← integral_units_mul K w u]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hmem : (u : LocField w) * x ∈ lattice K w (u * c) ↔ x ∈ lattice K w c := by
    rw [mem_lattice, mem_lattice]
    have hX : (((u * c)⁻¹ : (LocField w)ˣ) : LocField w) * ((u : LocField w) * x) =
        ((c⁻¹ : (LocField w)ˣ) : LocField w) * x := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc,
        ← mul_assoc ((u⁻¹ : (LocField w)ˣ) : LocField w), Units.inv_mul, one_mul]
    rw [hX]
  beta_reduce
  by_cases hx : x ∈ lattice K w c
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
    congr 1
    simp only [Units.val_mul]
    ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hmem.1 h))]

/-- **Coordinatewise scaling of `K_w^n`**: the image of the Haar measure. -/
theorem map_pi_units_mul (a : n → (LocField w)ˣ) :
    Measure.map (fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i) volume =
      (∏ i, (distribHaarChar (LocField w) (a i))⁻¹) • (volume : Measure (n → LocField w)) := by
  have hT : Measurable fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i :=
    (by fun_prop : Continuous fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i).measurable
  have key : Measure.pi (fun _ : n ↦ (volume : Measure (LocField w))) =
      (∏ i, distribHaarChar (LocField w) (a i)) •
        Measure.map (fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i)
          (Measure.pi fun _ : n ↦ (volume : Measure (LocField w))) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have hpre : (fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i) ⁻¹'
        (Set.pi Set.univ s) = Set.pi Set.univ fun i ↦ (a i)⁻¹ • s i := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine forall_congr' fun i ↦ ?_
      rw [Set.mem_inv_smul_set_iff]
      rfl
    rw [smul_apply, Measure.map_apply hT (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    simp_rw [← distribHaarChar_mul]
    rw [Finset.prod_mul_distrib, ENNReal.smul_def, smul_eq_mul, ← mul_assoc]
    have h0 : (∏ i, distribHaarChar (LocField w) (a i)) *
        ∏ i, distribHaarChar (LocField w) (a i)⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [map_inv, distribHaarChar_pos.ne']
    have h1 : ((∏ i, distribHaarChar (LocField w) (a i) : ℝ≥0) : ℝ≥0∞) *
        ∏ i, ((distribHaarChar (LocField w) (a i)⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
      exact_mod_cast h0
    rw [h1, one_mul]
  rw [volume_pi]
  conv_rhs => rw [key]
  rw [smul_smul, ← Finset.prod_mul_distrib]
  simp [distribHaarChar_pos.ne']

/-- **Change of variables for a coordinatewise scaling of `K_w^n`.** -/
theorem integral_pi_units_mul (a : n → (LocField w)ˣ) (f : (n → LocField w) → ℂ) :
    ∫ x : n → LocField w, f (fun i ↦ (a i : LocField w) * x i) =
      ((∏ i, haarMod K w (a i))⁻¹ : ℝ) * ∫ x, f x := by
  have he : MeasurableEmbedding fun x : n → LocField w ↦ fun i ↦ (a i : LocField w) * x i :=
    (Homeomorph.piCongrRight fun i ↦
      Homeomorph.mulLeft₀ (a i : LocField w) (a i).ne_zero).measurableEmbedding
  rw [← he.integral_map, map_pi_units_mul, integral_smul_nnreal_measure]
  simp [haarMod, NNReal.smul_def, Finset.prod_inv_distrib]

/-- **The Fourier transform and coordinatewise scalings.** -/
theorem fourierPi_scale (a : n → (LocField w)ˣ) (φ : (n → LocField w) → ℂ)
    (y : n → LocField w) :
    fourierPi K w (fun x ↦ φ fun i ↦ (a i : LocField w) * x i) y =
      ((∏ i, haarMod K w (a i))⁻¹ : ℝ) *
        fourierPi K w φ (fun i ↦ (((a i)⁻¹ : (LocField w)ˣ) : LocField w) * y i) := by
  rw [fourierPi_eq, fourierPi_eq, ← integral_pi_units_mul K w a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  beta_reduce
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have ha : (a i : LocField w) ≠ 0 := (a i).ne_zero
  rw [Units.val_inv_eq_inv_val]
  field_simp

end ERH.Colmez
