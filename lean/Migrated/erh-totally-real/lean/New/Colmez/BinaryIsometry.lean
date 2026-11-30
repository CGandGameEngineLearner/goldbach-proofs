import New.Colmez.PlaneGauss

/-!
# The stable Gauss integral of a binary form is an isometry invariant

For a finite place `w` of a number field `K`: if the linear map `L = (p q; r s)` of `K_w × K_w`, of
determinant `D ≠ 0`, carries the binary form `⟨s₁, s₂⟩` to `⟨s₁', s₂'⟩`
(`s₁' (p x + q z)² + s₂' (r x + s z)² = s₁ x² + s₂ z²`), then

`weilGauss d s₁ · weilGauss d s₂ = (haarMod D)⁻¹ · weilGauss d s₁' · weilGauss d s₂'`

(`weilGauss_mul_of_isometry`). Special case (`weilGauss_norm_mul`): for `t = x₀² - a z₀²`,
`weilGauss d t · weilGauss d (-t a) = (haarMod t)⁻¹ · weilGauss d 1 · weilGauss d (-a)` — the stable
Gauss integral of `t (x² - a z²)` for `t` a norm from `K_w[√a]`.

Consumer: the identification of the Weil index with the Hilbert symbol
(`New/Colmez/WeilHilbert.lean`), needed for the Weil representation of `SL₂(K_w)` on a quadratic
space of even dimension (Yuan–Zhang §6.1; YZZ §2.1.3).
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory
open scoped NNReal ENNReal

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- A lattice that is large for two coefficients and absorbs a finite set. -/
lemma exists_isGaussLarge_forall_mem (d s₁ s₂ : (LocField w)ˣ) (T : Finset (LocField w)) :
    ∃ c : (LocField w)ˣ, IsGaussLarge K w d s₁ c ∧ IsGaussLarge K w d s₂ c ∧
      ∀ t ∈ T, ((c⁻¹ : (LocField w)ˣ) : LocField w) * t ∈ LocInt w := by
  classical
  obtain ⟨c, hc, hc'⟩ := exists_unit_forall_mul_mem K w
    (insert ((d * (twoUnit K w * twoUnit K w * s₁)⁻¹ : (LocField w)ˣ) : LocField w)
      (insert ((d * (twoUnit K w * twoUnit K w * s₂)⁻¹ : (LocField w)ˣ) : LocField w) T))
  refine ⟨c, isGaussLarge_of_mem hc (hc' _ (Finset.mem_insert_self _ _)),
    isGaussLarge_of_mem hc (hc' _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))),
    fun t ht ↦ hc' t (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))⟩

variable {K w} in
lemma mul_mem_lattice {e : LocField w} {c c₀ : (LocField w)ˣ}
    (he : ((c⁻¹ : (LocField w)ˣ) : LocField w) * (e * (c₀ : LocField w)) ∈ LocInt w)
    {v : LocField w} (hv : v ∈ lattice K w c₀) : e * v ∈ lattice K w c := by
  rw [mem_lattice] at hv ⊢
  have h1 : ((c⁻¹ : (LocField w)ˣ) : LocField w) * (e * v) =
      ((c⁻¹ : (LocField w)ˣ) : LocField w) * (e * (c₀ : LocField w)) *
        (((c₀⁻¹ : (LocField w)ˣ) : LocField w) * v) := by
    have hc0 : (c₀ : LocField w) ≠ 0 := c₀.ne_zero
    rw [Units.val_inv_eq_inv_val c₀]
    field_simp
  rw [h1]
  exact mul_mem he hv

variable {K w} in
lemma add_mem_lattice {c : (LocField w)ˣ} {x y : LocField w} (hx : x ∈ lattice K w c)
    (hy : y ∈ lattice K w c) : x + y ∈ lattice K w c :=
  (add_mem_lattice_iff hy).2 hx

variable {K w} in
lemma sub_mem_lattice {c : (LocField w)ˣ} {x y : LocField w} (hx : x ∈ lattice K w c)
    (hy : y ∈ lattice K w c) : x - y ∈ lattice K w c := by
  rw [sub_eq_add_neg]
  exact add_mem_lattice hx (neg_mem_lattice K w hy)

variable {K w} in
/-- **Isometry invariance of the stable Gauss integral of a binary form.** -/
theorem weilGauss_mul_of_isometry {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (p q r s : LocField w) (D : (LocField w)ˣ) (hD : (D : LocField w) = p * s - q * r)
    (s₁ s₂ s₁' s₂' : (LocField w)ˣ)
    (hiso : ∀ v : LocField w × LocField w,
      binForm K w s₁' s₂' (p * v.1 + q * v.2, r * v.1 + s * v.2) = binForm K w s₁ s₂ v) :
    weilGauss K w d s₁ * weilGauss K w d s₂ =
      ((haarMod K w D)⁻¹ : ℝ) * (weilGauss K w d s₁' * weilGauss K w d s₂') := by
  classical
  obtain ⟨c₀, hc₀a, hc₀b, -⟩ := exists_isGaussLarge_forall_mem K w d s₁' s₂' ∅
  obtain ⟨c, hca, hcb, hcT⟩ := exists_isGaussLarge_forall_mem K w d s₁ s₂
    {((D⁻¹ : (LocField w)ˣ) : LocField w) * s * c₀, ((D⁻¹ : (LocField w)ˣ) : LocField w) * q * c₀,
      ((D⁻¹ : (LocField w)ˣ) : LocField w) * p * c₀, ((D⁻¹ : (LocField w)ˣ) : LocField w) * r * c₀}
  have hTs := hcT (((D⁻¹ : (LocField w)ˣ) : LocField w) * s * c₀) (by simp)
  have hTq := hcT (((D⁻¹ : (LocField w)ˣ) : LocField w) * q * c₀) (by simp)
  have hTp := hcT (((D⁻¹ : (LocField w)ˣ) : LocField w) * p * c₀) (by simp)
  have hTr := hcT (((D⁻¹ : (LocField w)ˣ) : LocField w) * r * c₀) (by simp)
  let L := planeLinear K w p q r s D hD
  have hL (v : LocField w × LocField w) : L v = (p * v.1 + q * v.2, r * v.1 + s * v.2) := rfl
  have hLsymm (v : LocField w × LocField w) :
      L.symm v = (((D⁻¹ : (LocField w)ˣ) : LocField w) * s * v.1 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * q * v.2,
        ((D⁻¹ : (LocField w)ˣ) : LocField w) * p * v.2 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * r * v.1) := by
    change (((D⁻¹ : (LocField w)ˣ) : LocField w) * (s * v.1 - q * v.2),
      ((D⁻¹ : (LocField w)ˣ) : LocField w) * (p * v.2 - r * v.1)) = _
    rw [mul_sub, mul_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  have hmL : MeasurableSet (lattice K w c) := measurableSet_latticeCoset K w 0 c
  have hmB : MeasurableSet (lattice K w c ×ˢ lattice K w c) := hmL.prod hmL
  let S : Set (LocField w × LocField w) := L.symm ⁻¹' (lattice K w c ×ˢ lattice K w c)
  have hS : MeasurableSet S := hmB.preimage L.symm.continuous.measurable
  have hLS (v : LocField w × LocField w) : L v ∈ S ↔ v ∈ lattice K w c ×ˢ lattice K w c := by
    change L.symm (L v) ∈ lattice K w c ×ˢ lattice K w c ↔ _
    rw [L.symm_apply_apply]
  -- the box of `c₀` lies in `S`
  have hbox₀ {v : LocField w × LocField w} (hv : v ∈ lattice K w c₀ ×ˢ lattice K w c₀) :
      v ∈ S := by
    change L.symm v ∈ lattice K w c ×ˢ lattice K w c
    rw [hLsymm]
    exact ⟨sub_mem_lattice (mul_mem_lattice hTs hv.1) (mul_mem_lattice hTq hv.2),
      sub_mem_lattice (mul_mem_lattice hTp hv.2) (mul_mem_lattice hTr hv.1)⟩
  have hSadd {v u : LocField w × LocField w} (hv : v ∈ S) (hu : u ∈ S) : v + u ∈ S := by
    change L.symm (v + u) ∈ lattice K w c ×ˢ lattice K w c
    have hv' : L.symm v ∈ lattice K w c ×ˢ lattice K w c := hv
    have hu' : L.symm u ∈ lattice K w c ×ˢ lattice K w c := hu
    rw [hLsymm] at hv' hu' ⊢
    have h1 : ((D⁻¹ : (LocField w)ˣ) : LocField w) * s * (v + u).1 -
        ((D⁻¹ : (LocField w)ˣ) : LocField w) * q * (v + u).2 =
        (((D⁻¹ : (LocField w)ˣ) : LocField w) * s * v.1 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * q * v.2) +
        (((D⁻¹ : (LocField w)ˣ) : LocField w) * s * u.1 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * q * u.2) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    have h2 : ((D⁻¹ : (LocField w)ˣ) : LocField w) * p * (v + u).2 -
        ((D⁻¹ : (LocField w)ˣ) : LocField w) * r * (v + u).1 =
        (((D⁻¹ : (LocField w)ˣ) : LocField w) * p * v.2 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * r * v.1) +
        (((D⁻¹ : (LocField w)ˣ) : LocField w) * p * u.2 -
          ((D⁻¹ : (LocField w)ˣ) : LocField w) * r * u.1) := by
      simp only [Prod.fst_add, Prod.snd_add]; ring
    rw [h1, h2]
    exact ⟨add_mem_lattice hv'.1 hu'.1, add_mem_lattice hv'.2 hu'.2⟩
  -- `S` has finite measure
  have hfin : volume S ≠ ⊤ := by
    have h1 := congrArg (fun μ : Measure (LocField w × LocField w) ↦ μ S)
      (map_plane_linear K w p q r s D hD)
    have hpre : (fun v : LocField w × LocField w ↦ (p * v.1 + q * v.2, r * v.1 + s * v.2)) ⁻¹' S =
        lattice K w c ×ˢ lattice K w c := by
      ext v
      exact hLS v
    beta_reduce at h1
    have hLm : Measurable fun v : LocField w × LocField w ↦
        (p * v.1 + q * v.2, r * v.1 + s * v.2) := L.continuous.measurable
    rw [Measure.map_apply hLm hS, hpre, smul_apply] at h1
    have h2 : volume (lattice K w c ×ˢ lattice K w c) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 c)
        (volume_latticeCoset_lt_top K w 0 c)
    rw [h1] at h2
    exact ((ENNReal.nnreal_smul_lt_top_iff (inv_ne_zero distribHaarChar_pos.ne')).1 h2).ne
  -- the Gauss integral over the box of `c`, computed in two ways
  have key1 : ∫ v in lattice K w c ×ˢ lattice K w c, localAddCharC K w (binForm K w s₁ s₂ v) =
      weilGauss K w d s₁ * weilGauss K w d s₂ := by
    rw [integral_box_binForm, gaussInt_eq_weilGauss hd hca, gaussInt_eq_weilGauss hd hcb]
  have key3 : ∫ v in S, localAddCharC K w (binForm K w s₁' s₂' v) =
      weilGauss K w d s₁' * weilGauss K w d s₂' := by
    refine integral_binForm_of_stable hd hc₀a hc₀b hS hfin (fun v hv ↦ hbox₀ hv)
      (fun v hv u hu ↦ hSadd hv (hbox₀ ?_))
    exact ⟨mem_lattice_of_mem_dual (coe_twoUnit K w) hc₀a hu.1,
      mem_lattice_of_mem_dual (coe_twoUnit K w) hc₀b hu.2⟩
  have key2 : ∫ v in lattice K w c ×ˢ lattice K w c, localAddCharC K w (binForm K w s₁ s₂ v) =
      ((haarMod K w D)⁻¹ : ℝ) * ∫ v in S, localAddCharC K w (binForm K w s₁' s₂' v) := by
    rw [← integral_indicator hmB, ← integral_indicator hS,
      ← integral_plane_linear K w p q r s D hD]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    by_cases hv : v ∈ lattice K w c ×ˢ lattice K w c
    · have hv' : (p * v.1 + q * v.2, r * v.1 + s * v.2) ∈ S := (hLS v).2 hv
      change (lattice K w c ×ˢ lattice K w c).indicator _ v = S.indicator _ _
      rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv', hiso]
    · have hv' : (p * v.1 + q * v.2, r * v.1 + s * v.2) ∉ S := fun h ↦ hv ((hLS v).1 h)
      change (lattice K w c ×ˢ lattice K w c).indicator _ v = S.indicator _ _
      rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv']
  rw [← key1, key2, key3]

variable {K w} in
/-- **The stable Gauss integral of `t (x² - a z²)` for `t = x₀² - a z₀²` a norm.** -/
theorem weilGauss_norm_mul {d : (LocField w)ˣ} (hd : IsDualGen K w d) (a t : (LocField w)ˣ)
    (x₀ z₀ : LocField w) (ht : (t : LocField w) = x₀ ^ 2 - a * z₀ ^ 2) :
    weilGauss K w d t * weilGauss K w d (-(t * a)) =
      ((haarMod K w t)⁻¹ : ℝ) * (weilGauss K w d 1 * weilGauss K w d (-a)) := by
  refine weilGauss_mul_of_isometry hd x₀ (a * z₀) z₀ x₀ t (by rw [ht]; ring) t (-(t * a)) 1 (-a)
    fun v ↦ ?_
  simp only [binForm, Units.val_one, Units.val_neg, Units.val_mul, ht]
  ring

end ERH.Colmez
