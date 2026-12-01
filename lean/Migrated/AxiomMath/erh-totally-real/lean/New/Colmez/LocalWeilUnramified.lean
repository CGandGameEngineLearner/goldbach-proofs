import New.Colmez.LocalWeilEnd

/-!
# The unramified vector of the local Weil representation

For a Weil datum `D` at a finite place `w` that is *unramified* (`D.IsUnramified`: `w` does not
divide the different, `2` and all coefficients `s i` are units, and the dual generator is `1`),
the characteristic function `stdSchwartz K w n` of `O_w^n` is fixed by

* `r(n(b))` for `b ∈ O_w` (`opN_stdSchwartz`),
* `r(m(a))` for `a ∈ O_w^×` (`opM_stdSchwartz`; the character of the datum is trivial on units,
  `chiC_eq_one_of_unit`),
* `r(w)` (`opW_stdSchwartz`; the constant `κ` is `1`).

These are the generators of `SL₂(O_w)`. Consumer: the restricted tensor product over the finite
places in the adelic Weil representation (Yuan–Zhang §6.1: "`φ_v` is the standard function for
almost all `v`").
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K) (n : Type*) [Fintype n]

/-- The characteristic function of `O_w^n`. -/
def stdSchwartz : (n → LocField w) → ℂ := cosetFn K w 0 0 1

lemma stdSchwartz_mem : stdSchwartz K w n ∈ schwartzSpace K w n :=
  cosetFn_mem_schwartzSpace K w 0 0 1

variable {K w n}

open Classical in
lemma stdSchwartz_apply (x : n → LocField w) :
    stdSchwartz K w n x = if ∀ i, x i ∈ LocInt w then 1 else 0 := by
  have hiff : x ∈ piCoset K w (0 : n → LocField w) 1 ↔ ∀ i, x i ∈ LocInt w := by
    rw [mem_piCoset]
    refine forall_congr' fun i ↦ ?_
    rw [mem_latticeCoset, inv_one, Units.val_one, one_mul, Pi.zero_apply, sub_zero]
  unfold stdSchwartz cosetFn
  by_cases h : ∀ i, x i ∈ LocInt w
  · rw [ite_eq_left (hiff.2 h), ite_eq_left h]
    simp
  · rw [ite_eq_right (fun h' ↦ h (hiff.1 h')), ite_eq_right h]

lemma stdSchwartz_of_mem {x : n → LocField w} (h : ∀ i, x i ∈ LocInt w) :
    stdSchwartz K w n x = 1 := by
  classical
  rw [stdSchwartz_apply, ite_eq_left h]

lemma stdSchwartz_of_not_mem {x : n → LocField w} (h : ¬ ∀ i, x i ∈ LocInt w) :
    stdSchwartz K w n x = 0 := by
  classical
  rw [stdSchwartz_apply, ite_eq_right h]

/-- Scaling the argument by units of `O_w` does not change the standard function. -/
lemma stdSchwartz_units_mul (a : n → (LocField w)ˣ) (ha : ∀ i, Valued.v (a i : LocField w) = 1)
    (x : n → LocField w) :
    stdSchwartz K w n (fun i ↦ (a i : LocField w) * x i) = stdSchwartz K w n x := by
  have hiff : (∀ i, (a i : LocField w) * x i ∈ LocInt w) ↔ ∀ i, x i ∈ LocInt w := by
    refine forall_congr' fun i ↦ ?_
    change Valued.v ((a i : LocField w) * x i) ≤ 1 ↔ Valued.v (x i) ≤ 1
    rw [map_mul, ha i, one_mul]
  by_cases h : ∀ i, x i ∈ LocInt w
  · rw [stdSchwartz_of_mem h, stdSchwartz_of_mem (hiff.2 h)]
  · rw [stdSchwartz_of_not_mem h, stdSchwartz_of_not_mem (fun h' ↦ h (hiff.1 h'))]

/-- At a place not dividing the different the standard function is its own Fourier transform. -/
lemma fourierPi_stdSchwartz (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal) :
    fourierPi K w (stdSchwartz K w n) = stdSchwartz K w n := by
  funext x
  have h := fourierPi_cosetFn (isDualGen_one K w hw) (0 : n → LocField w) 0 1 x
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one,
    Circle.coe_one, haarMod_one, Complex.ofReal_one, one_pow, one_mul, neg_zero, inv_one,
    mul_one] at h
  exact h

namespace WeilDatum

variable (D : WeilDatum K w n)

/-- An unramified Weil datum. -/
structure IsUnramified : Prop where
  different : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal
  two : Valued.v (2 : LocField w) = 1
  coeff : ∀ i, Valued.v (D.s i : LocField w) = 1
  dual : D.d = 1

variable {D}

lemma IsUnramified.weilGauss_eq_one (h : D.IsUnramified) {a : (LocField w)ˣ}
    (ha : Valued.v (a : LocField w) = 1) (i : n) : weilGauss K w D.d (a * D.s i) = 1 := by
  rw [h.dual]
  refine weilGauss_one_eq_one_of_unit K w h.different h.two ?_
  rw [Units.val_mul, map_mul, ha, h.coeff i, one_mul]

lemma IsUnramified.gam_eq_one (h : D.IsUnramified) : D.gam = 1 := by
  unfold gam
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have h1 := h.weilGauss_eq_one (a := 1) (by simp) i
  rwa [one_mul] at h1

/-- The character of an unramified datum is trivial on the units of `O_w`. -/
lemma IsUnramified.chiC_eq_one_of_unit (h : D.IsUnramified) {a : (LocField w)ˣ}
    (ha : Valued.v (a : LocField w) = 1) : D.chiC a = 1 := by
  have h1 := D.scal' a
  rw [Finset.prod_eq_one fun i _ ↦ h.weilGauss_eq_one ha i, h.gam_eq_one] at h1
  have h2 : modC (K := K) a = 1 := by
    unfold modC
    rw [haarMod_eq_one_of_unit ha]
    norm_num
  rw [h2, inv_one, one_pow, mul_one, mul_one] at h1
  exact h1.symm

lemma IsUnramified.kap_eq_one (h : D.IsUnramified) : D.kap = 1 := by
  have h1 : Valued.v (((-1 : (LocField w)ˣ) : (LocField w)ˣ) : LocField w) = 1 := by simp
  rw [kap, h.chiC_eq_one_of_unit h1, h.gam_eq_one, inv_one, mul_one]

/-- `r(n(b))` fixes the standard function for `b ∈ O_w`. -/
theorem IsUnramified.opN_stdSchwartz (h : D.IsUnramified) {b : LocField w} (hb : b ∈ LocInt w) :
    D.opN b (stdSchwartz K w n) = stdSchwartz K w n := by
  funext x
  change localAddCharC K w (∑ i, b * (D.s i : LocField w) * x i * x i) * stdSchwartz K w n x = _
  by_cases hx : ∀ i, x i ∈ LocInt w
  · have hmem : ∑ i, b * (D.s i : LocField w) * x i * x i ∈ LocInt w :=
      sum_mem fun i _ ↦ mul_mem (mul_mem (mul_mem hb (le_of_eq (h.coeff i))) (hx i)) (hx i)
    rw [localAddCharC_eq_one_of_mem K w hmem, one_mul]
  · rw [stdSchwartz_of_not_mem hx, mul_zero]

/-- `r(m(a))` fixes the standard function for `a ∈ O_w^×`. -/
theorem IsUnramified.opM_stdSchwartz (h : D.IsUnramified) {a : (LocField w)ˣ}
    (ha : Valued.v (a : LocField w) = 1) :
    D.opM a (stdSchwartz K w n) = stdSchwartz K w n := by
  funext x
  change D.chiC a * modC a ^ D.m * stdSchwartz K w n (fun i ↦ (a : LocField w) * x i) = _
  have h2 : modC (K := K) a = 1 := by
    unfold modC
    rw [haarMod_eq_one_of_unit ha]
    norm_num
  rw [h.chiC_eq_one_of_unit ha, h2, one_pow, one_mul, one_mul,
    stdSchwartz_units_mul (fun _ ↦ a) (fun _ ↦ ha)]

/-- `r(w)` fixes the standard function. -/
theorem IsUnramified.opW_stdSchwartz (h : D.IsUnramified) :
    D.opW (stdSchwartz K w n) = stdSchwartz K w n := by
  funext x
  change D.kap * fourierPi K w (stdSchwartz K w n)
    (fun i ↦ ((twoUnit K w * D.s i : (LocField w)ˣ) : LocField w) * x i) = _
  rw [h.kap_eq_one, one_mul, fourierPi_stdSchwartz h.different,
    stdSchwartz_units_mul (fun i ↦ twoUnit K w * D.s i) (fun i ↦ by
      rw [Units.val_mul, map_mul, coe_twoUnit, h.two, h.coeff i, one_mul])]

end WeilDatum

end ERH.Colmez
