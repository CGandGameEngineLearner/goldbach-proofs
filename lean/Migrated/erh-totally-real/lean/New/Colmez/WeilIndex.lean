import New.Colmez.GaussIntegral

/-!
# The stable Gauss integral of `ψ_w(s x²)` and its absolute value

For a number field `K`, a finite place `w`, the local additive character `ψ_w` and a generator
`d` of the dual lattice of `O_w`:

* `exists_unit_forall_mul_mem`: every finite set of elements of `K_w` lies in a lattice `c O_w`
  with `c⁻¹` integral (the lattices exhaust `K_w`);
* `IsGaussLarge d s c`: `d / (4 s c²) ∈ O_w`; such `c` exist (`exists_isGaussLarge`), and any
  two lattices are nested (`mem_or_mem_lattice`);
* `weilGauss K w d s`: the common value of the Gauss integrals `∫_{c O_w} ψ_w(s x²) dx` over the
  lattices that are large for `s` (`gaussInt_eq_weilGauss`);
* `weilGauss_mul_conj`: `|weilGauss d s|² = haarMod d / haarMod (2 s)`; in particular it is not
  zero (`weilGauss_ne_zero`);
* `integral_lattice_sq_add_mul`: for `c` large and `y / (2 s) ∈ c O_w`,
  `∫_{c O_w} ψ_w(s x² + x y) dx = ψ_w(-y² / (4 s)) · weilGauss d s` (completing the square);
* `weilGauss_one_eq_one_of_unit`: at a place dividing neither the different nor `2`, the stable
  Gauss integral of a unit `s` is `1`.

The Weil index of the quadratic form `s x²` is `weilGauss d s / |weilGauss d s|` (Weil, *Sur
certains groupes d'opérateurs unitaires*, n° 14); it is the constant `γ` of the operator
`r(w) φ = γ φ̂` of the Weil representation (Yuan–Zhang–Zhang §2.1.3) for a form in one variable.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory
open scoped ComplexConjugate

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- An element of `K_w^×` of norm `< 1`. -/
lemma exists_unit_norm_lt_one : ∃ ϖ : (LocField w)ˣ, ‖(ϖ : LocField w)‖ < 1 := by
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  have h0 : algebraMap K (LocField w) (π : K) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact fun h ↦ hπ0 (RingOfIntegers.coe_eq_zero_iff.1 h)
  refine ⟨Units.mk0 _ h0, ?_⟩
  rw [Units.val_mk0, Valued.toNormedField.norm_lt_one_iff]
  exact ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (π : K)).trans_lt
    ((HeightOneSpectrum.valuation_lt_one_iff_mem w π).2 hπ))

variable {w} in
lemma mem_LocInt_iff_norm_le_one {x : LocField w} : x ∈ LocInt w ↔ ‖x‖ ≤ 1 :=
  (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K w).trans
    Valued.toNormedField.norm_le_one_iff.symm

/-- **The lattices exhaust `K_w`.** Every finite set of elements of `K_w` lies in a lattice
`c O_w` with `c⁻¹` integral. -/
theorem exists_unit_forall_mul_mem (T : Finset (LocField w)) :
    ∃ c : (LocField w)ˣ, ((c⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w ∧
      ∀ t ∈ T, ((c⁻¹ : (LocField w)ˣ) : LocField w) * t ∈ LocInt w := by
  obtain ⟨ϖ, hϖ⟩ := exists_unit_norm_lt_one K w
  have hϖ0 : 0 < ‖(ϖ : LocField w)‖ := norm_pos_iff.2 ϖ.ne_zero
  -- for each `t`, an exponent that makes `ϖ ^ k * t` integral
  have hk (t : LocField w) : ∃ k : ℕ, ‖(ϖ : LocField w)‖ ^ k * ‖t‖ ≤ 1 := by
    by_cases ht : t = 0
    · exact ⟨0, by simp [ht]⟩
    · have ht0 : 0 < ‖t‖ := norm_pos_iff.2 ht
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 ht0) hϖ
      refine ⟨k, ?_⟩
      have := mul_le_mul_of_nonneg_right hk.le ht0.le
      rwa [inv_mul_cancel₀ ht0.ne'] at this
  choose k hk using hk
  refine ⟨(ϖ ^ T.sup k)⁻¹, ?_, fun t ht ↦ ?_⟩
  · rw [inv_inv, mem_LocInt_iff_norm_le_one, Units.val_pow_eq_pow_val, norm_pow]
    exact pow_le_one₀ hϖ0.le hϖ.le
  · rw [inv_inv, mem_LocInt_iff_norm_le_one, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg t)) (hk t)
    exact pow_le_pow_of_le_one hϖ0.le hϖ.le (Finset.le_sup ht)

/-- Any two lattices of `K_w` are nested. -/
lemma mem_or_mem_lattice (c c' : (LocField w)ˣ) :
    ((c'⁻¹ * c : (LocField w)ˣ) : LocField w) ∈ LocInt w ∨
      ((c⁻¹ * c' : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
  have h := (LocInt w).mem_or_inv_mem ((c'⁻¹ * c : (LocField w)ˣ) : LocField w)
  rcases h with h | h
  · exact Or.inl h
  · refine Or.inr ?_
    rw [← Units.val_inv_eq_inv_val] at h
    simpa [mul_comm] using h

/-- The unit `2` of `K_w`. -/
def twoUnit : (LocField w)ˣ :=
  Units.mk0 2 (by
    have h : (2 : LocField w) = algebraMap K (LocField w) 2 :=
      (map_ofNat (algebraMap K (LocField w)) 2).symm
    rw [h, Ne, map_eq_zero]
    exact two_ne_zero)

@[simp] lemma coe_twoUnit : ((twoUnit K w : (LocField w)ˣ) : LocField w) = 2 := rfl

/-- The lattice `c O_w` is large for `s`: `d / (4 s c²)` is integral. -/
def IsGaussLarge (d s c : (LocField w)ˣ) : Prop :=
  ((d * (twoUnit K w * twoUnit K w * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w

variable {K w} in
/-- A criterion for a lattice to be large. -/
lemma isGaussLarge_of_mem {d s c : (LocField w)ˣ}
    (hc : ((c⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w)
    (hc' : ((c⁻¹ : (LocField w)ˣ) : LocField w) *
      ((d * (twoUnit K w * twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    IsGaussLarge K w d s c := by
  have h1 := mul_mem hc' hc
  have h2 : ((d * (twoUnit K w * twoUnit K w * s * c * c)⁻¹ : (LocField w)ˣ) : LocField w) =
      ((c⁻¹ : (LocField w)ˣ) : LocField w) *
        ((d * (twoUnit K w * twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) *
        ((c⁻¹ : (LocField w)ˣ) : LocField w) := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    simp only [mul_inv_rev]
    rw [mul_comm c⁻¹ (d * _), mul_assoc, mul_assoc, mul_assoc]
    congr 1
    simp only [mul_assoc, mul_comm c⁻¹]
  rw [IsGaussLarge, h2]
  exact h1

/-- Large lattices exist. -/
lemma exists_isGaussLarge (d s : (LocField w)ˣ) : ∃ c, IsGaussLarge K w d s c := by
  obtain ⟨c, hc, hc'⟩ := exists_unit_forall_mul_mem K w
    {((d * (twoUnit K w * twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w)}
  exact ⟨c, isGaussLarge_of_mem hc (hc' _ (Finset.mem_singleton_self _))⟩

open Classical in
/-- **The stable Gauss integral** of `ψ_w(s x²)`: its integral over any lattice that is large
for `s`. -/
def weilGauss (d s : (LocField w)ˣ) : ℂ :=
  gaussInt K w s (exists_isGaussLarge K w d s).choose

variable {K w} in
/-- The Gauss integral over every large lattice is the stable Gauss integral. -/
theorem gaussInt_eq_weilGauss {d : (LocField w)ˣ} (hd : IsDualGen K w d) {s c : (LocField w)ˣ}
    (hc : IsGaussLarge K w d s c) : gaussInt K w s c = weilGauss K w d s := by
  have hc₀ : IsGaussLarge K w d s (exists_isGaussLarge K w d s).choose :=
    (exists_isGaussLarge K w d s).choose_spec
  unfold weilGauss
  generalize (exists_isGaussLarge K w d s).choose = c₀ at hc₀ ⊢
  unfold IsGaussLarge at hc hc₀
  rcases mem_or_mem_lattice K w c₀ c with h | h
  · exact gaussInt_eq_of_large hd s c₀ c (twoUnit K w) (coe_twoUnit K w) hc₀ h
  · exact (gaussInt_eq_of_large hd s c c₀ (twoUnit K w) (coe_twoUnit K w) hc h).symm

variable {K w} in
/-- **The absolute value of the stable Gauss integral**:
`|weilGauss d s|² = haarMod d / haarMod (2 s)`. -/
theorem weilGauss_mul_conj {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s : (LocField w)ˣ) :
    weilGauss K w d s * conj (weilGauss K w d s) =
      (haarMod K w d : ℝ) * ((haarMod K w (twoUnit K w * s))⁻¹ : ℝ) := by
  obtain ⟨c, hc⟩ := exists_isGaussLarge K w d s
  have hc' := hc
  unfold IsGaussLarge at hc'
  rw [← gaussInt_eq_weilGauss hd hc, gaussInt_mul_conj hd s c (twoUnit K w) (coe_twoUnit K w) hc']
  have h0 : c * ((twoUnit K w * s * c)⁻¹ * d) = d * (twoUnit K w * s)⁻¹ := by
    calc c * ((twoUnit K w * s * c)⁻¹ * d) = c * (c⁻¹ * (twoUnit K w * s)⁻¹ * d) := by
          rw [mul_inv_rev]
      _ = c * c⁻¹ * ((twoUnit K w * s)⁻¹ * d) := by simp only [mul_assoc]
      _ = d * (twoUnit K w * s)⁻¹ := by rw [mul_inv_cancel, one_mul, mul_comm]
  have h1 : haarMod K w c * haarMod K w ((twoUnit K w * s * c)⁻¹ * d) =
      haarMod K w d * (haarMod K w (twoUnit K w * s))⁻¹ := by
    rw [← haarMod_mul, h0, haarMod_mul, haarMod_inv]
  exact_mod_cast h1

variable {K w} in
lemma weilGauss_ne_zero {d : (LocField w)ˣ} (hd : IsDualGen K w d) (s : (LocField w)ˣ) :
    weilGauss K w d s ≠ 0 := by
  intro h0
  have h1 := weilGauss_mul_conj hd s
  rw [h0, zero_mul] at h1
  have h2 : (0 : ℝ) < haarMod K w d * (haarMod K w (twoUnit K w * s))⁻¹ :=
    mul_pos (haarMod_pos K w d) (inv_pos.2 (haarMod_pos K w _))
  have h3 : ((haarMod K w d : ℝ) : ℂ) * (((haarMod K w (twoUnit K w * s))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast h2.ne'
  exact h3 h1.symm

variable {K w} in
/-- **Completing the square.** For a lattice `c O_w` that is large for `s` and `y` with
`y / (2 s) ∈ c O_w`: `∫_{c O_w} ψ_w(s x² + x y) dx = ψ_w(-y² / (4 s)) · weilGauss d s`. -/
theorem integral_lattice_sq_add_mul {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {s c : (LocField w)ˣ} (hc : IsGaussLarge K w d s c) (y : LocField w)
    (hy : (((twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) * y ∈ lattice K w c) :
    ∫ x in lattice K w c, localAddCharC K w ((s : LocField w) * x * x + x * y) =
      localAddCharC K w (-(y * y) *
        (((twoUnit K w * twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w)) *
        weilGauss K w d s := by
  have hmL : MeasurableSet (lattice K w c) := measurableSet_latticeCoset K w 0 c
  have hs0 : (s : LocField w) ≠ 0 := s.ne_zero
  have h20 : (2 : LocField w) ≠ 0 := (twoUnit K w).ne_zero
  rw [← gaussInt_eq_weilGauss hd hc, gaussInt, ← integral_indicator hmL, ← integral_indicator hmL,
    ← integral_add_right_eq_self ((lattice K w c).indicator
      fun x ↦ localAddCharC K w ((s : LocField w) * x * x))
      ((((twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) * y), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ lattice K w c
  · have hx' : x + (((twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) * y ∈ lattice K w c :=
      (add_mem_lattice_iff hy).2 hx
    change (lattice K w c).indicator _ x = _ * (lattice K w c).indicator _ _
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', ← AddChar.map_add_eq_mul]
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, coe_twoUnit]
    field_simp
    ring
  · have hx' : x + (((twoUnit K w * s)⁻¹ : (LocField w)ˣ) : LocField w) * y ∉ lattice K w c :=
      fun h ↦ hx ((add_mem_lattice_iff hy).1 h)
    change (lattice K w c).indicator _ x = _ * (lattice K w c).indicator _ _
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx', mul_zero]

/-- **At a good place the stable Gauss integral of a unit is `1`.** If `w` divides neither the
different nor `2` and `s` is a unit of `O_w`, then `weilGauss 1 s = 1`: the lattice `O_w` is
large for `s` and `ψ_w(s x²)` is trivial on it. This is the factor `γ = 1` of the Weyl operator
on the standard function (`ERH.Colmez.weylWeil_stdFun`). -/
theorem weilGauss_one_eq_one_of_unit (hw : ¬ differentIdeal ℤ (𝓞 K) ≤ w.asIdeal)
    (h2 : Valued.v (2 : LocField w) = 1) {s : (LocField w)ˣ}
    (hs : Valued.v (s : LocField w) = 1) : weilGauss K w 1 s = 1 := by
  have hd : IsDualGen K w 1 := isDualGen_one K w hw
  have hlarge : IsGaussLarge K w 1 s 1 := by
    change Valued.v (((1 * (twoUnit K w * twoUnit K w * s * 1 * 1)⁻¹ : (LocField w)ˣ) :
      LocField w)) ≤ 1
    simp only [one_mul, mul_one, Units.val_inv_eq_inv_val, Units.val_mul, coe_twoUnit, map_inv₀,
      map_mul, h2, hs, inv_one, le_refl]
  rw [← gaussInt_eq_weilGauss hd hlarge, gaussInt]
  have hmeas : MeasurableSet (lattice K w 1) := measurableSet_latticeCoset K w 0 1
  have h1 : ∀ x ∈ lattice K w 1, localAddCharC K w ((s : LocField w) * x * x) = 1 := by
    intro x hx
    have hx' : x ∈ LocInt w := by
      have := mem_lattice.1 hx
      simpa using this
    exact localAddCharC_eq_one_of_mem K w
      (mul_mem (mul_mem (le_of_eq hs) hx') hx')
  rw [setIntegral_congr_fun hmeas h1, integral_lattice_one, haarMod_one]
  simp

end ERH.Colmez
