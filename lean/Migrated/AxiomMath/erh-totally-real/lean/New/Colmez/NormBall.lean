import New.Colmez.BinaryIsometry
import New.Colmez.CosetRefinement

/-!
# The norm form `x² - a z²` for a non-square `a`: anisotropy, norm balls, Gauss integrals over them

For a finite place `w` of a number field `K` and `a ∈ K_w^×` not a square:

* `normForm K w a` is the form `N(x, z) = x² - a z²` (the norm form of `K_w[√a]`);
* `exists_le_norm_normForm`: `‖N(v)‖ ≥ ε max(‖x‖, ‖z‖)²` for some `ε > 0` (compactness of the unit
  sphere and anisotropy);
* `nball K w a ρ = {v | N(v) ∈ ρ O_w}` is contained in a box (`exists_nball_subset_box`), hence of
  finite measure;
* `exists_finset_integral_nball`: for `u, ρ₀ ∈ K_w^×` and every sufficiently large `l`,
  `∫_{N(v) ∈ ρ₀ l² O_w} ψ_w(u N(v)) dv = weilGauss d u · weilGauss d (-u a)`:
  the Gauss integral of `u N` over a large norm ball is the stable one.

Consumer: `New/Colmez/WeilHilbert.lean` (the Weil index of `u (x² - a z²)` as a function of `u`
is the quadratic character of `K_w[√a]`), for the Weil representation of Yuan–Zhang §6.1.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField MeasureTheory

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- The norm form `x² - a z²`. -/
def normForm (a : (LocField w)ˣ) (v : LocField w × LocField w) : LocField w :=
  v.1 * v.1 - (a : LocField w) * v.2 * v.2

lemma continuous_normForm (a : (LocField w)ˣ) : Continuous (normForm K w a) := by
  unfold normForm
  fun_prop

lemma binForm_eq_mul_normForm (u a : (LocField w)ˣ) (v : LocField w × LocField w) :
    binForm K w u (-(u * a)) v = (u : LocField w) * normForm K w a v := by
  simp only [binForm, normForm, Units.val_neg, Units.val_mul]
  ring

lemma normForm_smul (a : (LocField w)ˣ) (l : LocField w) (v : LocField w × LocField w) :
    normForm K w a (l * v.1, l * v.2) = l * l * normForm K w a v := by
  simp only [normForm]
  ring

variable {K w} in
/-- The norm form of a non-square is anisotropic. -/
lemma normForm_ne_zero {a : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w))
    {v : LocField w × LocField w} (hv : v ≠ 0) : normForm K w a v ≠ 0 := by
  intro h
  unfold normForm at h
  by_cases hz : v.2 = 0
  · rw [hz, mul_zero, sub_zero] at h
    exact hv (Prod.ext (mul_self_eq_zero.1 h) hz)
  · refine ha ⟨v.1 / v.2, ?_⟩
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hz hz)]
    linear_combination -h

variable {K w} in
/-- **Anisotropy, quantitatively**: `‖N(v)‖ ≥ ε ‖x‖²` and `≥ ε ‖z‖²`. -/
theorem exists_le_norm_normForm {a : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : LocField w × LocField w,
      ε * ‖v.1‖ ^ 2 ≤ ‖normForm K w a v‖ ∧ ε * ‖v.2‖ ^ 2 ≤ ‖normForm K w a v‖ := by
  let Sph : Set (LocField w × LocField w) :=
    (lattice K w 1 ×ˢ lattice K w 1) ∩ {v | ‖v.1‖ = 1 ∨ ‖v.2‖ = 1}
  have hc : IsCompact Sph := by
    refine ((isCompact_lattice K w 1).prod (isCompact_lattice K w 1)).inter_right ?_
    exact (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).union
      (isClosed_eq (continuous_norm.comp continuous_snd) continuous_const)
  have hmem1 : ∀ x : LocField w, x ∈ lattice K w 1 ↔ ‖x‖ ≤ 1 := fun x ↦ by
    rw [mem_lattice, inv_one, Units.val_one, one_mul, mem_LocInt_iff_norm_le_one]
  have hne : Sph.Nonempty :=
    ⟨(1, 0), ⟨(hmem1 1).2 (by simp), (hmem1 0).2 (by simp)⟩, Or.inl (by simp)⟩
  obtain ⟨v₀, hv₀, hmin⟩ := hc.exists_isMinOn hne
    ((continuous_norm.comp (continuous_normForm K w a)).continuousOn)
  have hv₀0 : v₀ ≠ 0 := by
    rintro rfl
    rcases hv₀.2 with h | h <;> simp at h
  have key : ∀ u ∈ Sph, ‖normForm K w a v₀‖ ≤ ‖normForm K w a u‖ := fun u hu ↦
    isMinOn_iff.1 hmin u hu
  refine ⟨‖normForm K w a v₀‖, norm_pos_iff.2 (normForm_ne_zero ha hv₀0), fun v ↦ ?_⟩
  rcases le_total ‖v.2‖ ‖v.1‖ with h | h
  · by_cases h1 : v.1 = 0
    · have h2 : v.2 = 0 := by
        rw [h1, norm_zero] at h
        exact norm_le_zero_iff.1 h
      simp [h1, h2, normForm]
    · have hu : ((1 : LocField w), v.2 / v.1) ∈ Sph :=
        ⟨⟨(hmem1 _).2 (by simp), (hmem1 _).2 (by
          rw [norm_div]
          exact div_le_one_of_le₀ h (norm_nonneg _))⟩, Or.inl (by simp)⟩
      have hN : normForm K w a v = v.1 * v.1 * normForm K w a (1, v.2 / v.1) := by
        simp only [normForm]
        field_simp
      have h4 : ‖normForm K w a v₀‖ * ‖v.1‖ ^ 2 ≤ ‖normForm K w a v‖ := by
        rw [hN, norm_mul, norm_mul, ← sq, mul_comm]
        exact mul_le_mul_of_nonneg_left (key _ hu) (sq_nonneg _)
      exact ⟨h4, le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (norm_nonneg _)) h4⟩
  · by_cases h1 : v.2 = 0
    · have h2 : v.1 = 0 := by
        rw [h1, norm_zero] at h
        exact norm_le_zero_iff.1 h
      simp [h1, h2, normForm]
    · have hu : (v.1 / v.2, (1 : LocField w)) ∈ Sph :=
        ⟨⟨(hmem1 _).2 (by
          rw [norm_div]
          exact div_le_one_of_le₀ h (norm_nonneg _)), (hmem1 _).2 (by simp)⟩, Or.inr (by simp)⟩
      have hN : normForm K w a v = v.2 * v.2 * normForm K w a (v.1 / v.2, 1) := by
        simp only [normForm]
        field_simp
      have h4 : ‖normForm K w a v₀‖ * ‖v.2‖ ^ 2 ≤ ‖normForm K w a v‖ := by
        rw [hN, norm_mul, norm_mul, ← sq, mul_comm]
        exact mul_le_mul_of_nonneg_left (key _ hu) (sq_nonneg _)
      exact ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2)
        (norm_nonneg _)) h4, h4⟩

/-- Units of `K_w` of arbitrarily large norm. -/
lemma exists_unit_le_norm (R : ℝ) : ∃ κ : (LocField w)ˣ, R ≤ ‖(κ : LocField w)‖ := by
  obtain ⟨ϖ, hϖ⟩ := exists_unit_norm_lt_one K w
  have hϖ0 : 0 < ‖(ϖ : LocField w)‖ := norm_pos_iff.2 ϖ.ne_zero
  have hR : (0 : ℝ) < max 1 R := lt_max_of_lt_left zero_lt_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hR) hϖ
  refine ⟨(ϖ ^ k)⁻¹, ?_⟩
  rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, norm_inv, norm_pow]
  have h1 : max 1 R ≤ (‖(ϖ : LocField w)‖ ^ k)⁻¹ := by
    rw [le_inv_comm₀ hR (pow_pos hϖ0 k)]
    exact hk.le
  exact (le_max_right 1 R).trans h1

/-- The norm ball `{v | N(v) ∈ ρ O_w}`. -/
def nball (a ρ : (LocField w)ˣ) : Set (LocField w × LocField w) :=
  {v | ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w}

lemma measurableSet_nball (a ρ : (LocField w)ˣ) : MeasurableSet (nball K w a ρ) :=
  ((Valued.isOpen_integer (LocField w)).preimage
    (continuous_const.mul (continuous_normForm K w a))).measurableSet

variable {K w} in
/-- A norm ball of an anisotropic norm form lies in a box. -/
theorem exists_nball_subset_box {a : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w))
    (ρ : (LocField w)ˣ) :
    ∃ κ : (LocField w)ˣ, ∀ v ∈ nball K w a ρ, v.1 ∈ lattice K w κ ∧ v.2 ∈ lattice K w κ := by
  obtain ⟨ε, hε, hbound⟩ := exists_le_norm_normForm ha
  obtain ⟨κ, hκ⟩ := exists_unit_le_norm K w (max 1 (‖(ρ : LocField w)‖ / ε))
  have hκ1 : 1 ≤ ‖(κ : LocField w)‖ := (le_max_left _ _).trans hκ
  have hκ2 : ‖(ρ : LocField w)‖ / ε ≤ ‖(κ : LocField w)‖ ^ 2 :=
    ((le_max_right _ _).trans hκ).trans (by nlinarith)
  refine ⟨κ, fun v hv ↦ ?_⟩
  have hN : ‖normForm K w a v‖ ≤ ‖(ρ : LocField w)‖ := by
    have h1 : ‖((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v‖ ≤ 1 :=
      (mem_LocInt_iff_norm_le_one (K := K)).1 hv
    rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 ρ.ne_zero), mul_one] at h1
    exact h1
  have hmem : ∀ x : LocField w, ε * ‖x‖ ^ 2 ≤ ‖normForm K w a v‖ → x ∈ lattice K w κ :=
    fun x hx ↦ by
      rw [mem_lattice, mem_LocInt_iff_norm_le_one, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
        inv_mul_le_iff₀ (norm_pos_iff.2 κ.ne_zero), mul_one]
      have h2 : ‖x‖ ^ 2 ≤ ‖(κ : LocField w)‖ ^ 2 := by
        have h3 : ‖x‖ ^ 2 ≤ ‖(ρ : LocField w)‖ / ε := by
          rw [le_div_iff₀ hε]
          linarith [hx.trans hN]
        exact h3.trans hκ2
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  exact ⟨hmem _ (hbound v).1, hmem _ (hbound v).2⟩

variable {K w} in
/-- **The Gauss integral of `u N` over a large norm ball is the stable Gauss integral.** -/
theorem exists_finset_integral_nball {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {a : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w)) (u ρ₀ : (LocField w)ˣ) :
    ∃ T : Finset (LocField w), ∀ l : (LocField w)ˣ, ((l⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w →
      (∀ t ∈ T, ((l⁻¹ : (LocField w)ˣ) : LocField w) * t ∈ LocInt w) →
      ∫ v in nball K w a (ρ₀ * l * l), localAddCharC K w ((u : LocField w) * normForm K w a v) =
        weilGauss K w d u * weilGauss K w d (-(u * a)) := by
  classical
  obtain ⟨κ, hκ⟩ := exists_nball_subset_box ha ρ₀
  obtain ⟨e, he, heT⟩ := exists_unit_forall_mul_mem K w
    {((ρ₀⁻¹ : (LocField w)ˣ) : LocField w), ((ρ₀⁻¹ * a : (LocField w)ˣ) : LocField w)}
  have he1 := heT ((ρ₀⁻¹ : (LocField w)ˣ) : LocField w) (by simp)
  have he2 := heT ((ρ₀⁻¹ * a : (LocField w)ˣ) : LocField w) (by simp)
  refine ⟨{(e : LocField w),
    (e : LocField w) * ((d * (twoUnit K w * twoUnit K w * u)⁻¹ : (LocField w)ˣ) : LocField w),
    (e : LocField w) *
      ((d * (twoUnit K w * twoUnit K w * (-(u * a)))⁻¹ : (LocField w)ˣ) : LocField w),
    ((ρ₀⁻¹ * κ * d * u⁻¹ * e : (LocField w)ˣ) : LocField w)}, fun l hl hlT ↦ ?_⟩
  have hT1 := hlT (e : LocField w) (by simp)
  have hT2 := hlT ((e : LocField w) *
    ((d * (twoUnit K w * twoUnit K w * u)⁻¹ : (LocField w)ˣ) : LocField w)) (by simp)
  have hT3 := hlT ((e : LocField w) *
    ((d * (twoUnit K w * twoUnit K w * (-(u * a)))⁻¹ : (LocField w)ˣ) : LocField w)) (by simp)
  have hT4 := hlT ((ρ₀⁻¹ * κ * d * u⁻¹ * e : (LocField w)ˣ) : LocField w) (by simp)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : (LocField w)ˣ, c₀ = l * e⁻¹ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (LocField w)ˣ, ρ = ρ₀ * l * l := ⟨_, rfl⟩
  rw [← hρ]
  have hl0 : (l : LocField w) ≠ 0 := l.ne_zero
  have he0 : (e : LocField w) ≠ 0 := e.ne_zero
  have hρ₀0 : (ρ₀ : LocField w) ≠ 0 := ρ₀.ne_zero
  have hκ0 : (κ : LocField w) ≠ 0 := κ.ne_zero
  have hd0 : (d : LocField w) ≠ 0 := d.ne_zero
  have hu0 : (u : LocField w) ≠ 0 := u.ne_zero
  have ha0 : (a : LocField w) ≠ 0 := a.ne_zero
  have h20 : (2 : LocField w) ≠ 0 := (twoUnit K w).ne_zero
  -- (i) the lattice `c₀ O_w` is large for `u` and `-u a`
  have hc₀inv : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) = ((l⁻¹ : (LocField w)ˣ) : LocField w) * e := by
    rw [hc₀, mul_inv_rev, inv_inv, Units.val_mul, mul_comm]
  have hc₀mem : ((c₀⁻¹ : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    rw [hc₀inv]
    exact hT1
  have hL1 : IsGaussLarge K w d u c₀ := isGaussLarge_of_mem hc₀mem (by
    rw [hc₀inv, mul_assoc]
    exact hT2)
  have hL2 : IsGaussLarge K w d (-(u * a)) c₀ := isGaussLarge_of_mem hc₀mem (by
    rw [hc₀inv, mul_assoc]
    exact hT3)
  -- (ii) the box of `c₀` lies in the norm ball
  have hbox : ∀ v : LocField w × LocField w, v.1 ∈ lattice K w c₀ → v.2 ∈ lattice K w c₀ →
      v ∈ nball K w a ρ := by
    intro v h1 h2
    rw [mem_lattice] at h1 h2
    change ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w
    have hX : ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v =
        ((e⁻¹ : (LocField w)ˣ) : LocField w) * ((ρ₀⁻¹ : (LocField w)ˣ) : LocField w) *
            ((e⁻¹ : (LocField w)ˣ) : LocField w) *
            ((((c₀⁻¹ : (LocField w)ˣ) : LocField w) * v.1) *
              (((c₀⁻¹ : (LocField w)ˣ) : LocField w) * v.1)) -
          ((e⁻¹ : (LocField w)ˣ) : LocField w) * ((ρ₀⁻¹ * a : (LocField w)ˣ) : LocField w) *
            ((e⁻¹ : (LocField w)ˣ) : LocField w) *
            ((((c₀⁻¹ : (LocField w)ˣ) : LocField w) * v.2) *
              (((c₀⁻¹ : (LocField w)ˣ) : LocField w) * v.2)) := by
      rw [hc₀inv, hρ]
      simp only [normForm, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [hX]
    exact sub_mem (mul_mem (mul_mem he1 he) (mul_mem h1 h1))
      (mul_mem (mul_mem he2 he) (mul_mem h2 h2))
  -- (iii) the norm ball lies in the box of `l κ`
  have hsub : ∀ v ∈ nball K w a ρ, v.1 ∈ lattice K w (l * κ) ∧ v.2 ∈ lattice K w (l * κ) := by
    intro v hv
    have hv' : (((l⁻¹ : (LocField w)ˣ) : LocField w) * v.1,
        ((l⁻¹ : (LocField w)ˣ) : LocField w) * v.2) ∈ nball K w a ρ₀ := by
      change ((ρ₀⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a _ ∈ LocInt w
      have hX : ((ρ₀⁻¹ : (LocField w)ˣ) : LocField w) *
          normForm K w a (((l⁻¹ : (LocField w)ˣ) : LocField w) * v.1,
            ((l⁻¹ : (LocField w)ˣ) : LocField w) * v.2) =
          ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v := by
        rw [normForm_smul K w a _ v, hρ]
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp
      rw [hX]
      exact hv
    have h3 := hκ _ hv'
    have hX (x : LocField w) : (((l * κ)⁻¹ : (LocField w)ˣ) : LocField w) * x =
        ((κ⁻¹ : (LocField w)ˣ) : LocField w) * (((l⁻¹ : (LocField w)ˣ) : LocField w) * x) := by
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev]
      ring
    constructor
    · rw [mem_lattice, hX]
      exact mem_lattice.1 h3.1
    · rw [mem_lattice, hX]
      exact mem_lattice.1 h3.2
  have hfin : volume (nball K w a ρ) ≠ ⊤ := by
    refine ((measure_mono (fun v hv ↦ Set.mk_mem_prod (hsub v hv).1 (hsub v hv).2)).trans_lt ?_).ne
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 _)
      (volume_latticeCoset_lt_top K w 0 _)
  -- (iv) the norm ball is stable under the dual lattice of the box of `c₀`
  have hstab : ∀ v ∈ nball K w a ρ, ∀ μ ∈ lattice K w ((twoUnit K w * u * c₀)⁻¹ * d) ×ˢ
      lattice K w ((twoUnit K w * (-(u * a)) * c₀)⁻¹ * d), v + μ ∈ nball K w a ρ := by
    intro v hv μ hμ
    have hμbox : μ ∈ nball K w a ρ :=
      hbox μ (mem_lattice_of_mem_dual (coe_twoUnit K w) hL1 hμ.1)
        (mem_lattice_of_mem_dual (coe_twoUnit K w) hL2 hμ.2)
    have hy1 := mem_lattice.1 (hsub v hv).1
    have hy2 := mem_lattice.1 (hsub v hv).2
    have hz1 := mem_lattice.1 hμ.1
    have hz2 := mem_lattice.1 hμ.2
    change ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a (v + μ) ∈ LocInt w
    have hX : ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a (v + μ) =
        ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v +
          ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a μ +
          ((l⁻¹ : (LocField w)ˣ) : LocField w) *
            ((ρ₀⁻¹ * κ * d * u⁻¹ * e : (LocField w)ˣ) : LocField w) *
            ((l⁻¹ : (LocField w)ˣ) : LocField w) *
            ((((l * κ)⁻¹ : (LocField w)ˣ) : LocField w) * v.1) *
            (((((twoUnit K w * u * c₀)⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * μ.1) +
          ((l⁻¹ : (LocField w)ˣ) : LocField w) *
            ((ρ₀⁻¹ * κ * d * u⁻¹ * e : (LocField w)ˣ) : LocField w) *
            ((l⁻¹ : (LocField w)ˣ) : LocField w) *
            ((((l * κ)⁻¹ : (LocField w)ˣ) : LocField w) * v.2) *
            (((((twoUnit K w * (-(u * a)) * c₀)⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * μ.2) := by
      rw [hc₀, hρ]
      simp only [normForm, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, coe_twoUnit,
        Prod.fst_add, Prod.snd_add, mul_inv_rev, inv_inv]
      field_simp
      ring
    rw [hX]
    exact add_mem (add_mem (add_mem hv hμbox)
      (mul_mem (mul_mem (mul_mem hT4 hl) hy1) hz1)) (mul_mem (mul_mem (mul_mem hT4 hl) hy2) hz2)
  have hfinal := integral_binForm_of_stable hd hL1 hL2 (measurableSet_nball K w a ρ) hfin
    (fun v hv ↦ hbox v hv.1 hv.2) hstab
  simp_rw [binForm_eq_mul_normForm] at hfinal
  exact hfinal

end ERH.Colmez
