import New.Colmez.NormBall
import New.Colmez.DualGenerator

/-!
# The stable Gauss integral of `c (x² - a z²)` for `c` not a norm

For a finite place `w` of a number field `K`, `a ∈ K_w^×` not a square and `N(x, z) = x² - a z²`:
if the norms from `K_w[√a]` and one further class `c · (norms)` exhaust `K_w^×`
(`∀ u₀, IsNormOf a u₀ ∨ IsNormOf a (u₀ c⁻¹)`), then

`weilGauss d 1 · weilGauss d (-a) + haarMod c · weilGauss d c · weilGauss d (-c a) = 0`

(`weilGauss_add_nonnorm`): on the class of `c` the normalised stable Gauss integral of `u N` is
`-1` times its value at `u = 1`. Together with `weilGauss_norm_mul` (value `+1` on norms) this
identifies `u ↦ (Weil index of u N) / (Weil index of N)` with the quadratic character of
`K_w[√a] / K_w` as soon as the norm group has index at most two.

Proof. `I_ρ(u) = ∫_{N(v) ∈ ρ O_w} ψ_w(u N(v)) dv` (`normGauss`) satisfies
`I_ρ(u n) = |n|⁻¹ I_{nρ}(u)` for a norm `n` (multiplication by an element of norm `n` is a linear
map of determinant `n`). The symmetrised `Ĩ_ρ(u) = I_ρ(u) + |c| I_{ρ/c}(u c)` (`normGaussTwo`) then
has this covariance for every `u₀ ∈ K_w^×` (`normGaussTwo_mul`). Hence `Ĩ_ρ` is constant on the
units of `O_w`; integrating over `O_w ∖ ϖ O_w` and exchanging the integrals
(`integral_lattice_normGauss`) gives `vol(O_w^×) Ĩ_ρ(1) = Ṽ(d) - |ϖ| Ṽ(d/ϖ) = 0`, where
`Ṽ(ρ) = Ĩ_ρ(0)` scales by `|ϖ|`. For `ρ` large, `Ĩ_ρ(1)` is the left side of the statement
(`exists_finset_integral_nball`).

Consumer: `New/Colmez/WeilHilbertSymbol.lean` (the hypothesis is supplied by the Hilbert symbol
of the tree); the Weil representation of Yuan–Zhang §6.1.
-/

noncomputable section

namespace ERH.Colmez

open New NumberField IsDedekindDomain MeasureTheory WithZero

variable (K : Type*) [Field K] [NumberField K] (w : FinPlace K)

/-- `t` is a norm from `K_w[√a]`: `t = x² - a z²`. -/
def IsNormOf (a t : (LocField w)ˣ) : Prop :=
  ∃ x z : LocField w, (t : LocField w) = x ^ 2 - (a : LocField w) * z ^ 2

/-- The Gauss integral of `u N` over the norm ball of radius `ρ`. -/
def normGauss (a ρ : (LocField w)ˣ) (u : LocField w) : ℂ :=
  ∫ v in nball K w a ρ, localAddCharC K w (normForm K w a v * u)

/-- The symmetrisation of `normGauss` over the two classes `1`, `c`. -/
def normGaussTwo (a c ρ : (LocField w)ˣ) (u : LocField w) : ℂ :=
  normGauss K w a ρ u + (haarMod K w c : ℝ) * normGauss K w a (c⁻¹ * ρ) (u * c)

variable {K w} in
lemma nball_subset {a ρ₁ ρ₂ : (LocField w)ˣ}
    (h : ((ρ₂⁻¹ * ρ₁ : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    nball K w a ρ₁ ⊆ nball K w a ρ₂ := by
  intro v hv
  change ((ρ₂⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w
  have hX : ((ρ₂⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v =
      ((ρ₂⁻¹ * ρ₁ : (LocField w)ˣ) : LocField w) *
        (((ρ₁⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v) := by
    rw [Units.val_mul, mul_assoc, ← mul_assoc (ρ₁ : LocField w), Units.mul_inv, one_mul]
  rw [hX]
  exact mul_mem h hv

variable {K w} in
lemma mul_mem_LocInt_iff_of_unit {u₀ : (LocField w)ˣ} (hu : Valued.v (u₀ : LocField w) = 1)
    (x : LocField w) : ((u₀⁻¹ : (LocField w)ˣ) : LocField w) * x ∈ LocInt w ↔ x ∈ LocInt w := by
  change Valued.v (((u₀⁻¹ : (LocField w)ˣ) : LocField w) * x) ≤ 1 ↔ Valued.v x ≤ 1
  rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one, one_mul]

variable {K w} in
lemma nball_unit_mul {u₀ : (LocField w)ˣ} (hu : Valued.v (u₀ : LocField w) = 1)
    (a ρ : (LocField w)ˣ) : nball K w a (u₀ * ρ) = nball K w a ρ := by
  ext v
  change (((u₀ * ρ)⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w ↔
    ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w
  rw [mul_inv_rev, Units.val_mul, mul_comm ((ρ⁻¹ : (LocField w)ˣ) : LocField w), mul_assoc,
    mul_mem_LocInt_iff_of_unit hu]

variable {K w} in
/-- The modulus of a unit of `O_w` is `1`. -/
lemma haarMod_eq_one_of_unit {u₀ : (LocField w)ˣ} (hu : Valued.v (u₀ : LocField w) = 1) :
    haarMod K w u₀ = 1 := by
  have hset : lattice K w u₀ = lattice K w 1 := by
    ext x
    rw [mem_lattice, mem_lattice, mul_mem_LocInt_iff_of_unit hu, inv_one, Units.val_one, one_mul]
  have h1 := integral_lattice_one K w u₀
  rw [hset, integral_lattice_one, haarMod_one] at h1
  exact_mod_cast h1.symm

/-- A uniformizer of `K_w`. -/
lemma exists_uniformizer_unit : ∃ ϖ : (LocField w)ˣ, Valued.v (ϖ : LocField w) = exp (-1 : ℤ) := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer K
  have h1 : Valued.v (algebraMap K (LocField w) π) = exp (-1 : ℤ) :=
    (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w π).trans hπ
  have h0 : algebraMap K (LocField w) π ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact exp_ne_zero h1.symm
  exact ⟨Units.mk0 _ h0, h1⟩

variable {K w} in
/-- An element of `O_w ∖ ϖ O_w` is a unit. -/
lemma valued_eq_one_of_mem_diff {ϖ : (LocField w)ˣ} (hϖ : Valued.v (ϖ : LocField w) = exp (-1 : ℤ))
    {x : LocField w} (hx : x ∈ lattice K w 1 \ lattice K w ϖ) : Valued.v x = 1 := by
  have h1 : Valued.v x ≤ 1 := by
    have := mem_lattice.1 hx.1
    rwa [inv_one, Units.val_one, one_mul] at this
  by_contra hne
  have hle : Valued.v x ≤ exp (-1 : ℤ) := by
    refine not_lt.1 fun hlt ↦ hne (le_antisymm h1 ?_)
    have := exp_neg_le_of_lt (x := Valued.v x) (m := 0) (by simpa using hlt)
    simpa using this
  apply hx.2
  rw [mem_lattice]
  change Valued.v (((ϖ⁻¹ : (LocField w)ˣ) : LocField w) * x) ≤ 1
  rw [map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ, inv_mul_eq_div, div_le_one₀ exp_pos]
  exact hle

variable {K w} in
/-- **Covariance of the norm-ball Gauss integral under a norm.** -/
theorem normGauss_mul_norm {a n₀ : (LocField w)ˣ} (hn : IsNormOf K w a n₀) (ρ : (LocField w)ˣ)
    (u : LocField w) :
    normGauss K w a ρ (u * n₀) = ((haarMod K w n₀)⁻¹ : ℝ) * normGauss K w a (n₀ * ρ) u := by
  obtain ⟨x₀, z₀, hn⟩ := hn
  have hD : (n₀ : LocField w) = x₀ * x₀ - a * z₀ * z₀ := by
    rw [hn]
    ring
  rw [normGauss, normGauss, ← integral_indicator (measurableSet_nball K w a ρ),
    ← integral_indicator (measurableSet_nball K w a (n₀ * ρ)),
    ← integral_plane_linear K w x₀ (a * z₀) z₀ x₀ n₀ hD]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  have hN : normForm K w a (x₀ * v.1 + a * z₀ * v.2, z₀ * v.1 + x₀ * v.2) =
      n₀ * normForm K w a v := by
    simp only [normForm, hD]
    ring
  have hmem : (x₀ * v.1 + a * z₀ * v.2, z₀ * v.1 + x₀ * v.2) ∈ nball K w a (n₀ * ρ) ↔
      v ∈ nball K w a ρ := by
    change (((n₀ * ρ)⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a _ ∈ LocInt w ↔
      ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈ LocInt w
    rw [hN]
    have hX : (((n₀ * ρ)⁻¹ : (LocField w)ˣ) : LocField w) * ((n₀ : LocField w) * normForm K w a v) =
        ((ρ⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v := by
      rw [mul_inv_rev, Units.val_mul, mul_assoc,
        ← mul_assoc ((n₀⁻¹ : (LocField w)ˣ) : LocField w), Units.inv_mul, one_mul]
    rw [hX]
  beta_reduce
  by_cases hv : v ∈ nball K w a ρ
  · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hmem.2 hv), hN]
    congr 1
    ring
  · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem (fun h ↦ hv (hmem.1 h))]

variable {K w} in
/-- **Covariance of the symmetrised Gauss integral under every `u₀ ∈ K_w^×`**, when the norms and
the class of `c` exhaust `K_w^×`. -/
theorem normGaussTwo_mul {a c : (LocField w)ˣ}
    (H2 : ∀ u₀ : (LocField w)ˣ, IsNormOf K w a u₀ ∨ IsNormOf K w a (u₀ * c⁻¹))
    (u₀ ρ : (LocField w)ˣ) (u : LocField w) :
    normGaussTwo K w a c ρ (u * u₀) =
      ((haarMod K w u₀)⁻¹ : ℝ) * normGaussTwo K w a c (u₀ * ρ) u := by
  have hm0 : ((haarMod K w u₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarMod_pos K w u₀).ne'
  have hc0 : ((haarMod K w c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarMod_pos K w c).ne'
  rcases H2 u₀ with hn | hn
  · have h1 := normGauss_mul_norm hn ρ u
    have h2 := normGauss_mul_norm hn (c⁻¹ * ρ) (u * c)
    have e1 : u * (u₀ : LocField w) * c = u * c * u₀ := by ring
    have e2 : u₀ * (c⁻¹ * ρ) = c⁻¹ * (u₀ * ρ) := mul_left_comm _ _ _
    rw [normGaussTwo, normGaussTwo, h1, e1, h2, e2]
    push_cast
    ring
  · have hn2 : IsNormOf K w a (u₀ * c) := by
      obtain ⟨x, z, h⟩ := hn
      refine ⟨c * x, c * z, ?_⟩
      have h3 : ((u₀ * c : (LocField w)ˣ) : LocField w) =
          c * c * ((u₀ * c⁻¹ : (LocField w)ˣ) : LocField w) := by
        have hc : (c : LocField w) ≠ 0 := c.ne_zero
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        field_simp
      rw [h3, h]
      ring
    have h1 := normGauss_mul_norm hn ρ (u * c)
    have h2 := normGauss_mul_norm hn2 (c⁻¹ * ρ) u
    have e1 : u * (u₀ : LocField w) = u * c * ((u₀ * c⁻¹ : (LocField w)ˣ) : LocField w) := by
      have hc : (c : LocField w) ≠ 0 := c.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    have e2 : u * (u₀ : LocField w) * c = u * ((u₀ * c : (LocField w)ˣ) : LocField w) := by
      rw [Units.val_mul]
      ring
    have e3 : u₀ * c⁻¹ * ρ = c⁻¹ * (u₀ * ρ) := by rw [mul_comm u₀, mul_assoc]
    have e4 : u₀ * c * (c⁻¹ * ρ) = u₀ * ρ := by rw [mul_assoc, mul_inv_cancel_left]
    rw [normGaussTwo, normGaussTwo, e2, e1, h1, e3, h2, e4, haarMod_mul, haarMod_mul, haarMod_inv]
    push_cast
    field_simp
    ring

variable {K w} in
/-- **Integrating the norm-ball Gauss integral over a lattice of `u`.** -/
theorem integral_lattice_normGauss {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    (a ρ c' g : (LocField w)ˣ) (hfin : volume (nball K w a ρ) ≠ ⊤)
    (hsub : nball K w a (g⁻¹ * c'⁻¹ * d) ⊆ nball K w a ρ) :
    IntegrableOn (fun u₀ : LocField w ↦ normGauss K w a ρ (u₀ * g)) (lattice K w c') ∧
      ∫ u₀ in lattice K w c', normGauss K w a ρ (u₀ * g) =
        (haarMod K w c' : ℝ) * normGauss K w a (g⁻¹ * c'⁻¹ * d) 0 := by
  classical
  have hmL : MeasurableSet (lattice K w c') := measurableSet_latticeCoset K w 0 c'
  have hmB : MeasurableSet (nball K w a ρ) := measurableSet_nball K w a ρ
  let G : LocField w × (LocField w × LocField w) → ℂ := fun p ↦
    localAddCharC K w (normForm K w a p.2 * (p.1 * g))
  let H : LocField w → LocField w × LocField w → ℂ := fun u₀ v ↦
    (lattice K w c' ×ˢ nball K w a ρ).indicator G (u₀, v)
  have hG : Continuous G :=
    (continuous_localAddCharC K w).comp
      (((continuous_normForm K w a).comp continuous_snd).mul (continuous_fst.mul continuous_const))
  have hint : Integrable (Function.uncurry H) (volume.prod volume) := by
    have h1 : Function.uncurry H = (lattice K w c' ×ˢ nball K w a ρ).indicator G :=
      funext fun p ↦ rfl
    rw [h1, integrable_indicator_iff (hmL.prod hmB)]
    refine Measure.integrableOn_of_bounded (M := 1) ?_ hG.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [Measure.prod_prod]
      exact (ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 c') (lt_top_iff_ne_top.2 hfin)).ne
    · simp only [G, norm_localAddCharC, le_refl]
  have hH1 (u₀ : LocField w) : ∫ v, H u₀ v =
      (lattice K w c').indicator (fun u₀ ↦ normGauss K w a ρ (u₀ * g)) u₀ := by
    by_cases hu : u₀ ∈ lattice K w c'
    · rw [Set.indicator_of_mem hu, normGauss, ← integral_indicator hmB]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ nball K w a ρ
      · change (lattice K w c' ×ˢ nball K w a ρ).indicator G (u₀, v) =
          (nball K w a ρ).indicator _ v
        rw [Set.indicator_of_mem (Set.mk_mem_prod hu hv), Set.indicator_of_mem hv]
      · change (lattice K w c' ×ˢ nball K w a ρ).indicator G (u₀, v) =
          (nball K w a ρ).indicator _ v
        rw [Set.indicator_of_notMem (fun h ↦ hv (Set.mem_prod.1 h).2), Set.indicator_of_notMem hv]
    · rw [Set.indicator_of_notMem hu]
      have h0 : ∀ v, H u₀ v = 0 := fun v ↦
        Set.indicator_of_notMem (fun h ↦ hu (Set.mem_prod.1 h).1) G
      simp only [h0, integral_zero]
  have hH2 (v : LocField w × LocField w) : ∫ u₀, H u₀ v = (haarMod K w c' : ℝ) *
      (nball K w a (g⁻¹ * c'⁻¹ * d)).indicator (fun _ ↦ (1 : ℂ)) v := by
    by_cases hv : v ∈ nball K w a ρ
    · have h3 : (fun u₀ ↦ H u₀ v) = (lattice K w c').indicator
          (fun u₀ ↦ localAddCharC K w (normForm K w a v * g * u₀)) := by
        funext u₀
        by_cases hu : u₀ ∈ lattice K w c'
        · rw [Set.indicator_of_mem hu]
          change (lattice K w c' ×ˢ nball K w a ρ).indicator G (u₀, v) = _
          rw [Set.indicator_of_mem (Set.mk_mem_prod hu hv)]
          simp only [G]
          congr 1
          ring
        · rw [Set.indicator_of_notMem hu]
          exact Set.indicator_of_notMem (fun h ↦ hu (Set.mem_prod.1 h).1) G
      rw [h3, integral_indicator hmL,
        integral_lattice_localAddCharC K w (normForm K w a v * g) c']
      congr 1
      have hiff : (∀ y ∈ LocInt w,
          localAddChar K w (normForm K w a v * g * (c' : LocField w) * y) = 1) ↔
          v ∈ nball K w a (g⁻¹ * c'⁻¹ * d) := by
        rw [hd]
        change _ ↔ (((g⁻¹ * c'⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v ∈
          LocInt w
        have hX : ((d⁻¹ : (LocField w)ˣ) : LocField w) * (normForm K w a v * g * c') =
            (((g⁻¹ * c'⁻¹ * d)⁻¹ : (LocField w)ˣ) : LocField w) * normForm K w a v := by
          simp only [mul_inv_rev, inv_inv, Units.val_mul]
          ring
        rw [hX]
      by_cases hv2 : v ∈ nball K w a (g⁻¹ * c'⁻¹ * d)
      · rw [ite_eq_left (hiff.2 hv2), Set.indicator_of_mem hv2]
      · rw [ite_eq_right (fun h ↦ hv2 (hiff.1 h)), Set.indicator_of_notMem hv2]
    · have h0 : ∀ u₀, H u₀ v = 0 := fun u₀ ↦
        Set.indicator_of_notMem (fun h ↦ hv (Set.mem_prod.1 h).2) G
      have hv2 : v ∉ nball K w a (g⁻¹ * c'⁻¹ * d) := fun h ↦ hv (hsub h)
      simp only [h0, integral_zero, Set.indicator_of_notMem hv2, mul_zero]
  constructor
  · have h5 : Integrable (fun u₀ ↦ ∫ v, H u₀ v) := hint.integral_prod_left
    rw [show (fun u₀ ↦ ∫ v, H u₀ v) =
      (lattice K w c').indicator (fun u₀ ↦ normGauss K w a ρ (u₀ * g)) from funext hH1] at h5
    exact (integrable_indicator_iff hmL).1 h5
  · have h6 : ∫ u₀ in lattice K w c', normGauss K w a ρ (u₀ * g) = ∫ u₀, ∫ v, H u₀ v := by
      rw [← integral_indicator hmL]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u₀ ↦ (hH1 u₀).symm)
    rw [h6, integral_integral_swap hint, show (fun v ↦ ∫ u₀, H u₀ v) = fun v ↦
      ((haarMod K w c' : ℝ) : ℂ) *
        (nball K w a (g⁻¹ * c'⁻¹ * d)).indicator (fun _ ↦ (1 : ℂ)) v from funext hH2,
      integral_const_mul, integral_indicator (measurableSet_nball K w a _), normGauss]
    congr 1
    exact setIntegral_congr_fun (measurableSet_nball K w a _) fun v _ ↦ by simp

variable {K w} in
lemma volume_nball_ne_top {a : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w))
    (ρ : (LocField w)ˣ) : volume (nball K w a ρ) ≠ ⊤ := by
  obtain ⟨κ, hκ⟩ := exists_nball_subset_box ha ρ
  refine ((measure_mono (fun v hv ↦ Set.mk_mem_prod (hκ v hv).1 (hκ v hv).2)).trans_lt ?_).ne
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (volume_latticeCoset_lt_top K w 0 _) (volume_latticeCoset_lt_top K w 0 _)

variable {K w} in
lemma normGaussTwo_unit_mul {u₀ : (LocField w)ˣ} (hu : Valued.v (u₀ : LocField w) = 1)
    (a c ρ : (LocField w)ˣ) (u : LocField w) :
    normGaussTwo K w a c (u₀ * ρ) u = normGaussTwo K w a c ρ u := by
  rw [normGaussTwo, normGaussTwo, normGauss, normGauss, normGauss, normGauss,
    mul_left_comm c⁻¹ u₀ ρ, nball_unit_mul hu, nball_unit_mul hu]

variable {K w} in
/-- **The symmetrised Gauss integral over a large norm ball vanishes at `u = 1`.** -/
theorem normGaussTwo_one_eq_zero {d : (LocField w)ˣ} (hd : IsDualGen K w d)
    {a c : (LocField w)ˣ} (ha : ¬ IsSquare (a : LocField w))
    (H2 : ∀ u₀ : (LocField w)ˣ, IsNormOf K w a u₀ ∨ IsNormOf K w a (u₀ * c⁻¹))
    {ϖ : (LocField w)ˣ} (hϖ : Valued.v (ϖ : LocField w) = exp (-1 : ℤ)) (ρ : (LocField w)ˣ)
    (hρ : ((ρ⁻¹ * (ϖ⁻¹ * d) : (LocField w)ˣ) : LocField w) ∈ LocInt w) :
    normGaussTwo K w a c ρ 1 = 0 := by
  classical
  have hϖint : (ϖ : LocField w) ∈ LocInt w := by
    change Valued.v (ϖ : LocField w) ≤ 1
    rw [hϖ, ← exp_zero, exp_le_exp]
    norm_num
  have hfin1 := volume_nball_ne_top ha ρ
  have hfin2 := volume_nball_ne_top ha (c⁻¹ * ρ)
  -- the integral of `Ĩ_ρ` over a lattice `c' O_w` with `d / c' ∈ ρ O_w`
  have hJ : ∀ c' : (LocField w)ˣ, ((ρ⁻¹ * (c'⁻¹ * d) : (LocField w)ˣ) : LocField w) ∈ LocInt w →
      IntegrableOn (fun u₀ : LocField w ↦ normGaussTwo K w a c ρ u₀) (lattice K w c') ∧
        ∫ u₀ in lattice K w c', normGaussTwo K w a c ρ u₀ =
          (haarMod K w c' : ℝ) * normGaussTwo K w a c (c'⁻¹ * d) 0 := by
    intro c' hc'
    have hs1 : nball K w a (1⁻¹ * c'⁻¹ * d) ⊆ nball K w a ρ :=
      nball_subset (by
        rw [inv_one, one_mul]
        exact hc')
    have hs2 : nball K w a (c⁻¹ * c'⁻¹ * d) ⊆ nball K w a (c⁻¹ * ρ) :=
      nball_subset (by
        have hX : (c⁻¹ * ρ)⁻¹ * (c⁻¹ * c'⁻¹ * d) = ρ⁻¹ * (c'⁻¹ * d) := by
          rw [mul_inv_rev, inv_inv, mul_assoc c⁻¹ c'⁻¹ d, mul_assoc ρ⁻¹ c, mul_inv_cancel_left]
        rw [hX]
        exact hc')
    obtain ⟨hi1, he1⟩ := integral_lattice_normGauss hd a ρ c' 1 hfin1 hs1
    obtain ⟨hi2, he2⟩ := integral_lattice_normGauss hd a (c⁻¹ * ρ) c' c hfin2 hs2
    simp only [Units.val_one, mul_one, inv_one, one_mul] at hi1 he1
    have e : c⁻¹ * c'⁻¹ * d = c⁻¹ * (c'⁻¹ * d) := mul_assoc _ _ _
    rw [e] at he2
    refine ⟨hi1.add (hi2.const_mul _), ?_⟩
    simp only [normGaussTwo]
    rw [integral_add hi1 (hi2.const_mul _), integral_const_mul, he1, he2, zero_mul]
    ring
  have hρ1 : ((ρ⁻¹ * (1⁻¹ * d) : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    have hX : ((ρ⁻¹ * (1⁻¹ * d) : (LocField w)ˣ) : LocField w) =
        ((ρ⁻¹ * (ϖ⁻¹ * d) : (LocField w)ˣ) : LocField w) * ϖ := by
      have hϖ0 : (ϖ : LocField w) ≠ 0 := ϖ.ne_zero
      simp only [inv_one, one_mul, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    rw [hX]
    exact mul_mem hρ hϖint
  obtain ⟨hi₁, hJ1⟩ := hJ 1 hρ1
  obtain ⟨-, hJϖ⟩ := hJ ϖ hρ
  -- the two integrals agree
  have h3 := normGaussTwo_mul H2 ϖ (ϖ⁻¹ * d) 0
  rw [zero_mul, mul_inv_cancel_left] at h3
  have hm0 : ((haarMod K w ϖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (haarMod_pos K w ϖ).ne'
  rw [h3] at hJϖ
  rw [haarMod_one, inv_one, one_mul] at hJ1
  have hJeq : ∫ u₀ in lattice K w ϖ, normGaussTwo K w a c ρ u₀ =
      ∫ u₀ in lattice K w 1, normGaussTwo K w a c ρ u₀ := by
    rw [hJϖ, hJ1]
    push_cast
    field_simp
  -- split `O_w` into `ϖ O_w` and the units
  have hmL1 : MeasurableSet (lattice K w 1) := measurableSet_latticeCoset K w 0 1
  have hmLϖ : MeasurableSet (lattice K w ϖ) := measurableSet_latticeCoset K w 0 ϖ
  have hmdiff : MeasurableSet (lattice K w 1 \ lattice K w ϖ) := hmL1.diff hmLϖ
  have hsubL : lattice K w ϖ ⊆ lattice K w 1 := by
    intro x hx
    rw [mem_lattice] at hx ⊢
    have hX : (((1 : (LocField w)ˣ)⁻¹ : (LocField w)ˣ) : LocField w) * x =
        (ϖ : LocField w) * (((ϖ⁻¹ : (LocField w)ˣ) : LocField w) * x) := by
      rw [inv_one, Units.val_one, one_mul, ← mul_assoc, Units.mul_inv, one_mul]
    rw [hX]
    exact mul_mem hϖint hx
  have hsplit : ∫ u₀ in lattice K w 1, normGaussTwo K w a c ρ u₀ =
      (∫ u₀ in lattice K w ϖ, normGaussTwo K w a c ρ u₀) +
        ∫ u₀ in lattice K w 1 \ lattice K w ϖ, normGaussTwo K w a c ρ u₀ := by
    have hU : lattice K w 1 = lattice K w ϖ ∪ (lattice K w 1 \ lattice K w ϖ) :=
      (Set.union_sdiff_cancel hsubL).symm
    have h1 := setIntegral_union (μ := volume) (f := fun u₀ ↦ normGaussTwo K w a c ρ u₀)
      Set.disjoint_sdiff_right hmdiff (hi₁.mono_set hsubL) (hi₁.mono_set Set.sdiff_subset)
    rw [← hU] at h1
    exact h1
  have hdiff0 : ∫ u₀ in lattice K w 1 \ lattice K w ϖ, normGaussTwo K w a c ρ u₀ = 0 := by
    rw [hJeq] at hsplit
    linear_combination (-1 : ℂ) * hsplit
  -- on the units the integrand is constant
  have hconst : ∀ x ∈ lattice K w 1 \ lattice K w ϖ,
      normGaussTwo K w a c ρ x = normGaussTwo K w a c ρ 1 := by
    intro x hx
    have hv := valued_eq_one_of_mem_diff hϖ hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hv
    have hv' : Valued.v ((Units.mk0 x hx0 : (LocField w)ˣ) : LocField w) = 1 := hv
    have h := normGaussTwo_mul H2 (Units.mk0 x hx0) ρ 1
    rw [one_mul, Units.val_mk0, haarMod_eq_one_of_unit hv', normGaussTwo_unit_mul hv'] at h
    rw [h]
    simp
  rw [setIntegral_congr_fun hmdiff hconst, setIntegral_const] at hdiff0
  have hopen : IsOpen (lattice K w 1 \ lattice K w ϖ) :=
    (isOpen_latticeCoset K w 0 1).sdiff (isCompact_lattice K w ϖ).isClosed
  have hne : (lattice K w 1 \ lattice K w ϖ).Nonempty := by
    refine ⟨1, ?_, ?_⟩
    · rw [mem_lattice, inv_one, Units.val_one, one_mul]
      exact one_mem _
    · intro h
      rw [mem_lattice, mul_one] at h
      have h' : Valued.v (((ϖ⁻¹ : (LocField w)ˣ) : LocField w)) ≤ 1 := h
      rw [Units.val_inv_eq_inv_val, map_inv₀, hϖ, ← exp_neg, neg_neg, ← exp_zero, exp_le_exp] at h'
      norm_num at h'
  have hpos : (volume : Measure (LocField w)).real (lattice K w 1 \ lattice K w ϖ) ≠ 0 := by
    have h1 := hopen.measure_pos (volume : Measure (LocField w)) hne
    have h2 : volume (lattice K w 1 \ lattice K w ϖ) ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt (volume_latticeCoset_lt_top K w 0 1)).ne
    exact (ENNReal.toReal_pos h1.ne' h2).ne'
  exact (smul_eq_zero.1 hdiff0).resolve_left hpos

variable {K w} in
/-- **The stable Gauss integral of `c (x² - a z²)` on the non-trivial class.** If `a` is not a
square and the norms from `K_w[√a]` together with the class of `c` exhaust `K_w^×`, then
`weilGauss d 1 · weilGauss d (-a) + |c| · weilGauss d c · weilGauss d (-c a) = 0`. -/
theorem weilGauss_add_nonnorm {d : (LocField w)ˣ} (hd : IsDualGen K w d) {a c : (LocField w)ˣ}
    (ha : ¬ IsSquare (a : LocField w))
    (H2 : ∀ u₀ : (LocField w)ˣ, IsNormOf K w a u₀ ∨ IsNormOf K w a (u₀ * c⁻¹)) :
    weilGauss K w d 1 * weilGauss K w d (-a) +
      (haarMod K w c : ℝ) * (weilGauss K w d c * weilGauss K w d (-(c * a))) = 0 := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer_unit K w
  obtain ⟨T₁, hT₁⟩ := exists_finset_integral_nball hd ha 1 1
  obtain ⟨T₂, hT₂⟩ := exists_finset_integral_nball hd ha c c⁻¹
  obtain ⟨l, hl, hlT⟩ := exists_unit_forall_mul_mem K w
    (insert ((ϖ⁻¹ * d : (LocField w)ˣ) : LocField w) (T₁ ∪ T₂))
  have h1 := hT₁ l hl (fun t ht ↦ hlT t (by simp [ht]))
  have h2 := hT₂ l hl (fun t ht ↦ hlT t (by simp [ht]))
  have h3 := hlT _ (Finset.mem_insert_self _ _)
  have hρ : (((1 * l * l)⁻¹ * (ϖ⁻¹ * d) : (LocField w)ˣ) : LocField w) ∈ LocInt w := by
    have hX : (((1 * l * l)⁻¹ * (ϖ⁻¹ * d) : (LocField w)ˣ) : LocField w) =
        ((l⁻¹ : (LocField w)ˣ) : LocField w) *
          (((l⁻¹ : (LocField w)ˣ) : LocField w) * ((ϖ⁻¹ * d : (LocField w)ˣ) : LocField w)) := by
      simp only [one_mul, mul_inv_rev, Units.val_mul]
      ring
    rw [hX]
    exact mul_mem hl h3
  have h0 := normGaussTwo_one_eq_zero hd ha H2 hϖ (1 * l * l) hρ
  rw [normGaussTwo, normGauss, normGauss] at h0
  simp only [Units.val_one, one_mul, mul_one] at h1 h0
  have e : c⁻¹ * l * l = c⁻¹ * (l * l) := mul_assoc _ _ _
  rw [e] at h2
  simp_rw [mul_comm (c : LocField w)] at h2
  rw [h1, h2] at h0
  exact h0

end ERH.Colmez
