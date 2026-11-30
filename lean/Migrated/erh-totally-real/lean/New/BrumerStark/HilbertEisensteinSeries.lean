import New.BrumerStark.EisensteinCoefficients
import New.BrumerStark.HilbertFourierUniqueness
import DedekindZetaZeroFree.Arithmetic.Ideals.PrimeFactorDivisorBounds
import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.CosetIdealCorrespondence
import DedekindZetaZeroFree.Arithmetic.RayClasses.Representatives.IntegralRepresentatives
import DedekindZetaZeroFree.Theta.RayClasses.WeightedIdealBlockClassInvariance
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.Adelic.QuotientMeasure.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The holomorphic Fourier series of the narrow-ray Eisenstein coefficients

For the narrow class with representative fractional ideal `I`, a totally
positive `x ∈ I` has normalized ideal index `(x) I⁻¹`. The divisor
formula has polynomial growth in the real embeddings. Exponential decay
on the Hilbert tube therefore gives an actual analytic Fourier series
on this cusp.
-/

noncomputable section
open scoped Classical NumberField nonZeroDivisors Topology
open NumberField Module Filter MeasureTheory
open DedekindZetaZeroFree.AbelianQuotient DedekindZetaZeroFree.LargeSieve
open DedekindZetaZeroFree.Hecke.Theta

namespace New.BrumerStark

variable {F : Type} [Field F] [NumberField F]
variable {n : Ideal (𝓞 F)} {hn : n ≠ 0}

/-- Each prime-power divisor exponent has at most `N(q)^e` choices. -/
theorem divisors_card_le_norm (a : Ideal (𝓞 F)) (ha : a ≠ 0) :
    (idealDivisors a).card ≤ a.absNorm := by
  let m := UniqueFactorizationMonoid.normalizedFactors a
  have h := idealDivisorCount_le_normalizedFactors_box a ha
  change ((idealDivisors a).card : ℝ) ≤ ∏ q ∈ m.toFinset, ((m.count q : ℝ) + 1) at h
  have h' : (idealDivisors a).card ≤ ∏ q ∈ m.toFinset, (m.count q + 1) := by exact_mod_cast h
  refine h'.trans ?_
  rw [absNorm_eq_prod_normalizedFactors_counts a ha]
  apply Finset.prod_le_prod
  intro q hq
  exact (m.count q).lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (two_le_absNorm_of_mem_normalizedFactors a ha q hq) _)

private theorem norm_rayWeight_le_one (ψ : RayIdealClass F n hn →* ℂ) (a : Ideal (𝓞 F)) :
    ‖rayWeight ψ a‖ ≤ 1 := by
  change ‖((rayIdealClass F n hn a).map ψ).getD 0‖ ≤ 1
  cases h : rayIdealClass F n hn a with
  | none => simp
  | some g =>
    let : Fintype (RayIdealClass F n hn) := Fintype.ofFinite _
    have hpow := congrArg ψ (pow_card_eq_one (x := g))
    simp only [map_pow, map_one] at hpow
    simpa only [Option.map_some, Option.getD_some] using
      (Complex.norm_eq_one_of_pow_eq_one hpow Fintype.card_ne_zero).le

/-- Polynomial growth of the actual normalized scalar coefficients at
every weight, including weight one. -/
theorem norm_eisensteinCoeff_le (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ)
    (a : Ideal (𝓞 F)) (ha : a ≠ 0) :
    ‖eisensteinCoeff ψ k a‖ ≤ (a.absNorm : ℝ) ^ (k - 1 + 1) := by
  let s := (idealDivisors a ×ˢ idealDivisors a).filter
    (fun p ↦ (1 : Ideal (𝓞 F)) * (p.1 * p.2) = a)
  have hmem {p : Ideal (𝓞 F) × Ideal (𝓞 F)} (hp : p ∈ s) :
      p.1 ∈ idealDivisors a ∧ p.2 ∈ idealDivisors a ∧ p.1 * p.2 = a := by
    simpa [s, and_assoc] using hp
  have hcard : s.card ≤ a.absNorm := by
    refine (Finset.card_le_card_of_injOn Prod.fst (fun p hp ↦ (hmem hp).1) ?_).trans
      (divisors_card_le_norm a ha)
    rintro ⟨x,y⟩ hp ⟨u,v⟩ hq e
    change x = u at e
    subst u
    exact Prod.ext rfl (mul_left_cancel₀ (ne_bot_of_mem_idealDivisors (hmem hp).1)
      ((hmem hp).2.2.trans (hmem hq).2.2.symm))
  change ‖∑ p ∈ s, rayWeight ψ p.1 * (p.2.absNorm : ℂ) ^ (k - 1)‖ ≤ _
  calc
    _ ≤ ∑ p ∈ s, ‖rayWeight ψ p.1 * (p.2.absNorm : ℂ) ^ (k - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ s, (a.absNorm : ℝ) ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hnorm : (p.2.absNorm : ℝ) ≤ a.absNorm := by
        exact_mod_cast absNorm_le_of_mem_idealDivisors (hmem hp).2.1
      exact (mul_le_of_le_one_left (by positivity) (norm_rayWeight_le_one ψ _)).trans
        (pow_le_pow_left₀ (by positivity) hnorm _)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_succ, mul_comm]
      gcongr

variable (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ)

/-- The size of the ideal index in (91) in the real embedding space. -/
theorem norm_integralElementIdeal (x : J.val) :
    ((integralElementIdeal J x).absNorm : ℝ) =
      (FractionalIdeal.absNorm (J.val⁻¹) : ℝ) * mixedEmbedding.norm (mixedEmbedding F (x : F)) := by
  have h := congrArg FractionalIdeal.absNorm (integralElementIdeal_coe J x)
  rw [FractionalIdeal.coeIdeal_absNorm, map_mul, FractionalIdeal.absNorm_span_singleton] at h
  rw [mixedEmbedding.norm_eq_norm, mul_comm]
  exact_mod_cast h

private theorem mixedNorm_le_pow (x : mixedEmbedding.mixedSpace F) :
    mixedEmbedding.norm x ≤ ‖x‖ ^ finrank ℚ F := by
  rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (mixedEmbedding.normAtPlace_nonneg i x) _)
  intro i _
  apply pow_le_pow_left₀ (mixedEmbedding.normAtPlace_nonneg i x)
  by_cases hi : i.IsReal
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hi]
    exact (norm_le_pi_norm _ _).trans (norm_fst_le x)
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex (InfinitePlace.not_isReal_iff_isComplex.mp hi)]
    exact (norm_le_pi_norm _ _).trans (norm_snd_le x)

/-- The ideal index of a lattice element grows at most as the degree-th
power of its archimedean sup norm, including at mixed signature. -/
theorem norm_integralElementIdeal_le (x : J.val) :
    ((integralElementIdeal J x).absNorm : ℝ) ≤
      (FractionalIdeal.absNorm J.val⁻¹ : ℝ) * ‖mixedEmbedding F x.val‖ ^ finrank ℚ F := by
  rw [norm_integralElementIdeal]
  exact mul_le_mul_of_nonneg_left (mixedNorm_le_pow _) (by exact_mod_cast FractionalIdeal.absNorm_nonneg J.val⁻¹)

private theorem coeff_bound_at (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (x : J.val)
    (hx : (x : F) ≠ 0) :
    ‖eisensteinCoeff ψ k (integralElementIdeal J x)‖ ≤
      (FractionalIdeal.absNorm J.val⁻¹ : ℝ) ^ (k - 1 + 1) *
        ‖mixedEmbedding F (x : F)‖ ^ (finrank ℚ F * (k - 1 + 1)) := by
  have ha : integralElementIdeal J x ≠ ⊥ := by
    intro h
    have he := integralElementIdeal_coe J x
    rw [h, FractionalIdeal.coeIdeal_bot] at he
    exact (mul_ne_zero (by simpa using hx) (inv_ne_zero J.ne_zero)) he.symm
  refine (norm_eisensteinCoeff_le ψ k _ ha).trans ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (norm_integralElementIdeal_le J x) _

private theorem summable_lattice_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] (d : ℕ)
    {b : ℝ} (hb : 0 < b) : Summable fun l : L ↦ ‖(l : E)‖ ^ d * Real.exp (-b * ‖(l : E)‖) := by
  let r : ℝ := -(finrank ℤ L : ℝ) - 1
  have ht : Tendsto (fun l : L ↦ ‖(l : E)‖) cofinite atTop :=
    tendsto_norm_cocompact_atTop.comp
      (L.toAddSubgroup.tendsto_coe_cofinite_of_isDiscrete ⟨inferInstanceAs (DiscreteTopology L)⟩)
  have hO := (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ d) atTop).mul
    (isLittleO_exp_neg_mul_rpow_atTop hb (r - d)).isBigO
  have he : (fun t : ℝ ↦ t ^ d * t ^ (r - d)) =ᶠ[atTop] fun t ↦ t ^ r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
    rw [← Real.rpow_natCast, ← Real.rpow_add ht']
    congr 1
    ring
  exact summable_of_isBigO (ZLattice.summable_norm_rpow L r (sub_one_lt _))
    ((hO.congr' Filter.EventuallyEq.rfl he).comp_tendsto ht)

variable [IsTotallyReal F]
local notation "V∞" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "emb" => mixedEmbedding F

/-- The nonconstant term of the Eisenstein expansion at a cusp with
index lattice `J`. This uses each totally positive frequency in the lattice,
including distinct unit translates representing the same ideal. -/
def hilbertEisensteinTerm (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (x : J.val) (z : V∞ → ℂ) : ℂ :=
  if ∀ v, 0 < (emb (x : F)).1 v then
    eisensteinCoeff ψ k (integralElementIdeal J x) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ v, ((emb (x : F)).1 v : ℂ) * z v)
  else 0

omit [IsTotallyReal F] in
private theorem norm_hilbertEisensteinTerm (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ)
    (x : J.val) (hx : ∀ v, 0 < (emb (x : F)).1 v) (z : V∞ → ℂ) :
    ‖hilbertEisensteinTerm J ψ k x z‖ = ‖eisensteinCoeff ψ k (integralElementIdeal J x)‖ *
      Real.exp (-(2 * Real.pi) * ∑ v, (emb (x : F)).1 v * (z v).im) := by
  rw [hilbertEisensteinTerm, ite_eq_left hx, norm_mul, Complex.norm_exp]
  congr 2
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.im_sum, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_mul,
    mul_one, add_zero, sub_zero, zero_sub]
  ring

private theorem hilbertEisensteinTerm_bound (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ)
    (x : J.val) (z : V∞ → ℂ) {b : ℝ} (hb : 0 < b) (hz : ∀ v, b ≤ (z v).im) :
    ‖hilbertEisensteinTerm J ψ k x z‖ ≤ (FractionalIdeal.absNorm J.val⁻¹ : ℝ) ^ (k - 1 + 1) *
      (‖emb (x : F)‖ ^ (finrank ℚ F * (k - 1 + 1)) *
        Real.exp (-(2 * Real.pi * b) * ‖emb (x : F)‖)) := by
  let : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isComplex_iff_isReal.mpr (IsTotallyReal.isReal v.1)) v.2⟩
  have hnV : Nonempty V∞ := ⟨⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩⟩
  by_cases hpos : ∀ v, 0 < (emb (x : F)).1 v
  · have hx : (x : F) ≠ 0 := by
      intro he
      simpa [he] using hpos (Classical.choice hnV)
    have hsup : ‖emb (x : F)‖ ≤ ∑ v, (emb (x : F)).1 v := by
      have hs : (emb (x : F)).2 = 0 := Subsingleton.elim ..
      rw [Prod.norm_def, hs, norm_zero, max_eq_left (norm_nonneg _)]
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ ↦ (hpos i).le)).2
      intro i
      rw [Real.norm_of_nonneg (hpos i).le]
      exact Finset.single_le_sum (fun j _ ↦ (hpos j).le) (Finset.mem_univ i)
    have him : b * ‖emb (x : F)‖ ≤ ∑ v, (emb (x : F)).1 v * (z v).im := by
      refine (mul_le_mul_of_nonneg_left hsup hb.le).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ (mul_comm _ _).le.trans
        (mul_le_mul_of_nonneg_left (hz i) (hpos i).le)
    rw [norm_hilbertEisensteinTerm J ψ k x hpos, ← mul_assoc]
    exact mul_le_mul (coeff_bound_at J ψ k x hx)
      (Real.exp_le_exp.mpr (by
        simpa only [neg_mul, mul_assoc] using
          mul_le_mul_of_nonpos_left him (neg_nonpos.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)))) (Real.exp_pos _).le
      (mul_nonneg (pow_nonneg (by exact_mod_cast FractionalIdeal.absNorm_nonneg J.val⁻¹) _)
        (pow_nonneg (norm_nonneg _) _))
  · simp only [hilbertEisensteinTerm, ite_eq_right hpos, norm_zero]
    positivity [FractionalIdeal.absNorm_nonneg J.val⁻¹]

/-- Absolute convergence and holomorphy of the explicit Eisenstein expansion
on every fractional-ideal component. The weight-one nonconstant expansion
converges on the same tube. -/
theorem summable_analyticAt_hilbertEisenstein (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ)
    {z : V∞ → ℂ} (hz : z ∈ hilbertTube _) :
    Summable (fun x : J.val ↦ hilbertEisensteinTerm J ψ k x z) ∧
      AnalyticAt ℂ (fun w ↦ ∑' x : J.val, hilbertEisensteinTerm J ψ k x w) z := by
  let : Nonempty V∞ := ⟨⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩⟩
  obtain ⟨v,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun v ↦ (z v).im) Finset.univ_nonempty
  let b := (z v).im / 2
  have hb : 0 < b := half_pos (hz v)
  have near : ∀ᶠ w : V∞ → ℂ in 𝓝 z, ∀ i, b ≤ (w i).im := by
    apply eventually_all.mpr
    intro i
    have hlt : b < (z i).im := (half_lt_self (hz v)).trans_le (hmin i (Finset.mem_univ i))
    have hi : ContinuousAt (fun w : V∞ → ℂ ↦ w i) z := (continuous_apply i).continuousAt
    have hcont : ContinuousAt (fun w : V∞ → ℂ ↦ (w i).im) z := Complex.continuous_im.continuousAt.comp hi
    exact (hcont.tendsto.eventually (lt_mem_nhds hlt)).mono fun _ h ↦ h.le
  let L := mixedEmbedding.idealLattice F J
  let embJ (x : J.val) : L := ⟨emb (x : F), (mixedEmbedding.mem_idealLattice F J).mpr ⟨_,x.property,rfl⟩⟩
  have hinj : Function.Injective embJ := fun x y h ↦ Subtype.ext ((mixedEmbedding F).injective (congrArg Subtype.val h))
  let N := finrank ℚ F * (k - 1 + 1)
  let g (x : J.val) := (FractionalIdeal.absNorm J.val⁻¹ : ℝ) ^ (k - 1 + 1) *
    (‖emb (x : F)‖ ^ N * Real.exp (-(2 * Real.pi * b) * ‖emb (x : F)‖))
  have hsum : Summable g := ((summable_lattice_exp L N (b := 2 * Real.pi * b) (by positivity)).comp_injective
    hinj).mul_left _
  have hd : ∀ᶠ w : V∞ → ℂ in 𝓝 z, ∀ x : J.val,
      DifferentiableAt ℂ (hilbertEisensteinTerm J ψ k x) w ∧ ‖hilbertEisensteinTerm J ψ k x w‖ ≤ g x := by
    filter_upwards [near] with w hw x
    refine ⟨?_,hilbertEisensteinTerm_bound J ψ k x w hb hw⟩
    unfold hilbertEisensteinTerm
    split <;> fun_prop
  refine ⟨hsum.of_norm_bounded (fun x ↦ (hd.self_of_nhds x).2), ?_⟩
  let : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  let : MeasurableSpace J.val := ⊤
  let : MeasurableSingletonClass J.val := ⟨fun _ ↦ trivial⟩
  have h := analyticAt_of_eventually_differentiableAt (New.eventually_differentiableAt_integral
    (integrable_count_iff.mpr hsum.abs) (fun w ↦ (measurable_of_countable _).aestronglyMeasurable) hd)
  simpa only [integral_count_eq_tsum] using h

open DedekindZetaZeroFree.AbelianQuotient.Theta UnitAddTorus

/-- The normalized component at infinity. Its terms use the coefficients
after multiplication by `N(J)^(-k/2)` in DK (90)–(91). -/
def hilbertEisensteinComponent (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    (z : V∞ → ℂ) : ℂ := c₀ + ∑' x : J.val, hilbertEisensteinTerm J ψ k x z

theorem analyticOnNhd_hilbertEisensteinComponent (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ) :
    AnalyticOnNhd ℂ (hilbertEisensteinComponent J ψ k c₀) (hilbertTube _) :=
  fun _ hz ↦ analyticAt_const.add (summable_analyticAt_hilbertEisenstein J ψ k hz).2

/-- At the standard cusp the component tends to its prescribed constant
as soon as one imaginary coordinate tends to infinity and all heights
stay bounded below by a positive number. The real parts are arbitrary. -/
theorem tendsto_hilbertEisensteinComponent {α : Type*} {l : Filter α}
    (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ) (z : α → V∞ → ℂ)
    {b : ℝ} (hb : 0 < b) (hlower : ∀ᶠ t in l, ∀ v, b ≤ (z t v).im)
    (w : V∞) (hw : Tendsto (fun t ↦ (z t w).im) l atTop) :
    Tendsto (fun t ↦ hilbertEisensteinComponent J ψ k c₀ (z t)) l (𝓝 c₀) := by
  let z₀ := horizontal (0 : V∞ → ℝ) (fun _ ↦ b)
  have him (v : V∞) : (z₀ v).im = b := by simp [z₀, horizontal]
  have hz₀ : z₀ ∈ hilbertTube _ := fun v ↦ (him v).symm ▸ hb
  have hs := (summable_analyticAt_hilbertEisenstein J ψ k hz₀).1.norm
  have hlim (x : J.val) : Tendsto (fun t ↦ hilbertEisensteinTerm J ψ k x (z t)) l (𝓝 0) := by
    by_cases hx : ∀ v, 0 < (emb (x : F)).1 v
    · have hsum : Tendsto (fun t ↦ ∑ v, (emb (x : F)).1 v * (z t v).im) l atTop := by
        apply tendsto_atTop_mono' l _ (hw.const_mul_atTop (hx w))
        filter_upwards [hlower] with t ht
        exact Finset.single_le_sum (fun v _ ↦ mul_nonneg (hx v).le (hb.le.trans (ht v))) (Finset.mem_univ w)
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [norm_hilbertEisensteinTerm J ψ k x hx]
      simpa using (Real.tendsto_exp_atBot.comp (hsum.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)))).const_mul
        ‖eisensteinCoeff ψ k (integralElementIdeal J x)‖
    · simpa only [hilbertEisensteinTerm, ite_eq_right hx] using
        (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℂ)) l (𝓝 0))
  have hbound : ∀ᶠ t in l, ∀ x : J.val,
      ‖hilbertEisensteinTerm J ψ k x (z t)‖ ≤ ‖hilbertEisensteinTerm J ψ k x z₀‖ := by
    filter_upwards [hlower] with t ht x
    by_cases hx : ∀ v, 0 < (emb (x : F)).1 v
    · simp only [norm_hilbertEisensteinTerm J ψ k x hx, him]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le))
      exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (ht v) (hx v).le
    · simp only [hilbertEisensteinTerm, ite_eq_right hx, le_refl]
  have h := tendsto_tsum_of_dominated_convergence hs hlim hbound
  simpa only [hilbertEisensteinComponent, tsum_zero, add_zero] using h.const_add c₀

private theorem eisensteinTerm_horizontal (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ)
    (ξ : ((traceDualIdealUnit F J).val : Submodule (𝓞 F) F)) (x : Free.ChooseBasisIndex ℤ J → ℝ) (y : V∞ → ℝ) :
    hilbertEisensteinTerm (traceDualIdealUnit F J) ψ k ξ (horizontal (idealPeriodCoordinates F J x) y) =
      hilbertEisensteinTerm (traceDualIdealUnit F J) ψ k ξ (horizontal 0 y) *
        mFourier (traceFrequency F J ξ) (fun i ↦ (x i : UnitAddCircle)) := by
  let A := idealPeriodCoordinates F J
  have hsum : (∑ v, ((emb (ξ : F)).1 v : ℂ) * horizontal (A x) y v) =
      (∑ v, ((emb (ξ : F)).1 v : ℂ) * horizontal 0 y v) +
        ((∑ v, (emb (ξ : F)).1 v * A x v : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [horizontal, Pi.zero_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_mul]
    ring
  rw [mFourier_traceFrequency]
  unfold hilbertEisensteinTerm
  split_ifs
  · rw [hsum, mul_add, Complex.exp_add]
    exact (mul_assoc _ _ _).symm
  · simp

/-- The horizontal slice reads exactly the coefficient at the imaginary
point of that height, together with the chosen constant at frequency zero. -/
theorem sliceCoeff_hilbertEisensteinComponent (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    (y : V∞ → ℝ) (hy : ∀ v, 0 < y v) (j : Free.ChooseBasisIndex ℤ J → ℤ) :
    hilbertSliceCoeff (idealPeriodCoordinates F J) y
      (hilbertEisensteinComponent (traceDualIdealUnit F J) ψ k c₀) j =
      (if j = 0 then c₀ else 0) + hilbertEisensteinTerm (traceDualIdealUnit F J) ψ k
        ((traceFrequency F J).symm j) (horizontal 0 y) := by
  let D := traceDualIdealUnit F J
  have hheight (x : V∞ → ℝ) : horizontal x y ∈ hilbertTube _ := by
    intro v
    simpa [horizontal] using hy v
  have hs (x : V∞ → ℝ) := (summable_analyticAt_hilbertEisenstein D ψ k (hheight x)).1
  refine hilbertSliceCoeff_of_equiv_hasSum (traceFrequency F J).toEquiv (idealPeriodCoordinates F J) y
    (hilbertEisensteinComponent D ψ k c₀) c₀ (fun l ↦ hilbertEisensteinTerm D ψ k l (horizontal 0 y))
    (hs 0).norm ?_ j
  intro x
  change HasSum _ ((c₀ + _) - c₀)
  rw [add_sub_cancel_left]
  apply (hs (idealPeriodCoordinates F J x)).hasSum.congr_fun
  intro l
  exact (eisensteinTerm_horizontal J ψ k l x y).symm

/-- At a totally positive frequency the slice integral is the DK
divisor coefficient at `(ξ) tλ⁻¹` times its positive height factor. -/
theorem sliceCoeff_hilbertEisenstein_positive (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    (y : V∞ → ℝ) (hy : ∀ v, 0 < y v) (ξ : ((traceDualIdealUnit F J).val : Submodule (𝓞 F) F))
    (hξ : ∀ v, 0 < (emb (ξ : F)).1 v) :
    hilbertSliceCoeff (idealPeriodCoordinates F J) y
      (hilbertEisensteinComponent (traceDualIdealUnit F J) ψ k c₀) (traceFrequency F J ξ) =
      eisensteinCoeff ψ k (integralElementIdeal (traceDualIdealUnit F J) ξ) *
        (Real.exp (-(2 * Real.pi) * ∑ v, (emb (ξ : F)).1 v * y v) : ℝ) := by
  let e := traceFrequency F J
  have hnξ : e ξ ≠ 0 := by
    intro h
    have he := congrArg (fun t ↦ (e.symm t).val) h
    rw [e.symm_apply_apply, e.symm.map_zero] at he
    simpa [he] using hξ ⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩
  rw [sliceCoeff_hilbertEisensteinComponent J ψ k c₀ y hy, ite_eq_right hnξ, zero_add,
    LinearEquiv.symm_apply_apply, hilbertEisensteinTerm, ite_eq_left hξ, Complex.ofReal_exp]
  congr 2
  simp only [horizontal, Pi.zero_apply, Complex.ofReal_zero, zero_add, ← mul_assoc,
    ← Finset.sum_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum]
  ring_nf
  simp

/-- The chosen normalized constant is read at the zero frequency at every height. -/
theorem sliceCoeff_hilbertEisenstein_zero (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    (y : V∞ → ℝ) (hy : ∀ v, 0 < y v) :
    hilbertSliceCoeff (idealPeriodCoordinates F J) y
      (hilbertEisensteinComponent (traceDualIdealUnit F J) ψ k c₀) 0 = c₀ := by
  rw [sliceCoeff_hilbertEisensteinComponent J ψ k c₀ y hy, ite_eq_left rfl, (traceFrequency F J).symm.map_zero]
  have v : V∞ := ⟨Classical.arbitrary _, IsTotallyReal.isReal _⟩
  have h : ¬∀ w : V∞, 0 < (emb (0 : F)).1 w := fun H ↦ by simpa using H v
  simp only [hilbertEisensteinTerm, Submodule.coe_zero, ite_eq_right h, add_zero]

/-- Translation invariance by every element of the actual cusp period ideal. -/
theorem hilbertEisensteinComponent_periodic (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    {a : F} (ha : a ∈ (J : Set F)) (x y : V∞ → ℝ) :
    hilbertEisensteinComponent (traceDualIdealUnit F J) ψ k c₀ (horizontal (x + (emb a).1) y) =
      hilbertEisensteinComponent (traceDualIdealUnit F J) ψ k c₀ (horizontal x y) := by
  obtain ⟨m,hm⟩ := exists_integral_periodCoordinates F J ha
  let A := idealPeriodCoordinates F J
  obtain ⟨r,rfl⟩ := A.surjective x
  have hshift : A r + (emb a).1 = A (r + fun i ↦ (m i : ℝ)) := by rw [map_add, hm]
  have ht : (fun i ↦ ((r i + (m i : ℝ) : ℝ) : UnitAddCircle)) =
      (fun i ↦ (r i : UnitAddCircle)) := by
    funext i
    rw [AddCircle.coe_add]
    have hzero : ((m i : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m i, by simp⟩
    rw [hzero, add_zero]
  unfold hilbertEisensteinComponent
  apply congrArg (c₀ + ·)
  apply tsum_congr
  intro ξ
  rw [hshift, eisensteinTerm_horizontal J ψ k ξ (r + fun i ↦ (m i : ℝ)) y,
    eisensteinTerm_horizontal J ψ k ξ r y]
  exact congrArg (fun t ↦ _ * mFourier (traceFrequency F J ξ) t) ht

omit [IsTotallyReal F] in
/-- The integral ideal belonging to a Fourier index is invariant under
multiplication by a unit of the ring of integers. -/
theorem integralElementIdeal_unit (u : (𝓞 F)ˣ) (x : J.val) :
    integralElementIdeal J (unitEquiv J u x) = integralElementIdeal J x := by
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change (integralElementIdeal J (unitEquiv J u x) : FractionalIdeal (𝓞 F)⁰ F) =
    (integralElementIdeal J x : FractionalIdeal (𝓞 F)⁰ F)
  rw [integralElementIdeal_coe, integralElementIdeal_coe]
  change FractionalIdeal.spanSingleton _ ((algebraMap (𝓞 F) F) u * (x : F)) * _ = _
  rw [map_mul (FractionalIdeal.spanSingleton (𝓞 F)⁰), ← FractionalIdeal.coeIdeal_span_singleton,
    Ideal.span_singleton_eq_top.mpr u.isUnit, FractionalIdeal.coeIdeal_top, one_mul]

omit [IsTotallyReal F] in
/-- Invariance under the totally positive diagonal units of the
parabolic stabilizer. Every unit translates the indexing ideal bijectively. -/
theorem hilbertEisensteinComponent_unit (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
    (u : (𝓞 F)ˣ) (hu : ∀ v, 0 < (emb ((u : 𝓞 F) : F)).1 v) (z : V∞ → ℂ) :
    hilbertEisensteinComponent J ψ k c₀ (fun v ↦ ((emb ((u : 𝓞 F) : F)).1 v : ℂ) * z v) =
      hilbertEisensteinComponent J ψ k c₀ z := by
  let e := unitEquiv J u
  have hterm (x : J.val) : hilbertEisensteinTerm J ψ k x (fun v ↦ ((emb ((u : 𝓞 F) : F)).1 v : ℂ) * z v) =
      hilbertEisensteinTerm J ψ k (e x) z := by
    have hm (v : V∞) : (emb (e x : F)).1 v = (emb ((u : 𝓞 F) : F)).1 v * (emb (x : F)).1 v := by
      change (emb (((u : 𝓞 F) : F) * (x : F))).1 v = _
      rw [map_mul]
      rfl
    have hp : (∀ v, 0 < (emb (e x : F)).1 v) ↔ ∀ v, 0 < (emb (x : F)).1 v := by
      exact forall_congr' fun v ↦ by rw [hm, mul_pos_iff_of_pos_left (hu v)]
    unfold hilbertEisensteinTerm
    rw [if_congr hp rfl rfl]
    split_ifs
    · rw [show integralElementIdeal J (e x) = integralElementIdeal J x from integralElementIdeal_unit J u x]
      simp only [hm, Complex.ofReal_mul, mul_left_comm, mul_assoc]
    · rfl
  unfold hilbertEisensteinComponent
  exact congrArg (c₀ + ·) ((tsum_congr hterm).trans (e.tsum_eq (fun x ↦ hilbertEisensteinTerm J ψ k x z)))

omit [IsTotallyReal F] in
private theorem exists_cusp_frequency {a m : Ideal (𝓞 F)} (ha : a ≠ 0)
    (c : RayIdealClass F 1 one_ne_zero) (hc : rayIdealClass F 1 one_ne_zero a = some c⁻¹)
    (hm : rayIdealClass F 1 one_ne_zero m = some c) :
    ∃ x : (rayIdealFractionalIdeal F a ha).val, (∀ v, 0 < (emb (x : F)).1 v) ∧
      integralElementIdeal (rayIdealFractionalIdeal F a ha) x = m := by
  let D : RayCoset.Data F := ⟨1, one_ne_zero, a, ha, by simp, 0, a.zero_mem, by simp⟩
  obtain ⟨⟨q,hq⟩,he⟩ := (RayCoset.positiveIdealEquiv D c hc).surjective ⟨m,hm⟩
  obtain ⟨α,rfl⟩ := Quotient.exists_rep q
  change RayCoset.TotallyPositive F α.val at hq
  have hα := ((RayCoset.mem_C_iff D α.val).mp ((RayCoset.mem_Cnonzero_iff D α.val).mp α.property).1).1
  let x : (rayIdealFractionalIdeal F a ha).val :=
    ⟨(α.val : F), FractionalIdeal.mem_coeIdeal_of_mem (𝓞 F)⁰ hα⟩
  refine ⟨x, fun v ↦ hq (InfinitePlace.embedding_of_isReal v.property), ?_⟩
  have he' : RayCoset.elementIdeal D α = m := congrArg Subtype.val he
  rw [← he']
  apply FractionalIdeal.coeIdeal_injective (K := F)
  change (integralElementIdeal _ x : FractionalIdeal (𝓞 F)⁰ F) = (RayCoset.elementIdeal D α : FractionalIdeal (𝓞 F)⁰ F)
  rw [integralElementIdeal_coe, RayCoset.elementIdeal_fractionalImage, FractionalIdeal.coeIdeal_span_singleton]
  rfl

/-- The unnormalized classical component of DK (89) at an integral
representative of a narrow class. Its constant at infinity is
`N(a)^(k/2) * c₀`. -/
def hilbertEisensteinRawComponent (a : Ideal (𝓞 F)) (ha : a ≠ 0)
    (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ) (z : V∞ → ℂ) : ℂ :=
  ((a.absNorm : ℝ) ^ ((k : ℝ) / 2) : ℝ) *
    hilbertEisensteinComponent (rayIdealFractionalIdeal F a ha) ψ k c₀ z

private theorem normalized_raw_slice (a : Ideal (𝓞 F)) (ha : a ≠ 0)
    (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ) (y : V∞ → ℝ)
    (j : Free.ChooseBasisIndex ℤ J → ℤ) :
    ((a.absNorm : ℝ) ^ (-((k : ℝ) / 2)) : ℝ) *
      hilbertSliceCoeff (idealPeriodCoordinates F J) y (hilbertEisensteinRawComponent a ha ψ k c₀) j =
    hilbertSliceCoeff (idealPeriodCoordinates F J) y
      (hilbertEisensteinComponent (rayIdealFractionalIdeal F a ha) ψ k c₀) j := by
  have hN : (0 : ℝ) < a.absNorm := by exact_mod_cast Nat.pos_of_ne_zero (fun h ↦ ha (Ideal.absNorm_eq_zero_iff.mp h))
  unfold hilbertEisensteinRawComponent
  rw [hilbertSliceCoeff_const_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- For any integral class representative `a = t_λ`, every ideal `m` in
class `λ⁻¹` has a positive frequency giving its coefficient in DK (91).
The raw coefficient is read at height `y` and both normalization factors
are displayed. The same component gives the constant in DK (90). -/
theorem eisensteinCoefficients_at_classRepresentative
    (label : RayIdealClass F 1 one_ne_zero) (a m : Ideal (𝓞 F)) (ha : a ≠ 0)
    (hlabel : rayIdealClass F 1 one_ne_zero a = some label)
    (hm : rayIdealClass F 1 one_ne_zero m = some label⁻¹) :
    let I := rayIdealFractionalIdeal F a ha
    let P := traceDualIdealUnit F I
    ∃ ξ : (traceDualIdealUnit F P).val, (∀ v, 0 < (emb (ξ : F)).1 v) ∧
      integralElementIdeal (traceDualIdealUnit F P) ξ = m ∧
      ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
        (y : V∞ → ℝ), (∀ v, 0 < y v) →
        let f := hilbertEisensteinRawComponent a ha ψ k c₀
        let normalizer : ℂ := ((a.absNorm : ℝ) ^ (-((k : ℝ) / 2)) : ℝ)
        normalizer * hilbertSliceCoeff (idealPeriodCoordinates F P) y f 0 = c₀ ∧
        normalizer * hilbertSliceCoeff (idealPeriodCoordinates F P) y f (traceFrequency F P ξ) *
          (Real.exp (2 * Real.pi * ∑ v, (emb (ξ : F)).1 v * y v) : ℝ) = eisensteinCoeff ψ k m := by
  let I := rayIdealFractionalIdeal F a ha
  let P := traceDualIdealUnit F I
  have hP : traceDualIdealUnit F P = I := traceDualIdealUnit_traceDualIdealUnit F I
  have hx : ∃ ξ : (traceDualIdealUnit F P).val, (∀ v, 0 < (emb (ξ : F)).1 v) ∧
      integralElementIdeal (traceDualIdealUnit F P) ξ = m := by
    rw [hP]
    exact exists_cusp_frequency ha label⁻¹ (by simpa only [inv_inv] using hlabel) hm
  obtain ⟨ξ,hξ,hmξ⟩ := hx
  refine ⟨ξ, hξ, hmξ, ?_⟩
  intro n hn ψ k c₀ y hy
  dsimp only
  rw [normalized_raw_slice, normalized_raw_slice]
  change hilbertSliceCoeff (idealPeriodCoordinates F P) y (hilbertEisensteinComponent I ψ k c₀) 0 = c₀ ∧
    hilbertSliceCoeff (idealPeriodCoordinates F P) y (hilbertEisensteinComponent I ψ k c₀)
      (traceFrequency F P ξ) * _ = _
  rw [← hP, sliceCoeff_hilbertEisenstein_zero P ψ k c₀ y hy,
    sliceCoeff_hilbertEisenstein_positive P ψ k c₀ y hy ξ hξ, hmξ]
  simp only [true_and, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_mul,
    neg_add_cancel, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- Choose one standard period ideal per narrow ideal class. Every nonzero
integral ideal occurs at a totally positive frequency in its own component.
The choice of frequency works for all heights, weights and ray characters. -/
theorem exists_cuspPeriods_eisensteinCoefficients :
    ∃ periods : RayIdealClass F 1 one_ne_zero → (FractionalIdeal (𝓞 F)⁰ F)ˣ,
    ∀ (m : Ideal (𝓞 F)) (_ : m ≠ 0), ∃ (c : RayIdealClass F 1 one_ne_zero)
      (ξ : (traceDualIdealUnit F (periods c)).val), rayIdealClass F 1 one_ne_zero m = some c ∧
      (∀ v, 0 < (emb (ξ : F)).1 v) ∧ integralElementIdeal (traceDualIdealUnit F (periods c)) ξ = m ∧
      ∀ {n : Ideal (𝓞 F)} {hn : n ≠ 0} (ψ : RayIdealClass F n hn →* ℂ) (k : ℕ) (c₀ : ℂ)
        (y : V∞ → ℝ), (∀ v, 0 < y v) →
        hilbertSliceCoeff (idealPeriodCoordinates F (periods c)) y
          (hilbertEisensteinComponent (traceDualIdealUnit F (periods c)) ψ k c₀)
          (traceFrequency F (periods c) ξ) =
        eisensteinCoeff ψ k m * (Real.exp (-(2 * Real.pi) * ∑ v, (emb (ξ : F)).1 v * y v) : ℝ) := by
  choose a ha _ hc using exists_integral_inverse_rayIdealClass F 1 one_ne_zero
  let periods (c : RayIdealClass F 1 one_ne_zero) := traceDualIdealUnit F (rayIdealFractionalIdeal F (a c) (ha c))
  refine ⟨periods, ?_⟩
  intro m hm
  obtain ⟨c, hmc⟩ : ∃ c, rayIdealClass F 1 one_ne_zero m = some c :=
    ⟨_, rayIdealClass_eq_some F 1 one_ne_zero m hm (by simp)⟩
  have hξ : ∃ x : (traceDualIdealUnit F (periods c)).val, (∀ v, 0 < (emb (x : F)).1 v) ∧
      integralElementIdeal (traceDualIdealUnit F (periods c)) x = m := by
    have hd : traceDualIdealUnit F (periods c) = rayIdealFractionalIdeal F (a c) (ha c) :=
      traceDualIdealUnit_traceDualIdealUnit F _
    rw [hd]
    exact exists_cusp_frequency (ha c) c (hc c) hmc
  obtain ⟨ξ,hpos,hmξ⟩ := hξ
  refine ⟨c, ξ, hmc, hpos, hmξ, ?_⟩
  intro n hn ψ k c₀ y hy
  simpa only [hmξ] using sliceCoeff_hilbertEisenstein_positive (periods c) ψ k c₀ y hy ξ hpos

end New.BrumerStark
