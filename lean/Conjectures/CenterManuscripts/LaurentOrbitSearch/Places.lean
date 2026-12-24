import Mathlib
import Conjectures.CenterManuscripts.UnitClassRegulatorMajorant
import Conjectures.CenterManuscripts.UnitRelativeMahler
import Conjectures.CenterManuscripts.UnitHeightToAnnihilator
import Conjectures.CenterManuscripts.UnitPlaceCriterion
import Conjectures.CenterManuscripts.UnitPrimeNormProduct
import Conjectures.CenterManuscripts.UnitSmallPlace
import Conjectures.CenterManuscripts.LaurentOrbitSearch.Arith

/-!
# Valuation dominance, product formula, bounded-height monoid generation, and
coset representative bounds for `L-center-manuscripts-laurent-orbit-search`.
-/

namespace LaurentOrbit

open FieldSysCommon NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped NumberField nonZeroDivisors Classical

noncomputable section

section PlaceTools

variable {K : Type} [Field K] [NumberField K]

lemma finitePlace_norm_eq_val (v : FinitePlace K) (x : K) :
    v x = (WithZeroMulInt.toNNReal
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).ne'
      (v.maximalIdeal.valuation K x) : ℝ) := by
  have hmk : FinitePlace.mk v.maximalIdeal = v := FinitePlace.mk_maximalIdeal v
  conv_lhs => rw [← hmk, FinitePlace.mk_apply, FinitePlace.norm_embedding']

lemma finitePlace_le_one_iff (v : FinitePlace K) (x : K) :
    v x ≤ 1 ↔ v.maximalIdeal.valuation K x ≤ 1 := by
  rw [finitePlace_norm_eq_val]
  have h1 : ((WithZeroMulInt.toNNReal
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).ne'
      (v.maximalIdeal.valuation K x) : NNReal) : ℝ) ≤ 1 ↔
      WithZeroMulInt.toNNReal
      (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)).ne'
      (v.maximalIdeal.valuation K x) ≤ 1 := by exact_mod_cast Iff.rfl
  rw [h1]
  exact WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal)

lemma finitePlace_eq_one_iff (v : FinitePlace K) (x : K) :
    v x = 1 ↔ v.maximalIdeal.valuation K x = 1 := by
  by_cases hx : x = 0
  · subst hx
    simp [map_zero]
  · constructor
    · intro h
      have hle := (finitePlace_le_one_iff v x).mp h.le
      have hge := (finitePlace_le_one_iff v x⁻¹).mp (by rw [map_inv₀, h, inv_one])
      rw [map_inv₀] at hge
      have hpos : 0 < v.maximalIdeal.valuation K x := zero_lt_iff.mpr (by simp [hx])
      exact le_antisymm hle ((inv_le_one₀ hpos).mp hge)
    · intro h
      have hle := (finitePlace_le_one_iff v x).mpr h.le
      have hge := (finitePlace_le_one_iff v x⁻¹).mpr (by rw [map_inv₀, h, inv_one])
      rw [map_inv₀] at hge
      exact le_antisymm hle ((inv_le_one₀ (FinitePlace.pos_iff.mpr hx)).mp hge)

/-- Integer valuation exponent `valExp v x` such that `v x = (N v : ℝ) ^ (valExp v x)`. -/
def valExp (v : FinitePlace K) (x : K) : ℤ :=
  if hx : x = 0 then 0 else
    Multiplicative.toAdd (WithZero.unzero (show v.maximalIdeal.valuation K x ≠ 0 by simp [hx]))

lemma finitePlace_eq_absNorm_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    v x = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (valExp v x) := by
  have hne : v.maximalIdeal.valuation K x ≠ 0 := by simp [hx]
  have hcoe : v.maximalIdeal.valuation K x =
      WithZero.coe (Multiplicative.ofAdd (valExp v x)) := by
    simp [valExp, hx]
  rw [finitePlace_norm_eq_val, hcoe]
  simp [WithZeroMulInt.toNNReal, WithZero.log]

lemma absNorm_gt_one (v : FinitePlace K) : 1 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

lemma absNorm_pos (v : FinitePlace K) : 0 < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  lt_trans zero_lt_one (absNorm_gt_one v)

lemma valExp_mul (v : FinitePlace K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    valExp v (x * y) = valExp v x + valExp v y := by
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  have h := finitePlace_eq_absNorm_zpow v hxy
  rw [map_mul, finitePlace_eq_absNorm_zpow v hx, finitePlace_eq_absNorm_zpow v hy,
    ← zpow_add₀ (absNorm_pos v).ne'] at h
  exact ((zpow_right_strictMono₀ (absNorm_gt_one v)).injective h).symm

lemma valExp_inv (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    valExp v x⁻¹ = -valExp v x := by
  have h := finitePlace_eq_absNorm_zpow v (inv_ne_zero hx)
  rw [map_inv₀, finitePlace_eq_absNorm_zpow v hx, ← zpow_neg] at h
  exact ((zpow_right_strictMono₀ (absNorm_gt_one v)).injective h).symm

lemma valExp_one (v : FinitePlace K) : valExp v 1 = 0 := by
  have h := finitePlace_eq_absNorm_zpow v one_ne_zero
  rw [map_one, ← zpow_zero (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)] at h
  exact ((zpow_right_strictMono₀ (absNorm_gt_one v)).injective h).symm

lemma valExp_le_zero_iff (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    valExp v x ≤ 0 ↔ v x ≤ 1 := by
  rw [finitePlace_eq_absNorm_zpow v hx]
  have h1 := absNorm_gt_one v
  constructor
  · intro hle
    calc ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ valExp v x
      _ ≤ ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ (0 : ℤ) :=
          zpow_le_zpow_right₀ h1.le hle
      _ = 1 := zpow_zero _
  · intro hle
    by_contra hgt
    push_neg at hgt
    have : (1 : ℝ) < ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ valExp v x := by
      rw [← zpow_zero (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)]
      exact zpow_lt_zpow_right₀ h1 hgt
    linarith

lemma valExp_eq_zero_iff (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    valExp v x = 0 ↔ v x = 1 := by
  constructor
  · intro h
    rw [finitePlace_eq_absNorm_zpow v hx, h, zpow_zero]
  · intro h
    have h1 := (valExp_le_zero_iff v hx).mpr h.le
    have h2 := (valExp_le_zero_iff v (inv_ne_zero hx)).mpr (by rw [map_inv₀, h, inv_one])
    rw [valExp_inv v hx] at h2
    omega

lemma log_finitePlace (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    Real.log (v x) = (valExp v x : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  rw [finitePlace_eq_absNorm_zpow v hx, Real.log_zpow]

/-- Action of a `ℚ`-automorphism `σ` on `RingOfIntegers K`. -/
def sigmaRingEquiv (σ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K where
  toFun x := ⟨σ x.1, x.2.map σ.toAlgHom⟩
  invFun x := ⟨σ.symm x.1, x.2.map σ.symm.toAlgHom⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)
  map_mul' x y := Subtype.ext (map_mul σ x.1 y.1)
  map_add' x y := Subtype.ext (map_add σ x.1 y.1)

/-- Pullback of a `HeightOneSpectrum` along `σ : K ≃ₐ[ℚ] K`. -/
def sigmaSpectrum (σ : K ≃ₐ[ℚ] K) (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 K) where
  asIdeal := p.asIdeal.comap (sigmaRingEquiv σ).toRingHom
  isPrime := Ideal.comap_isPrime (sigmaRingEquiv σ).toRingHom p.asIdeal
  ne_bot := by
    intro h
    apply p.ne_bot
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : (sigmaRingEquiv σ).symm x ∈ p.asIdeal.comap (sigmaRingEquiv σ).toRingHom := by
      change (sigmaRingEquiv σ) ((sigmaRingEquiv σ).symm x) ∈ p.asIdeal
      simpa using hx
    rw [h] at this
    have h0 : (sigmaRingEquiv σ).symm x = 0 := Ideal.mem_bot.mp this
    have := congrArg (sigmaRingEquiv σ) h0
    simpa using this

lemma sigmaSpectrum_absNorm (σ : K ≃ₐ[ℚ] K)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm (sigmaSpectrum σ p).asIdeal = Ideal.absNorm p.asIdeal := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  let e : (𝓞 K) ⧸ (sigmaSpectrum σ p).asIdeal ≃+* (𝓞 K) ⧸ p.asIdeal :=
    Ideal.quotientEquiv (sigmaSpectrum σ p).asIdeal p.asIdeal (sigmaRingEquiv σ) (by
      ext x
      change x ∈ p.asIdeal ↔ x ∈ Ideal.map (sigmaRingEquiv σ).toRingHom (sigmaSpectrum σ p).asIdeal
      rw [Ideal.mem_map_iff_of_surjective (sigmaRingEquiv σ).toRingHom (sigmaRingEquiv σ).surjective]
      constructor
      · intro hx
        exact ⟨(sigmaRingEquiv σ).symm x, by change (sigmaRingEquiv σ) ((sigmaRingEquiv σ).symm x) ∈ p.asIdeal; simpa using hx, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy)
  exact Nat.card_congr e.toEquiv

lemma sigmaSpectrum_valuation (σ : K ≃ₐ[ℚ] K)
    (p : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : K) :
    (sigmaSpectrum σ p).valuation K x = p.valuation K (σ x) := by
  -- Write `x = a / b` with `a, b ∈ 𝓞 K`, `b ≠ 0`
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  have hb0 : (b : K) ≠ 0 := by
    intro h
    exact nonZeroDivisors.ne_zero hb (Subtype.ext h)
  have hx_eq : x = (a : K) / (b : K) := by
    rw [eq_div_iff hb0]
    simpa [RingOfIntegers.coe_eq_algebraMap] using hab
  have hsx_eq : σ x = ((sigmaRingEquiv σ a : 𝓞 K) : K) / ((sigmaRingEquiv σ b : 𝓞 K) : K) := by
    rw [hx_eq, map_div₀]
    rfl
  suffices hint : ∀ z : 𝓞 K, (sigmaSpectrum σ p).intValuation z = p.intValuation (sigmaRingEquiv σ z) by
    rw [hsx_eq, hx_eq, map_div₀, map_div₀]
    congr 1
    · simpa [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] using hint a
    · simpa [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] using hint b
  intro z
  by_cases hz : z = 0
  · subst hz; simp
  have hsz : sigmaRingEquiv σ z ≠ 0 := by
    intro h
    exact hz ((sigmaRingEquiv σ).injective (by simpa using h))
  rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hz,
    IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hsz]
  congr 2
  -- Show `(sigmaSpectrum σ p).asIdeal ^ n ∣ Ideal.span {z} ↔ p.asIdeal ^ n ∣ Ideal.span {σ z}`
  have hpow : ∀ n : ℕ, (sigmaSpectrum σ p).asIdeal ^ n =
      (p.asIdeal ^ n).comap (sigmaRingEquiv σ).toRingHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      ext w
      constructor
      · intro hw
        have hm : Ideal.map (sigmaRingEquiv σ).toRingHom
            ((p.asIdeal ^ n).comap (sigmaRingEquiv σ).toRingHom * (sigmaSpectrum σ p).asIdeal) ≤
            p.asIdeal ^ n * p.asIdeal := by
          rw [Ideal.map_mul]
          exact Ideal.mul_mono Ideal.map_comap_le Ideal.map_comap_le
        exact hm (Ideal.mem_map_of_mem _ hw)
      · intro hw
        change sigmaRingEquiv σ w ∈ p.asIdeal ^ n * p.asIdeal at hw
        have hmap : Ideal.map (sigmaRingEquiv σ).symm.toRingHom (p.asIdeal ^ n * p.asIdeal) ≤
            (p.asIdeal ^ n).comap (sigmaRingEquiv σ).toRingHom * (sigmaSpectrum σ p).asIdeal := by
          rw [Ideal.map_mul]
          apply Ideal.mul_mono
          · intro u hu
            rw [Ideal.mem_map_iff_of_surjective (sigmaRingEquiv σ).symm.toRingHom
              (sigmaRingEquiv σ).symm.surjective] at hu
            obtain ⟨y, hy, rfl⟩ := hu
            change (sigmaRingEquiv σ) ((sigmaRingEquiv σ).symm y) ∈ p.asIdeal ^ n
            simpa using hy
          · intro u hu
            rw [Ideal.mem_map_iff_of_surjective (sigmaRingEquiv σ).symm.toRingHom
              (sigmaRingEquiv σ).symm.surjective] at hu
            obtain ⟨y, hy, rfl⟩ := hu
            change (sigmaRingEquiv σ) ((sigmaRingEquiv σ).symm y) ∈ p.asIdeal
            simpa using hy
        have hmem := hmap (Ideal.mem_map_of_mem _ hw)
        simpa using hmem
  have hiff : ∀ n : ℕ, (sigmaSpectrum σ p).asIdeal ^ n ∣ Ideal.span {z} ↔
      p.asIdeal ^ n ∣ Ideal.span {sigmaRingEquiv σ z} := by
    intro n
    rw [Ideal.dvd_span_singleton, Ideal.dvd_span_singleton, hpow n]
    rfl
  -- Equal `emultiplicity` implies equal `normalizedFactors.count`
  have h1 := IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd (sigmaSpectrum σ p) z
  have h2 := IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd p (sigmaRingEquiv σ z)
  set c1 := (Associates.mk (sigmaSpectrum σ p).asIdeal).count
      (Associates.mk (Ideal.span {z})).factors
  set c2 := (Associates.mk p.asIdeal).count
      (Associates.mk (Ideal.span {sigmaRingEquiv σ z})).factors
  have hle1 : c1 ≤ c2 := by
    have hd1 : (sigmaSpectrum σ p).asIdeal ^ c1 ∣ Ideal.span {z} := by
      rw [← h1 c1, IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hz]
    have hd2 : p.asIdeal ^ c1 ∣ Ideal.span {sigmaRingEquiv σ z} := (hiff c1).mp hd1
    have hv2 := (h2 c1).mpr hd2
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hsz] at hv2
    have hleZ : -(c2 : ℤ) ≤ -(c1 : ℤ) := by
      have := WithZero.coe_le_coe.mp hv2
      simpa using this
    omega
  have hle2 : c2 ≤ c1 := by
    have hd2 : p.asIdeal ^ c2 ∣ Ideal.span {sigmaRingEquiv σ z} := by
      rw [← h2 c2, IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hsz]
    have hd1 : (sigmaSpectrum σ p).asIdeal ^ c2 ∣ Ideal.span {z} := (hiff c2).mpr hd2
    have hv1 := (h1 c2).mpr hd1
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ hz] at hv1
    have hleZ : -(c1 : ℤ) ≤ -(c2 : ℤ) := by
      have := WithZero.coe_le_coe.mp hv1
      simpa using this
    omega
  omega

/-- Action of `σ : K ≃ₐ[ℚ] K` on `FinitePlace K` satisfying `(sigmaFinitePlace σ v) x = v (σ x)`. -/
def sigmaFinitePlace (σ : K ≃ₐ[ℚ] K) : FinitePlace K ≃ FinitePlace K where
  toFun v := FinitePlace.mk (sigmaSpectrum σ v.maximalIdeal)
  invFun v := FinitePlace.mk (sigmaSpectrum σ.symm v.maximalIdeal)
  left_inv v := by
    apply FinitePlace.maximalIdeal_injective
    apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
    simp only [FinitePlace.maximalIdeal_mk, sigmaSpectrum]
    ext x
    change sigmaRingEquiv σ (sigmaRingEquiv σ.symm x) ∈ v.maximalIdeal.asIdeal ↔ x ∈ v.maximalIdeal.asIdeal
    rw [show sigmaRingEquiv σ (sigmaRingEquiv σ.symm x) = x from Subtype.ext (σ.apply_symm_apply x.1)]
  right_inv v := by
    apply FinitePlace.maximalIdeal_injective
    apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
    simp only [FinitePlace.maximalIdeal_mk, sigmaSpectrum]
    ext x
    change sigmaRingEquiv σ.symm (sigmaRingEquiv σ x) ∈ v.maximalIdeal.asIdeal ↔ x ∈ v.maximalIdeal.asIdeal
    rw [show sigmaRingEquiv σ.symm (sigmaRingEquiv σ x) = x from Subtype.ext (σ.symm_apply_apply x.1)]

lemma sigmaFinitePlace_apply (σ : K ≃ₐ[ℚ] K) (v : FinitePlace K) (x : K) :
    sigmaFinitePlace σ v x = v (σ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  have hsx : σ x ≠ 0 := by simpa using hx
  rw [finitePlace_eq_absNorm_zpow _ hx, finitePlace_eq_absNorm_zpow _ hsx]
  simp only [sigmaFinitePlace, Equiv.coe_fn_mk, FinitePlace.maximalIdeal_mk,
    sigmaSpectrum_absNorm]
  congr 1
  simp only [valExp, hx, hsx, ↓reduceDIte, FinitePlace.maximalIdeal_mk, sigmaSpectrum_valuation]

/-- Action of `σ : K ≃ₐ[ℚ] K` on `InfinitePlace K` satisfying `(sigmaInfinitePlace σ w) x = w (σ x)`. -/
def sigmaInfinitePlace (σ : K ≃ₐ[ℚ] K) : InfinitePlace K ≃ InfinitePlace K where
  toFun w := InfinitePlace.mk (w.embedding.comp σ.toRingHom)
  invFun w := InfinitePlace.mk (w.embedding.comp σ.symm.toRingHom)
  left_inv w := by
    ext x
    change (InfinitePlace.mk ((InfinitePlace.mk (w.embedding.comp σ.toRingHom)).embedding.comp σ.symm.toRingHom)) x = w x
    rw [InfinitePlace.apply, RingHom.comp_apply, InfinitePlace.norm_embedding_eq,
      InfinitePlace.apply, RingHom.comp_apply]
    have hx : σ.toRingHom (σ.symm.toRingHom x) = x := σ.apply_symm_apply x
    rw [hx, InfinitePlace.norm_embedding_eq]
  right_inv w := by
    ext x
    change (InfinitePlace.mk ((InfinitePlace.mk (w.embedding.comp σ.symm.toRingHom)).embedding.comp σ.toRingHom)) x = w x
    rw [InfinitePlace.apply, RingHom.comp_apply, InfinitePlace.norm_embedding_eq,
      InfinitePlace.apply, RingHom.comp_apply]
    have hx : σ.symm.toRingHom (σ.toRingHom x) = x := σ.symm_apply_apply x
    rw [hx, InfinitePlace.norm_embedding_eq]

lemma sigmaInfinitePlace_apply (σ : K ≃ₐ[ℚ] K) (w : InfinitePlace K) (x : K) :
    sigmaInfinitePlace σ w x = w (σ x) := by
  change (InfinitePlace.mk (w.embedding.comp σ.toRingHom)) x = w (σ x)
  rw [InfinitePlace.apply, RingHom.comp_apply]
  exact InfinitePlace.norm_embedding_eq w (σ x)

lemma sigmaInfinitePlace_mult (σ : K ≃ₐ[ℚ] K) (w : InfinitePlace K) :
    (sigmaInfinitePlace σ w).mult = w.mult := by
  have hreal : InfinitePlace.IsReal (sigmaInfinitePlace σ w) ↔ InfinitePlace.IsReal w := by
    change InfinitePlace.IsReal (InfinitePlace.mk (w.embedding.comp σ.toRingHom)) ↔ InfinitePlace.IsReal w
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff, InfinitePlace.isReal_iff,
      ComplexEmbedding.isReal_iff]
    constructor
    · intro h
      ext x
      have := RingHom.congr_fun h (σ.symm x)
      simpa using this
    · intro h
      ext x
      exact RingHom.congr_fun h (σ x)
  unfold InfinitePlace.mult
  simp [hreal]

lemma logHeight₁_map_algEquiv (σ : K ≃ₐ[ℚ] K) (x : K) :
    Height.logHeight₁ (σ x) = Height.logHeight₁ x := by
  rw [Height.logHeight₁_eq_log_mulHeight₁, Height.logHeight₁_eq_log_mulHeight₁]
  congr 1
  rw [NumberField.mulHeight₁_eq, NumberField.mulHeight₁_eq]
  congr 1
  · exact Fintype.prod_equiv (sigmaInfinitePlace σ) _ _ (fun w => by
      rw [sigmaInfinitePlace_apply, sigmaInfinitePlace_mult])
  · conv_rhs => rw [← finprod_comp_equiv (sigmaFinitePlace σ)]
    congr 1
    ext v
    rw [sigmaFinitePlace_apply]

/-! ## Product formula and height arithmetic via `NegativePlace.total` -/

lemma sum_localLog_eq_zero (T : Finset (FinitePlace K)) {x : K}
    (hx : x ≠ 0) (hT : ∀ v : FinitePlace K, v ∉ T → v x = 1) :
    ∑ i : InfinitePlace K ⊕ ↥T, NegativePlace.localLog T x i = 0 := by
  have h1 : Height.logHeight₁ x = ∑ i, max 0 (NegativePlace.localLog T x i) :=
    NegativePlace.total T x hT
  have h2 : Height.logHeight₁ x = ∑ i, max 0 (-NegativePlace.localLog T x i) := by
    rw [← Height.logHeight₁_inv, NegativePlace.total T x⁻¹ (fun v hv => by simp [hT v hv])]
    apply Finset.sum_congr rfl
    rintro (w | v) _ <;> simp [NegativePlace.localLog, Real.log_inv]
  have hsub : ∑ i : InfinitePlace K ⊕ ↥T, NegativePlace.localLog T x i =
      (∑ i, max 0 (NegativePlace.localLog T x i)) -
      (∑ i, max 0 (-NegativePlace.localLog T x i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases le_total 0 (NegativePlace.localLog T x i) with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_left h, max_eq_right (neg_nonneg.mpr h), zero_sub, neg_neg]
  rw [hsub, ← h1, ← h2, sub_self]

lemma logHeight₁_nonneg' (z : K) : 0 ≤ Height.logHeight₁ z := by
  rw [Height.logHeight₁_eq_log_mulHeight₁]
  exact Real.log_nonneg (Height.one_le_mulHeight₁ z)

lemma logHeight₁_mul_le (x y : K) :
    Height.logHeight₁ (x * y) ≤ Height.logHeight₁ x + Height.logHeight₁ y := by
  by_cases hx : x = 0
  · subst hx; simp [logHeight₁_nonneg']
  by_cases hy : y = 0
  · subst hy; simp [logHeight₁_nonneg']
  let Tx := (FinitePlace.hasFiniteMulSupport hx).toFinset
  let Ty := (FinitePlace.hasFiniteMulSupport hy).toFinset
  let T := Tx ∪ Ty
  have hTx : ∀ v, v ∉ T → v x = 1 := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_left _ ((FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr h))
  have hTy : ∀ v, v ∉ T → v y = 1 := fun v hv => by
    by_contra h
    exact hv (Finset.mem_union_right _ ((FinitePlace.hasFiniteMulSupport hy).mem_toFinset.mpr h))
  have hTxy : ∀ v, v ∉ T → v (x * y) = 1 := fun v hv => by
    rw [map_mul, hTx v hv, hTy v hv, mul_one]
  rw [NegativePlace.total T (x * y) hTxy, NegativePlace.total T x hTx, NegativePlace.total T y hTy,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  rintro (w | v) _
  · simp only [NegativePlace.localLog, Sum.elim_inl, map_mul]
    rw [Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' (InfinitePlace.pos_iff.mpr hy).ne', mul_add]
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right (0 : ℝ) ((w.mult : ℝ) * Real.log (w x)),
        le_max_right (0 : ℝ) ((w.mult : ℝ) * Real.log (w y))])
  · simp only [NegativePlace.localLog, Sum.elim_inr, map_mul]
    rw [Real.log_mul (FinitePlace.pos_iff.mpr hx).ne' (FinitePlace.pos_iff.mpr hy).ne']
    exact max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith [le_max_right (0 : ℝ) (Real.log (v.val x)),
        le_max_right (0 : ℝ) (Real.log (v.val y))])

lemma logHeight₁_sq (x : K) : Height.logHeight₁ (x ^ 2) = 2 * Height.logHeight₁ x := by
  by_cases hx : x = 0
  · subst hx; simp
  let T := (FinitePlace.hasFiniteMulSupport hx).toFinset
  have hT : ∀ v, v ∉ T → v x = 1 := fun v hv => by
    by_contra h
    exact hv ((FinitePlace.hasFiniteMulSupport hx).mem_toFinset.mpr h)
  have hT2 : ∀ v, v ∉ T → v (x ^ 2) = 1 := fun v hv => by rw [map_pow, hT v hv, one_pow]
  rw [NegativePlace.total T (x ^ 2) hT2, NegativePlace.total T x hT, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro (w | v) _
  · simp only [NegativePlace.localLog, Sum.elim_inl, map_pow, Real.log_pow, Nat.cast_ofNat]
    rw [show (w.mult : ℝ) * (2 * Real.log (w x)) = 2 * ((w.mult : ℝ) * Real.log (w x)) by ring]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]
  · simp only [NegativePlace.localLog, Sum.elim_inr, map_pow, Real.log_pow, Nat.cast_ofNat]
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), mul_zero]

lemma logHeight₁_div_sigma (σ : K ≃ₐ[ℚ] K) (x : K) :
    Height.logHeight₁ (x / σ x) ≤ 2 * Height.logHeight₁ x := by
  rw [div_eq_mul_inv]
  calc Height.logHeight₁ (x * (σ x)⁻¹)
    _ ≤ Height.logHeight₁ x + Height.logHeight₁ (σ x)⁻¹ := logHeight₁_mul_le x _
    _ = Height.logHeight₁ x + Height.logHeight₁ (σ x) := by rw [Height.logHeight₁_inv]
    _ = 2 * Height.logHeight₁ x := by rw [logHeight₁_map_algEquiv, two_mul]

lemma logHeight₁_le_of_localBounds (T : Finset (FinitePlace K)) {x : K}
    (hT : ∀ v : FinitePlace K, v ∉ T → v x = 1) {M_inf M_fin : ℝ}
    (hinf : ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w x)| ≤ M_inf)
    (hfin : ∑ v ∈ T, |Real.log (v x)| ≤ M_fin) :
    Height.logHeight₁ x ≤ M_inf + M_fin := by
  rw [NegativePlace.total T x hT, Fintype.sum_sum_type]
  have hA : ∑ w : InfinitePlace K, max 0 ((w.mult : ℝ) * Real.log (w x)) ≤ M_inf :=
    (Finset.sum_le_sum fun w _ => max_le (abs_nonneg _) (le_abs_self _)).trans hinf
  have hB : ∑ v : ↥T, max 0 (Real.log (v.val x)) ≤ M_fin := by
    rw [Finset.sum_coe_sort T (fun v => max 0 (Real.log (v x)))]
    exact (Finset.sum_le_sum fun v _ => max_le (abs_nonneg _) (le_abs_self _)).trans hfin
  change (∑ w : InfinitePlace K, max 0 ((w.mult : ℝ) * Real.log (w x))) +
    (∑ v : ↥T, max 0 (Real.log (v.val x))) ≤ M_inf + M_fin
  linarith

/-! ## Valuation characterization of `Osub a s` and Laurent dominance -/

lemma val_le_one_of_mem_Osub {a : K} {s : B} {x : K} (hx : x ∈ Osub a s)
    (v : FinitePlace K) (hv : ∀ u ∈ s, v (val a u) ≤ 1) : v x ≤ 1 := by
  rw [finitePlace_le_one_iff]
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · rw [Finset.mem_coe, List.mem_toFinset, List.mem_map] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      exact (finitePlace_le_one_iff v _).mp (hv u hu)
    · exact (finitePlace_le_one_iff v y).mp ((ClearByPowers.integral_iff y).mp hy v)
  | algebraMap r =>
    exact (finitePlace_le_one_iff v _).mp ((ClearByPowers.integral_iff _).mp (isIntegral_intCast r) v)
  | add y z _ _ hy hz =>
    exact (v.maximalIdeal.valuation K).map_add_le_max' y z |>.trans (max_le hy hz)
  | mul y z _ _ hy hz =>
    rw [map_mul]
    exact mul_le_one' hy hz

lemma mem_Osub_of_val_le_one {a : K} {s : B} {x : K}
    (h : ∀ v : FinitePlace K, (∀ u ∈ s, v (val a u) ≤ 1) → v x ≤ 1) :
    x ∈ Osub a s := by
  apply AffineParameter.localOk (s.map (val a)).toFinset x
  intro p hp
  have hv := h (FinitePlace.mk p) (fun u hu => by
    rw [finitePlace_le_one_iff, FinitePlace.maximalIdeal_mk]
    exact hp (val a u) (List.mem_toFinset.mpr (List.mem_map_of_mem hu)))
  rwa [finitePlace_le_one_iff, FinitePlace.maximalIdeal_mk] at hv

/-- Laurent valuation dominance: if `p` has a positive-exponent nonzero term and `d` clears
all nonzero coefficients and their inverses, then `v (evL a (x, x⁻¹) p) ≤ 1` implies
`v (d^2 * x) ≤ 1`. -/
lemma laurent_dominance_pos {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    {p : P} {d : ℕ} (hd : 0 < d)
    (hclear : ∀ t ∈ groupLaurent l p,
      IsIntegral ℤ ((d : K) * val a t.2) ∧ IsIntegral ℤ ((d : K) * (val a t.2)⁻¹))
    (hpos : ∃ t ∈ groupLaurent l p, 0 < t.1)
    {x : K} (hx : x ≠ 0) (v : FinitePlace K) (hv : v (evL a (x, x⁻¹) p) ≤ 1) :
    v ((d : K) ^ 2 * x) ≤ 1 := by
  let w := v.maximalIdeal.valuation K
  rw [finitePlace_le_one_iff] at hv ⊢
  rw [evL_eq_sum_groupLaurent hmin p hx] at hv
  by_contra hbad
  push_neg at hbad
  change 1 < w ((d : K) ^ 2 * x) at hbad
  rw [map_mul, map_pow] at hbad
  have wd : w (d : K) ≤ 1 :=
    (finitePlace_le_one_iff v _).mp ((ClearByPowers.integral_iff _).mp (isIntegral_natCast d) v)
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have pd : 0 < w (d : K) := zero_lt_iff.mpr (by simp [w, hd0])
  have big : 1 < w x := by
    have hwd2 : w (d : K) ^ 2 ≤ 1 := pow_le_one' wd 2
    have := mul_le_mul' hwd2 (le_refl (w x))
    rw [one_mul] at this
    exact hbad.trans_le this
  -- Convert `groupLaurent l p` to a Finset over `expList (maxExp p)`
  let L := groupLaurent l p
  have hnd : (L.map Prod.fst).Nodup := by
    have aux (E : List ℤ) (hE : E.Nodup) :
        ((E.foldr (fun k r => if isZeroA l (coeffZ p k) then r else (k, coeffZ p k) :: r) []).map
          Prod.fst).Nodup := by
      induction E with
      | nil => simp
      | cons k E ih =>
        rw [List.nodup_cons] at hE
        simp only [List.foldr_cons]
        split_ifs
        · exact ih hE.2
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => hE.1 ?_, ih hE.2⟩
          rw [List.mem_map] at hmem
          obtain ⟨⟨k', c'⟩, hc', hk'⟩ := hmem
          dsimp only at hk'
          subst hk'
          have : ∀ M : List ℤ, (k', c') ∈ M.foldr
              (fun k'' r => if isZeroA l (coeffZ p k'') then r else (k'', coeffZ p k'') :: r) [] →
              k' ∈ M := by
            intro M
            induction M with
            | nil => simp
            | cons u M ihM =>
              simp only [List.foldr_cons]
              split_ifs
              · intro hm; exact List.mem_cons_of_mem _ (ihM hm)
              · intro hm
                rcases List.mem_cons.mp hm with heq | hm
                · obtain ⟨rfl, _⟩ := Prod.mk.inj heq; exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (ihM hm)
          exact this E hc'
    exact aux (expList (maxExp p)) (expList_nodup _)
  let S : Finset ℤ := (L.map Prod.fst).toFinset
  have hsum : (L.map (fun t => val a t.2 * x ^ t.1)).sum =
      ∑ k ∈ S, val a (coeffZ p k) * x ^ k := by
    have hLnd : L.Nodup := List.Nodup.of_map Prod.fst hnd
    have hmem : ∀ t ∈ L, t.2 = coeffZ p t.1 := fun t ht => (groupLaurent_mem hmin p t.1 t.2 ht).1
    have hcongr : L.map (fun t => val a t.2 * x ^ t.1) =
        (L.map Prod.fst).map (fun k => val a (coeffZ p k) * x ^ k) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      simp [hmem t ht]
    rw [hcongr, ← List.sum_toFinset _ hnd]
  rw [hsum] at hv
  obtain ⟨t0, ht0, ht0pos⟩ := hpos
  have hSnon : S.Nonempty := ⟨t0.1, List.mem_toFinset.mpr (List.mem_map_of_mem ht0)⟩
  let j := S.max' hSnon
  have hjS : j ∈ S := Finset.max'_mem S hSnon
  have hjpos : 1 ≤ j := by
    have hle : t0.1 ≤ j := Finset.le_max' S t0.1 (List.mem_toFinset.mpr (List.mem_map_of_mem ht0))
    omega
  have hjL : (j, coeffZ p j) ∈ L := by
    have hm := List.mem_toFinset.mp hjS
    rw [List.mem_map] at hm
    obtain ⟨⟨k, c⟩, hkc, hk⟩ := hm
    dsimp only at hk
    rw [← hk]
    rwa [← (groupLaurent_mem hmin p k c hkc).1]
  have hj0 : val a (coeffZ p j) ≠ 0 := (groupLaurent_mem hmin p j _ hjL).2.1
  have lo : w (d : K) ≤ w (val a (coeffZ p j)) := by
    have h := (finitePlace_le_one_iff v _).mp ((ClearByPowers.integral_iff _).mp (hclear _ hjL).2 v)
    change w ((d : K) * (val a (coeffZ p j))⁻¹) ≤ 1 at h
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      div_le_iff₀ (zero_lt_iff.mpr (by simp [w, hj0])), one_mul] at h
    exact h
  have hxj : w x ≤ w x ^ j := by
    conv_lhs => rw [← zpow_one (w x)]
    exact zpow_le_zpow_right₀ big.le hjpos
  have large : 1 < w (val a (coeffZ p j) * x ^ j) := by
    rw [map_mul, map_zpow₀]
    apply hbad.trans_le
    have c : w (d : K) ^ 2 ≤ w (val a (coeffZ p j)) := by
      rw [sq]
      exact (mul_le_of_le_one_right' wd).trans lo
    exact mul_le_mul' c hxj
  apply large.not_ge
  rw [w.map_sum_eq_of_lt hjS] at hv
  · exact hv
  intro k hk
  obtain ⟨hkS, hkj⟩ := Finset.mem_sdiff.mp hk
  have hkL : (k, coeffZ p k) ∈ L := by
    have hm := List.mem_toFinset.mp hkS
    rw [List.mem_map] at hm
    obtain ⟨⟨k', c'⟩, hkc', rfl⟩ := hm
    rwa [← (groupLaurent_mem hmin p k' c' hkc').1]
  have kle : k + 1 ≤ j := by
    have hle := Finset.le_max' S k hkS
    have hne : k ≠ j := by simpa using hkj
    omega
  have u : w ((d : K) * val a (coeffZ p k)) ≤ 1 :=
    (finitePlace_le_one_iff v _).mp ((ClearByPowers.integral_iff _).mp (hclear _ hkL).1 v)
  rw [map_mul] at u
  have lt : w (val a (coeffZ p k)) < w (val a (coeffZ p j)) * w x := by
    apply (mul_lt_mul_iff_right₀ pd).mp
    apply (u.trans_lt hbad).trans_le
    rw [sq, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl lo) le_rfl
  rw [map_mul, map_zpow₀, map_mul, map_zpow₀]
  have hwx_pos : 0 < w x := zero_lt_one.trans big
  have hpow_pos : 0 < w x ^ k := zpow_pos hwx_pos k
  apply (mul_lt_mul_of_pos_right lt hpow_pos).trans_le
  rw [mul_assoc, ← zpow_one_add₀ hwx_pos.ne', add_comm 1 k]
  exact mul_le_mul' le_rfl (zpow_le_zpow_right₀ big.le kle)

lemma laurent_dominance_neg {a : K} {l : A} (hmin : minpoly ℚ a = pol l)
    {p : P} {d : ℕ} (hd : 0 < d)
    (hclear : ∀ t ∈ groupLaurent l p,
      IsIntegral ℤ ((d : K) * val a t.2) ∧ IsIntegral ℤ ((d : K) * (val a t.2)⁻¹))
    (hneg : ∃ t ∈ groupLaurent l p, t.1 < 0)
    {x : K} (hx : x ≠ 0) (v : FinitePlace K) (hv : v (evL a (x, x⁻¹) p) ≤ 1) :
    v ((d : K) ^ 2 * x⁻¹) ≤ 1 := by
  have hswap_clear : ∀ t ∈ groupLaurent l (swapP p),
      IsIntegral ℤ ((d : K) * val a t.2) ∧ IsIntegral ℤ ((d : K) * (val a t.2)⁻¹) := by
    rintro ⟨k, c⟩ ht
    obtain ⟨rfl, hnz, hkE⟩ := groupLaurent_mem hmin (swapP p) k c ht
    have hmem : (-k, coeffZ p (-k)) ∈ groupLaurent l p := by
      rw [mem_groupLaurent_iff hmin]
      · rwa [← coeffZ_swapP]
      · rw [maxExp_swapP] at hkE
        unfold expList at hkE ⊢
        rw [List.mem_map] at hkE ⊢
        obtain ⟨i, hi, hik⟩ := hkE
        rw [List.mem_range] at hi
        exact ⟨2 * maxExp p - i, List.mem_range.mpr (by omega), by omega⟩
    simpa [coeffZ_swapP] using hclear (-k, coeffZ p (-k)) hmem
  have hswap_pos : ∃ t ∈ groupLaurent l (swapP p), 0 < t.1 := by
    obtain ⟨⟨k, c⟩, hkc, hkneg⟩ := hneg
    obtain ⟨rfl, hnz, hkE⟩ := groupLaurent_mem hmin p k c hkc
    refine ⟨(-k, coeffZ (swapP p) (-k)), ?_, by omega⟩
    rw [mem_groupLaurent_iff hmin]
    · rwa [coeffZ_swapP, neg_neg]
    · rw [maxExp_swapP]
      unfold expList at hkE ⊢
      rw [List.mem_map] at hkE ⊢
      obtain ⟨i, hi, hik⟩ := hkE
      rw [List.mem_range] at hi
      exact ⟨2 * maxExp p - i, List.mem_range.mpr (by omega), by omega⟩
  have hv' : v (evL a (x⁻¹, (x⁻¹)⁻¹) (swapP p)) ≤ 1 := by
    rwa [inv_inv, evL_swapP]
  exact laurent_dominance_pos hmin hd hswap_clear hswap_pos (inv_ne_zero hx) v hv'

/-! ## Principal ideal generators `π_v` and bounded-height unit basis -/

/-- For every finite place `v`, `v.maximalIdeal ^ h` (`h = classNumber K`) is principal,
giving `π_v ∈ 𝓞 K \ {0}` with `valExp v π_v = -h` and `valExp w π_v = 0` for `w ≠ v`. -/
lemma exists_prime_power_gen (v : FinitePlace K) :
    ∃ π : K, π ≠ 0 ∧ IsIntegral ℤ π ∧
      valExp v π = -(NumberField.classNumber K : ℤ) ∧
      ∀ w : FinitePlace K, w ≠ v → w π = 1 := by
  let h := NumberField.classNumber K
  let I : (Ideal (𝓞 K))⁰ := ⟨v.maximalIdeal.asIdeal,
    mem_nonZeroDivisors_of_ne_zero v.maximalIdeal.ne_bot⟩
  have hpow : (ClassGroup.mk0 I) ^ h = 1 := pow_card_eq_one
  rw [← map_pow] at hpow
  have hprin : Submodule.IsPrincipal ((I ^ h : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) :=
    (ClassGroup.mk0_eq_one_iff (I ^ h).2).mp hpow
  obtain ⟨πO, hspan⟩ := hprin
  have hspan' : v.maximalIdeal.asIdeal ^ h = Ideal.span {πO} := by
    simpa [I, Submodule.span_singleton_eq_span_singleton] using hspan
  have hπO_ne : πO ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_zero] at hspan'
    have hbot : v.maximalIdeal.asIdeal ^ h ≠ ⊥ := pow_ne_zero h v.maximalIdeal.ne_bot
    exact hbot hspan'
  have hπ_ne : (πO : K) ≠ 0 := fun h0 => hπO_ne (Subtype.ext h0)
  have hother : ∀ w : FinitePlace K, w ≠ v → w (πO : K) = 1 := by
    intro w hw
    rw [← FinitePlace.norm_embedding_eq w]
    apply (FinitePlace.norm_eq_one_iff_notMem K w.maximalIdeal πO).mpr
    intro hmem
    have hle : v.maximalIdeal.asIdeal ^ h ≤ w.maximalIdeal.asIdeal := by
      rw [hspan', Ideal.span_singleton_le_iff_mem]
      exact hmem
    have hle' : v.maximalIdeal.asIdeal ≤ w.maximalIdeal.asIdeal :=
      w.maximalIdeal.isPrime.le_of_pow_le hle
    have heq := (IsDedekindDomain.HeightOneSpectrum.isMaximal v.maximalIdeal).eq_of_le
      w.maximalIdeal.isPrime.ne_top hle'
    exact hw (FinitePlace.maximalIdeal_injective
      (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective heq)).symm
  -- Compute `valExp v πO` via product formula + `InfinitePlace.prod_eq_abs_norm`
  have hsum0 := sum_localLog_eq_zero {v} hπ_ne (fun w hw => hother w (by simpa using hw))
  rw [Fintype.sum_sum_type] at hsum0
  have hfin_sum : ∑ w : ↥({v} : Finset (FinitePlace K)), NegativePlace.localLog {v} (πO : K) (Sum.inr w) =
      Real.log (v (πO : K)) := by
    simp [NegativePlace.localLog]
  rw [hfin_sum] at hsum0
  have hinf_sum : ∑ w : InfinitePlace K, NegativePlace.localLog {v} (πO : K) (Sum.inl w) =
      Real.log (∏ w : InfinitePlace K, (w (πO : K)) ^ w.mult) := by
    rw [Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.mpr hπ_ne).ne')]
    apply Finset.sum_congr rfl
    intro w _
    simp [NegativePlace.localLog, Real.log_pow]
  rw [hinf_sum, InfinitePlace.prod_eq_abs_norm] at hsum0
  have hnorm : |(Algebra.norm ℚ (πO : K) : ℝ)| =
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ^ h := by
    have h1 : Ideal.absNorm (Ideal.span {πO}) = (Ideal.absNorm v.maximalIdeal.asIdeal) ^ h := by
      rw [← hspan', map_pow]
    have h2 : (Ideal.absNorm (Ideal.span {πO}) : ℝ) = |(Algebra.norm ℚ (πO : K) : ℝ)| := by
      rw [Ideal.absNorm_span_singleton]
      have hn : ((Algebra.norm ℤ πO : ℤ) : ℚ) = Algebra.norm ℚ (πO : K) :=
        Algebra.coe_norm_int πO
      have hnR : ((Algebra.norm ℤ πO : ℤ) : ℝ) = (Algebra.norm ℚ (πO : K) : ℝ) := by
        exact_mod_cast hn
      rw [← hnR, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← h2, h1, Nat.cast_pow]
  rw [Rat.cast_abs, hnorm, Real.log_pow, log_finitePlace v hπ_ne] at hsum0
  have hlog_pos : 0 < Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
    Real.log_pos (absNorm_gt_one v)
  have hexp_real : (valExp v (πO : K) : ℝ) = -(h : ℝ) := by
    nlinarith
  have hexp : valExp v (πO : K) = -(h : ℤ) := by
    exact_mod_cast hexp_real
  exact ⟨(πO : K), hπ_ne, πO.2, hexp, hother⟩

/-- Bounded-height maximal-rank family of ordinary units from `UnitClassRegulatorMajorantAux`. -/
lemma exists_bounded_unit_family {a : K} {l : A} (hv : AffineParameter.valid a l) :
    let R := UnitClassRegulatorMajorantAux.majorant l
    NumberField.classNumber K ≤ R ∧
    Module.finrank ℚ K ≤ l.length ∧
    ∃ u : Fin (rank K) → (𝓞 K)ˣ,
      IsMaxRank u ∧
      ∀ (i : Fin (rank K)) (w : {w : InfinitePlace K // w ≠ w₀}),
        |logEmbedding K (Additive.ofMul (u i)) w| ≤ (R : ℝ) := by
  intro R
  set n := Module.finrank ℚ K
  set D := UnitClassRegulatorMajorantAux.discrBound l
  set B := 2 ^ n * (D + 1)
  set Bl := 2 ^ l.length * (D + 1)
  have hD : |(NumberField.discr K : ℝ)| ≤ (D : ℝ) :=
    UnitClassRegulatorMajorantAux.abs_discr_le_discrBound hv.1 hv.2
  obtain ⟨hB_pos, hcl, hmink⟩ :=
    UnitClassRegulatorMajorantAux.class_and_minkowski_of_discr_le (K := K) hD
  have hn_le : n ≤ l.length := by
    let pba := (Algebra.adjoin.powerBasis (IsIntegral.of_finite ℚ a)).map
      ((Subalgebra.equivOfEq _ _ hv.2).trans Subalgebra.topEquiv)
    change Module.finrank ℚ K ≤ l.length
    rw [pba.finrank]
    simp [pba, Algebra.adjoin.powerBasis,
      show minpoly ℚ a = UnitClassRegulatorMajorantAux.polOf l from hv.1,
      UnitClassRegulatorMajorantAux.natDegree_polOf_le]
  have hB_le : B ≤ Bl := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hn_le)
  have hN_le : UnitClassRegulatorMajorantAux.countBound n B ≤
      UnitClassRegulatorMajorantAux.countBound l.length Bl := by
    unfold UnitClassRegulatorMajorantAux.countBound
    apply Nat.pow_le_pow_right two_pos
    calc B.factorial ^ n
      _ ≤ Bl.factorial ^ n := Nat.pow_le_pow_left (Nat.factorial_le hB_le) _
      _ ≤ Bl.factorial ^ l.length := Nat.pow_le_pow_right (Nat.factorial_pos _) hn_le
  have hseq_le : ∀ k, UnitClassRegulatorMajorantAux.seqBound n B k ≤
      UnitClassRegulatorMajorantAux.seqBound l.length Bl k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change B * (2 * UnitClassRegulatorMajorantAux.seqBound n B k ^ n) ^ n ≤
        Bl * (2 * UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length) ^ l.length
      have h1 : UnitClassRegulatorMajorantAux.seqBound n B k ^ n ≤
          UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length :=
        (Nat.pow_le_pow_left ih _).trans
          (Nat.pow_le_pow_right (UnitClassRegulatorMajorantAux.seqBound_pos _ _ (by positivity) _) hn_le)
      have h2 : (2 * UnitClassRegulatorMajorantAux.seqBound n B k ^ n) ^ n ≤
          (2 * UnitClassRegulatorMajorantAux.seqBound l.length Bl k ^ l.length) ^ l.length :=
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h1) _).trans
          (Nat.pow_le_pow_right (Nat.mul_pos two_pos
            (pow_pos (UnitClassRegulatorMajorantAux.seqBound_pos _ _ (by positivity) _) _)) hn_le)
      exact Nat.mul_le_mul hB_le h2
  have hBl_pos : 0 < Bl := Nat.mul_pos (pow_pos two_pos _) (Nat.succ_pos _)
  have hln1 : 1 ≤ l.length := (Nat.succ_le_of_lt (Module.finrank_pos (R := ℚ) (M := K))).trans hn_le
  set Ml := 2 * (l.length + 1) * UnitClassRegulatorMajorantAux.seqBound l.length Bl
      (UnitClassRegulatorMajorantAux.countBound l.length Bl)
  set Nl := UnitClassRegulatorMajorantAux.countBound l.length Bl
  have hM_le : 2 * (n + 1) * UnitClassRegulatorMajorantAux.seqBound n B
      (UnitClassRegulatorMajorantAux.countBound n B) ≤ Ml := by
    have hs := (hseq_le _).trans
      (UnitClassRegulatorMajorantAux.seqBound_mono l.length Bl hBl_pos hln1 hN_le)
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.succ_le_succ hn_le)) hs
  have hMl_pos : 1 ≤ Ml := by
    have hs := UnitClassRegulatorMajorantAux.seqBound_pos l.length Bl hBl_pos Nl
    change 1 ≤ 2 * (l.length + 1) * _
    nlinarith
  have hNl_pos : 1 ≤ Nl := Nat.one_le_pow _ _ two_pos
  have hR_eq : R = Nl * (l.length.factorial * Ml ^ l.length) := rfl
  have hfac_pos : 1 ≤ l.length.factorial := Nat.factorial_pos _
  have hcl_R : NumberField.classNumber K ≤ R := by
    rw [hR_eq]
    have h2 : 1 ≤ l.length.factorial * Ml ^ l.length :=
      Nat.mul_pos hfac_pos (pow_pos hMl_pos _)
    exact (hcl.trans hN_le).trans (Nat.le_mul_of_pos_right _ h2)
  have hMl_R : Ml ≤ R := by
    rw [hR_eq]
    have h1 : Ml ≤ Ml ^ l.length := Nat.le_self_pow (by omega) Ml
    have h2 : Ml ^ l.length ≤ l.length.factorial * Ml ^ l.length :=
      Nat.le_mul_of_pos_left _ hfac_pos
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ hNl_pos)
  refine ⟨hcl_R, hn_le, ?_⟩
  let v : {w : InfinitePlace K // w ≠ w₀} → (𝓞 K)ˣ :=
    fun w => (UnitClassRegulatorMajorantAux.exists_bounded_unit w.val hB_pos hmink).choose
  have hv_neg : ∀ (w₁ : {w : InfinitePlace K // w ≠ w₀}) (w : InfinitePlace K),
      w ≠ w₁.val → Real.log (w (v w₁ : K)) < 0 :=
    fun w₁ => (UnitClassRegulatorMajorantAux.exists_bounded_unit w₁.val hB_pos hmink).choose_spec.1
  have hv_bd : ∀ (w₁ w : {w : InfinitePlace K // w ≠ w₀}),
      |logEmbedding K (Additive.ofMul (v w₁)) w| ≤
        ((2 * (n + 1) * UnitClassRegulatorMajorantAux.seqBound n B
          (UnitClassRegulatorMajorantAux.countBound n B) : ℕ) : ℝ) :=
    fun w₁ w => (UnitClassRegulatorMajorantAux.exists_bounded_unit w₁.val hB_pos hmink).choose_spec.2 w
  let u : Fin (rank K) → (𝓞 K)ˣ := fun i => v (equivFinRank K i)
  have hu_max : IsMaxRank u := by
    apply regOfFamily_ne_zero_iff.mp
    rw [regOfFamily_eq_det']
    apply abs_ne_zero.mpr
    have heq : (Matrix.of fun i => logEmbedding K (Additive.ofMul (u ((equivFinRank K).symm i)))) =
        (Matrix.of fun i j => logEmbedding K (Additive.ofMul (v i)) j) := by
      ext i j; simp [u]
    rw [heq, ← Matrix.det_transpose]
    refine det_ne_zero_of_sum_col_lt_diag (fun w => ?_)
    simp_rw [Matrix.transpose_apply, Matrix.of_apply, Real.norm_eq_abs]
    rw [← sub_pos, Finset.sum_congr rfl (fun x hx => abs_of_neg ?_), Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_erase_eq_sub (Finset.mem_univ _), ← add_comm_sub]
    · refine add_pos_of_nonneg_of_pos ?_ ?_
      · rw [sub_nonneg]; exact le_abs_self _
      · rw [sum_logEmbedding_component (v w)]
        refine mul_pos_of_neg_of_neg ?_ (hv_neg w w₀ w.prop.symm)
        rw [InfinitePlace.mult]; split_ifs <;> norm_num
    · refine mul_neg_of_pos_of_neg ?_
        (hv_neg w x.val (Subtype.ext_iff.not.mp (Finset.ne_of_mem_erase hx)))
      rw [InfinitePlace.mult]; split_ifs <;> norm_num
  refine ⟨u, hu_max, fun i w => (hv_bd (equivFinRank K i) w).trans ?_⟩
  exact_mod_cast hM_le.trans hMl_R

/-- Infinite-place reduction: given a maximal-rank unit family `u` bounded by `R`,
any `x ∈ K^\times` can be multiplied by `∏ (u i)^{a_i}` so every infinite place `w ≠ w₀`
has `|w.mult * log (w x')| ≤ rank K * R`. -/
lemma reduce_infinite_places (u : Fin (rank K) → (𝓞 K)ˣ) (hu : IsMaxRank u)
    {R : ℝ} (hR : 0 ≤ R)
    (hbd : ∀ (i : Fin (rank K)) (w : {w : InfinitePlace K // w ≠ w₀}),
      |logEmbedding K (Additive.ofMul (u i)) w| ≤ R)
    {x : K} (hx : x ≠ 0) :
    ∃ a : Fin (rank K) → ℤ,
      let y := x * ∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (a i)
      ∀ w : {w : InfinitePlace K // w ≠ w₀},
        |(w.val.mult : ℝ) * Real.log (w.val y)| ≤ (rank K : ℝ) * R := by
  let E := {w : InfinitePlace K // w ≠ w₀} → ℝ
  let b : Fin (rank K) → E := fun i w => logEmbedding K (Additive.ofMul (u i)) w
  have hdet : (Matrix.of fun i => b ((equivFinRank K).symm i)).det ≠ 0 := by
    have hne := regOfFamily_ne_zero_iff.mpr hu
    rw [regOfFamily_eq_det'] at hne
    exact abs_ne_zero.mp hne
  have hli : LinearIndependent ℝ b := by
    have hli' : LinearIndependent ℝ (fun j : {w : InfinitePlace K // w ≠ w₀} =>
        b ((equivFinRank K).symm j)) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hdet
    exact (linearIndependent_equiv (equivFinRank K).symm).mp hli'
  have hcard : Module.finrank ℝ E = Fintype.card (Fin (rank K)) := by
    rw [Module.finrank_pi_fintype, Fintype.card_fin]
    have h1 := Fintype.card_congr (equivFinRank K)
    simpa [Fintype.card_fin] using h1.symm
  by_cases hrank : rank K = 0
  · refine ⟨fun _ => 0, ?_⟩
    intro y w
    exfalso
    have h0 : Fintype.card {w : InfinitePlace K // w ≠ w₀} = 0 := by
      rw [← Fintype.card_congr (equivFinRank K), Fintype.card_fin, hrank]
    exact (Fintype.card_pos_iff.mpr ⟨w⟩).ne' h0
  haveI : Nonempty (Fin (rank K)) := ⟨⟨0, Nat.pos_of_ne_zero hrank⟩⟩
  let bas : Module.Basis (Fin (rank K)) ℝ E := basisOfLinearIndependentOfCardEqFinrank hli hcard.symm
  let target : E := fun w => (w.val.mult : ℝ) * Real.log (w.val x)
  let α : Fin (rank K) → ℝ := fun i => bas.repr target i
  refine ⟨fun i => -⌊α i⌋, ?_⟩
  intro y w
  have hsum_target : target w = ∑ i : Fin (rank K), α i * b i w := by
    have hrep := bas.sum_repr target
    have hw := congrFun hrep w
    rw [← hw]
    rw [Finset.sum_apply w]
    apply Finset.sum_congr rfl
    intro i _
    simp only [α, bas, coe_basisOfLinearIndependentOfCardEqFinrank]; rfl
  have hlog_y : (w.val.mult : ℝ) * Real.log (w.val y) =
      target w + ∑ i : Fin (rank K), (-(⌊α i⌋ : ℝ)) * b i w := by
    have hprod_pos : 0 < w.val (∏ i : Fin (rank K), ((u i : 𝓞 K) : K) ^ (-⌊α i⌋)) := by
      apply InfinitePlace.pos_iff.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      exact zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0))
    change (w.val.mult : ℝ) * Real.log (w.val (x * ∏ i, ((u i : 𝓞 K) : K) ^ (-⌊α i⌋))) = _
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hx).ne' hprod_pos.ne', mul_add, map_prod]
    rw [Real.log_prod (f := fun i : Fin (rank K) => w.val (((u i : 𝓞 K) : K) ^ (-⌊α i⌋)))
      (fun i _ => (InfinitePlace.pos_iff.mpr
        (zpow_ne_zero _ (fun h0 => (u i).ne_zero (Subtype.ext h0)))).ne'), Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zpow₀, Real.log_zpow, Int.cast_neg]
    simp only [b, logEmbedding_component]
    ring
  rw [hlog_y, hsum_target, ← Finset.sum_add_distrib]
  have hrew : ∑ i : Fin (rank K), (α i * b i w + -(⌊α i⌋ : ℝ) * b i w) =
      ∑ i : Fin (rank K), (α i - ⌊α i⌋) * b i w := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hrew]
  calc |∑ i : Fin (rank K), (α i - ⌊α i⌋) * b i w|
    _ ≤ ∑ i : Fin (rank K), |(α i - ⌊α i⌋) * b i w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (rank K), R := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        have hfrac : |α i - ⌊α i⌋| ≤ 1 := by
          rw [abs_le]
          exact ⟨by linarith [Int.floor_le (α i)], by linarith [Int.lt_floor_add_one (α i)]⟩
        calc |α i - ⌊α i⌋| * |b i w| ≤ 1 * R :=
              mul_le_mul hfrac (hbd i w) (abs_nonneg _) zero_le_one
          _ = R := one_mul R
    _ = (rank K : ℝ) * R := by simp

lemma logHeight₁_of_reduced (T : Finset (FinitePlace K)) {x : K} (hx : x ≠ 0)
    (hT : ∀ v : FinitePlace K, v ∉ T → v x = 1)
    {M_inf M_fin : ℝ} (hMinf : 0 ≤ M_inf)
    (hinf : ∀ w : {w : InfinitePlace K // w ≠ w₀}, |(w.val.mult : ℝ) * Real.log (w.val x)| ≤ M_inf)
    (hfin : ∑ v ∈ T, |Real.log (v x)| ≤ M_fin) :
    Height.logHeight₁ x ≤ 2 * (rank K : ℝ) * M_inf + 2 * M_fin := by
  have hsum0 := sum_localLog_eq_zero T hx hT
  rw [Fintype.sum_sum_type] at hsum0
  have hcard_ne : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    simpa [Fintype.card_fin] using (Fintype.card_congr (equivFinRank K)).symm
  have hsum_erase : ∑ w ∈ Finset.univ.erase w₀, |(w.mult : ℝ) * Real.log (w x)| ≤
      (rank K : ℝ) * M_inf := by
    have heq : ∑ w ∈ Finset.univ.erase w₀, |(w.mult : ℝ) * Real.log (w x)| =
        ∑ w : {w : InfinitePlace K // w ≠ w₀}, |(w.val.mult : ℝ) * Real.log (w.val x)| := by
      refine Finset.sum_bij (fun w hw => ⟨w, (Finset.mem_erase.mp hw).1⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun w _ => ⟨w.val, Finset.mem_erase.mpr ⟨w.prop, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [heq]
    calc ∑ w : {w : InfinitePlace K // w ≠ w₀}, |(w.val.mult : ℝ) * Real.log (w.val x)|
      _ ≤ ∑ _w : {w : InfinitePlace K // w ≠ w₀}, M_inf := Finset.sum_le_sum fun w _ => hinf w
      _ = (rank K : ℝ) * M_inf := by simp [hcard_ne]
  have hw0 : |((w₀ (K := K)).mult : ℝ) * Real.log (w₀ x)| ≤ (rank K : ℝ) * M_inf + M_fin := by
    have hsplit : ∑ w : InfinitePlace K, NegativePlace.localLog T x (Sum.inl w) =
        ((w₀ (K := K)).mult : ℝ) * Real.log (w₀ x) +
        ∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w x) := by
      exact (Finset.add_sum_erase Finset.univ
        (fun w : InfinitePlace K => (w.mult : ℝ) * Real.log (w x)) (Finset.mem_univ w₀)).symm
    rw [hsplit] at hsum0
    have heq0 : ((w₀ (K := K)).mult : ℝ) * Real.log (w₀ x) =
        -(∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w x)) -
        ∑ v : ↥T, Real.log (v.val x) := by
      have : ∑ v : ↥T, NegativePlace.localLog T x (Sum.inr v) = ∑ v : ↥T, Real.log (v.val x) := rfl
      linarith
    rw [heq0]
    have hfin_eq : ∑ v : ↥T, |Real.log (v.val x)| = ∑ v ∈ T, |Real.log (v x)| :=
      Finset.sum_coe_sort T (fun v => |Real.log (v x)|)
    calc |-(∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w x)) -
          ∑ v : ↥T, Real.log (v.val x)|
      _ ≤ |-(∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w x))| +
          |∑ v : ↥T, Real.log (v.val x)| := abs_sub _ _
      _ = |∑ w ∈ Finset.univ.erase w₀, (w.mult : ℝ) * Real.log (w x)| +
          |∑ v : ↥T, Real.log (v.val x)| := by rw [abs_neg]
      _ ≤ (∑ w ∈ Finset.univ.erase w₀, |(w.mult : ℝ) * Real.log (w x)|) +
          (∑ v : ↥T, |Real.log (v.val x)|) := by
          linarith [Finset.abs_sum_le_sum_abs (fun w : InfinitePlace K => (w.mult : ℝ) * Real.log (w x)) (Finset.univ.erase w₀),
            Finset.abs_sum_le_sum_abs (fun v : ↥T => Real.log (v.val x)) Finset.univ]
      _ ≤ (rank K : ℝ) * M_inf + M_fin := by rw [hfin_eq]; linarith
  have hall_inf : ∑ w : InfinitePlace K, |(w.mult : ℝ) * Real.log (w x)| ≤
      2 * (rank K : ℝ) * M_inf + M_fin := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun w : InfinitePlace K => |(w.mult : ℝ) * Real.log (w x)|) (Finset.mem_univ w₀)]
    linarith
  have := logHeight₁_le_of_localBounds T hT hall_inf hfin
  linarith

/-! ## Explicit computable height bound `heightBound` and the two main structure theorems -/

/-- Explicit primitive-recursive height bound covering both `Gens_M` and `Reps`. -/
def heightBound (n R d_s d_F : ℕ) : ℕ :=
  let β := d_s * d_F + 1
  let logβ := n * β + 1
  let B0 := (2 * R + 4 * n * d_F + 2) * logβ + 2 * n * n * R + n + 2
  (n * β + n + 4) * B0 + n + 2

lemma heightBound_prim : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
    heightBound t.1.1 t.1.2 t.2.1 t.2.2) := by
  have hn : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1) := Primrec.fst.comp Primrec.fst
  have hR : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.2) := Primrec.snd.comp Primrec.fst
  have hds : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.1) := Primrec.fst.comp Primrec.snd
  have hdF : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.2) := Primrec.snd.comp Primrec.snd
  have hβ : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2.1 * t.2.2 + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp hds hdF)
  have hlogβ : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1 * (t.2.1 * t.2.2 + 1) + 1) :=
    Primrec.succ.comp (Primrec.nat_mul.comp hn hβ)
  have hc1 : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => 2 * t.1.2 + 4 * t.1.1 * t.2.2 + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hR)
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hn) hdF))
      (Primrec.const 2)
  have hB0 : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) =>
      (2 * t.1.2 + 4 * t.1.1 * t.2.2 + 2) * (t.1.1 * (t.2.1 * t.2.2 + 1) + 1) +
        2 * t.1.1 * t.1.1 * t.1.2 + t.1.1 + 2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp hc1 hlogβ)
          (Primrec.nat_mul.comp
            (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hn) hn) hR))
        hn)
      (Primrec.const 2)
  have hfac : Primrec (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.1.1 * (t.2.1 * t.2.2 + 1) + t.1.1 + 4) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp hn hβ) hn)
      (Primrec.const 4)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hfac hB0) hn)
    (Primrec.const 2)

/-- Support finset `S_β` for `β = d_s * d_F`, with norm product and cardinality bounds. -/
lemma support_bounds {m : ℕ} (hm : 0 < m) :
    ∃ T : Finset (FinitePlace K),
      (∀ v : FinitePlace K, v ∈ T ↔ v (m : K) ≠ 1) ∧
      (T.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (m : ℝ) ∧
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
        (Module.finrank ℚ K : ℝ) * (m : ℝ) := by
  obtain ⟨T, hT, hdvd⟩ := Conjectures.CenterManuscripts.UnitPrimeNormProduct K m hm
  have hprod_le : (∏ v ∈ T, Ideal.absNorm v.maximalIdeal.asIdeal) ≤ m ^ Module.finrank ℚ K :=
    Nat.le_of_dvd (pow_pos hm _) hdvd
  have h2card : 2 ^ T.card ≤ ∏ v ∈ T, Ideal.absNorm v.maximalIdeal.asIdeal := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun v _ => NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
  have hcard_le : (T.card : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (m : ℝ) := by
    have h1 : T.card ≤ 2 ^ T.card := Nat.lt_two_pow_self.le
    have hlog : (T.card : ℝ) * Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ T.card := by positivity
      have hle' : ((2 : ℝ) ^ T.card) ≤ ((m : ℝ) ^ Module.finrank ℚ K) := by
        exact_mod_cast h2card.trans hprod_le
      have hl := Real.log_le_log hpos hle'
      rwa [Real.log_pow, Real.log_pow] at hl
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hcard_nn : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
    have hd_nn : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    -- Even simpler: `T.card ≤ ∏ N v` is false for large `m`? Wait: `log(m) ≤ m * log 2` for all `m ≥ 1`!
    -- Check: `log(m) ≤ (m - 1) * log 2`? For `m = 1`: `0 ≤ 0`; `m = 2`: `log 2 ≤ log 2`; `m ≥ 2`: `2^m ≥ m`!
    have hm_le_2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self.le
    have hlogm2 : Real.log (m : ℝ) ≤ (m : ℝ) * Real.log 2 := by
      have hl := Real.log_le_log (by positivity) hm_le_2m
      rwa [Real.log_pow] at hl
    have : (T.card : ℝ) * Real.log 2 ≤ ((Module.finrank ℚ K : ℝ) * (m : ℝ)) * Real.log 2 := by
      calc (T.card : ℝ) * Real.log 2
        _ ≤ (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := hlog
        _ ≤ (Module.finrank ℚ K : ℝ) * ((m : ℝ) * Real.log 2) :=
            mul_le_mul_of_nonneg_left hlogm2 hd_nn
        _ = ((Module.finrank ℚ K : ℝ) * (m : ℝ)) * Real.log 2 := by ring
    exact le_of_mul_le_mul_right this (Real.log_pos one_lt_two)
  have hsum_log : ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≤
      (Module.finrank ℚ K : ℝ) * (m : ℝ) := by
    rw [← Real.log_prod (fun v _ => (absNorm_pos v).ne')]
    have hprod_pos : (0 : ℝ) < ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
      Finset.prod_pos fun v _ => absNorm_pos v
    have hle' : (∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)) ≤
        (m : ℝ) ^ Module.finrank ℚ K := by exact_mod_cast hprod_le
    calc Real.log (∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
      _ ≤ Real.log ((m : ℝ) ^ Module.finrank ℚ K) := Real.log_le_log hprod_pos hle'
      _ = (Module.finrank ℚ K : ℝ) * Real.log (m : ℝ) := Real.log_pow _ _
      _ ≤ (Module.finrank ℚ K : ℝ) * (m : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hm : (0 : ℝ) < m)]
  exact ⟨T, hT, hcard_le, hsum_log⟩

/-- The target monoid `M`: elements `u ∈ K^\times` in `O a s`, with `u⁻¹ ∈ O a s` if `twoSided`,
and `u * σ u = 1` if `useNorm`. -/
def targetMonoid (a : K) (s : B) (σ : K ≃ₐ[ℚ] K) (useNorm twoSided : Bool) : Submonoid K where
  carrier := {u : K | u ≠ 0 ∧ (useNorm = true → u * σ u = 1) ∧
    u ∈ Osub a s ∧ (twoSided = true → u⁻¹ ∈ Osub a s)}
  mul_mem' := by
    rintro x y ⟨hx0, hxn, hxO, hxi⟩ ⟨hy0, hyn, hyO, hyi⟩
    refine ⟨mul_ne_zero hx0 hy0, fun hn => ?_, (Osub a s).mul_mem hxO hyO, fun ht => ?_⟩
    · rw [map_mul]
      calc x * y * (σ x * σ y) = (x * σ x) * (y * σ y) := by ring
        _ = 1 * 1 := by rw [hxn hn, hyn hn]
        _ = 1 := one_mul 1
    · rw [mul_inv]
      exact (Osub a s).mul_mem (hxi ht) (hyi ht)
  one_mem' := by
    refine ⟨one_ne_zero, fun _ => by simp, (Osub a s).one_mem, fun _ => by simpa using (Osub a s).one_mem⟩

/-- Helper: bound on `|valExp v (d_F^2)|` for any finite place `v`. -/
lemma valExp_nat_bound (v : FinitePlace K) {d : ℕ} (hd : 0 < d) :
    -(2 * (Module.finrank ℚ K : ℤ) * (d : ℤ)) ≤ valExp v ((d : K) ^ 2) := by
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hle : (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-valExp v (d : K)) ≤
      (d : ℝ) ^ Module.finrank ℚ K := by
    -- `v (d)⁻¹ = (N v)^(-valExp v d)`, and `∏_w w(d) = 1 / d^n`, each `w(d) ≤ 1`
    have hprod_le : (v (d : K))⁻¹ ≤ (d : ℝ) ^ Module.finrank ℚ K := by
      have hT : ∀ w : FinitePlace K, w ∉ (FinitePlace.hasFiniteMulSupport hd0).toFinset → w (d : K) = 1 :=
        fun w hw => by by_contra h; exact hw ((FinitePlace.hasFiniteMulSupport hd0).mem_toFinset.mpr h)
      let T := insert v (FinitePlace.hasFiniteMulSupport hd0).toFinset
      have hsum0 := sum_localLog_eq_zero T
        hd0 (fun w hw => hT w (fun hm => hw (Finset.mem_insert_of_mem hm)))
      rw [Fintype.sum_sum_type] at hsum0
      have hinf : ∑ w : InfinitePlace K, NegativePlace.localLog T (d : K) (Sum.inl w) =
          (Module.finrank ℚ K : ℝ) * Real.log (d : ℝ) := by
        have : ∀ w : InfinitePlace K, w (d : K) = (d : ℝ) := fun w => by
          rw [← InfinitePlace.norm_embedding_eq w, map_natCast, Complex.norm_natCast]
        simp only [NegativePlace.localLog, Sum.elim_inl, this, ← Finset.sum_mul,
          ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      rw [hinf] at hsum0
      have hfin_le : ∑ w : ↥T, Real.log (w.val (d : K)) ≤ Real.log (v (d : K)) := by
        rw [Finset.sum_coe_sort T (fun w : FinitePlace K => Real.log (w (d : K)))]
        rw [← Finset.add_sum_erase T (fun w : FinitePlace K => Real.log (w (d : K)))
          (Finset.mem_insert_self v _)]
        have hrest : ∑ w ∈ T.erase v, Real.log (w (d : K)) ≤ 0 := by
          apply Finset.sum_nonpos
          intro w _
          exact Real.log_nonpos (FinitePlace.pos_iff.mpr hd0).le
            ((ClearByPowers.integral_iff _).mp (isIntegral_natCast d) w)
        linarith
      have hlog_inv : Real.log ((v (d : K))⁻¹) ≤ Real.log ((d : ℝ) ^ Module.finrank ℚ K) := by
        rw [Real.log_inv, Real.log_pow]
        have : ∑ w : ↥T, NegativePlace.localLog T (d : K) (Sum.inr w) =
            ∑ w : ↥T, Real.log (w.val (d : K)) := rfl
        linarith
      exact (Real.log_le_log_iff (inv_pos.mpr (FinitePlace.pos_iff.mpr hd0)) (by positivity)).mp hlog_inv
    rwa [finitePlace_eq_absNorm_zpow v hd0, ← zpow_neg] at hprod_le
  have h1 : (-valExp v (d : K) : ℝ) * Real.log 2 ≤ (Module.finrank ℚ K : ℝ) * Real.log (d : ℝ) := by
    have hN2 : (2 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
    have hnn : 0 ≤ -valExp v (d : K) := by
      have := (valExp_le_zero_iff v hd0).mpr ((ClearByPowers.integral_iff _).mp (isIntegral_natCast d) v)
      omega
    have h2 : (2 : ℝ) ^ (-valExp v (d : K)) ≤
        (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-valExp v (d : K)) := by
      lift (-valExp v (d : K)) to ℕ using hnn with k hk
      rw [zpow_natCast, zpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) hN2 k
    have hl := Real.log_le_log (zpow_pos two_pos _) (h2.trans hle)
    rwa [Real.log_zpow, Real.log_pow] at hl
  have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) * Real.log 2 := by
    have hle2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    have hl := Real.log_le_log (by exact_mod_cast hd) hle2
    rwa [Real.log_pow] at hl
  have hbound : (-valExp v (d : K) : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (d : ℝ) := by
    have : (-valExp v (d : K) : ℝ) * Real.log 2 ≤
        ((Module.finrank ℚ K : ℝ) * (d : ℝ)) * Real.log 2 :=
      h1.trans (by
        calc (Module.finrank ℚ K : ℝ) * Real.log (d : ℝ)
          _ ≤ (Module.finrank ℚ K : ℝ) * ((d : ℝ) * Real.log 2) :=
              mul_le_mul_of_nonneg_left hlogd (Nat.cast_nonneg _)
          _ = ((Module.finrank ℚ K : ℝ) * (d : ℝ)) * Real.log 2 := by ring)
    exact le_of_mul_le_mul_right this (Real.log_pos one_lt_two)
  have hboundZ : -valExp v (d : K) ≤ (Module.finrank ℚ K : ℤ) * (d : ℤ) := by
    exact_mod_cast hbound
  rw [sq, valExp_mul v hd0 hd0]
  linarith


end PlaceTools

end

end LaurentOrbit
