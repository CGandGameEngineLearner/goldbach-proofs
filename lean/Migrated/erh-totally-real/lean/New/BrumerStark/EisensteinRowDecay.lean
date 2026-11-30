import New.BrumerStark.EisensteinHorizontalSum
import Mathlib

/-!
# Decay of the nonhorizontal Hilbert Eisenstein rows

In the proof of (39) of Dasgupta–Kakde, the series over nonzero transformed
first coordinates vanishes at the cusp in the absolutely convergent range.
We use the Gaussian extension proof from the release's
`IrreducibleXSqAddOne`, `AlgebraNormRatGaussianExtensionOfPair`,
`FiniteGaussianExtensionUnitsQuotUnits` and `SummableGaussianExtensionNormRpow`.
Here both fractional row ideals are arbitrary and the quotient is by the
level and weight dependent congruence units.
-/

noncomputable section

open NumberField Complex Polynomial FractionalIdeal
open scoped NumberField nonZeroDivisors Classical Topology
namespace New.BrumerStark.EisensteinCusp

namespace Gaussian

variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem irreducible_X_sq_add_one : Irreducible (X ^ 2 + 1 : F[X]) := by
  have hdeg : (X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]) (by rw [hdeg]; norm_num)).2 ?_
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  rw [mem_roots (Monic.ne_zero (by monicity!)), IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
  obtain ⟨τ⟩ : Nonempty (F →+* ℝ) := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ)); exact ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding⟩
  have := congrArg τ hr
  simp at this
  nlinarith [sq_nonneg (τ r)]

scoped instance : Fact (Irreducible (X ^ 2 + 1 : F[X])) := ⟨irreducible_X_sq_add_one F⟩

abbrev Ext : Type := AdjoinRoot (X ^ 2 + 1 : F[X])

scoped instance : Module.Finite F (Ext F) :=
  (AdjoinRoot.powerBasis (Monic.ne_zero (by monicity!) : (X ^ 2 + 1 : F[X]) ≠ 0)).finite

scoped instance : NumberField (Ext F) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap F (Ext F)).injective
  to_finiteDimensional := Module.Finite.trans F (Ext F)

def ii : Ext F := AdjoinRoot.root _

theorem ii_sq : ii F ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 + 1 : F[X])
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h; rw [ii]; linear_combination h

def gEmb (p : F × F) : Ext F := algebraMap F (Ext F) p.1 + algebraMap F (Ext F) p.2 * ii F

theorem prod_emb (x : F) :
    ∏ τ : F →+* ℝ, ((τ x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x; rw [eq_ratCast] at h1
  rw [h1]
  have h2 : ∏ σ : F →ₐ[ℚ] ℂ, σ x = ∏ φ : F →+* ℂ, φ x :=
    Fintype.prod_bijective (fun σ : F →ₐ[ℚ] ℂ => (σ : F →+* ℂ))
      (RingHom.equivRatAlgHom F ℂ).symm.bijective _ _ (fun _ => rfl)
  have h3 : ∏ τ : F →+* ℝ, ((τ x : ℝ) : ℂ) = ∏ φ : F →+* ℂ, φ x := by
    refine Fintype.prod_bijective (fun τ : F →+* ℝ => Complex.ofRealHom.comp τ) ⟨?_, ?_⟩ _ _
      (fun _ => rfl)
    · intro a b h
      ext y
      have := congrArg (fun f : F →+* ℂ => f y) h
      simpa using this
    · intro φ
      have hφ : ComplexEmbedding.IsReal φ :=
        InfinitePlace.isReal_mk_iff.mp (IsTotallyReal.isReal _)
      exact ⟨hφ.embedding, by ext y; simp [ComplexEmbedding.IsReal.coe_embedding_apply]⟩
  rw [h2, h3]

omit [NumberField F] [IsTotallyReal F] in
theorem X_sq_add_one_ne_zero : (X ^ 2 + 1 : F[X]) ≠ 0 := Monic.ne_zero (by monicity!)

omit [IsTotallyReal F] in
theorem natDegree_X_sq_add_one : (X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!

def basisOneI : Module.Basis (Fin 2) F (Ext F) :=
  (AdjoinRoot.powerBasis (X_sq_add_one_ne_zero F)).basis.reindex
    (finCongr (by rw [AdjoinRoot.powerBasis_dim, natDegree_X_sq_add_one]))

theorem basisOneI_apply (j : Fin 2) : basisOneI F j = ii F ^ (j : ℕ) := by
  simp [basisOneI, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis_gen, ii]

theorem basisOneI_zero : basisOneI F 0 = 1 := by simp [basisOneI_apply]
theorem basisOneI_one : basisOneI F 1 = ii F := by simp [basisOneI_apply]

theorem gEmb_eq (a b : F) : gEmb F (a, b) = a • basisOneI F 0 + b • basisOneI F 1 := by simp [gEmb, basisOneI_zero, basisOneI_one, Algebra.smul_def]

theorem gEmb_mul_ii (a b : F) : gEmb F (a, b) * ii F = (-b) • basisOneI F 0 + a • basisOneI F 1 := by
  simp only [gEmb, basisOneI_zero, basisOneI_one, Algebra.smul_def, map_neg]; linear_combination (algebraMap F (Ext F) b) * ii_sq F

theorem norm_gEmb_F (a b : F) : Algebra.norm F (gEmb F (a, b)) = a ^ 2 + b ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (basisOneI F), Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.mul_apply']
  rw [basisOneI_zero, mul_one, basisOneI_one, gEmb_mul_ii, gEmb_eq]
  simp [Module.Basis.repr_self]; ring

theorem norm_gEmb (a b : F) :
    ((Algebra.norm ℚ (gEmb F (a, b)) : ℚ) : ℝ) = ∏ τ : F →+* ℝ, ((τ a) ^ 2 + (τ b) ^ 2) := by
  rw [← Algebra.norm_norm (S := F), norm_gEmb_F]
  have h := prod_emb (F := F) (a ^ 2 + b ^ 2); apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← h, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp

theorem aeval_neg_ii : aeval (-ii F) (X ^ 2 + 1 : F[X]) = 0 := by
  simp only [map_add (f := _), map_pow, aeval_X, map_one, neg_sq, ii_sq F]; ring

def conj : Ext F →ₐ[F] Ext F := AdjoinRoot.liftAlgHom (X ^ 2 + 1 : F[X]) (Algebra.ofId F (Ext F)) (-ii F)
  (by have := aeval_neg_ii F; rwa [aeval_def] at this)

theorem conj_ii : conj F (ii F) = -ii F := by simp [conj, ii]

theorem conj_algebraMap (a : F) : conj F (algebraMap F (Ext F) a) = algebraMap F (Ext F) a :=
  (conj F).commutes a

theorem exists_repr (x : Ext F) : ∃ a b : F, x = algebraMap F (Ext F) a + algebraMap F (Ext F) b * ii F := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  have hm : (X ^ 2 + 1 : F[X]).Monic := by monicity!
  have hdeg : (X ^ 2 + 1 : F[X]).natDegree = 2 := by compute_degree!
  set r := p %ₘ (X ^ 2 + 1 : F[X])
  have hr : AdjoinRoot.mk (X ^ 2 + 1 : F[X]) p = AdjoinRoot.mk _ r := by
    rw [AdjoinRoot.mk_eq_mk]
    exact ⟨p /ₘ (X ^ 2 + 1), by have := modByMonic_add_div p (X ^ 2 + 1 : F[X]); linear_combination -this⟩
  have hrd : r.natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt p hm (by intro h; have := congrArg natDegree h; rw [hdeg] at this; simp at this)
    change (p %ₘ (X ^ 2 + 1 : F[X])).natDegree ≤ 1
    omega
  refine ⟨r.coeff 0, r.coeff 1, ?_⟩
  rw [hr, eq_X_add_C_of_natDegree_le_one hrd]
  simp [ii, AdjoinRoot.algebraMap_eq, add_comm]

theorem ii_ne_zero : ii F ≠ 0 := by
  intro h
  have := ii_sq F
  rw [h] at this
  norm_num at this

theorem mem_range_of_conj_eq (x : Ext F) (hx : conj F x = x) : ∃ a : F, algebraMap F (Ext F) a = x := by
  obtain ⟨a, b, rfl⟩ := exists_repr F x
  refine ⟨a, ?_⟩
  simp only [map_add (f := _), map_mul, conj_algebraMap, conj_ii] at hx
  have h2 : (2 : Ext F) * algebraMap F (Ext F) b * ii F = 0 := by linear_combination -hx
  have hb : algebraMap F (Ext F) b = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h two_ne_zero
      · exact h
    · exact absurd h (ii_ne_zero F)
  rw [hb]; ring

theorem embedding_conj (φ : Ext F →+* ℂ) (x : Ext F) : φ (conj F x) = starRingEnd ℂ (φ x) := by
  have key : φ.comp (conj F).toRingHom = (starRingEnd ℂ).comp φ := by
    apply AdjoinRoot.ringHom_ext
    · ext a
      have hre := NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap F (Ext F)))
      have h1 := hre.coe_embedding_apply a
      simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq] at h1 ⊢
      have h3 : (conj F).toRingHom (AdjoinRoot.of _ a) = AdjoinRoot.of _ a := by
        rw [← AdjoinRoot.algebraMap_eq]; exact conj_algebraMap F a
      rw [h3, ← h1, Complex.conj_ofReal]
    · have h := congrArg φ (ii_sq F)
      simp only [map_pow, map_neg, map_one] at h
      have hc : (φ (ii F) - I) * (φ (ii F) + I) = 0 := by linear_combination h - I_sq
      simp only [RingHom.comp_apply]
      change φ (conj F (ii F)) = starRingEnd ℂ (φ (ii F))
      rw [conj_ii, map_neg]
      rcases mul_eq_zero.1 hc with h' | h'
      · rw [sub_eq_zero.1 h']; simp
      · rw [eq_neg_of_add_eq_zero_left h']; simp
  exact congrArg (fun f => f x) key

theorem isIntegral_conj {x : Ext F} (hx : IsIntegral ℤ x) : IsIntegral ℤ (conj F x) :=
  hx.map ((conj F).toRingHom.toIntAlgHom)

theorem pow_mem_range (u : (𝓞 (Ext F))ˣ) :
    ∃ m : ℕ, 0 < m ∧ u ^ m ∈ (Units.map (algebraMap (𝓞 F) (𝓞 (Ext F))).toMonoidHom).range := by
  set x : Ext F := ((u : 𝓞 (Ext F)) : Ext F)
  set y : Ext F := (((u⁻¹ : (𝓞 (Ext F))ˣ) : 𝓞 (Ext F)) : Ext F)
  have hxy : x * y = 1 := by
    simp [x, y]
  have hx0 : x ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hint : IsIntegral ℤ (x * conj F y) :=
    (RingOfIntegers.isIntegral_coe _).mul (isIntegral_conj F (RingOfIntegers.isIntegral_coe _))
  obtain ⟨m, hm, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one (Ext F) ℂ hint fun φ => by
    have h1 : φ x * φ y = 1 := by rw [← map_mul, hxy, map_one]
    rw [map_mul, embedding_conj, norm_mul, Complex.norm_conj, ← norm_mul, h1, norm_one]
  refine ⟨m, hm, ?_⟩
  have hcxy : conj F x * conj F y = 1 := by rw [← map_mul, hxy, map_one]
  have hfix : conj F (x ^ m) = x ^ m := by
    have : (x * conj F y) ^ m * (conj F x) ^ m = (conj F x) ^ m := by rw [hpow, one_mul]
    rw [map_pow, ← this, ← mul_pow, mul_assoc, mul_comm (conj F y), hcxy, mul_one]
  obtain ⟨a, ha⟩ := mem_range_of_conj_eq F _ hfix
  have hai : IsIntegral ℤ a := by
    refine (isIntegral_algebraMap_iff (B := Ext F)).1 ?_
    rw [ha]; exact (RingOfIntegers.isIntegral_coe _).pow m
  have hfix' : conj F (y ^ m) = y ^ m := by
    have e : y ^ m = (x ^ m)⁻¹ := by rw [← inv_pow, inv_eq_of_mul_eq_one_right hxy]
    rw [e, map_inv₀, hfix]
  obtain ⟨b, hb⟩ := mem_range_of_conj_eq F _ hfix'
  have hbi : IsIntegral ℤ b := by
    refine (isIntegral_algebraMap_iff (B := Ext F)).1 ?_
    rw [hb]; exact (RingOfIntegers.isIntegral_coe _).pow m
  have hab : a * b = 1 := by
    apply (algebraMap F (Ext F)).injective
    rw [map_mul, ha, hb, ← mul_pow, hxy, one_pow, map_one]
  let A : 𝓞 F := ⟨a, hai⟩
  let B : 𝓞 F := ⟨b, hbi⟩
  have hAB : A * B = 1 := RingOfIntegers.ext hab
  refine ⟨⟨A, B, hAB, by rw [mul_comm]; exact hAB⟩, ?_⟩
  apply Units.ext
  apply RingOfIntegers.ext
  simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val]
  rw [show (((u : 𝓞 (Ext F)) ^ m : 𝓞 (Ext F)) : Ext F) = x ^ m by simp [x], ← ha]
  rfl

theorem finite_quot : Finite ((NumberField.RingOfIntegers (Ext F))ˣ ⧸
    (Units.map (algebraMap (NumberField.RingOfIntegers F)
      (NumberField.RingOfIntegers (Ext F))).toMonoidHom).range) := by
  let _ : Group.FG (𝓞 (Ext F))ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  refine CommGroup.finite_of_fg_isMulTorsion _ fun q => ?_
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨m, hm, hu⟩ := pow_mem_range F u
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩
  rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]


end Gaussian

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F

/-- Rows in the two transformed ideals, with the zero pair removed. -/
def PlaneRow (I J : FIˣ) := {p : F × F // p.1 ∈ I.val ∧ p.2 ∈ J.val ∧ p ≠ 0}

/-- Diagonal congruence-unit equivalence on physical nonzero rows. -/
def rowRel (U : Subgroup (𝓞 F)ˣ) (I J : FIˣ) : Setoid (PlaneRow I J) where
  r p q := ∃ e ∈ U, q.val.1 = ((e : 𝓞 F) : F) * p.val.1 ∧
    q.val.2 = ((e : 𝓞 F) : F) * p.val.2
  iseqv := {
    refl := fun _ ↦ ⟨1, U.one_mem, by simp, by simp⟩
    symm := by
      rintro p q ⟨e, he, h₁, h₂⟩
      refine ⟨e⁻¹, U.inv_mem he, ?_, ?_⟩ <;>
        simp [h₁, h₂]
    trans := by
      rintro p q t ⟨e, he, h₁, h₂⟩ ⟨d, hd, h₃, h₄⟩
      exact ⟨d * e, U.mul_mem hd he, by simp [h₃, h₁, mul_assoc], by simp [h₄, h₂, mul_assoc]⟩ }

namespace Gaussian

variable [IsTotallyReal F]
theorem eq_zero_of_add_mul_ii {x y : F}
    (h : algebraMap F (Ext F) x + algebraMap F (Ext F) y * ii F = 0) : x = 0 ∧ y = 0 := by
  have hy : y = 0 := by
    by_contra hy
    have hy' : algebraMap F (Ext F) y ≠ 0 := (_root_.map_ne_zero _).2 hy
    have hi : ii F = algebraMap F (Ext F) (-x / y) := by
      rw [map_div₀, map_neg, eq_div_iff hy']
      linear_combination h
    have h2 : algebraMap F (Ext F) ((-x / y) ^ 2 + 1) = 0 := by
      rw [map_add (f := _), map_pow, ← hi, ii_sq, map_one]; ring
    have h3 : (-x / y) ^ 2 + 1 = 0 := (map_eq_zero _).1 h2
    obtain ⟨τ⟩ : Nonempty (F →+* ℝ) := by
      obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
      exact ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding⟩
    have h4 := congrArg τ h3
    rw [map_add (f := _), map_pow, map_one, map_zero] at h4
    nlinarith [sq_nonneg (τ (-x / y))]
  refine ⟨?_, hy⟩
  rw [hy, map_zero, zero_mul, add_zero] at h
  exact (map_eq_zero _).1 h

theorem isIntegral_ii : IsIntegral ℤ (ii F) :=
  ⟨X ^ 2 + 1, by monicity!, by simp [ii_sq]⟩


omit [NumberField F] [IsTotallyReal F] in
theorem exists_den (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ d : 𝓞 F, d ≠ 0 ∧ ∀ b ∈ I, ∃ x : 𝓞 F, (x : F) = (d : F) * b := by
  obtain ⟨d, hd, h⟩ := I.isFractional
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun b hb => ?_⟩
  obtain ⟨x, hx⟩ := h b hb
  exact ⟨x, by rw [← Algebra.smul_def] at *; simpa using hx⟩


private theorem finite_unit_quotient (U : Subgroup (𝓞 F)ˣ) [Finite ((𝓞 F)ˣ ⧸ U)] :
    Finite ((𝓞 (Ext F))ˣ ⧸ U.map (Units.map (algebraMap (𝓞 F) (𝓞 (Ext F))).toMonoidHom)) := by
  let j := Units.map (algebraMap (𝓞 F) (𝓞 (Ext F))).toMonoidHom
  have hj : Function.Injective j := Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 (Ext F)))
  let _ : Finite ((𝓞 (Ext F))ˣ ⧸ j.range) := finite_quot F
  apply Nat.finite_of_card_ne_zero
  change (U.map j).index ≠ 0
  rw [Subgroup.index_map, ((MonoidHom.ker_eq_bot_iff j).mpr hj), sup_bot_eq]
  exact mul_ne_zero (Nat.card_pos (α := (𝓞 F)ˣ ⧸ U)).ne'
    (Nat.card_pos (α := (𝓞 (Ext F))ˣ ⧸ j.range)).ne'

private theorem summable_ideal_norm (K : Type) [Field K] [NumberField K] {t : ℝ} (ht : 1 < t) :
    Summable fun I : Ideal (𝓞 K) ↦ (Ideal.absNorm I : ℝ) ^ (-t) := by
  apply (DedekindZetaZeroFree.LargeSieve.summable_ideal_inverse_power K t ht).congr
  intro I
  split_ifs with h
  · simp [h, Real.zero_rpow (by linarith : -t ≠ 0)]
  · rfl

/-- The Gaussian norm majorant for both row coordinates modulo the actual
finite-index subgroup of units. -/
theorem summable_norm_rpow (U : Subgroup (𝓞 F)ˣ) [Finite ((𝓞 F)ˣ ⧸ U)]
    (𝔞 𝔟 : FIˣ) {t : ℝ} (ht : 1 < t) :
    Summable (fun c : Quotient (rowRel U 𝔞 𝔟) ↦
      |((Algebra.norm ℚ (gEmb F c.out.val) : ℚ) : ℝ)| ^ (-t)) := by
  classical
  obtain ⟨d₁, hd₁, h₁⟩ := exists_den 𝔞.val
  obtain ⟨d₂, hd₂, h₂⟩ := exists_den 𝔟.val
  have hd : ((d₁ : F) * (d₂ : F)) ≠ 0 := mul_ne_zero (by exact_mod_cast hd₁) (by exact_mod_cast hd₂)
  choose ga hga using fun c : Quotient (rowRel U 𝔞 𝔟) => h₁ c.out.1.1 c.out.2.1
  choose gb hgb using fun c : Quotient (rowRel U 𝔞 𝔟) => h₂ c.out.1.2 c.out.2.2.1
  let iO : 𝓞 (Ext F) := ⟨ii F, isIntegral_ii⟩
  let y : Quotient (rowRel U 𝔞 𝔟) → 𝓞 (Ext F) := fun c =>
    algebraMap (𝓞 F) (𝓞 (Ext F)) (d₂ * ga c) + algebraMap (𝓞 F) (𝓞 (Ext F)) (d₁ * gb c) * iO
  have hy : ∀ c, ((y c : 𝓞 (Ext F)) : Ext F) = algebraMap F (Ext F) ((d₁ : F) * (d₂ : F)) * gEmb F c.out.1 := by
    intro c
    have e : ((y c : 𝓞 (Ext F)) : Ext F) =
        algebraMap F (Ext F) ((d₂ * ga c : 𝓞 F) : F) + algebraMap F (Ext F) ((d₁ * gb c : 𝓞 F) : F) * ii F := rfl
    have ea : ((d₂ * ga c : 𝓞 F) : F) = (d₂ : F) * (ga c : F) := rfl
    have eb : ((d₁ * gb c : 𝓞 F) : F) = (d₁ : F) * (gb c : F) := rfl
    rw [e, ea, eb, hga, hgb, gEmb]
    simp only [map_mul]
    ring

  let rep : Ideal (𝓞 (Ext F)) → 𝓞 (Ext F) := fun J =>
    if h : ∃ x, J = Ideal.span {x} then h.choose else 0
  have hrep : ∀ c, Associated (rep (Ideal.span {y c})) (y c) := by
    intro c
    have hex : ∃ x, Ideal.span {y c} = Ideal.span {x} := ⟨y c, rfl⟩
    refine Ideal.span_singleton_eq_span_singleton.1 ?_
    simp only [rep, dite_eq_left hex]
    exact hex.choose_spec.symm
  choose u hu using hrep
  let Q := (𝓞 (Ext F))ˣ ⧸ U.map (Units.map (algebraMap (𝓞 F) (𝓞 (Ext F))).toMonoidHom)
  let φ : Quotient (rowRel U 𝔞 𝔟) → Ideal (𝓞 (Ext F)) × Q := fun c =>
    (Ideal.span {y c}, (QuotientGroup.mk (u c) : Q))
  have hinj : Function.Injective φ := by
    intro c c' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨hJ, hq⟩ := h
    obtain ⟨η, hηU, hη⟩ := QuotientGroup.eq.1 hq
    have hu' : ((u c' : (𝓞 (Ext F))ˣ) : 𝓞 (Ext F)) = (u c : 𝓞 (Ext F)) * algebraMap (𝓞 F) (𝓞 (Ext F)) (η : 𝓞 F) := by
      have : u c' = u c * Units.map (algebraMap (𝓞 F) (𝓞 (Ext F))).toMonoidHom η := by
        rw [hη]; group
      rw [this]; simp
    have key : y c' = y c * algebraMap (𝓞 F) (𝓞 (Ext F)) (η : 𝓞 F) := by
      rw [← hu c', ← hu c, ← hJ, hu']; ring
    have h3 : ((y c' : 𝓞 (Ext F)) : Ext F) = (y c : Ext F) * algebraMap F (Ext F) ((η : 𝓞 F) : F) := by
      rw [key]; rfl
    rw [hy, hy] at h3
    have h4 : gEmb F c'.out.1 = gEmb F c.out.1 * algebraMap F (Ext F) ((η : 𝓞 F) : F) :=
      mul_left_cancel₀ ((_root_.map_ne_zero _).2 hd) (by rw [h3]; ring)
    unfold gEmb at h4
    have h5 : algebraMap F (Ext F) (c'.out.1.1 - ((η : 𝓞 F) : F) * c.out.1.1) +
        algebraMap F (Ext F) (c'.out.1.2 - ((η : 𝓞 F) : F) * c.out.1.2) * ii F = 0 := by
      simp only [map_sub, map_mul]
      linear_combination h4
    obtain ⟨e1, e2⟩ := eq_zero_of_add_mul_ii h5
    exact (Quotient.out_equiv_out.1 ⟨η, hηU, by linear_combination e1, by linear_combination e2⟩)
  let _ : Finite Q := finite_unit_quotient U
  have hS : Summable (fun p : Ideal (𝓞 (Ext F)) × Q => ((Ideal.absNorm p.1 : ℕ) : ℝ) ^ (-t) * (fun _ : Q => (1 : ℝ)) p.2) :=
    (summable_ideal_norm (Ext F) ht).mul_of_nonneg (Summable.of_finite)
      (fun J => Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ => zero_le_one)
  have hS' := hS.comp_injective hinj
  set K : ℝ := |((Algebra.norm ℚ (algebraMap F (Ext F) ((d₁ : F) * (d₂ : F))) : ℚ) : ℝ)| with hK
  have hK0 : 0 < K := by
    rw [hK]
    have h0 : algebraMap F (Ext F) ((d₁ : F) * (d₂ : F)) ≠ 0 := (_root_.map_ne_zero _).2 hd
    have h1 : Algebra.norm ℚ (algebraMap F (Ext F) ((d₁ : F) * (d₂ : F))) ≠ 0 := Algebra.norm_ne_zero_iff.2 h0
    exact abs_pos.2 (by exact_mod_cast h1)
  refine (hS'.mul_left (K ^ t)).congr fun c => ?_
  have e1 : ((Algebra.norm ℤ (y c) : ℤ) : ℚ) =
      Algebra.norm ℚ (algebraMap F (Ext F) ((d₁ : F) * (d₂ : F))) * Algebra.norm ℚ (gEmb F c.out.1) := by
    rw [Algebra.coe_norm_int, hy, map_mul]
  have e2 : ((Algebra.norm ℤ (y c) : ℤ) : ℝ) =
      ((Algebra.norm ℚ (algebraMap F (Ext F) ((d₁ : F) * (d₂ : F))) : ℚ) : ℝ) * ((Algebra.norm ℚ (gEmb F c.out.1) : ℚ) : ℝ) := by
    exact_mod_cast congrArg (fun q : ℚ => (q : ℝ)) e1
  have hN : ((Ideal.absNorm (Ideal.span ({y c} : Set (𝓞 (Ext F)))) : ℕ) : ℝ) =
      K * |((Algebra.norm ℚ (gEmb F c.out.1) : ℚ) : ℝ)| := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, e2, abs_mul]
  simp only [Function.comp_apply, φ, mul_one]
  rw [hN, Real.mul_rpow hK0.le (abs_nonneg _), ← mul_assoc, ← Real.rpow_add hK0, add_neg_cancel,
    Real.rpow_zero, one_mul]

end Gaussian
open Filter
open scoped Gaussian

variable [IsTotallyReal F]

/-- One place of the denominator uz + v on the diagonal ray zτ = iy. -/
private def localDenom (y u v : ℝ) : ℂ := (v : ℂ) + (u * y : ℝ) * Complex.I

private theorem norm_localDenom_sq (y u v : ℝ) :
    ‖localDenom y u v‖ ^ 2 = v ^ 2 + (u * y)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [localDenom, sq]

/-- The product denominator in equation (39), before dividing by any class norm. -/
def diagonalTerm (k : ℕ) (y : ℝ) (p : F × F) : ℂ :=
  (∏ τ : F →+* ℝ, (localDenom y (τ p.1) (τ p.2)))⁻¹ ^ k

theorem diagonalTerm_unit (k : ℕ) (y : ℝ) (p : F × F) (e : F) (he : Algebra.norm ℚ e = 1) :
    diagonalTerm k y (e * p.1, e * p.2) = diagonalTerm k y p := by
  have h (τ : F →+* ℝ) : localDenom y (τ (e * p.1)) (τ (e * p.2)) =
      (τ e : ℂ) * localDenom y (τ p.1) (τ p.2) := by
    simp only [localDenom, map_mul, Complex.ofReal_mul]
    ring
  simp only [diagonalTerm, h, Finset.prod_mul_distrib, Gaussian.prod_emb, he, Rat.cast_one, one_mul]

/-- The Gaussian ideal norm controls the vertical kernel, for every integral weight. -/
theorem norm_diagonalTerm_le (k : ℕ) {y : ℝ} (hy : 1 ≤ y) (p : F × F) (hp : p ≠ 0) :
    ‖diagonalTerm k y p‖ ≤
      |((Algebra.norm ℚ (Gaussian.gEmb F p) : ℚ) : ℝ)| ^ (-(k : ℝ) / 2) := by
  let d (τ : F →+* ℝ) := ‖localDenom y (τ p.1) (τ p.2)‖
  let P := ∏ τ : F →+* ℝ, ((τ p.1)^2 + (τ p.2)^2)
  have hP : 0 < P := by
    apply Finset.prod_pos
    intro τ _
    by_contra! he
    exact hp (Prod.ext ((map_eq_zero τ).mp (by nlinarith [sq_nonneg (τ p.2)]))
      ((map_eq_zero τ).mp (by nlinarith [sq_nonneg (τ p.1)])))
  have hle : P ≤ (∏ τ, d τ)^2 := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
    intro τ _
    dsimp [d]
    rw [norm_localDenom_sq, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (τ p.1)) (show 0 ≤ y^2-1 by nlinarith)]
  have hd : 0 ≤ ∏ τ, d τ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  rw [Gaussian.norm_gEmb, abs_of_pos hP]
  change ‖diagonalTerm k y p‖ ≤ P ^ (-(k : ℝ) / 2)
  calc
    _ = ((∏ τ, d τ)^2) ^ (-(k : ℝ)/2) := by
      rw [show (∏ τ, d τ)^2 = (∏ τ, d τ)^(2 : ℝ) by rw [Real.rpow_two],
        ← Real.rpow_mul hd, show 2 * (-(k : ℝ)/2) = -(k : ℝ) by ring,
        Real.rpow_neg hd, Real.rpow_natCast]
      simp [diagonalTerm, norm_prod, d, inv_pow]
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hP hle (by linarith [Nat.cast_nonneg (α := ℝ) k])

private theorem tendsto_inv_localDenom (u v : ℝ) (hu : u ≠ 0) :
    Tendsto (fun y : ℝ ↦ (localDenom y u v)⁻¹) atTop (𝓝 0) := by
  apply tendsto_inv₀_cobounded.comp
  apply tendsto_norm_atTop_iff_cobounded.mp
  refine tendsto_atTop_mono (f := fun y : ℝ ↦ y * |u|) ?_ (tendsto_id.atTop_mul_const (abs_pos.mpr hu))
  intro y
  calc
    _ ≤ |u * y| := by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (le_abs_self y) (abs_nonneg u)
    _ ≤ _ := by simpa [localDenom] using Complex.abs_im_le_norm (localDenom y u v)

private theorem tendsto_diagonalTerm {k : ℕ} (hk : k ≠ 0) {p : F × F} (hp : p.1 ≠ 0) :
    Tendsto (fun y : ℝ ↦ diagonalTerm k y p) atTop (𝓝 0) := by
  let _ : Nonempty (F →+* ℝ) := by
    obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
    exact ⟨(IsTotallyReal.complexEmbedding_isReal φ).embedding⟩
  have hlim := tendsto_finsetProd (Finset.univ : Finset (F →+* ℝ)) fun τ _ ↦
    tendsto_inv_localDenom (τ p.1) (τ p.2) ((map_ne_zero τ).mpr hp)
  simpa [diagonalTerm, ← Finset.prod_inv_distrib, hk] using hlim.pow k

theorem diagonalTerm_horizontal (k : ℕ) (y : ℝ) (v : F) :
    diagonalTerm k y (0,v) = ((Algebra.norm ℚ v : ℚ) : ℂ)⁻¹ ^ k := by
  simp [diagonalTerm, localDenom, Gaussian.prod_emb]

/-- Along y ≥ 1 the sum on any fixed fractional row lattice is absolutely
convergent, also after deleting an arbitrary subset of its orbits. -/
theorem summable_diagonal (n : Ideal (𝓞 F)) (hn : n ≠ 0) {k : ℕ} (hk : 2 < k)
    (I J : FIˣ) (w : Quotient (rowRel (cuspUnits n k) I J) → ℂ) (hw : ∀ c, ‖w c‖ ≤ 1)
    {y : ℝ} (hy : 1 ≤ y) :
    Summable (fun c ↦ ‖w c * diagonalTerm k y c.out.val‖) := by
  let _ := finite_cuspUnits_quotient n hn k
  have ht : 1 < (k : ℝ)/2 := by
    have : (2 : ℝ) < k := by exact_mod_cast hk
    linarith
  apply (Gaussian.summable_norm_rpow (cuspUnits n k) I J ht).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
  intro c
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw c)).trans
    (by simpa [neg_div] using norm_diagonalTerm_le k hy c.out.val c.out.property.2.2)

/-- All nonhorizontal rows together tend to zero at the cusp. The estimate
allows any fixed bounded coefficient on the row orbits. -/
theorem tendsto_nonhorizontal (n : Ideal (𝓞 F)) (hn : n ≠ 0) {k : ℕ} (hk : 2 < k)
    (I J : FIˣ) (w : Quotient (rowRel (cuspUnits n k) I J) → ℂ) (hw : ∀ c, ‖w c‖ ≤ 1) :
    Tendsto (fun y : ℝ ↦ ∑' c : {c : Quotient (rowRel (cuspUnits n k) I J) // c.out.val.1 ≠ 0},
      w c.val * diagonalTerm k y c.val.out.val) atTop (𝓝 0) := by
  let _ := finite_cuspUnits_quotient n hn k
  have hs := Gaussian.summable_norm_rpow (cuspUnits n k) I J
    (t := (k : ℝ)/2) (by
      have : (2 : ℝ) < k := by exact_mod_cast hk
      linarith)
  have hsum := hs.subtype (fun c ↦ c.out.val.1 ≠ 0)
  have h := tendsto_tsum_of_dominated_convergence hsum (g := fun _ ↦ (0 : ℂ))
    (f := fun y c ↦ w c.val * diagonalTerm k y c.val.out.val)
    (fun c ↦ by simpa using (tendsto_diagonalTerm (by omega : k ≠ 0) c.property).const_mul (w c.val))
    (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      intro c
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans
        (by simpa [neg_div] using norm_diagonalTerm_le k hy c.val.out.val c.val.out.property.2.2))
  simpa using h

end New.BrumerStark.EisensteinCusp
