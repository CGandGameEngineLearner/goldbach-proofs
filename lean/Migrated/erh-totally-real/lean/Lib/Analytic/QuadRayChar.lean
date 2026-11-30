import Lib.Analytic.HeckeHalfPlane
import Lib.ClassField.Global.QuadraticHeckeFamily
import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Intrinsic quadratic narrow ray-class character of `k(√(-δ)) / k`

For a totally real number field `k` and a totally positive algebraic integer `δ : 𝓞 k` with
`(4 : 𝓞 k) ∣ 1 + δ`, this file constructs the quadratic Hecke character of the CM extension
`k(√(-δ)) / k` directly as a `DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {δ})`:

* `New.quadCharPrime k δ v`: `0` if `δ ∈ v`, `+1` if `X² - X + (1 + δ) / 4` has a root modulo `v`,
  and `-1` otherwise.
* `New.quadRayClassChar k hδ_pos hδ_4`: the `DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {δ})`
  extending `New.quadCharPrime k δ` multiplicatively to all ideals of `𝓞 k`, proved via global Artin
  reciprocity (`Lib.ClassField.Global.ArtinReciprocity`).
-/

noncomputable section

open Complex Filter Nat Real Set Topology NumberField IsDedekindDomain
open scoped Classical

namespace New

/-- On a prime ideal `v : New.FinPlace k`, the quadratic character `η_δ(v)` of the intrinsic CM
extension `F = k(√(-δ)) / k` (for `δ : 𝓞 k` with `(4 : 𝓞 k) ∣ 1 + δ`): `0` if `δ ∈ v`, `+1` if
`X² - X + (1 + δ)/4` has a root modulo `v` (`v` splits in `F`), and `-1` otherwise (`v` is inert
in `F`). Works uniformly at all primes of `k`, including dyadic primes `v ∣ 2`. -/
def quadCharPrime (k : Type) [Field k]
    (δ : 𝓞 k) (v : FinPlace k) : ℂ :=
  if δ ∈ v.asIdeal then 0
  else if h4 : (4 : 𝓞 k) ∣ 1 + δ then
    if ∃ x : 𝓞 k, x ^ 2 - x + h4.choose ∈ v.asIdeal then 1 else -1
  else 0

private def quadCharFun (k : Type) [Field k] [NumberField k]
    (δ : 𝓞 k) (I : Ideal (𝓞 k)) : ℂ :=
  if I = ⊥ then 0
  else ((UniqueFactorizationMonoid.normalizedFactors I).map
    (HeightOneSpectrum.asIdeal.extend (quadCharPrime k δ) 0)).prod

private def quadCharHom (k : Type) [Field k] [NumberField k] (δ : 𝓞 k) :
    Ideal (𝓞 k) →* ℂ where
  toFun := quadCharFun k δ
  map_one' := by
    simp [quadCharFun, ↓UniqueFactorizationMonoid.normalizedFactors_one]
  map_mul' I J := by
    by_cases hI : I = ⊥
    · subst hI; simp [quadCharFun]
    · by_cases hJ : J = ⊥
      · subst hJ; simp [quadCharFun]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp [quadCharFun, hI, hJ, hIJ, UniqueFactorizationMonoid.normalizedFactors_mul hI hJ]

private lemma quadCharFun_prime (k : Type) [Field k] [NumberField k] (δ : 𝓞 k) (v : FinPlace k) :
    quadCharFun k δ v.asIdeal = quadCharPrime k δ v := by
  simp only [quadCharFun, v.ne_bot, ↓reduceIte,
    UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible,
    normalize_eq, Multiset.map_singleton, Multiset.prod_singleton,
    HeightOneSpectrum.asIdeal_injective.extend_apply]

/-- Elementary Hensel square root in `LocField v`: if `Valued.v (2 : LocField v) = 1` and
`Valued.v (a - 1) < 1`, then `a` is a square in `(LocField v)ˣ`. -/
private lemma exists_sq_eq_of_val_sub_one_lt_one {L : Type} [Field L] [NumberField L]
    (v : FinPlace L) {a : LocField v} (h2 : Valued.v (2 : LocField v) = 1)
    (ha : Valued.v (a - 1) < 1) :
    ∃ u : (LocField v)ˣ, (u : LocField v) ^ 2 = a := by
  have h2_ne : (2 : LocField v) ≠ 0 := fun h0 ↦ by simp [h0] at h2
  have ha_val_le : Valued.v (a - 1) ≤ WithZero.exp (-1 : ℤ) := by
    by_cases h0 : Valued.v (a - 1) = 0
    · rw [h0]; exact bot_le
    · obtain ⟨n, hn⟩ := WithZero.ne_zero_iff_exists.1 h0
      have h_lt : (n : WithZero (Multiplicative ℤ)) < WithZero.exp (0 : ℤ) := by
        simpa [hn] using ha
      have h_lt_add : Multiplicative.toAdd n < 0 := by
        have h1 : n < Multiplicative.ofAdd (0 : ℤ) := WithZero.coe_lt_coe.1 h_lt
        exact Multiplicative.toAdd_lt.2 h1
      have h_le : n ≤ Multiplicative.ofAdd (-1 : ℤ) :=
        Multiplicative.toAdd_le.1 (by simpa using (show Multiplicative.toAdd n ≤ -1 by omega))
      rw [← hn]
      exact WithZero.coe_le_coe.2 h_le
  let y : ℕ → LocField v := fun n ↦ Nat.rec 0 (fun _ prev ↦ (a - 1 - prev ^ 2) / 2) n
  have hy_val (n : ℕ) : Valued.v (y n) ≤ Valued.v (a - 1) := by
    induction n with
    | zero => simp [y]
    | succ n ih =>
      show Valued.v ((a - 1 - y n ^ 2) / 2) ≤ Valued.v (a - 1)
      rw [map_div₀, h2, div_one]
      have h_sq : Valued.v (y n ^ 2) ≤ Valued.v (a - 1) := by
        rw [map_pow]
        have h1 : Valued.v (y n) ≤ 1 := ih.trans ha.le
        calc Valued.v (y n) ^ 2 = Valued.v (y n) * Valued.v (y n) := sq _
          _ ≤ Valued.v (a - 1) * 1 := mul_le_mul' ih h1
          _ = Valued.v (a - 1) := mul_one _
      exact (Valuation.map_sub _ _ _).trans (max_le le_rfl h_sq)
  have hy_step (n : ℕ) : Valued.v (y (n + 1) - y n) ≤ WithZero.exp (-(n + 1 : ℤ)) := by
    induction n with
    | zero =>
      show Valued.v ((a - 1 - 0 ^ 2) / 2 - 0) ≤ WithZero.exp (-(0 + 1 : ℤ))
      simpa [map_div₀, h2] using ha_val_le
    | succ n ih =>
      have h_diff : y (n + 2) - y (n + 1) = -((y (n + 1) + y n) * (y (n + 1) - y n)) / 2 := by
        show (a - 1 - y (n + 1) ^ 2) / 2 - (a - 1 - y n ^ 2) / 2 = _
        field_simp [h2_ne]
        ring
      rw [h_diff, map_div₀, h2, div_one, Valuation.map_neg, map_mul]
      have h_sum_le : Valued.v (y (n + 1) + y n) ≤ WithZero.exp (-1 : ℤ) :=
        ((Valuation.map_add _ _ _).trans (max_le (hy_val (n + 1)) (hy_val n))).trans ha_val_le
      calc Valued.v (y (n + 1) + y n) * Valued.v (y (n + 1) - y n)
          ≤ WithZero.exp (-1 : ℤ) * WithZero.exp (-(n + 1 : ℤ)) := mul_le_mul' h_sum_le ih
        _ = WithZero.exp (-((n + 1 : ℕ) + 1 : ℤ)) := by
            rw [← WithZero.exp_add]; congr 1; push_cast; ring
  have hy_dist (N : ℕ) {n m : ℕ} (hn : N ≤ n) (hm : n ≤ m) :
      Valued.v (y m - y n) ≤ WithZero.exp (-(N + 1 : ℤ)) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => simp
    | succ k ih =>
      have h_split : y (n + (k + 1)) - y n = (y (n + k + 1) - y (n + k)) + (y (n + k) - y n) := by
        rw [Nat.add_assoc]; ring
      rw [h_split]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ (ih (Nat.le_add_right n k)))
      refine (hy_step (n + k)).trans ?_
      rw [WithZero.exp_le_exp]
      omega
  have hy_cauchy : CauchySeq y := by
    rw [cauchySeq_iff]
    intro U hU
    obtain ⟨γ, -, hγ_sub⟩ := (Valued.hasBasis_uniformity (LocField v)
      (WithZero (Multiplicative ℤ))).mem_iff.1 hU
    have hγ_ne : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0 := by
      simp
    obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 hγ_ne
    let N : ℕ := (-Multiplicative.toAdd k).toNat + 1
    refine ⟨N, fun n hn m hm ↦ hγ_sub ?_⟩
    have h_lt : WithZero.exp (-(N + 1 : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← hk]
      exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (by
        change -(N + 1 : ℤ) < Multiplicative.toAdd k
        dsimp only [N]
        omega))
    have h_dist : Valued.v (y m - y n) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rcases le_total n m with hnm | hmn
      · exact (hy_dist N hn hnm).trans_lt h_lt
      · rw [← Valuation.map_neg, neg_sub]
        exact (hy_dist N hm hmn).trans_lt h_lt
    exact Valued.v.restrict_lt_iff_lt_embedding.2 h_dist
  obtain ⟨y_lim, (hy_lim : Tendsto y atTop (𝓝 y_lim))⟩ := CompleteSpace.complete hy_cauchy
  have h_cont : Continuous (fun z : LocField v ↦ (a - 1 - z ^ 2) / 2) := by
    fun_prop
  have h_lim1 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 ((a - 1 - y_lim ^ 2) / 2)) :=
    (h_cont.tendsto y_lim).comp hy_lim
  have h_lim2 : Tendsto (fun n ↦ y (n + 1)) atTop (𝓝 y_lim) :=
    hy_lim.comp (tendsto_add_atTop_nat 1)
  have h_fix : y_lim = (a - 1 - y_lim ^ 2) / 2 := tendsto_nhds_unique h_lim2 h_lim1
  have h_sq : (1 + y_lim) ^ 2 = a := by
    have h2y : 2 * y_lim = a - 1 - y_lim ^ 2 := by
      conv_lhs => rw [h_fix]
      exact mul_div_cancel₀ _ h2_ne
    linear_combination h2y
  have ha_ne : a ≠ 0 := by
    intro h0
    rw [h0, zero_sub, Valuation.map_neg, map_one] at ha
    exact lt_irrefl _ ha
  have hu_ne : 1 + y_lim ≠ 0 := fun h0 ↦ ha_ne (by rw [← h_sq, h0, zero_pow two_ne_zero])
  exact ⟨Units.mk0 (1 + y_lim) hu_ne, h_sq⟩

private lemma quadCharFun_span_embedded {L : Type} [Field L] [EmbeddedNumberField L]
    [NumberField.IsTotallyReal L] {δ : 𝓞 L}
    (hδ_pos : ∀ ψ : L →+* ℂ, 0 < (ψ (δ : L)).re)
    (hδ_4 : (4 : 𝓞 L) ∣ 1 + δ)
    {α : 𝓞 L} (hα : α ≠ 0)
    (hcase : (α - 1 ∈ Ideal.span {δ}) ∨
      ((Ideal.span {δ}).IsPrime ∧ α ∉ Ideal.span {δ} ∧ IsTotallyPositive (α : L) ∧
        ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α))) :
    (α - 1 ∈ Ideal.span {δ} →
      quadCharFun L δ (Ideal.span {α}) = if 0 < Algebra.norm ℚ (α : L) then 1 else -1) ∧
    ((Ideal.span {δ}).IsPrime → α ∉ Ideal.span {δ} → IsTotallyPositive (α : L) →
      ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α) →
      quadCharFun L δ (Ideal.span {α}) = -1) := by
  let c : 𝓞 L := hδ_4.choose
  have hc_eq : 1 + δ = 4 * c := hδ_4.choose_spec
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hpos := hδ_pos (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
    simp [h0] at hpos
  let fPoly : Polynomial Ω :=
    Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (algebraMap L Ω (c : L))
  have hf_deg : fPoly.degree ≠ 0 := by
    have hdeg2 : fPoly.degree = 2 := by
      have hd1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial Ω).degree = 2 := by
        rw [Polynomial.degree_sub_eq_left_of_degree_lt]
        · exact Polynomial.degree_X_pow 2
        · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide
      rw [show fPoly = (Polynomial.X ^ 2 - Polynomial.X) + Polynomial.C (algebraMap L Ω (c : L)) from rfl,
        Polynomial.degree_add_eq_left_of_degree_lt]
      · exact hd1
      · rw [hd1]; exact Polynomial.degree_C_le.trans_lt (by decide)
    rw [hdeg2]; decide
  obtain ⟨β, hβ_root⟩ := IsAlgClosed.exists_root fPoly hf_deg
  have hβ_eq : β ^ 2 - β + algebraMap L Ω (c : L) = 0 := by
    simpa [fPoly] using hβ_root
  have h2β_sq : (2 * β - 1) ^ 2 = -algebraMap L Ω (δ : L) := by
    have h4c : (1 : Ω) + algebraMap L Ω (δ : L) = 4 * algebraMap L Ω (c : L) := by
      have hL : (1 : L) + (δ : L) = 4 * (c : L) := by
        simpa [map_add, map_mul, map_one, map_ofNat] using congrArg (algebraMap (𝓞 L) L) hc_eq
      simpa [map_add, map_mul, map_one, map_ofNat] using congrArg (algebraMap L Ω) hL
    linear_combination 4 * hβ_eq + h4c
  have h2β_ne : 2 * β - 1 ≠ 0 := by
    intro h0
    have hδ0 : algebraMap L Ω (δ : L) = 0 := by
      have := h2β_sq; rw [h0, zero_pow two_ne_zero] at this; exact neg_eq_zero.1 this.symm
    exact hδ_ne (Subtype.ext ((map_eq_zero (algebraMap L Ω)).1 hδ0))
  have hβ_ne : 1 - β ≠ β := fun h ↦ h2β_ne (by linear_combination -h)
  have h_gal_or (g : Gal(Ω/L)) : g • β = β ∨ g • β = 1 - β := by
    have hg_root : (g • β) ^ 2 - g • β + algebraMap L Ω (c : L) = 0 := by
      have := congrArg (fun x : Ω ↦ g • x) hβ_eq
      simpa [smul_add, smul_sub, smul_pow, AlgEquiv.smul_def, AlgEquiv.commutes] using this
    have h_fac : (g • β - β) * (g • β - (1 - β)) = 0 := by linear_combination hg_root - hβ_eq
    rcases _root_.mul_eq_zero.1 h_fac with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)
  let z2 : QZ := QZ.ofZMod 2 1
  have hz2_ne : z2 ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod 2) = 0 := QZ.ofZMod_injective (n := 2) (by simpa [z2] using h0)
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hz2_two : 2 • z2 = 0 := by
    change 2 • QZ.ofZMod 2 1 = 0
    rw [← map_nsmul]
    simp [show (2 • (1 : ZMod 2)) = 0 by decide]
  let ξFun : Gal(Ω/L) → QZ := fun g ↦ if g • β = β then 0 else z2
  have hξ_mul (g h : Gal(Ω/L)) : ξFun (g * h) = ξFun g + ξFun h := by
    have h2z : z2 + z2 = 0 := by rw [← two_nsmul]; exact hz2_two
    change (if (g * h) • β = β then 0 else z2) =
      (if g • β = β then 0 else z2) + (if h • β = β then 0 else z2)
    rcases h_gal_or g with hg | hg <;> rcases h_gal_or h with hh | hh
    · have hgh : (g * h) • β = β := by rw [mul_smul, hh, hg]
      rw [ite_eq_left hgh, ite_eq_left hg, ite_eq_left hh, add_zero]
    · have hgh : (g * h) • β = 1 - β := by rw [mul_smul, hh, smul_sub, smul_one, hg]
      rw [ite_eq_right (hgh.symm ▸ hβ_ne), ite_eq_left hg, ite_eq_right (hh.symm ▸ hβ_ne), zero_add]
    · have hgh : (g * h) • β = 1 - β := by rw [mul_smul, hh, hg]
      rw [ite_eq_right (hgh.symm ▸ hβ_ne), ite_eq_right (hg.symm ▸ hβ_ne), ite_eq_left hh, add_zero]
    · have hgh : (g * h) • β = β := by rw [mul_smul, hh, smul_sub, smul_one, hg]; ring
      rw [ite_eq_left hgh, ite_eq_right (hg.symm ▸ hβ_ne), ite_eq_right (hh.symm ▸ hβ_ne), h2z]
  have hξ_cont : Continuous ξFun := by
    let hom : Gal(Ω/L) →* Multiplicative QZ :=
      MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (ξFun g)) (fun g h ↦ by
        simp [hξ_mul, ofAdd_add])
    have h_open_ker : hom.ker.IsOpen := by
      have h_eq : (hom.ker : Set Gal(Ω/L)) = (MulAction.stabilizer Gal(Ω/L) β : Set Gal(Ω/L)) := by
        ext g
        simp only [SetLike.mem_coe, MonoidHom.mem_ker, MulAction.mem_stabilizer_iff, hom,
          MonoidHom.mk'_apply, ofAdd_eq_one, ξFun]
        by_cases hgb : g • β = β <;> simp [hgb, hz2_ne]
      change IsOpen (hom.ker : Set Gal(Ω/L))
      rw [h_eq]
      exact (inferInstance : IsProGalois Gal(Ω/L) L Ω).isOpen_stabilizer β
    exact continuous_toAdd.comp (Continuous.of_isOpen_ker hom h_open_ker)
  let ξ : QZChar Gal(Ω/L) := ⟨ξFun, hξ_cont, hξ_mul⟩
  have hξ_two (g : Gal(Ω/L)) : 2 • (ξ : Gal(Ω/L) → QZ) g = 0 := by
    change 2 • ξFun g = 0
    dsimp only [ξFun]
    split_ifs
    · simp
    · exact hz2_two
  have hξ_sq_lift (a : TopologicalAbelianization Gal(Ω/L)) :
      (QZChar.abelianLift ξ a) ^ 2 = 1 := by
    induction a using QuotientGroup.induction_on with
    | H g =>
      rw [← map_pow]
      change QZChar.toHom ξ (g ^ 2) = 1
      rw [map_pow, QZChar.toHom_apply, ← ofAdd_nsmul, hξ_two g, ofAdd_zero]
  have hα_L_ne : (α : L) ≠ 0 := fun h0 ↦ hα (Subtype.ext h0)
  let x : Lˣ := Units.mk0 (α : L) hα_L_ne
  have hξ_conj : ∀ c : Gal(Ω/L), IsComplexConj c → (ξ : Gal(Ω/L) → QZ) c ≠ 0 := by
    intro g hg
    obtain ⟨j, hj⟩ := hg
    have hreal : NumberField.ComplexEmbedding.IsReal (j.comp (algebraMap L Ω)) :=
      Cohomology.isReal_comp_algebraMap hj
    have hδ_re : 0 < (j (algebraMap L Ω (δ : L))).re := hδ_pos (j.comp (algebraMap L Ω))
    have hδ_im : (j (algebraMap L Ω (δ : L))).im = 0 :=
      Complex.conj_eq_iff_im.1
        (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) (δ : L))
    have hne_fix : g • β ≠ β := by
      intro hfix
      have hfix2 : g • (2 * β - 1) = 2 * β - 1 := by
        change g (2 * β - 1) = 2 * β - 1
        rw [map_sub, map_mul, map_ofNat, map_one]
        exact congrArg (fun t ↦ 2 * t - 1) hfix
      have hconj : star (j (2 * β - 1)) = j (2 * β - 1) := by
        rw [← hj, hfix2]
      have him : (j (2 * β - 1)).im = 0 := Complex.conj_eq_iff_im.1 hconj
      have hsq : j (2 * β - 1) ^ 2 = -j (algebraMap L Ω (δ : L)) := by
        rw [← map_pow, h2β_sq, map_neg]
      have hre := congrArg Complex.re hsq
      simp only [sq, Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re] at hre
      nlinarith
    change (if g • β = β then 0 else z2) ≠ 0
    rw [ite_eq_right hne_fix]
    exact hz2_ne
  have h_rec_prod :
      ∏ᶠ v : FinPlace L, QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x))) =
        QZChar.abelianLift ξ (artinMap Gal(Ω/L) (principalIdele x)) :=
    (abelianLift_artinMap_eq_finprod ξ (principalIdele x)).symm
  have hβ_int : IsIntegral ℤ β := by
    let cΩ : Ω := algebraMap L Ω (c : L)
    have h_int_c : IsIntegral ℤ cΩ :=
      (NumberField.RingOfIntegers.isIntegral_coe c).map (algebraMap L Ω).toIntAlgHom
    let R := Algebra.adjoin ℤ ({cΩ} : Set Ω)
    have hR_int : Algebra.IsIntegral ℤ R := ⟨fun y ↦ by
      have : IsIntegral ℤ (y : Ω) := Algebra.adjoin_induction
        (fun _ h ↦ by rcases Set.mem_singleton_iff.1 h with rfl; exact h_int_c)
        (fun r ↦ isIntegral_algebraMap)
        (fun _ _ _ _ ha hb ↦ ha.add hb)
        (fun _ _ _ _ ha hb ↦ ha.mul hb) y.2
      exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ R Ω) Subtype.val_injective).1 this⟩
    have h_alg : IsIntegral R β :=
      ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C ⟨cΩ, Algebra.subset_adjoin rfl⟩,
        by
          have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial R).Monic :=
            (Polynomial.monic_X_pow 2).sub_of_left (by rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide)
          refine h1.add_of_left ?_
          rw [Polynomial.degree_sub_eq_left_of_degree_lt]
          · rw [Polynomial.degree_X_pow]; exact Polynomial.degree_C_le.trans_lt (by decide)
          · rw [Polynomial.degree_X, Polynomial.degree_X_pow]; decide,
        by simpa [cΩ] using hβ_eq⟩
    exact isIntegral_trans (R := ℤ) (A := R) _ h_alg
  let s : Multiset (Ideal (𝓞 L)) := UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α})
  have hα_span_ne : Ideal.span {α} ≠ ⊥ := mt Ideal.span_singleton_eq_bot.1 hα
  have hs_prod : s.prod = Ideal.span {α} :=
    associated_iff_eq.1 (UniqueFactorizationMonoid.prod_normalizedFactors hα_span_ne)
  have h_local_dvd (hα_mod : α - 1 ∈ Ideal.span {δ}) (v : FinPlace L) (hδ_mem : δ ∈ v.asIdeal) :
      QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x))) = 1 := by
    have h2_not : (2 : 𝓞 L) ∉ v.asIdeal := by
      intro h2
      have h4_mem : (4 : 𝓞 L) ∈ v.asIdeal := by
        rw [show (4 : 𝓞 L) = 2 * 2 by norm_num]
        exact v.asIdeal.mul_mem_right 2 h2
      have h1δ_mem : 1 + δ ∈ v.asIdeal := by
        rw [hc_eq]
        exact v.asIdeal.mul_mem_right c h4_mem
      have h1_mem : (1 : 𝓞 L) ∈ v.asIdeal := by
        simpa using v.asIdeal.sub_mem h1δ_mem hδ_mem
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have h2_val : Valued.v (2 : LocField v) = 1 := by
      have h_coe : (2 : LocField v) = algebraMap L (LocField v) (algebraMap (𝓞 L) L (2 : 𝓞 L)) := by
        rw [map_ofNat, map_ofNat]
      rw [h_coe, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
      exact v.intValuation_eq_one_iff.2 h2_not
    have hα_sub : Valued.v ((ideleAt v (principalIdele x) : LocField v) - 1) < 1 := by
      have h_idele : ((ideleAt v (principalIdele x) : (LocField v)ˣ) : LocField v) =
          algebraMap L (LocField v) (x : L) := rfl
      have h_eq : ((ideleAt v (principalIdele x) : (LocField v)ˣ) : LocField v) - 1 =
          algebraMap L (LocField v) (algebraMap (𝓞 L) L (α - 1 : 𝓞 L)) := by
        rw [h_idele, map_sub, map_one, map_sub, map_one]; rfl
      rw [h_eq, v_algebraMap_eq_valuation, v.valuation_of_algebraMap]
      have h_mem : α - 1 ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem v.asIdeal).2 hδ_mem hα_mod
      exact (v.intValuation_lt_one_iff_mem (α - 1)).2 h_mem
    obtain ⟨u, hu⟩ := exists_sq_eq_of_val_sub_one_lt_one v h2_val hα_sub
    have hu_eq : u ^ 2 = ideleAt v (principalIdele x) := Units.ext (by simpa using hu)
    rw [← hu_eq, map_pow, map_pow]
    exact hξ_sq_lift _
  have h_local_not_dvd (v : FinPlace L) (hδ_not : δ ∉ v.asIdeal) :
      QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x))) =
        Multiplicative.ofAdd
          ((s.count v.asIdeal) • (if quadCharPrime L δ v = 1 then (0 : QZ) else z2)) := by
    let A : ValuationSubring Ω := placeOver v
    have hAv : IsPlaceOver A v := v.isPlaceOver_placeOver
    have hA_mem_of_int {w : Ω} (hw : IsIntegral ℤ w) : w ∈ A :=
      Subring.isIntegrallyClosedIn_iff.mp inferInstance hw.tower_top
    have hA_val_of_int {w : Ω} (hw : IsIntegral ℤ w) : A.valuation w ≤ 1 :=
      (A.valuation_le_one_iff w).2 (hA_mem_of_int hw)
    have hA_mem_max_iff (w : A) : w ∈ IsLocalRing.maximalIdeal A ↔ A.valuation w.val < 1 := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      constructor
      · intro hnu
        have hle : A.valuation w.val ≤ 1 := (A.valuation_le_one_iff w.val).2 w.2
        refine lt_of_le_of_ne hle fun h1 ↦ hnu ?_
        have hw_ne : w.val ≠ 0 := fun h0 ↦ by simp [h0] at h1
        have hinv_mem : w.val⁻¹ ∈ A := (A.valuation_le_one_iff w.val⁻¹).1 (by rw [map_inv₀, h1, inv_one])
        exact isUnit_iff_exists_inv.2 ⟨⟨w.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ hw_ne)⟩
      · intro hlt ⟨u, hu⟩
        have h1 : A.valuation ((u : A) : Ω) * A.valuation (((u⁻¹ : Aˣ) : A) : Ω) = 1 := by
          rw [← map_mul, ← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one, map_one]
        have h2 : A.valuation (((u⁻¹ : Aˣ) : A) : Ω) ≤ 1 :=
          (A.valuation_le_one_iff _).2 ((u⁻¹ : Aˣ) : A).2
        rw [hu] at h1
        have h_lt : A.valuation w.val * A.valuation (((u⁻¹ : Aˣ) : A) : Ω) < 1 :=
          (mul_le_mul_of_nonneg_left h2 bot_le).trans_lt (by simpa using hlt)
        exact h_lt.ne h1
    have hβ_mem : β ∈ A := hA_mem_of_int hβ_int
    have hβ_le : A.valuation β ≤ 1 := (A.valuation_le_one_iff β).2 hβ_mem
    have h2β_val : A.valuation (2 * β - 1) = 1 := by
      have hδ_val : A.valuation (algebraMap L Ω (δ : L)) = 1 := by
        have h_le : A.valuation (algebraMap L Ω (δ : L)) ≤ 1 :=
          hA_val_of_int ((NumberField.RingOfIntegers.isIntegral_coe δ).map (algebraMap L Ω).toIntAlgHom)
        have h_not_lt : ¬A.valuation (algebraMap L Ω (δ : L)) < 1 := by
          intro hlt
          exact hδ_not ((hAv δ).1 hlt)
        exact le_antisymm h_le (not_lt.1 h_not_lt)
      have hsq : (A.valuation (2 * β - 1)) ^ 2 = 1 := by
        rw [← map_pow, h2β_sq, Valuation.map_neg, hδ_val]
      by_contra hne
      have h2_val_le : A.valuation (2 : Ω) ≤ 1 :=
        hA_val_of_int (show IsIntegral ℤ (algebraMap ℤ Ω 2) from isIntegral_algebraMap)
      have h_le1 : A.valuation (2 * β - 1) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le ((map_mul _ _ _).le.trans
          (mul_le_one' h2_val_le hβ_le)) (by simp))
      have h_lt1 : A.valuation (2 * β - 1) < 1 := lt_of_le_of_ne h_le1 hne
      have h_sq_lt : (A.valuation (2 * β - 1)) ^ 2 < 1 := by
        rw [sq]
        exact (mul_le_mul_of_nonneg_left h_lt1.le bot_le).trans_lt (by simpa using h_lt1)
      exact h_sq_lt.ne hsq
    have h_eq_of_lt {g : Gal(Ω/L)} (h_lt : A.valuation (g • β - β) < 1) : g • β = β := by
      rcases h_gal_or g with h1 | h2
      · exact h1
      · exfalso
        have h_sub : g • β - β = -(2 * β - 1) := by rw [h2]; ring
        rw [h_sub, Valuation.map_neg, h2β_val] at h_lt
        exact lt_irrefl _ h_lt
    have h_unr : inertiaGroup Gal(Ω/L) A ≤ QZChar.ker ξ := by
      intro g hg
      rw [QZChar.mem_ker_iff]
      have h_lt : A.valuation (g • β - β) < 1 := by
        simpa [pow_one] using hg.2 β hβ_le
      have h_fix : g • β = β := h_eq_of_lt h_lt
      change (if g • β = β then 0 else z2) = 0
      rw [ite_eq_left h_fix]
    obtain ⟨frob, hfrob⟩ := hAv.exists_isFrob Gal(Ω/L)
    have h_art := hAv.abelianLift_artinAt_of_inertiaGroup_le_ker (χ := ξ) h_unr hfrob x
    have h_val_log : -(v.valuation L (x : L)).log = (s.count v.asIdeal : ℤ) := by
      set e : ℕ := s.count v.asIdeal
      have h_mem_e : α ∈ v.asIdeal ^ e := by
        rw [← Ideal.dvd_span_singleton]
        have h_rep : Multiset.replicate e v.asIdeal ≤ s := Multiset.le_count_iff_replicate_le.1 le_rfl
        have h_dvd : (Multiset.replicate e v.asIdeal).prod ∣ s.prod := Multiset.prod_dvd_prod_of_le h_rep
        rwa [Multiset.prod_replicate, hs_prod] at h_dvd
      have h_not_e1 : α ∉ v.asIdeal ^ (e + 1) := by
        intro hmem
        have h_dvd : v.asIdeal ^ (e + 1) ∣ Ideal.span {α} := Ideal.dvd_span_singleton.2 hmem
        obtain ⟨J, hJ⟩ := h_dvd
        have hJ_ne : J ≠ ⊥ := fun h0 ↦ hα_span_ne (by simp [hJ, h0])
        have hnf_pow : UniqueFactorizationMonoid.normalizedFactors (v.asIdeal ^ (e + 1)) =
            Multiset.replicate (e + 1) v.asIdeal := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow,
            UniqueFactorizationMonoid.normalizedFactors_irreducible v.irreducible,
            normalize_eq, Multiset.nsmul_singleton]
        have h_cnt : e + 1 ≤ s.count v.asIdeal := by
          rw [show s = UniqueFactorizationMonoid.normalizedFactors (Ideal.span {α}) from rfl, hJ,
            UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ v.ne_bot) hJ_ne,
            hnf_pow, Multiset.count_add, Multiset.count_replicate_self]
          exact Nat.le_add_right _ _
        omega
      have h_le : v.intValuation α ≤ WithZero.exp (-(e : ℤ)) :=
        (v.intValuation_le_pow_iff_mem α e).2 h_mem_e
      have h_gt : WithZero.exp (-((e + 1 : ℕ) : ℤ)) < v.intValuation α := by
        by_contra hle
        push Not at hle
        exact h_not_e1 ((v.intValuation_le_pow_iff_mem α (e + 1)).1 hle)
      have h_ne0 : v.intValuation α ≠ 0 :=
        ne_of_gt (lt_trans WithZero.exp_pos h_gt)
      have h_eq_exp : v.valuation L (x : L) = WithZero.exp (v.valuation L (x : L)).log :=
        (WithZero.exp_log (by simpa [x, v.valuation_of_algebraMap] using h_ne0)).symm
      rw [show (x : L) = algebraMap (𝓞 L) L α from rfl, v.valuation_of_algebraMap] at h_eq_exp ⊢
      rw [h_eq_exp, WithZero.exp_le_exp] at h_le
      rw [h_eq_exp, WithZero.exp_lt_exp] at h_gt
      omega
    have h_frob_iff : frob • β = β ↔ quadCharPrime L δ v = 1 := by
      have h_qcp : quadCharPrime L δ v = 1 ↔ ∃ r : 𝓞 L, r ^ 2 - r + c ∈ v.asIdeal := by
        rw [quadCharPrime, ite_eq_right hδ_not, dite_eq_left hδ_4]
        split_ifs with hex
        · exact ⟨fun _ ↦ hex, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h hex⟩
      rw [h_qcp]
      constructor
      · intro hfrobβ
        have h_pow_lt : A.valuation (β ^ v.q - β) < 1 := by
          have h1 := hfrob.valuation_sub_pow_lt_one hβ_le
          rw [hfrobβ, ← Valuation.map_neg, neg_sub] at h1
          exact h1
        let κ := IsLocalRing.ResidueField A
        let resA : A →+* κ := IsLocalRing.residue A
        let resL : 𝓞 L →+* κ := resA.comp
          { toFun r := ⟨algebraMap L Ω (r : L), hA_mem_of_int
              ((NumberField.RingOfIntegers.isIntegral_coe r).map (algebraMap L Ω).toIntAlgHom)⟩
            map_one' := Subtype.ext (by simp)
            map_mul' _ _ := Subtype.ext (by simp)
            map_zero' := Subtype.ext (by simp)
            map_add' _ _ := Subtype.ext (by simp) }
        have h_ker_resL : RingHom.ker resL = v.asIdeal := by
          ext r
          rw [RingHom.mem_ker]
          change IsLocalRing.residue A ⟨algebraMap L Ω (r : L), _⟩ = 0 ↔ r ∈ v.asIdeal
          rw [IsLocalRing.residue_eq_zero_iff, hA_mem_max_iff]
          exact hAv r
        let emb : (𝓞 L ⧸ v.asIdeal) →+* κ := Ideal.Quotient.lift v.asIdeal resL fun r hr ↦
          (RingHom.mem_ker.1 (h_ker_resL.symm ▸ hr))
        have hemb_inj : Function.Injective emb := by
          rw [injective_iff_map_eq_zero]
          intro y hy
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          rw [Ideal.Quotient.eq_zero_iff_mem, ← h_ker_resL, RingHom.mem_ker]
          exact hy
        have : Fintype (𝓞 L ⧸ v.asIdeal) := Fintype.ofFinite _
        have h_card : Fintype.card (𝓞 L ⧸ v.asIdeal) = v.q := by
          rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
        let b_res : κ := resA ⟨β, hβ_mem⟩
        have hb_pow : b_res ^ v.q - b_res = 0 := by
          have h1 : resA ⟨β ^ v.q - β, A.sub_mem (A.pow_mem hβ_mem v.q) hβ_mem⟩ = 0 := by
            rw [IsLocalRing.residue_eq_zero_iff, hA_mem_max_iff]
            exact h_pow_lt
          have hsub : (⟨β ^ v.q - β, A.sub_mem (A.pow_mem hβ_mem v.q) hβ_mem⟩ : A) =
              ⟨β, hβ_mem⟩ ^ v.q - ⟨β, hβ_mem⟩ := Subtype.ext (by simp)
          rw [hsub, map_sub, map_pow] at h1
          exact h1
        let P : Polynomial κ := ∏ y : 𝓞 L ⧸ v.asIdeal, (Polynomial.X - Polynomial.C (emb y))
        have hP_dvd : P ∣ Polynomial.X ^ v.q - Polynomial.X := by
          refine Finset.prod_dvd_of_coprime (fun y₁ _ y₂ _ hne ↦ ?_) fun y _ ↦ ?_
          · exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
              (isUnit_iff_ne_zero.2 (sub_ne_zero.2 (fun heq ↦ hne (hemb_inj heq))))
          · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
              Polynomial.eval_X_pow, Polynomial.eval_X, ← map_pow, ← map_sub]
            have hy_pow : y ^ v.q = y := by
              rw [← h_card]; exact FiniteField.pow_card y
            rw [hy_pow, sub_self, map_zero]
        have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun y _ ↦ Polynomial.monic_X_sub_C _
        have hP_deg : P.natDegree = v.q := by
          rw [Polynomial.natDegree_prod_of_monic _ _ fun y _ ↦ Polynomial.monic_X_sub_C _]
          simp [h_card]
        have hQ_monic : (Polynomial.X ^ v.q - Polynomial.X : Polynomial κ).Monic :=
          (Polynomial.monic_X_pow v.q).sub_of_left (by
            rw [Polynomial.degree_X, Polynomial.degree_X_pow]
            exact_mod_cast v.one_lt_q)
        have hQ_deg : (Polynomial.X ^ v.q - Polynomial.X : Polynomial κ).natDegree = v.q := by
          rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow v.q
          · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact v.one_lt_q
        have hPQ : P = Polynomial.X ^ v.q - Polynomial.X := by
          obtain ⟨R, hR⟩ := hP_dvd
          have hR_ne : R ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hR, h0, mul_zero])
          have hR_deg : R.natDegree = 0 := by
            have := congrArg Polynomial.natDegree hR
            rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at this
            omega
          have hR_monic : R.Monic := by
            have := congrArg Polynomial.leadingCoeff hR
            rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at this
            exact this.symm
          have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hR_monic hR_deg
          rw [hR, hR1, mul_one]
        have h_eval0 : P.eval b_res = 0 := by rw [hPQ]; simpa using hb_pow
        rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h_eval0
        obtain ⟨y, -, hy⟩ := h_eval0
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hr_mem : algebraMap L Ω (r : L) ∈ A :=
          hA_mem_of_int ((NumberField.RingOfIntegers.isIntegral_coe r).map (algebraMap L Ω).toIntAlgHom)
        have h_sub_res : resA ⟨β - algebraMap L Ω (r : L), A.sub_mem hβ_mem hr_mem⟩ = 0 := by
          have hsub : (⟨β - algebraMap L Ω (r : L), A.sub_mem hβ_mem hr_mem⟩ : A) =
              ⟨β, hβ_mem⟩ - ⟨algebraMap L Ω (r : L), hr_mem⟩ := Subtype.ext rfl
          rw [hsub, map_sub]
          simpa [b_res, resL, emb] using hy
        have h_sub_lt : A.valuation (β - algebraMap L Ω (r : L)) < 1 := by
          rwa [IsLocalRing.residue_eq_zero_iff, hA_mem_max_iff] at h_sub_res
        refine ⟨r, (hAv (r ^ 2 - r + c)).1 ?_⟩
        have h_fac : algebraMap L Ω ((r ^ 2 - r + c : 𝓞 L) : L) =
            (algebraMap L Ω (r : L) - β) * (algebraMap L Ω (r : L) - (1 - β)) := by
          change algebraMap L Ω (algebraMap (𝓞 L) L (r ^ 2 - r + c)) = _
          simp only [map_add, map_sub, map_pow]
          linear_combination hβ_eq
        rw [h_fac, map_mul]
        have h1_lt : A.valuation (algebraMap L Ω (r : L) - β) < 1 := by
          rwa [← Valuation.map_neg, neg_sub]
        have h2_le : A.valuation (algebraMap L Ω (r : L) - (1 - β)) ≤ 1 :=
          (Valuation.map_sub _ _ _).trans (max_le
            (hA_val_of_int ((NumberField.RingOfIntegers.isIntegral_coe r).map (algebraMap L Ω).toIntAlgHom))
            ((Valuation.map_sub _ _ _).trans (max_le (by simp) hβ_le)))
        exact (mul_le_mul_of_nonneg_left h2_le bot_le).trans_lt (by simpa using h1_lt)
      · rintro ⟨r, hr⟩
        have h_fac : algebraMap L Ω ((r ^ 2 - r + c : 𝓞 L) : L) =
            (algebraMap L Ω (r : L) - β) * (algebraMap L Ω (r : L) - (1 - β)) := by
          change algebraMap L Ω (algebraMap (𝓞 L) L (r ^ 2 - r + c)) = _
          simp only [map_add, map_sub, map_pow]
          linear_combination hβ_eq
        have h_prod_lt : A.valuation ((algebraMap L Ω (r : L) - β) *
            (algebraMap L Ω (r : L) - (1 - β))) < 1 := by
          rw [← h_fac]
          exact (hAv (r ^ 2 - r + c)).2 hr
        rw [map_mul] at h_prod_lt
        have h_smul_lt (w : Ω) : A.valuation (frob • w) < 1 ↔ A.valuation w < 1 := by
          have h_lt_iff (z : Ω) : A.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ A := by
            by_cases hz : z = 0
            · simp [hz]
            · simp only [hz, false_or, ← A.valuation_le_one_iff, map_inv₀, not_le]
              constructor
              · intro h
                have hpos : 0 < A.valuation z := zero_lt_iff.2 (by simpa [Valuation.zero_iff] using hz)
                exact one_lt_inv₀ hpos |>.2 h
              · intro h
                have hpos : 0 < A.valuation z := zero_lt_iff.2 (by simpa [Valuation.zero_iff] using hz)
                exact (one_lt_inv₀ hpos).1 h
          rw [h_lt_iff, h_lt_iff]
          have h_mem_inv : (frob • w)⁻¹ ∈ A ↔ w⁻¹ ∈ A := by
            have hinv : (frob • w)⁻¹ = frob • w⁻¹ := by
              change (frob w)⁻¹ = frob w⁻¹; exact (map_inv₀ frob w).symm
            rw [hinv]
            exact mem_decompGroup_iff.1 hfrob.mem_decompGroup w⁻¹
          have h_zero : frob • w = 0 ↔ w = 0 := by
            change frob w = 0 ↔ w = 0; exact map_eq_zero_iff frob frob.injective
          rw [h_zero, h_mem_inv]
        by_cases h1 : A.valuation (algebraMap L Ω (r : L) - β) < 1
        · refine h_eq_of_lt ?_
          have h_split : frob • β - β = (algebraMap L Ω (r : L) - β) -
              frob • (algebraMap L Ω (r : L) - β) := by
            simp only [smul_sub, AlgEquiv.smul_def, AlgEquiv.commutes]; ring
          rw [h_split]
          exact (Valuation.map_sub _ _ _).trans_lt (max_lt h1 ((h_smul_lt _).2 h1))
        · have h2 : A.valuation (algebraMap L Ω (r : L) - (1 - β)) < 1 := by
            by_contra h2_ge
            push Not at h1 h2_ge
            have : 1 ≤ A.valuation (algebraMap L Ω (r : L) - β) *
                A.valuation (algebraMap L Ω (r : L) - (1 - β)) := one_le_mul_of_one_le_of_one_le h1 h2_ge
            exact not_lt.2 this h_prod_lt
          refine h_eq_of_lt ?_
          have h_split : frob • β - β = frob • (algebraMap L Ω (r : L) - (1 - β)) -
              (algebraMap L Ω (r : L) - (1 - β)) := by
            simp only [smul_sub, smul_one, AlgEquiv.smul_def, AlgEquiv.commutes]; ring
          rw [h_split]
          exact (Valuation.map_sub _ _ _).trans_lt (max_lt ((h_smul_lt _).2 h2) h2)
    rw [h_art]
    congr 1
    have h_val_ξ : (ξ : Gal(Ω/L) → QZ) frob = if quadCharPrime L δ v = 1 then 0 else z2 := by
      change (if frob • β = β then 0 else z2) = _
      rw [h_frob_iff]
    rw [h_val_ξ]
    have h_neg_smul : (v.valuation L (x : L)).log • (if quadCharPrime L δ v = 1 then (0 : QZ) else z2) =
        (-(v.valuation L (x : L)).log) • (if quadCharPrime L δ v = 1 then (0 : QZ) else z2) := by
      split_ifs
      · simp
      · have h_neg_z2 : -z2 = z2 := by
          rw [neg_eq_iff_add_eq_zero, ← two_nsmul]; exact hz2_two
        rw [neg_zsmul, ← zsmul_neg, h_neg_z2]
    rw [h_neg_smul, h_val_log, natCast_zsmul]
  have hδ_not_mem_s (P : Ideal (𝓞 L)) (hP : P ∈ s) : δ ∉ P := by
    intro hδP
    have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
    have hαP : α ∈ P :=
      Ideal.dvd_span_singleton.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hP)
    rcases hcase with hα_mod | ⟨hδ_prime, hα_not, -, -⟩
    · have hα1P : α - 1 ∈ P := (Ideal.span_singleton_le_iff_mem P).2 hδP hα_mod
      have h1P : (1 : 𝓞 L) ∈ P := by simpa using P.sub_mem hαP hα1P
      exact (Ideal.isPrime_of_prime hP_prime).ne_top (Ideal.eq_top_of_isUnit_mem _ h1P isUnit_one)
    · have hle : Ideal.span {δ} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hδP
      have hmax : (Ideal.span {δ}).IsMaximal :=
        hδ_prime.isMaximal (Ideal.span_singleton_eq_bot.not.2 hδ_ne)
      have hEq : Ideal.span {δ} = P := hmax.eq_of_le (Ideal.isPrime_of_prime hP_prime).ne_top hle
      exact hα_not (hEq ▸ hαP)
  let S : Finset (FinPlace L) := s.toFinset.attach.image fun P ↦
    let hP := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.1 P.2)
    ⟨P.1, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
  let N_inert : ℕ := ∑ v ∈ S, if quadCharPrime L δ v = 1 then 0 else s.count v.asIdeal
  have h_prod_eq :
      ∏ v ∈ S, QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x))) =
        Multiplicative.ofAdd (N_inert • z2) := by
    have h_each (v : FinPlace L) (hv : v ∈ S) :
        QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x))) =
          Multiplicative.ofAdd ((if quadCharPrime L δ v = 1 then 0 else s.count v.asIdeal) • z2) := by
      obtain ⟨⟨P, hP⟩, -, rfl⟩ := Finset.mem_image.1 hv
      rw [h_local_not_dvd _ (hδ_not_mem_s P (Multiset.mem_toFinset.1 hP))]
      split_ifs <;> simp
    rw [Finset.prod_congr rfl h_each, ← ofAdd_sum]
    congr 1
    dsimp only [N_inert]
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_nsmul, ih]
  have h_eval : quadCharFun L δ (Ideal.span {α}) = (-1 : ℂ) ^ N_inert := by
    rw [quadCharFun, ite_eq_right hα_span_ne]
    change (s.map (HeightOneSpectrum.asIdeal.extend (quadCharPrime L δ) 0)).prod = _
    have h_ms_prod (t : Multiset (Ideal (𝓞 L))) (f : Ideal (𝓞 L) → ℂ) :
        (t.map f).prod = ∏ P ∈ t.toFinset, f P ^ t.count P := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, ih]
        by_cases ha : a ∈ t
        · have htf : (a ::ₘ t).toFinset = t.toFinset := by
            ext x
            simp only [Multiset.mem_toFinset, Multiset.mem_cons]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ ha) id, Or.inr⟩
          rw [htf, ← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.2 ha),
            ← Finset.mul_prod_erase t.toFinset _ (Multiset.mem_toFinset.2 ha),
            Multiset.count_cons_self, _root_.pow_succ', mul_assoc]
          congr 2
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hb)]
        · have htf : (a ::ₘ t).toFinset = insert a t.toFinset := Multiset.toFinset_cons a t
          rw [htf, Finset.prod_insert (by simpa using ha), Multiset.count_cons_self,
            Multiset.count_eq_zero.2 ha, pow_one]
          congr 1
          refine Finset.prod_congr rfl fun b hb ↦ ?_
          have hba : b ≠ a := fun h ↦ ha (h ▸ Multiset.mem_toFinset.1 hb)
          rw [Multiset.count_cons_of_ne hba]
    rw [h_ms_prod]
    have h_inj : ∀ a ∈ s.toFinset.attach, ∀ b ∈ s.toFinset.attach,
        (⟨a.1, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor a.1 (Multiset.mem_toFinset.1 a.2)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor a.1 (Multiset.mem_toFinset.1 a.2)).ne_zero⟩ : FinPlace L) =
        ⟨b.1, Ideal.isPrime_of_prime (UniqueFactorizationMonoid.prime_of_normalized_factor b.1 (Multiset.mem_toFinset.1 b.2)),
          (UniqueFactorizationMonoid.prime_of_normalized_factor b.1 (Multiset.mem_toFinset.1 b.2)).ne_zero⟩ → a = b := by
      intro a _ b _ hab
      exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal hab)
    rw [show N_inert = ∑ v ∈ S, if quadCharPrime L δ v = 1 then 0 else s.count v.asIdeal from rfl,
      ← Finset.prod_pow_eq_pow_sum, Finset.prod_image h_inj]
    rw [← Finset.prod_attach s.toFinset]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    let hP_pr := UniqueFactorizationMonoid.prime_of_normalized_factor P.1 (Multiset.mem_toFinset.1 P.2)
    let vP : FinPlace L := ⟨P.1, Ideal.isPrime_of_prime hP_pr, hP_pr.ne_zero⟩
    have h_ext : HeightOneSpectrum.asIdeal.extend (quadCharPrime L δ) 0 P.1 = quadCharPrime L δ vP :=
      HeightOneSpectrum.asIdeal_injective.extend_apply _ _ vP
    rw [h_ext]
    have hδ_not : δ ∉ vP.asIdeal := hδ_not_mem_s P.1 (Multiset.mem_toFinset.1 P.2)
    have hval : quadCharPrime L δ vP = 1 ∨ quadCharPrime L δ vP = -1 := by
      rw [quadCharPrime, ite_eq_right hδ_not, dite_eq_left hδ_4]
      split_ifs <;> simp
    change quadCharPrime L δ vP ^ s.count P.1 =
      (-1 : ℂ) ^ (if quadCharPrime L δ vP = 1 then 0 else s.count P.1)
    rcases hval with h1 | hm1
    · rw [h1, ite_eq_left rfl, one_pow, pow_zero]
    · rw [hm1, ite_eq_right (by norm_num)]
  have h_even_iff (n : ℕ) : Even n ↔ Multiplicative.ofAdd (n • z2) = 1 := by
    rw [ofAdd_eq_one, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    constructor
    · intro h0
      have h_eq : QZ.ofZMod 2 (n : ZMod 2) = n • z2 := by
        dsimp only [z2]; rw [← map_nsmul, nsmul_eq_mul, mul_one]
      rw [← h_eq, h0, map_zero]
    · intro h0
      apply QZ.ofZMod_injective (n := 2)
      rw [map_zero]
      have h_eq : QZ.ofZMod 2 (n : ZMod 2) = n • z2 := by
        dsimp only [z2]; rw [← map_nsmul, nsmul_eq_mul, mul_one]
      rwa [h_eq]
  constructor
  · intro hα_mod
    have h_supp : Function.mulSupport
        (fun v : FinPlace L ↦
          QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x)))) ⊆
        (S : Set (FinPlace L)) := by
      intro v hv
      simp only [Function.mem_mulSupport] at hv
      by_cases hδv : δ ∈ v.asIdeal
      · exact absurd (h_local_dvd hα_mod v hδv) hv
      · have hcnt_ne : s.count v.asIdeal ≠ 0 := by
          intro h0
          apply hv
          rw [h_local_not_dvd v hδv, h0, zero_smul, ofAdd_zero]
        have hv_mem : v.asIdeal ∈ s := Multiset.count_pos.1 (Nat.pos_of_ne_zero hcnt_ne)
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨v.asIdeal, Multiset.mem_toFinset.2 hv_mem⟩, Finset.mem_attach _ _, rfl⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ h_supp, h_prod_eq] at h_rec_prod
    have h_iff : Even N_inert ↔ 0 < Algebra.norm ℚ (α : L) := by
      rw [h_even_iff, h_rec_prod]
      exact abelianLift_artinMap_principalIdele_eq_one_iff hξ_conj x
    rw [h_eval]
    by_cases hpos : 0 < Algebra.norm ℚ (α : L)
    · rw [ite_eq_left hpos, (h_iff.2 hpos).neg_one_pow]
    · rw [ite_eq_right hpos, (Nat.not_even_iff_odd.1 (mt h_iff.1 hpos)).neg_one_pow]
  · intro hδ_prime hα_not hα_pos hα_nsq
    have hδ_ne_bot : Ideal.span {δ} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hδ_ne
    let v_δ : FinPlace L := ⟨Ideal.span {δ}, hδ_prime, hδ_ne_bot⟩
    have hvδ_unique (v : FinPlace L) (hδv : δ ∈ v.asIdeal) : v = v_δ := by
      have hmax : (Ideal.span {δ}).IsMaximal := hδ_prime.isMaximal hδ_ne_bot
      exact HeightOneSpectrum.ext
        (hmax.eq_of_le v.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem v.asIdeal).2 hδv)).symm
    have hvδ_not_mem_S : v_δ ∉ S := by
      intro hmem
      obtain ⟨⟨P, hP⟩, -, hEq⟩ := Finset.mem_image.1 hmem
      have hP_eq : P = Ideal.span {δ} := congrArg HeightOneSpectrum.asIdeal hEq
      exact hδ_not_mem_s P (Multiset.mem_toFinset.1 hP) (hP_eq ▸ Ideal.subset_span rfl)
    have h_supp : Function.mulSupport
        (fun v : FinPlace L ↦
          QZChar.abelianLift ξ (artinAt Gal(Ω/L) v (ideleAt v (principalIdele x)))) ⊆
        ((insert v_δ S : Finset (FinPlace L)) : Set (FinPlace L)) := by
      intro v hv
      simp only [Function.mem_mulSupport] at hv
      rw [Finset.coe_insert, Set.mem_insert_iff]
      by_cases hδv : δ ∈ v.asIdeal
      · exact Or.inl (hvδ_unique v hδv)
      · right
        have hcnt_ne : s.count v.asIdeal ≠ 0 := by
          intro h0
          apply hv
          rw [h_local_not_dvd v hδv, h0, zero_smul, ofAdd_zero]
        have hv_mem : v.asIdeal ∈ s := Multiset.count_pos.1 (Nat.pos_of_ne_zero hcnt_ne)
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨⟨v.asIdeal, Multiset.mem_toFinset.2 hv_mem⟩, Finset.mem_attach _ _, rfl⟩
    rw [finprod_eq_prod_of_mulSupport_subset _ h_supp, Finset.prod_insert hvδ_not_mem_S, h_prod_eq,
      artinMap_principalIdele_eq_one_of_isTotallyPositive hα_pos, map_one] at h_rec_prod
    -- Identify `ξ = quadQZChar (-δ)` and evaluate the local factor at `v_δ` via Hilbert symbol.
    have hnegδ_ne : (-(δ : L)) ≠ 0 := neg_ne_zero.2 (fun h0 ↦ hδ_ne (Subtype.ext h0))
    let a_δ : Lˣ := Units.mk0 (-(δ : L)) hnegδ_ne
    have hξ_eq : ξ = quadQZChar a_δ := by
      ext g
      have hsq : (2 * β - 1) ^ 2 = algebraMap L Ω a_δ.val := by
        simpa [a_δ, map_neg] using h2β_sq
      rw [quadQZChar_apply_of_sq_eq hsq g]
      have h_iff : g • (2 * β - 1) = 2 * β - 1 ↔ g • β = β := by
        constructor
        · intro h
          change g (2 * β - 1) = 2 * β - 1 at h
          rw [map_sub, map_mul, map_ofNat, map_one] at h
          have h2 : (2 : Ω) * (g β - β) = 0 := by linear_combination h
          exact sub_eq_zero.1 ((_root_.mul_eq_zero.1 h2).resolve_left two_ne_zero)
        · intro h
          change g (2 * β - 1) = 2 * β - 1
          rw [map_sub, map_mul, map_ofNat, map_one]
          exact congrArg (fun t ↦ 2 * t - 1) h
      change (if g • β = β then 0 else z2) = if g • (2 * β - 1) = 2 * β - 1 then 0 else QZ.ofZMod 2 1
      rw [h_iff]
    have h2_not : (2 : 𝓞 L) ∉ v_δ.asIdeal := by
      intro h2
      have h4_mem : (4 : 𝓞 L) ∈ v_δ.asIdeal := by
        rw [show (4 : 𝓞 L) = 2 * 2 by norm_num]
        exact v_δ.asIdeal.mul_mem_right 2 h2
      have h1δ_mem : 1 + δ ∈ v_δ.asIdeal := by
        rw [hc_eq]; exact v_δ.asIdeal.mul_mem_right c h4_mem
      have h1_mem : (1 : 𝓞 L) ∈ v_δ.asIdeal := by
        simpa using v_δ.asIdeal.sub_mem h1δ_mem (Ideal.subset_span rfl)
      exact v_δ.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1_mem isUnit_one)
    have hx_val : v_δ.valuation L x.val = 1 := by
      change v_δ.valuation L (algebraMap (𝓞 L) L α) = 1
      rw [v_δ.valuation_of_algebraMap]
      exact v_δ.intValuation_eq_one_iff.2 hα_not
    have hx_even : Even (v_δ.valuation L x.val).log := by rw [hx_val]; simp
    have haδ_val : v_δ.valuation L a_δ.val = WithZero.exp (-1 : ℤ) := by
      change v_δ.valuation L (-(algebraMap (𝓞 L) L δ)) = WithZero.exp (-1 : ℤ)
      rw [Valuation.map_neg, v_δ.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v_δ hδ_ne]
      have hmult : multiplicity v_δ.asIdeal (Ideal.span {δ}) = 1 := by
        change multiplicity v_δ.asIdeal v_δ.asIdeal = 1
        refine multiplicity_eq_of_dvd_of_not_dvd (by simp) fun hsq ↦ ?_
        rw [sq, dvd_iff_exists_eq_mul_right] at hsq
        obtain ⟨J, hJ⟩ := hsq
        have h1 : (1 : Ideal (𝓞 L)) = v_δ.asIdeal * J :=
          mul_left_cancel₀ v_δ.ne_bot (by rw [mul_one, ← mul_assoc]; exact hJ)
        exact v_δ.isPrime.ne_top (top_unique (by
          rw [← Ideal.one_eq_top, h1, mul_comm]; exact Ideal.mul_le_right))
      simp [hmult]
    let u_δ : (LocField v_δ)ˣ := ideleAt v_δ (principalIdele a_δ) * (uniformizer v_δ)⁻¹
    have hu_val : Valued.v u_δ.val = 1 := by
      dsimp only [u_δ]
      rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, v_uniformizer]
      change Valued.v (algebraMap L (LocField v_δ) a_δ.val) * (WithZero.exp (-1 : ℤ))⁻¹ = 1
      rw [v_algebraMap_eq_valuation, haδ_val, mul_inv_cancel₀ WithZero.coe_ne_zero]
    have h_hilb_eq :
        hilbertSymbol v_δ a_δ (ideleAt v_δ (principalIdele x)) =
          hilbertSymbol v_δ x (uniformizer v_δ) := by
      rw [hilbertSymbol_symm]
      have ha_decomp : ideleAt v_δ (principalIdele a_δ) = u_δ * uniformizer v_δ := by
        dsimp only [u_δ]; simp
      rw [ha_decomp, hilbertSymbol_mul_right,
        hilbertSymbol_eq_one_of_even_valuation h2_not hx_even (by rw [hu_val]; simp), one_mul]
    have h_not_sq_loc : ¬ IsSquare (algebraMap L (LocField v_δ) x.val) := by
      rintro ⟨y, hy⟩
      have hy_val : Valued.v y = 1 := by
        have hsq : Valued.v y ^ 2 = 1 := by
          rw [← map_pow, sq, ← hy, v_algebraMap_eq_valuation, hx_val]
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ((mul_le_mul_of_nonneg_right hlt.le bot_le).trans_lt (by simpa using hlt)).ne
            (by simpa [sq] using hsq)
        · exact (one_lt_mul_of_lt_of_le' hgt hgt.le).ne' (by simpa [sq] using hsq)
      -- Approximate `y` by `q_L ∈ L` with `Valued.v (q_L - y) < 1`.
      have hmem_nhds : {w : LocField v_δ | Valued.v (w - y) < (1 : WithZero (Multiplicative ℤ))} ∈ 𝓝 y := by
        have h0 : {z : LocField v_δ | Valued.v z < (1 : WithZero (Multiplicative ℤ))} ∈ 𝓝 (0 : LocField v_δ) :=
          (Valued.hasBasis_nhds_zero (LocField v_δ) (WithZero (Multiplicative ℤ))).mem_iff.2
            ⟨1, trivial, fun z hz ↦ by
              change Valued.v.restrict z < 1 at hz
              rw [Valued.v.restrict_lt_iff_lt_embedding] at hz
              simpa using hz⟩
        have hpre : (fun w : LocField v_δ ↦ w - y) ⁻¹'
            {z : LocField v_δ | Valued.v z < (1 : WithZero (Multiplicative ℤ))} ∈ 𝓝 y :=
          (continuous_sub_right y).continuousAt.preimage_mem_nhds (by simpa [sub_self] using h0)
        exact hpre
      have hy_clos : y ∈ closure (Set.range (algebraMap L (LocField v_δ))) :=
        v_δ.denseRange_algebraMap L y
      obtain ⟨_, hw_near, q_L, rfl⟩ := (mem_closure_iff_nhds.1 hy_clos) _ hmem_nhds
      have hq_val : v_δ.valuation L q_L ≤ 1 := by
        have hle : Valued.v (algebraMap L (LocField v_δ) q_L) ≤ 1 := by
          have h1 : Valued.v (algebraMap L (LocField v_δ) q_L - y) < 1 := hw_near
          have h2 := (Valuation.map_add _ (algebraMap L (LocField v_δ) q_L - y) y).trans
            (max_le h1.le hy_val.le)
          simpa using h2
        rwa [v_algebraMap_eq_valuation] at hle
      -- Write `q_L = a' / b'` with `b' ∉ v_δ.asIdeal` using principality `v_δ.asIdeal = Ideal.span {δ}`.
      obtain ⟨a, b, hb_ne, hq_div⟩ := IsFractionRing.div_surjective (A := 𝓞 L) q_L
      have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb_ne
      set k : ℕ := multiplicity v_δ.asIdeal (Ideal.span {b})
      have hk_fin : FiniteMultiplicity v_δ.asIdeal (Ideal.span {b}) :=
        FiniteMultiplicity.of_prime_left (Ideal.prime_of_isPrime v_δ.ne_bot v_δ.isPrime)
          (Ideal.span_singleton_eq_bot.not.2 hb0)
      have hb_pow_dvd : v_δ.asIdeal ^ k ∣ Ideal.span {b} := pow_multiplicity_dvd v_δ.asIdeal _
      have hb_not_succ : ¬ v_δ.asIdeal ^ (k + 1) ∣ Ideal.span {b} := hk_fin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k)
      have hspan_pow (n : ℕ) : v_δ.asIdeal ^ n = Ideal.span {δ ^ n} := by
        change Ideal.span {δ} ^ n = Ideal.span {δ ^ n}
        rw [Ideal.span_singleton_pow]
      have hb_mem_pow : b ∈ Ideal.span {δ ^ k} := by
        rw [← hspan_pow]; exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hb_pow_dvd)
      obtain ⟨b', hb'⟩ := Ideal.mem_span_singleton.1 hb_mem_pow
      have hb'_not : b' ∉ v_δ.asIdeal := by
        intro hb'_mem
        obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton.1 hb'_mem
        apply hb_not_succ
        rw [hspan_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
        exact ⟨c', by rw [hb', hc', pow_succ]; ring⟩
      have ha_mem_pow : a ∈ Ideal.span {δ ^ k} := by
        rw [← hspan_pow]
        have hv_le : v_δ.intValuation a ≤ v_δ.intValuation b := by
          have hb_L_ne : (b : L) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff).2 hb0
          have hmul : v_δ.valuation L (a : L) = v_δ.valuation L q_L * v_δ.valuation L (b : L) := by
            rw [← map_mul, ← hq_div, div_mul_cancel₀ _ hb_L_ne]
          have hle : v_δ.valuation L (a : L) ≤ v_δ.valuation L (b : L) := by
            rw [hmul]; exact mul_le_of_le_one_left bot_le hq_val
          simpa only [v_δ.valuation_of_algebraMap] using hle
        rw [← v_δ.intValuation_le_pow_iff_mem]
        have hb_val : v_δ.intValuation b = WithZero.exp (-(k : ℤ)) :=
          v_δ.intValuation_eq_exp_neg_multiplicity hb0
        rwa [hb_val] at hv_le
      obtain ⟨a', ha'⟩ := Ideal.mem_span_singleton.1 ha_mem_pow
      have hq_eq' : (b' : L) * q_L = (a' : L) := by
        have hb_L_ne : (b : L) ≠ 0 := (RingOfIntegers.coe_ne_zero_iff).2 hb0
        have hδk_ne : ((δ ^ k : 𝓞 L) : L) ≠ 0 :=
          (RingOfIntegers.coe_ne_zero_iff).2 (pow_ne_zero k hδ_ne)
        have h1 : (b : L) * q_L = (a : L) := by rw [← hq_div, mul_div_cancel₀ _ hb_L_ne]
        have h2 : ((δ ^ k : 𝓞 L) : L) * ((b' : L) * q_L) = ((δ ^ k : 𝓞 L) : L) * (a' : L) := by
          have ha_L : (a : L) = ((δ ^ k : 𝓞 L) : L) * (a' : L) := by
            simpa [map_mul] using congrArg (algebraMap (𝓞 L) L) ha'
          have hb_L : (b : L) = ((δ ^ k : 𝓞 L) : L) * (b' : L) := by
            simpa [map_mul] using congrArg (algebraMap (𝓞 L) L) hb'
          rw [← mul_assoc, ← hb_L, h1, ha_L]
        exact mul_left_cancel₀ hδk_ne h2
      -- Lift `a' / b' mod v_δ` to `z : 𝓞 L` and compare `z ^ 2` with `α` modulo `v_δ`.
      have : v_δ.asIdeal.IsMaximal := hδ_prime.isMaximal hδ_ne_bot
      let : Field (𝓞 L ⧸ v_δ.asIdeal) := Ideal.Quotient.field v_δ.asIdeal
      have hb'_unit : IsUnit (Ideal.Quotient.mk v_δ.asIdeal b') :=
        isUnit_iff_ne_zero.2 (mt (Ideal.Quotient.eq_zero_iff_mem).1 hb'_not)
      obtain ⟨z, hz_mod⟩ := Ideal.Quotient.mk_surjective
        (((hb'_unit.unit⁻¹ : (𝓞 L ⧸ v_δ.asIdeal)ˣ) : 𝓞 L ⧸ v_δ.asIdeal) * Ideal.Quotient.mk v_δ.asIdeal a')
      have hbz_mem : b' * z - a' ∈ v_δ.asIdeal := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hz_mod, ← mul_assoc,
          hb'_unit.mul_val_inv, one_mul, sub_self]
      have hqz_lt : v_δ.valuation L (q_L - (z : L)) < 1 := by
        have h_id : (b' : L) * (q_L - (z : L)) = -((b' * z - a' : 𝓞 L) : L) := by
          push_cast; linear_combination hq_eq'
        have hb'_v : v_δ.valuation L (b' : L) = 1 := by
          change v_δ.valuation L (algebraMap (𝓞 L) L b') = 1
          rw [v_δ.valuation_of_algebraMap]
          exact v_δ.intValuation_eq_one_iff.2 hb'_not
        have hval := congrArg (v_δ.valuation L) h_id
        rw [map_mul, hb'_v, one_mul, Valuation.map_neg, v_δ.valuation_of_algebraMap] at hval
        rw [hval]
        exact (v_δ.intValuation_lt_one_iff_mem _).2 hbz_mem
      have hyz_lt : Valued.v (y - algebraMap L (LocField v_δ) (z : L)) < 1 := by
        have h1 : Valued.v (y - algebraMap L (LocField v_δ) q_L) < 1 := by
          rw [← Valuation.map_neg, neg_sub]; exact hw_near
        have h2 : Valued.v (algebraMap L (LocField v_δ) q_L - algebraMap L (LocField v_δ) (z : L)) < 1 := by
          rw [← map_sub, v_algebraMap_eq_valuation]; exact hqz_lt
        have hsplit : y - algebraMap L (LocField v_δ) (z : L) =
            (y - algebraMap L (LocField v_δ) q_L) +
            (algebraMap L (LocField v_δ) q_L - algebraMap L (LocField v_δ) (z : L)) := by ring
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans_lt (max_lt h1 h2)
      have hz_le : Valued.v (algebraMap L (LocField v_δ) (z : L)) ≤ 1 := by
        rw [v_algebraMap_eq_valuation, v_δ.valuation_of_algebraMap]
        exact v_δ.intValuation_le_one z
      have hyz_add_le : Valued.v (y + algebraMap L (LocField v_δ) (z : L)) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le hy_val.le hz_le)
      have hsq_lt : Valued.v (algebraMap L (LocField v_δ) ((α - z ^ 2 : 𝓞 L) : L)) < 1 := by
        have h_eq : algebraMap L (LocField v_δ) ((α - z ^ 2 : 𝓞 L) : L) =
            (y - algebraMap L (LocField v_δ) (z : L)) * (y + algebraMap L (LocField v_δ) (z : L)) := by
          change algebraMap L (LocField v_δ) ((α : L) - (z : L) ^ 2) = _
          rw [map_sub, map_pow]
          have hxy : algebraMap L (LocField v_δ) (α : L) = y * y := hy
          rw [hxy]; ring
        rw [h_eq, map_mul]
        exact (mul_le_mul_of_nonneg_left hyz_add_le bot_le).trans_lt (by simpa using hyz_lt)
      rw [v_algebraMap_eq_valuation, v_δ.valuation_of_algebraMap,
        v_δ.intValuation_lt_one_iff_mem] at hsq_lt
      apply hα_nsq
      refine ⟨Ideal.Quotient.mk v_δ.asIdeal z, ?_⟩
      have h0 : Ideal.Quotient.mk v_δ.asIdeal (α - z ^ 2) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).2 hsq_lt
      rw [map_sub, map_pow, sq] at h0
      exact sub_eq_zero.1 h0
    have hvδ_ne_one : QZChar.abelianLift ξ (artinAt Gal(Ω/L) v_δ (ideleAt v_δ (principalIdele x))) ≠ 1 := by
      rw [hξ_eq]
      intro h1
      have h_hilb1 : hilbertSymbol v_δ a_δ (ideleAt v_δ (principalIdele x)) = 1 :=
        (hilbertSymbol_eq_one_iff v_δ a_δ (ideleAt v_δ (principalIdele x))).2 h1
      rw [h_hilb_eq, hilbertSymbol_uniformizer_eq_one_iff h2_not hx_even] at h_hilb1
      exact h_not_sq_loc h_hilb1
    have hvδ_eq_z2 :
        QZChar.abelianLift ξ (artinAt Gal(Ω/L) v_δ (ideleAt v_δ (principalIdele x))) =
          Multiplicative.ofAdd z2 := by
      have h_or (a : TopologicalAbelianization Gal(Ω/L)) :
          QZChar.abelianLift ξ a = 1 ∨ QZChar.abelianLift ξ a = Multiplicative.ofAdd z2 := by
        induction a using QuotientGroup.induction_on with
        | H γ =>
          change Multiplicative.ofAdd (if γ • β = β then 0 else z2) = 1 ∨
            Multiplicative.ofAdd (if γ • β = β then 0 else z2) = Multiplicative.ofAdd z2
          split_ifs
          · exact Or.inl rfl
          · exact Or.inr rfl
      exact (h_or _).resolve_left hvδ_ne_one
    rw [hvδ_eq_z2, ← ofAdd_add, ← succ_nsmul'] at h_rec_prod
    have h_even_succ : Even (N_inert + 1) := (h_even_iff (N_inert + 1)).2 h_rec_prod
    have h_odd : Odd N_inert := by
      obtain ⟨m, hm⟩ := h_even_succ
      exact ⟨m - 1, by omega⟩
    rw [h_eval, h_odd.neg_one_pow]

private lemma quadCharFun_span_cases {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    {α : 𝓞 k} (hα : α ≠ 0)
    (hcase : (α - 1 ∈ Ideal.span {δ}) ∨
      ((Ideal.span {δ}).IsPrime ∧ α ∉ Ideal.span {δ} ∧
        (∀ rEmb : k →+* ℝ, 0 < rEmb (α : k)) ∧
        ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α))) :
    (α - 1 ∈ Ideal.span {δ} →
      quadCharFun k δ (Ideal.span {α}) = if 0 < Algebra.norm ℚ (α : k) then 1 else -1) ∧
    ((Ideal.span {δ}).IsPrime → α ∉ Ideal.span {δ} →
      (∀ rEmb : k →+* ℝ, 0 < rEmb (α : k)) →
      ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α) →
      quadCharFun k δ (Ideal.span {α}) = -1) := by
  let ι₀ : k →ₐ[ℚ] Ω := (Ω.fieldEmb k).toRatAlgHom
  let L : IntermediateField ℚ Ω := ι₀.fieldRange
  let e : k ≃ₐ[ℚ] L := AlgEquiv.ofInjectiveField ι₀
  have : FiniteDimensional ℚ L := e.toLinearEquiv.finiteDimensional
  have : NumberField L := {}
  have : NumberField.IsTotallyReal L := ⟨fun v ↦ by
    have hreal := NumberField.IsTotallyReal.isReal
      (NumberField.InfinitePlace.mk (v.embedding.comp e.toRingHom))
    rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff,
      RingHom.ext_iff] at hreal ⊢
    intro x
    have h1 := hreal (e.symm x)
    rcases NumberField.InfinitePlace.embedding_mk_eq (v.embedding.comp e.toRingHom) with h | h
    · rw [h] at h1
      simpa using h1
    · rw [h] at h1
      have h2 : starRingEnd ℂ (starRingEnd ℂ (v.embedding x)) = starRingEnd ℂ (v.embedding x) := by
        simpa using h1
      simpa using congrArg (starRingEnd ℂ) h2⟩
  let ringEquiv : 𝓞 k ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hδL_pos : ∀ ψ : L →+* ℂ, 0 < (ψ (ringEquiv δ : L)).re := fun ψ ↦ by
    have := hδ_pos (ψ.comp e.toRingHom)
    simpa [ringEquiv] using this
  have hδL_4 : (4 : 𝓞 L) ∣ 1 + ringEquiv δ := by
    obtain ⟨c, hc⟩ := hδ_4
    refine ⟨ringEquiv c, ?_⟩
    simpa [map_add, map_mul, map_one, map_ofNat] using congrArg ringEquiv hc
  have hαL_ne : ringEquiv α ≠ 0 := by simpa using hα
  have h_span_map : (Ideal.span {δ}).map ringEquiv.toRingHom = Ideal.span {ringEquiv δ} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  have h_mem_δ_iff (z : 𝓞 k) : ringEquiv z ∈ Ideal.span {ringEquiv δ} ↔ z ∈ Ideal.span {δ} := by
    rw [← h_span_map, Ideal.mem_map_iff_of_surjective ringEquiv.toRingHom ringEquiv.surjective]
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ ringEquiv.injective hyz ▸ hy, fun hz ↦ ⟨z, hz, rfl⟩⟩
  have h_mod_imp (hα_mod : α - 1 ∈ Ideal.span {δ}) : ringEquiv α - 1 ∈ Ideal.span {ringEquiv δ} := by
    simpa [map_sub, map_one] using (h_mem_δ_iff (α - 1)).2 hα_mod
  have h_prime_imp (hδ_prime : (Ideal.span {δ}).IsPrime) : (Ideal.span {ringEquiv δ}).IsPrime := by
    have : (Ideal.span {δ}).IsPrime := hδ_prime
    rw [← h_span_map]; exact Ideal.map_isPrime_of_equiv ringEquiv
  have h_nsq_imp (hα_nsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α)) :
      ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ringEquiv δ}) (ringEquiv α)) := by
    rintro ⟨q, hq⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hmem : ringEquiv α - y * y ∈ Ideal.span {ringEquiv δ} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq, sub_self]
    have hmem' : α - ringEquiv.symm y * ringEquiv.symm y ∈ Ideal.span {δ} := by
      rw [← h_mem_δ_iff, map_sub, map_mul, ringEquiv.apply_symm_apply]
      exact hmem
    apply hα_nsq
    refine ⟨Ideal.Quotient.mk (Ideal.span {δ}) (ringEquiv.symm y), ?_⟩
    have h0 : Ideal.Quotient.mk (Ideal.span {δ}) (α - ringEquiv.symm y * ringEquiv.symm y) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 hmem'
    rw [map_sub, map_mul] at h0
    exact sub_eq_zero.1 h0
  have hcaseL : (ringEquiv α - 1 ∈ Ideal.span {ringEquiv δ}) ∨
      ((Ideal.span {ringEquiv δ}).IsPrime ∧ ringEquiv α ∉ Ideal.span {ringEquiv δ} ∧
        IsTotallyPositive (ringEquiv α : L) ∧
        ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {ringEquiv δ}) (ringEquiv α))) := by
    rcases hcase with hα_mod | ⟨hδ_prime, hα_not, hα_pos, hα_nsq⟩
    · exact Or.inl (h_mod_imp hα_mod)
    · exact Or.inr ⟨h_prime_imp hδ_prime, mt (h_mem_δ_iff α).1 hα_not,
        fun rEmb ↦ by simpa [ringEquiv] using hα_pos (rEmb.comp e.toRingHom), h_nsq_imp hα_nsq⟩
  have h_emb := quadCharFun_span_embedded hδL_pos hδL_4 hαL_ne hcaseL
  have h_map_ne_bot (I : Ideal (𝓞 k)) (hI : I ≠ ⊥) : I.map ringEquiv.toRingHom ≠ ⊥ := by
    intro h0
    apply hI
    rw [eq_bot_iff]
    intro x hx
    have hmem : ringEquiv x ∈ (⊥ : Ideal (𝓞 L)) := h0 ▸ Ideal.mem_map_of_mem ringEquiv.toRingHom hx
    rw [Ideal.mem_bot] at hmem ⊢
    exact ringEquiv.injective (hmem.trans (map_zero ringEquiv).symm)
  have h_qcp (v : FinPlace k) :
      quadCharPrime k δ v = quadCharPrime L (ringEquiv δ)
        ⟨v.asIdeal.map ringEquiv.toRingHom, Ideal.map_isPrime_of_equiv ringEquiv,
          h_map_ne_bot v.asIdeal v.ne_bot⟩ := by
    let vL : FinPlace L := ⟨v.asIdeal.map ringEquiv.toRingHom, Ideal.map_isPrime_of_equiv ringEquiv,
      h_map_ne_bot v.asIdeal v.ne_bot⟩
    have h_mem_iff (x : 𝓞 k) : ringEquiv x ∈ vL.asIdeal ↔ x ∈ v.asIdeal := by
      change ringEquiv x ∈ Ideal.map ringEquiv.toRingHom v.asIdeal ↔ x ∈ v.asIdeal
      rw [Ideal.mem_map_iff_of_surjective ringEquiv.toRingHom ringEquiv.surjective]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ringEquiv.injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rw [quadCharPrime, quadCharPrime]
    by_cases hδv : δ ∈ v.asIdeal
    · have hδvL : ringEquiv δ ∈ vL.asIdeal := (h_mem_iff δ).2 hδv
      dsimp only [vL] at hδvL
      rw [ite_eq_left hδv, ite_eq_left hδvL]
    · have hδvL : ringEquiv δ ∉ vL.asIdeal := mt (h_mem_iff δ).1 hδv
      dsimp only [vL] at hδvL
      rw [ite_eq_right hδv, ite_eq_right hδvL, dite_eq_left hδ_4, dite_eq_left hδL_4]
      have hc_eq : hδL_4.choose = ringEquiv hδ_4.choose := by
        have h1 : (4 : 𝓞 L) * hδL_4.choose = (4 : 𝓞 L) * ringEquiv hδ_4.choose := by
          rw [← hδL_4.choose_spec, ← map_ofNat ringEquiv 4, ← map_mul, ← hδ_4.choose_spec,
            map_add, map_one]
        exact mul_left_cancel₀ (by norm_num) h1
      have h_iff : (∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal) ↔
          (∃ y : 𝓞 L, y ^ 2 - y + hδL_4.choose ∈ vL.asIdeal) := by
        constructor
        · rintro ⟨x, hx⟩
          refine ⟨ringEquiv x, ?_⟩
          rw [hc_eq, ← map_pow, ← map_sub, ← map_add]
          exact (h_mem_iff _).2 hx
        · rintro ⟨y, hy⟩
          refine ⟨ringEquiv.symm y, ?_⟩
          rw [← h_mem_iff, map_add, map_sub, map_pow, ringEquiv.apply_symm_apply, ← hc_eq]
          exact hy
      by_cases hex : ∃ x : 𝓞 k, x ^ 2 - x + hδ_4.choose ∈ v.asIdeal
      · rw [ite_eq_left hex, ite_eq_left (h_iff.1 hex)]
      · rw [ite_eq_right hex, ite_eq_right (mt h_iff.2 hex)]
  have h_eq_all (I : Ideal (𝓞 k)) :
      quadCharFun k δ I = quadCharFun L (ringEquiv δ) (I.map ringEquiv.toRingHom) := by
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => simp [quadCharFun]
    | h₂ u hu =>
      have hu1 : u = 1 := (Ideal.isUnit_iff.1 hu).trans Ideal.one_eq_top.symm
      subst hu1
      change quadCharHom k δ 1 = quadCharHom L (ringEquiv δ) _
      rw [map_one, Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top, map_one]
    | h₃ J P hJ_ne hP ih =>
      have hP_prime : P.IsPrime := Ideal.isPrime_of_prime hP
      let v : FinPlace k := ⟨P, hP_prime, hP.ne_zero⟩
      let vL : FinPlace L := ⟨P.map ringEquiv.toRingHom, Ideal.map_isPrime_of_equiv ringEquiv,
        h_map_ne_bot P hP.ne_zero⟩
      change quadCharHom k δ (P * J) =
        quadCharHom L (ringEquiv δ) ((P * J).map ringEquiv.toRingHom)
      rw [Ideal.map_mul, map_mul, map_mul]
      change quadCharFun k δ v.asIdeal * quadCharFun k δ J =
        quadCharFun L (ringEquiv δ) vL.asIdeal *
          quadCharFun L (ringEquiv δ) (J.map ringEquiv.toRingHom)
      rw [quadCharFun_prime, quadCharFun_prime, h_qcp v, ih]
  rw [h_eq_all (Ideal.span {α}), Ideal.map_span, Set.image_singleton]
  have h_norm_eq : Algebra.norm ℚ (ringEquiv α : L) = Algebra.norm ℚ (α : k) := by
    change Algebra.norm ℚ (e (α : k)) = Algebra.norm ℚ (α : k)
    have h1 : ((Algebra.norm ℚ (e (α : k)) : ℚ) : ℂ) = ((Algebra.norm ℚ (α : k) : ℚ) : ℂ) := by
      have hL := Algebra.norm_eq_prod_embeddings ℚ ℂ (e (α : k))
      have hk := Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k)
      change (algebraMap ℚ ℂ) (Algebra.norm ℚ (e (α : k))) = (algebraMap ℚ ℂ) (Algebra.norm ℚ (α : k))
      rw [hL, hk]
      refine Fintype.prod_equiv
        { toFun := fun σ : L →ₐ[ℚ] ℂ ↦ σ.comp e.toAlgHom
          invFun := fun τ : k →ₐ[ℚ] ℂ ↦ τ.comp e.symm.toAlgHom
          left_inv := fun σ ↦ by ext z; simp
          right_inv := fun τ ↦ by ext z; simp }
        _ _ fun σ ↦ rfl
    exact Rat.cast_injective h1
  constructor
  · intro hα_mod
    change quadCharFun L (ringEquiv δ) (Ideal.span {ringEquiv α}) = _
    rw [h_emb.1 (h_mod_imp hα_mod), h_norm_eq]
  · intro hδ_prime hα_not hα_pos hα_nsq
    change quadCharFun L (ringEquiv δ) (Ideal.span {ringEquiv α}) = -1
    exact h_emb.2 (h_prime_imp hδ_prime) (mt (h_mem_δ_iff α).1 hα_not)
      (fun rEmb ↦ by simpa [ringEquiv] using hα_pos (rEmb.comp e.toRingHom))
      (h_nsq_imp hα_nsq)

private lemma quadCharFun_span_eq_one {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re)
    (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    {α : 𝓞 k} (hα : α ≠ 0) (hα_mod : α - 1 ∈ Ideal.span {δ})
    (hα_pos : ∀ rEmb : k →+* ℝ, 0 < rEmb (α : k)) :
    quadCharFun k δ (Ideal.span {α}) = 1 := by
  rw [(quadCharFun_span_cases hδ_pos hδ_4 hα (Or.inl hα_mod)).1 hα_mod]
  have hnorm_pos : 0 < Algebra.norm ℚ (α : k) := by
    have hprod : (Algebra.norm ℚ (α : k) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ (α : k) := by
      simpa using Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k)
    have hreal (σ : k →ₐ[ℚ] ℂ) : ∃ r : ℝ, 0 < r ∧ σ (α : k) = (r : ℂ) := by
      have hisReal := NumberField.IsTotallyReal.complexEmbedding_isReal σ.toRingHom
      have him : ∀ x : k, (σ x).im = 0 := fun x ↦
        Complex.conj_eq_iff_im.1 (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hisReal) x)
      let rEmb : k →+* ℝ :=
        { toFun := fun x ↦ (σ x).re
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [him x, him y]
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      exact ⟨rEmb (α : k), hα_pos rEmb, Complex.ext rfl (by simp [him])⟩
    choose r hr_pos hr_eq using hreal
    have hprod_re : (Algebra.norm ℚ (α : k) : ℝ) = ∏ σ : k →ₐ[ℚ] ℂ, r σ := by
      have h1 : ((Algebra.norm ℚ (α : k) : ℝ) : ℂ) = ((∏ σ : k →ₐ[ℚ] ℂ, r σ : ℝ) : ℂ) := by
        rw [Complex.ofReal_ratCast, hprod, Complex.ofReal_prod]
        exact Finset.prod_congr rfl fun σ _ ↦ hr_eq σ
      exact Complex.ofReal_injective h1
    exact_mod_cast (hprod_re.symm ▸ Finset.prod_pos fun σ _ ↦ hr_pos σ)
  rw [ite_eq_left hnorm_pos]

/-- The quadratic Hecke character of the intrinsic CM extension `k(√(-δ)) / k` directly as a
`DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {δ})`. -/
def quadRayClassChar (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {δ : 𝓞 k} (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ) :
    DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {δ}) where
  toFun := quadCharFun k δ
  map_mul' := (quadCharHom k δ).map_mul
  map_top' := by
    rw [← Ideal.one_eq_top]
    exact (quadCharHom k δ).map_one
  eq_zero_iff' I := by
    by_cases hI : I = ⊥
    · subst hI; simp [quadCharFun]
    · simp only [hI, false_or, ne_eq]
      rw [← not_iff_not, not_not]
      rw [quadCharFun, ite_eq_right hI]
      constructor
      · intro hne
        by_contra hnot
        obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ Ideal.span {δ}) hnot
        have hI_le : I ≤ P := le_sup_left.trans hle
        have hmδ_le : Ideal.span {δ} ≤ P := le_sup_right.trans hle
        have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.1 (hbot ▸ hI_le))
        have hP_mem : P ∈ UniqueFactorizationMonoid.normalizedFactors I :=
          (Ideal.mem_normalizedFactors_iff hI).2 ⟨hP_max.isPrime, hI_le⟩
        let v : FinPlace k := ⟨P, hP_max.isPrime, hP_ne_bot⟩
        have hδP : δ ∈ v.asIdeal := (Ideal.span_singleton_le_iff_mem P).1 hmδ_le
        have hv0 : quadCharPrime k δ v = 0 := by simp [quadCharPrime, hδP]
        have h0_mem : (0 : ℂ) ∈ (UniqueFactorizationMonoid.normalizedFactors I).map
            (HeightOneSpectrum.asIdeal.extend (quadCharPrime k δ) 0) := by
          refine Multiset.mem_map.2 ⟨P, hP_mem, ?_⟩
          rw [show P = v.asIdeal from rfl, HeightOneSpectrum.asIdeal_injective.extend_apply, hv0]
        exact hne (Multiset.prod_eq_zero h0_mem)
      · intro hsup
        refine Multiset.prod_ne_zero fun h0 ↦ ?_
        obtain ⟨P, hP, hP0⟩ := Multiset.mem_map.1 h0
        have hP_prime : Prime P := UniqueFactorizationMonoid.prime_of_normalized_factor P hP
        let v : FinPlace k := ⟨P, Ideal.isPrime_of_prime hP_prime, hP_prime.ne_zero⟩
        have hv_val : quadCharPrime k δ v = 0 := by
          rw [← HeightOneSpectrum.asIdeal_injective.extend_apply (quadCharPrime k δ) 0 v]
          exact hP0
        have hδ_mem : δ ∈ v.asIdeal := by
          by_contra hnot
          rw [quadCharPrime, ite_eq_right hnot, dite_eq_left hδ_4] at hv_val
          split_ifs at hv_val <;> norm_num at hv_val
        have hI_le : I ≤ P := (Ideal.mem_normalizedFactors_iff hI).1 hP |>.2
        have hmδ_le : Ideal.span {δ} ≤ P := (Ideal.span_singleton_le_iff_mem P).2 hδ_mem
        exact v.isPrime.ne_top (top_unique (hsup ▸ sup_le hI_le hmδ_le))
  map_span' α hα hα_mod hα_pos := quadCharFun_span_eq_one hδ_pos hδ_4 hα hα_mod hα_pos

@[simp]
lemma quadRayClassChar_apply_prime (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ) (v : FinPlace k) :
    quadRayClassChar k hδ_pos hδ_4 v.asIdeal = quadCharPrime k δ v :=
  quadCharFun_prime k δ v

/-- **Sign law for `New.quadRayClassChar` on elements `≡ 1 mod (δ)` (all totally real `k`):**
for any nonzero `α : 𝓞 k` with `α - 1 ∈ Ideal.span {δ}`, `quadRayClassChar (Ideal.span {α})`
equals `1` if `0 < Algebra.norm ℚ (α : k)` and `-1` otherwise (proving that every real place of `k`
has odd sign parity `-1` for `η_{k(√−δ)/k}`). -/
theorem quadRayClassChar_span_eq_of_congr_one (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    {α : 𝓞 k} (hα : α ≠ 0) (hα_mod : α - 1 ∈ Ideal.span {δ}) :
    quadRayClassChar k hδ_pos hδ_4 (Ideal.span {α}) =
      if 0 < Algebra.norm ℚ (α : k) then 1 else -1 :=
  (quadCharFun_span_cases hδ_pos hδ_4 hα (Or.inl hα_mod)).1 hα_mod

/-- **Quadratic-nonresidue evaluation for `New.quadRayClassChar` at a prime ideal `(δ)`:**
if `Ideal.span {δ}` is prime and `α : 𝓞 k` is totally positive and a non-square modulo
`Ideal.span {δ}`, then `quadRayClassChar (Ideal.span {α}) = -1`. -/
theorem quadRayClassChar_span_eq_neg_one_of_prime_not_isSquare (k : Type) [Field k]
    [NumberField k] [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    (hδ_prime : (Ideal.span {δ}).IsPrime)
    {α : 𝓞 k} (hα : α ≠ 0) (hα_not : α ∉ Ideal.span {δ})
    (hα_pos : ∀ rEmb : k →+* ℝ, 0 < rEmb (α : k))
    (hα_nsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α)) :
    quadRayClassChar k hδ_pos hδ_4 (Ideal.span {α}) = -1 :=
  (quadCharFun_span_cases hδ_pos hδ_4 hα (Or.inr ⟨hδ_prime, hα_not, hα_pos, hα_nsq⟩)).2
    hδ_prime hα_not hα_pos hα_nsq

/-- **Exact primitivity of `New.quadRayClassChar` at conductor `Ideal.span {δ}` (all totally real
`k`, `lead-c` 19:28 UTC Check (a)):** whenever `Ideal.span {δ}` is a prime ideal with `δ` totally
positive and `(4 : 𝓞 k) ∣ 1 + δ`, `quadRayClassChar k hδ_pos hδ_4` is PRIMITIVE of exact conductor
`Ideal.span {δ}` (no Euler factor removed at any prime ideal `v ≠ Ideal.span {δ}`, including
`v ∣ 2` and `v ∣ q₀`). -/
theorem quadRayClassChar_isPrimitive (k : Type) [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {δ : 𝓞 k}
    (hδ_pos : ∀ ψ : k →+* ℂ, 0 < (ψ (δ : k)).re) (hδ_4 : (4 : 𝓞 k) ∣ 1 + δ)
    (hδ_prime : (Ideal.span {δ}).IsPrime) :
    (quadRayClassChar k hδ_pos hδ_4).IsPrimitive := by
  have hδ_ne : δ ≠ 0 := by
    intro h0
    have hpos := hδ_pos (NumberField.InfinitePlace.embedding (Classical.choice inferInstance))
    simp [h0] at hpos
  have hδ_ne_bot : Ideal.span {δ} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hδ_ne
  have hδ_max : (Ideal.span {δ}).IsMaximal := hδ_prime.isMaximal hδ_ne_bot
  have h2_not : (2 : 𝓞 k) ∉ Ideal.span {δ} := by
    intro h2
    obtain ⟨c, hc⟩ := hδ_4
    have h4 : (4 : 𝓞 k) ∈ Ideal.span {δ} := by
      rw [show (4 : 𝓞 k) = 2 * 2 by norm_num]; exact (Ideal.span {δ}).mul_mem_right 2 h2
    have h1δ : 1 + δ ∈ Ideal.span {δ} := by rw [hc]; exact (Ideal.span {δ}).mul_mem_right c h4
    have h1 : (1 : 𝓞 k) ∈ Ideal.span {δ} := by
      simpa using (Ideal.span {δ}).sub_mem h1δ (Ideal.subset_span rfl)
    exact hδ_prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  let : Field (𝓞 k ⧸ Ideal.span {δ}) := Ideal.Quotient.field (Ideal.span {δ})
  have : Finite (𝓞 k ⧸ Ideal.span {δ}) := (Ideal.span {δ}).finiteQuotientOfFreeOfNeBot hδ_ne_bot
  let : Fintype (𝓞 k ⧸ Ideal.span {δ}) := Fintype.ofFinite _
  have h2_ne0 : (2 : 𝓞 k ⧸ Ideal.span {δ}) ≠ 0 := by
    intro h0
    exact h2_not ((Ideal.Quotient.eq_zero_iff_mem).1 (by rwa [map_ofNat]))
  have h_exists_nsq : ∃ u : 𝓞 k ⧸ Ideal.span {δ}, ¬ IsSquare u := by
    have hnot_inj : ¬ Function.Injective (fun x : 𝓞 k ⧸ Ideal.span {δ} ↦ x ^ 2) := by
      intro hinj
      have h1 : (1 : 𝓞 k ⧸ Ideal.span {δ}) = -1 := hinj (by simp)
      apply h2_ne0
      linear_combination h1
    have hnot_surj : ¬ Function.Surjective (fun x : 𝓞 k ⧸ Ideal.span {δ} ↦ x ^ 2) :=
      fun hsurj ↦ hnot_inj ((Finite.injective_iff_surjective).2 hsurj)
    rw [Function.Surjective] at hnot_surj
    push Not at hnot_surj
    obtain ⟨u, hu⟩ := hnot_surj
    exact ⟨u, fun ⟨y, hy⟩ ↦ hu y (by simpa [sq] using hy.symm)⟩
  obtain ⟨u, hu_nsq⟩ := h_exists_nsq
  obtain ⟨α₀, hα₀⟩ := Ideal.Quotient.mk_surjective u
  -- Shift `α₀` by a large positive integer multiple of `(Ideal.span {δ}).absNorm` to make it totally positive.
  let N : ℕ := (Ideal.span {δ}).absNorm
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 hδ_ne_bot)
  have hN_mem : (N : 𝓞 k) ∈ Ideal.span {δ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    have hcard : Nat.card (𝓞 k ⧸ Ideal.span {δ}) = N := by
      change Nat.card (𝓞 k ⧸ Ideal.span {δ}) = (Ideal.span {δ}).absNorm
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rw [← hcard, ← nsmul_one]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 (addOrderOf_dvd_natCard _)
  have : Fintype (k →+* ℝ) := Fintype.ofFinite _
  let B : ℝ := ∑ rEmb : k →+* ℝ, |rEmb (α₀ : k)| + 1
  let M : ℕ := ⌈B / (N : ℝ)⌉₊ + 1
  let α : 𝓞 k := α₀ + (M * N : ℕ)
  have hα_pos : ∀ rEmb : k →+* ℝ, 0 < rEmb (α : k) := fun rEmb ↦ by
    have h1 : rEmb (α : k) = rEmb (α₀ : k) + (M : ℝ) * (N : ℝ) := by
      change rEmb ((α₀ : k) + ((M * N : ℕ) : k)) = _
      rw [map_add, map_natCast, Nat.cast_mul]
    have hle_B : |rEmb (α₀ : k)| < B := by
      have hsum : |rEmb (α₀ : k)| ≤ ∑ ψ : k →+* ℝ, |ψ (α₀ : k)| :=
        Finset.single_le_sum (f := fun ψ : k →+* ℝ ↦ |ψ (α₀ : k)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ rEmb)
      linarith
    have hM_gt : B < (M : ℝ) * (N : ℝ) := by
      have hceil : B / (N : ℝ) ≤ (⌈B / (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
      have hlt : B / (N : ℝ) < (M : ℝ) := by
        dsimp only [M]; push_cast; linarith
      exact (div_lt_iff₀ hN_posR).1 hlt
    have hneg : -|rEmb (α₀ : k)| ≤ rEmb (α₀ : k) := neg_abs_le _
    linarith
  have hα_ne : α ≠ 0 := by
    intro h0
    let v₀ : InfinitePlace k := Classical.choice inferInstance
    have hreal : NumberField.ComplexEmbedding.IsReal v₀.embedding :=
      NumberField.IsTotallyReal.complexEmbedding_isReal v₀.embedding
    have him : ∀ x : k, (v₀.embedding x).im = 0 := fun x ↦
      Complex.conj_eq_iff_im.1 (RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hreal) x)
    let rEmb₀ : k →+* ℝ :=
      { toFun := fun x ↦ (v₀.embedding x).re
        map_one' := by simp
        map_mul' := fun x y ↦ by simp [him x, him y]
        map_zero' := by simp
        map_add' := fun x y ↦ by simp }
    have hpos := hα_pos rEmb₀
    simp [h0] at hpos
  have hα_mk : Ideal.Quotient.mk (Ideal.span {δ}) α = u := by
    have hMN_mem : ((M * N : ℕ) : 𝓞 k) ∈ Ideal.span {δ} := by
      rw [Nat.cast_mul]; exact (Ideal.span {δ}).mul_mem_left (M : 𝓞 k) hN_mem
    have hMN0 : Ideal.Quotient.mk (Ideal.span {δ}) ((M * N : ℕ) : 𝓞 k) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).2 hMN_mem
    change Ideal.Quotient.mk (Ideal.span {δ}) (α₀ + ((M * N : ℕ) : 𝓞 k)) = u
    rw [map_add, hMN0, add_zero, hα₀]
  have hα_nsq : ¬ IsSquare (Ideal.Quotient.mk (Ideal.span {δ}) α) := by
    rwa [hα_mk]
  have hα_not : α ∉ Ideal.span {δ} := fun hmem ↦ by
    apply hα_nsq
    rw [(Ideal.Quotient.eq_zero_iff_mem).2 hmem]
    exact ⟨0, by simp⟩
  have hα_cop : Ideal.span {α} ⊔ Ideal.span {δ} = ⊤ := by
    by_contra hne
    have hEq : Ideal.span {δ} = Ideal.span {α} ⊔ Ideal.span {δ} :=
      hδ_max.eq_of_le hne le_sup_right
    exact hα_not (hEq ▸ Ideal.mem_sup_left (Ideal.subset_span rfl))
  intro 𝔣 h𝔣
  have h𝔣_top : 𝔣 = ⊤ := by
    by_contra hne
    exact h𝔣.ne (hδ_max.eq_of_le hne h𝔣.le)
  refine ⟨α, hα_ne, h𝔣_top ▸ Submodule.mem_top, hα_pos, hα_cop, ?_⟩
  rw [quadRayClassChar_span_eq_neg_one_of_prime_not_isSquare k hδ_pos hδ_4 hδ_prime
    hα_ne hα_not hα_pos hα_nsq]
  norm_num

lemma four_dvd_one_add_of_cong {k : Type} [Field k] [NumberField k] {q : ℕ}
    (h8q : 8 ∣ q) {δ₀ δ : 𝓞 k} (hδ₀_8 : (8 : 𝓞 k) ∣ δ₀ + 1) (hδ_cong : (q : 𝓞 k) ∣ δ - δ₀) :
    (4 : 𝓞 k) ∣ 1 + δ := by
  have h4_q : (4 : 𝓞 k) ∣ (q : 𝓞 k) := by
    obtain ⟨m, hm⟩ := (by decide : 4 ∣ 8).trans h8q
    exact ⟨(m : 𝓞 k), by exact_mod_cast hm⟩
  have h4_δ₀ : (4 : 𝓞 k) ∣ δ₀ + 1 := dvd_trans ⟨(2 : 𝓞 k), by norm_num⟩ hδ₀_8
  have h_eq : (1 : 𝓞 k) + δ = (δ - δ₀) + (δ₀ + 1) := by ring
  rw [h_eq]
  exact dvd_add (h4_q.trans hδ_cong) h4_δ₀

lemma quadCharPrime_values {k : Type} [Field k] {δ : 𝓞 k}
    (h4 : (4 : 𝓞 k) ∣ 1 + δ) (v : FinPlace k) :
    quadCharPrime k δ v = 0 ∨ quadCharPrime k δ v = 1 ∨ quadCharPrime k δ v = -1 := by
  rw [quadCharPrime]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

lemma quadCharPrime_im {k : Type} [Field k] {δ : 𝓞 k}
    (h4 : (4 : 𝓞 k) ∣ 1 + δ) (v : FinPlace k) :
    (quadCharPrime k δ v).im = 0 := by
  rcases quadCharPrime_values h4 v with h | h | h <;> simp [h]

lemma quadCharPrime_eq_zero_iff {k : Type} [Field k] {δ : 𝓞 k}
    (h4 : (4 : 𝓞 k) ∣ 1 + δ) (v : FinPlace k) :
    quadCharPrime k δ v = 0 ↔ δ ∈ v.asIdeal := by
  rw [quadCharPrime]
  split_ifs with hδ _
  · simp [hδ]
  · simp [hδ]
  · norm_num [hδ]

lemma quadCharPrime_eq_one_of_dvd_one_add {k : Type} [Field k] {δ : 𝓞 k}
    (h4 : (4 : 𝓞 k) ∣ 1 + δ) {v : FinPlace k}
    (h2 : (2 : 𝓞 k) ∉ v.asIdeal) (h1 : 1 + δ ∈ v.asIdeal) :
    quadCharPrime k δ v = 1 := by
  have hδ : δ ∉ v.asIdeal := fun hmem ↦ by
    have h1mem : (1 : 𝓞 k) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem h1 hmem
      simpa using this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1mem)
  have h4not : (4 : 𝓞 k) ∉ v.asIdeal := by
    have h4eq : (4 : 𝓞 k) = 2 * 2 := by norm_num
    rw [h4eq]
    exact fun hmem ↦ (v.isPrime.mem_or_mem hmem).elim h2 h2
  have hc_mem : h4.choose ∈ v.asIdeal := by
    have hmul : (4 : 𝓞 k) * h4.choose ∈ v.asIdeal := h4.choose_spec ▸ h1
    exact (v.isPrime.mem_or_mem hmul).resolve_left h4not
  rw [quadCharPrime, ite_eq_right hδ, dite_eq_left h4, ite_eq_left ⟨0, by simpa using hc_mem⟩]

lemma quadCharPrime_eq_one_of_eight_dvd_and_two_mem {k : Type} [Field k] [NumberField k] {δ : 𝓞 k}
    (h8 : (8 : 𝓞 k) ∣ 1 + δ) {v : FinPlace k} (h2 : (2 : 𝓞 k) ∈ v.asIdeal) :
    quadCharPrime k δ v = 1 := by
  have h4 : (4 : 𝓞 k) ∣ 1 + δ := dvd_trans ⟨2, by norm_num⟩ h8
  have h1 : 1 + δ ∈ v.asIdeal := by
    obtain ⟨c, hc⟩ := h8
    have h2dvd : (2 : 𝓞 k) ∣ 1 + δ := ⟨4 * c, by rw [hc]; ring⟩
    obtain ⟨d, hd⟩ := h2dvd
    rw [hd]
    exact v.asIdeal.mul_mem_right d h2
  have hδ : δ ∉ v.asIdeal := fun hmem ↦ by
    have h1mem : (1 : 𝓞 k) ∈ v.asIdeal := by
      have := v.asIdeal.sub_mem h1 hmem
      simpa using this
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1mem)
  have hc_mem : h4.choose ∈ v.asIdeal := by
    obtain ⟨d, hd⟩ := h8
    have hEq : (4 : 𝓞 k) * h4.choose = (4 : 𝓞 k) * (2 * d) := by
      rw [← h4.choose_spec, hd]; ring
    have hchoose : h4.choose = 2 * d := mul_left_cancel₀ (by norm_num) hEq
    rw [hchoose]
    exact v.asIdeal.mul_mem_right d h2
  rw [quadCharPrime, ite_eq_right hδ, dite_eq_left h4, ite_eq_left ⟨0, by simpa using hc_mem⟩]

section QuadRat

private lemma int_eq_of_ratInt (x : 𝓞 ℚ) : ∃ z : ℤ, (z : 𝓞 ℚ) = x := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 (RingOfIntegers.isIntegral_coe x)
  exact ⟨z, Subtype.ext hz⟩

private lemma span_absNorm_eq_self_rat (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊥) :
    Ideal.span {(I.absNorm : 𝓞 ℚ)} = I := by
  have h_le : Ideal.span {(I.absNorm : 𝓞 ℚ)} ≤ I :=
    (Ideal.span_singleton_le_iff_mem I).2 I.absNorm_mem
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 h_le
  have h_norm : I.absNorm = I.absNorm * J.absNorm := by
    calc I.absNorm = (Ideal.span {(I.absNorm : 𝓞 ℚ)}).absNorm :=
          (absNorm_span_natCast_rat I.absNorm).symm
      _ = (I * J).absNorm := congrArg Ideal.absNorm hJ
      _ = I.absNorm * J.absNorm := map_mul Ideal.absNorm I J
  have hI_pos : 0 < I.absNorm :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI)
  have hJ_one : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left hI_pos (by omega)
  rw [hJ, Ideal.absNorm_eq_one_iff.1 hJ_one, Ideal.mul_top]

private lemma natCast_mem_finPlace_rat_iff (v : FinPlace ℚ) (z : ℤ) :
    (z : 𝓞 ℚ) ∈ v.asIdeal ↔ (v.q : ℤ) ∣ z := by
  have hv_eq : v.asIdeal = Ideal.span {(v.q : 𝓞 ℚ)} := (span_absNorm_eq_self_rat v.asIdeal v.ne_bot).symm
  rw [hv_eq, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨m, rfl⟩ := int_eq_of_ratInt w
    refine ⟨m, ?_⟩
    have hq : (z : ℚ) = ((v.q : ℤ) * m : ℤ) := by
      have := congrArg (algebraMap (𝓞 ℚ) ℚ) hw
      simpa using this
    exact Int.cast_injective hq
  · rintro ⟨m, rfl⟩
    exact ⟨(m : 𝓞 ℚ), by simp⟩

/-- Over `k = ℚ`, for a prime `d ≡ 7 [MOD 8]` and a prime `v : New.FinPlace ℚ` (of prime norm
`p = v.q`), the intrinsic quadratic character `New.quadCharPrime ℚ d v` equals `New.chiK d v.q`.
Special to `ℚ`: identifies the intrinsic quadratic character over `ℚ` with the classical Legendre
symbol `New.chiK d`. -/
lemma quadCharPrime_rat {d : ℕ} [hd_prime : Fact d.Prime] (hd8 : d % 8 = 7)
    (v : FinPlace ℚ) :
    quadCharPrime ℚ (d : 𝓞 ℚ) v = ((chiK d v.q : ℤ) : ℂ) := by
  have hp : v.q.Prime := by
    have hv_eq : v.asIdeal = Ideal.span {(v.q : 𝓞 ℚ)} :=
      (span_absNorm_eq_self_rat v.asIdeal v.ne_bot).symm
    have h_pr : Prime (v.q : 𝓞 ℚ) := by
      rw [← Ideal.span_singleton_prime (by exact_mod_cast (zero_lt_one.trans v.one_lt_q).ne')]
      rw [← hv_eq]
      exact v.isPrime
    have h_irr : Irreducible (v.q : 𝓞 ℚ) := h_pr.irreducible
    refine Nat.prime_iff.2 (Nat.irreducible_iff_prime.1 ⟨Nat.isUnit_iff.not.2 v.one_lt_q.ne', fun a b hab ↦ ?_⟩)
    have h_mul : (v.q : 𝓞 ℚ) = (a : 𝓞 ℚ) * (b : 𝓞 ℚ) := by exact_mod_cast hab
    rcases h_irr.isUnit_or_isUnit h_mul with ha | hb
    · left
      obtain ⟨u, hu⟩ := ha
      obtain ⟨m, hm⟩ := int_eq_of_ratInt (u⁻¹ : (𝓞 ℚ)ˣ).val
      have h1 : (a : ℤ) * m = 1 := by
        have h_val : ((u : 𝓞 ℚ) * (u⁻¹ : (𝓞 ℚ)ˣ).val : ℚ) = 1 := by simp
        rw [hu, ← hm] at h_val
        have h_val' : (((a : ℤ) * m : ℤ) : ℚ) = (1 : ℤ) := by simpa using h_val
        exact Int.cast_injective h_val'
      have h_abs : a * m.natAbs = 1 := by
        have := congrArg Int.natAbs h1
        simpa [Int.natAbs_mul] using this
      exact (Nat.eq_one_of_mul_eq_one_right h_abs) ▸ isUnit_one
    · right
      obtain ⟨u, hu⟩ := hb
      obtain ⟨m, hm⟩ := int_eq_of_ratInt (u⁻¹ : (𝓞 ℚ)ˣ).val
      have h1 : (b : ℤ) * m = 1 := by
        have h_val : ((u : 𝓞 ℚ) * (u⁻¹ : (𝓞 ℚ)ˣ).val : ℚ) = 1 := by simp
        rw [hu, ← hm] at h_val
        have h_val' : (((b : ℤ) * m : ℤ) : ℚ) = (1 : ℤ) := by simpa using h_val
        exact Int.cast_injective h_val'
      have h_abs : b * m.natAbs = 1 := by
        have := congrArg Int.natAbs h1
        simpa [Int.natAbs_mul] using this
      exact (Nat.eq_one_of_mul_eq_one_right h_abs) ▸ isUnit_one
  have : Fact v.q.Prime := ⟨hp⟩
  have hd2 : d ≠ 2 := by omega
  set k4 : ℕ := (1 + d) / 4
  have h4_nat : 1 + d = 4 * k4 := by omega
  have h4 : (4 : 𝓞 ℚ) ∣ 1 + (d : 𝓞 ℚ) := by
    refine ⟨(k4 : 𝓞 ℚ), ?_⟩
    exact_mod_cast h4_nat
  have hc_eq : h4.choose = (k4 : 𝓞 ℚ) := by
    have h1 : (4 : 𝓞 ℚ) * h4.choose = (4 : 𝓞 ℚ) * (k4 : 𝓞 ℚ) := by
      rw [← h4.choose_spec]
      exact_mod_cast h4_nat
    exact mul_left_cancel₀ (by norm_num) h1
  rw [quadCharPrime]
  by_cases hpd : v.q = d
  · have hd_mem : (d : 𝓞 ℚ) ∈ v.asIdeal := by
      have := (natCast_mem_finPlace_rat_iff v d).2 (by rw [hpd])
      simpa using this
    simp only [hd_mem, ↓reduceIte, hpd, chiK]
    rw [ZMod.natCast_self, quadraticChar_zero, Int.cast_zero]
  · have hd_notMem : (d : 𝓞 ℚ) ∉ v.asIdeal := by
      intro hmem
      have hdvd : (v.q : ℤ) ∣ (d : ℤ) := (natCast_mem_finPlace_rat_iff v d).1 (by simpa using hmem)
      exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd_prime.out).1 (Int.natCast_dvd_natCast.1 hdvd))
    simp only [hd_notMem, ↓reduceIte, h4, ↓reduceDIte, hc_eq]
    by_cases hp2 : v.q = 2
    · have hex : ∃ x : 𝓞 ℚ, x ^ 2 - x + (k4 : 𝓞 ℚ) ∈ v.asIdeal := by
        refine ⟨0, ?_⟩
        have h2dvd : 2 ∣ k4 := by omega
        have hmem := (natCast_mem_finPlace_rat_iff v (k4 : ℤ)).2 (by
          rw [hp2]; exact_mod_cast h2dvd)
        rw [zero_pow two_ne_zero, sub_zero, zero_add]
        exact (Int.cast_natCast (R := 𝓞 ℚ) k4) ▸ hmem
      simp only [hex, ↓reduceIte, hp2, chiK_eq_legendreSym]
      rw [show ((2 : ℕ) : ℤ) = 2 by rfl, legendreSym.at_two hd2]
      have hmod : (d : ZMod 8) = 7 := by
        rw [← ZMod.natCast_mod d 8, hd8]; norm_num
      have hchi : ZMod.χ₈ d = 1 := by
        rw [hmod]
        decide
      simp [hchi]
    · have h_iff :
          (∃ x : 𝓞 ℚ, x ^ 2 - x + (k4 : 𝓞 ℚ) ∈ v.asIdeal) ↔
            IsSquare (-(d : ZMod v.q)) := by
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨m, rfl⟩ := int_eq_of_ratInt x
          have hx' : (((m ^ 2 - m + (k4 : ℤ) : ℤ) : 𝓞 ℚ)) ∈ v.asIdeal := by
            rw [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
            exact hx
          have hdvd : (v.q : ℤ) ∣ m ^ 2 - m + (k4 : ℤ) :=
            (natCast_mem_finPlace_rat_iff v _).1 hx'
          have h0 : ((m : ZMod v.q) ^ 2 - (m : ZMod v.q) + (k4 : ZMod v.q)) = 0 := by
            have := (ZMod.intCast_zmod_eq_zero_iff_dvd (m ^ 2 - m + (k4 : ℤ)) v.q).2 hdvd
            rwa [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast] at this
          have h4_eq : (4 : ZMod v.q) * (k4 : ZMod v.q) = 1 + (d : ZMod v.q) := by
            have := congrArg (Nat.cast (R := ZMod v.q)) h4_nat.symm
            simpa [Nat.cast_mul, Nat.cast_add] using this
          refine ⟨2 * (m : ZMod v.q) - 1, ?_⟩
          linear_combination -4 * h0 + h4_eq
        · rintro ⟨y, hy⟩
          have h2ne : (2 : ZMod v.q) ≠ 0 := by
            intro h0
            have h2dvd : v.q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 v.q).1 (by simpa using h0)
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2dvd)
          let x0 : ZMod v.q := (y + 1) * (2 : ZMod v.q)⁻¹
          refine ⟨(x0.val : 𝓞 ℚ), ?_⟩
          have h_zmod : (x0 ^ 2 - x0 + (k4 : ZMod v.q)) = 0 := by
            have h4ne : (4 : ZMod v.q) ≠ 0 := by
              rw [show (4 : ZMod v.q) = 2 * 2 by norm_num]
              exact mul_ne_zero h2ne h2ne
            apply mul_left_cancel₀ h4ne
            have h4_eq : (4 : ZMod v.q) * (k4 : ZMod v.q) = 1 + (d : ZMod v.q) := by
              have := congrArg (Nat.cast (R := ZMod v.q)) h4_nat.symm
              simpa [Nat.cast_mul, Nat.cast_add] using this
            have h2x : (2 : ZMod v.q) * x0 = y + 1 := by
              dsimp only [x0]
              rw [mul_left_comm, mul_inv_cancel₀ h2ne, mul_one]
            calc (4 : ZMod v.q) * (x0 ^ 2 - x0 + (k4 : ZMod v.q))
                = (2 * x0 - 1) ^ 2 + (d : ZMod v.q) := by
                    linear_combination h4_eq
              _ = y ^ 2 + (d : ZMod v.q) := by rw [h2x]; ring
              _ = 0 := by rw [sq, ← hy]; ring
              _ = 4 * 0 := by ring
          have hdvd : (v.q : ℤ) ∣ (x0.val : ℤ) ^ 2 - (x0.val : ℤ) + (k4 : ℤ) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_sub, Int.cast_pow,
              Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
            exact h_zmod
          have hmem := (natCast_mem_finPlace_rat_iff v
            ((x0.val : ℤ) ^ 2 - (x0.val : ℤ) + (k4 : ℤ))).2 hdvd
          rwa [Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_natCast] at hmem
      have h_ne0 : ((-(d : ℤ) : ℤ) : ZMod v.q) ≠ 0 := by
        rw [Int.cast_neg, neg_ne_zero, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact hpd ((Nat.prime_dvd_prime_iff_eq hp hd_prime.out).1 hdvd)
      have h_leg : (if IsSquare (-(d : ZMod v.q)) then (1 : ℂ) else -1) =
          ((legendreSym v.q (-(d : ℤ)) : ℤ) : ℂ) := by
        split_ifs with hsq
        · have h1 : legendreSym v.q (-(d : ℤ)) = 1 :=
            (legendreSym.eq_one_iff v.q h_ne0).2 (by simpa using hsq)
          simp [h1]
        · have h1 : legendreSym v.q (-(d : ℤ)) = -1 :=
            (legendreSym.eq_neg_one_iff v.q).2 (by simpa using hsq)
          simp [h1]
      have h_qr : legendreSym v.q (-(d : ℤ)) = chiK d v.q := by
        have h_recip : chiK d v.q = (-1) ^ (v.q / 2) * legendreSym v.q d := by
          rw [chiK_eq_legendreSym, legendreSym.quadratic_reciprocity' hp2 hd2]
          have hd_odd : d / 2 % 2 = 1 := by omega
          have h_pow : (-1 : ℤ) ^ (v.q / 2 * (d / 2)) = (-1 : ℤ) ^ (v.q / 2) := by
            rw [pow_mul]
            have : Odd (d / 2) := Nat.odd_iff.2 hd_odd
            rcases Nat.even_or_odd (v.q / 2) with hv_ev | hv_od
            · simp [hv_ev.neg_one_pow]
            · simp [hv_od.neg_one_pow, this.neg_one_pow]
          rw [h_pow]
        have h_neg1 : legendreSym v.q (-1) = (-1) ^ (v.q / 2) := by
          rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
          have hp_odd : v.q % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
          split_ifs with h4_0 h4_1
          · omega
          · have : Even (v.q / 2) := ⟨v.q / 4, by omega⟩
            simp [this.neg_one_pow]
          · have : Odd (v.q / 2) := ⟨v.q / 4, by omega⟩
            simp [this.neg_one_pow]
        rw [show -(d : ℤ) = (-1) * (d : ℤ) by ring, legendreSym.mul, h_neg1, ← h_recip]
      rw [if_congr h_iff rfl rfl, h_leg, h_qr]

/-- Over `k = ℚ`, for a prime `d ≡ 7 [MOD 8]` and any nonzero ideal `I` of `𝓞 ℚ`,
`New.quadRayClassChar ℚ hδ_pos hδ_4 I = New.chiK d I.absNorm`.
Special to `ℚ`: lifts `New.quadCharPrime_rat` to ideals of `𝓞 ℚ`. -/
lemma quadRayClassChar_rat {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 7)
    (hδ_pos : ∀ ψ : ℚ →+* ℂ, 0 < (ψ ((d : 𝓞 ℚ) : ℚ)).re)
    (hδ_4 : (4 : 𝓞 ℚ) ∣ 1 + (d : 𝓞 ℚ))
    (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊥) :
    quadRayClassChar ℚ hδ_pos hδ_4 I = ((chiK d I.absNorm : ℤ) : ℂ) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ u hu =>
    have hu1 : u = 1 := (Ideal.isUnit_iff.1 hu).trans Ideal.one_eq_top.symm
    subst hu1
    rw [Ideal.one_eq_top, (quadRayClassChar ℚ hδ_pos hδ_4).map_top', Ideal.absNorm_top]
    simp
  | h₃ J P hJ_ne hP ih =>
    have hP_ne : P ≠ ⊥ := hP.ne_zero
    let v : FinPlace ℚ := ⟨P, Ideal.isPrime_of_prime hP, hP_ne⟩
    rw [(quadRayClassChar ℚ hδ_pos hδ_4).map_mul' P J,
      show P = v.asIdeal from rfl, quadRayClassChar_apply_prime,
      quadCharPrime_rat hd8 v, ih hJ_ne, map_mul Ideal.absNorm v.asIdeal J,
      Nat.cast_mul, map_mul, Int.cast_mul]

end QuadRat

end New
