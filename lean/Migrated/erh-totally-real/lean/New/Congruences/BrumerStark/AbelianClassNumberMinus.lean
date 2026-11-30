import Lib.Analytic.AbelianDedekindZeta
import New.Congruences.BrumerStark.ClassGroupMinusPart
import New.Congruences.FirstOrder.DyadicSmoothness
import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.FirstOrder.StickelbergerDepletion

/-!
# Brumer–Stark Node H5 (Unconditional Abelian CM & Cyclotomic Layer Analytic Class Number Formula)

This file completes Brumer–Stark Node `H5` (`#1823`, Washington Thm. 4.17, Dasgupta–Kakde *Ann.
of Math.* 197 (2023) §5 & Lemma 2.1 (22)–(23), Dasgupta–Kakde–Silliman–Wang `arXiv:2310.16399`
§2.5 & Lemma 2.12) by combining:
* `Lib.Analytic.AbelianDedekindZeta` (general abelian Dedekind zeta factorisation, exact CM
  `s = 0 ↔ 1` reflection with ZERO Conductor–Discriminant input, global CFT `QZChar.artinHeckeL`,
  and unramified smoothing/depletion identities),
* `New.BrumerStark.AnalyticClassNumberMinus` & `New.BrumerStark.ClassGroupMinusPart` (Hasse CM
  unit index `Q_H ∣ 2`, Hasse regulator ratio, Washington Thm. 4.10 & Prop. 4.11 odd-`ℓ` minus
  class group splitting `#Cl(H)[ℓ^∞]⁻ = ℓ ^ v_ℓ(h⁻(H))`), and
* `New.OddPart.LayerFieldCM` & `New.OddPart.OddClasses` (CM structure on `H_b = layerField ℓ E b`,
  `IsRelSymbol ℓ E η`, `classCoeff ℓ η b p`, and `IsDirichletValue`).

## Main results and next consumers

1. **Unconditional general abelian CM analytic class number formula (`H5.3`):**
   * `New.BrumerStark.prod_odd_artinHeckeL_zero_eq_relativeClassNumber`: for EVERY CM field `H`
     abelian over `F` (`U`, `c`, `U_plus`), with ZERO `h_res`, `h_fe`, `hL1`, or Conductor–Discriminant:
     `∏_{ψ odd} L_F(0, ψ) = 2 ^ [H⁺ : ℚ] * h⁻(H) / (Q_H * w_H)`.
   * `New.BrumerStark.prod_odd_artinHeckeL_zero_mul_eq_nat`: exact integer-scaled form
     `(Q_H * w_H) * ∏_{ψ odd} L_F(0, ψ) = 2 ^ [H⁺ : ℚ] * h⁻(H)`.
   * `New.BrumerStark.pow_factorization_prod_odd_artinHeckeL_zero_eq_card_classGroupMinusPPart`:
     for every odd prime `ℓ ≠ 2`, if `w_H * ∏_{ψ odd} L_F(0, ψ) = n`, then
     `ℓ ^ n.factorization ℓ = Nat.card (classGroupMinusPPart H ℓ)`.
   * Next consumer: `ERH.DKRibet.character_order_index` / `ERH.DKRibet.span_eq_of_character_product`
     (`CharacterIndexEquality.lean`) and `ERH.DasguptaKakdeOddInput` (`OddClasses.lean`).
2. **Smoothed and `Σ_c`-depleted abelian CM analytic class number formula (`H5.4`, DK Lemma 2.1
   (22)–(23) & DKSW Lemma 2.12):**
   * `New.BrumerStark.smoothed_prod_odd_artinHeckeL_zero_mul_eq`: multiplying by any finite set `T`
     of unramified smoothing primes `(1 - χ_ψ(v) · N(v))` multiplies the RHS by the exact ratio
     `∏_{v ∈ T} (1 - N(v)^f(v))^g(v) / (1 - N(v)^{f⁺(v)})^{g⁺(v)}`.
   * `New.BrumerStark.depleted_prod_odd_artinHeckeL_zero_eq`: multiplying by any finite set `Σ_c`
     of unramified primes inert in `H / H⁺` (`c ∈ D_v`) multiplies the product by the exact dyadic
     factor `2 ^ (∑ v ∈ Σ_c, #{w : FinPlace H | w.below F = v})`.
   * Next consumer: `New.BrumerStark.DyadicCounting` and `ERH.DKSWAtTwoInput` (`OddClasses.lean`).
3. **Cyclotomic layer `H_b = layerField ℓ E b / E⁺` abelian CM setup and literal Stickelberger
   `classCoeff` evaluation at `s = 0` (`H5 → S1/S2`):**
   * `New.BrumerStark.layerPlusHom`, `New.BrumerStark.layerPlusSubgroup`, `New.BrumerStark.layerPlusConj`,
     `New.BrumerStark.layerPlusMaxRealSubgroup`: explicit finite abelian Galois presentation of
     `H_b / E⁺` and `H_b⁺ / E⁺` embedded into `(ZMod (ℓ ^ b))ˣ × ℤˣ`.
   * `New.BrumerStark.layerPlusHom_frob_eq_of_relSymbol`: at every `v : FinPlace E⁺` with `η v ≠ 0`,
     `v` is unramified in `H_b / E⁺` and `layerPlusHom φ_v = ((v.q : ZMod (ℓ ^ b))ˣ, (η v : ℤˣ))`.
   * `New.BrumerStark.isDirichletValue_classCoeff_eq_zero_of_notMem_range`: `z p = 0` for every
     `p ∉ (layerPlusHom ℓ E b).range`, so the Stickelberger element is supported on `Gal(H_b / E⁺)`.
   * `New.BrumerStark.sum_qzToComplex_mul_z_eq_euler_mul_artinHeckeL` &
     `New.BrumerStark.sum_qzToComplex_mul_theta_eq`: exact character evaluation of the literal
     `OddClasses.lean` partial zeta values `z p` and `𝔮`-smoothed Stickelberger coefficients `θ p`
     as `S_bad`-depleted, `𝔮`-smoothed `QZChar.artinHeckeL (pullbackQZChar U ψ) 0`.
   * `New.BrumerStark.prod_odd_sum_theta_mul_eq_relativeClassNumber`: complete end-to-end
     unconditional analytic class number formula for the literal `OddClasses.lean` Stickelberger
     coefficients `θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ` on `H_b = layerField ℓ E b`.
   * Next consumer: `New.OddPart.StrongBrumerStarkStatement` (`ERH.DasguptaKakdeOddInput`) and
     `New.OddPart.LocalizedAnnihilationStatement` (`ERH.DKSWAtTwoInput`).
-/

noncomputable section

open Complex Finset IsDedekindDomain NumberField Real Subgroup
open scoped Classical

namespace New.BrumerStark

/-! ### 1. Unconditional general abelian CM analytic class number formula (`H5.3`) -/

section AbelianCMClassNumber

variable {F H : Type} [Field F] [New.EmbeddedNumberField F]
  [Field H] [New.EmbeddedNumberField H] [IsCMField H]
  [Algebra F H] [IsScalarTower F H New.Ω] [IsGalois F H]
  [Algebra F (maximalRealSubfield H)] [IsScalarTower F (maximalRealSubfield H) H]
  [IsScalarTower F (maximalRealSubfield H) New.Ω] [IsGalois F (maximalRealSubfield H)]

/-- **Unconditional general abelian CM analytic class number formula at `s = 0` (`H5.3`, Washington
Thm. 4.17 / DK §5 / DKSW §2.5):** for EVERY CM field `H` abelian over a subfield `F` (cut out by
an open normal subgroup `U ≤ Gal(Ω/F)` with `c` cutting out `H⁺ = maximalRealSubfield H`), with
ZERO `h_res`, `h_fe`, `hL1`, or Conductor–Discriminant hypothesis:
`∏_{ψ odd} L_F(0, ψ) = 2 ^ [H⁺ : ℚ] * h⁻(H) / (Q_H * w_H)`.
Next consumer: `ERH.DKRibet.character_order_index` (`CharacterIndexEquality.lean`) and
`ERH.DasguptaKakdeOddInput` / `ERH.DKSWAtTwoInput` (`OddClasses.lean`). -/
theorem prod_odd_artinHeckeL_zero_eq_relativeClassNumber
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) =
      (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  intro hFinG hFintypeHom
  obtain ⟨hP0_im, -, -, hP1_re, hP0_re⟩ := New.prod_odd_artinHeckeL_zero_and_one_real U c U_plus hU_plus
  have hrel := odd_L_zero_prod_eq_relativeClassNumber H hP1_re hP0_re
  have hclass : (NumberField.classNumber H : ℝ) =
      (NumberField.classNumber (maximalRealSubfield H) : ℝ) * (relativeClassNumber H : ℝ) := by
    exact_mod_cast classNumber_eq_mul_relativeClassNumber H
  have hQ : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hw : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  have hh : (NumberField.classNumber (maximalRealSubfield H) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.classNumber_ne_zero _)
  have hre : (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
      New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0).re =
      (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) := by
    rw [hrel, hclass]
    field_simp [hQ, hw, hh]
  exact Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [hP0_im, Complex.ofReal_im])

/-- **Integer-scaled unconditional abelian CM analytic class number identity (`H5.3`):**
`(Q_H * w_H) * ∏_{ψ odd} L_F(0, ψ) = 2 ^ [H⁺ : ℚ] * h⁻(H)` in `ℂ`.
Next consumer: `New.BrumerStark.pow_factorization_prod_odd_artinHeckeL_zero_eq_card_classGroupMinusPPart`
and `New.BrumerStark.DyadicCounting`. -/
theorem prod_odd_artinHeckeL_zero_mul_eq_nat
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ((hasseUnitIndex H * NumberField.Units.torsionOrder H : ℕ) : ℂ) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) =
      ((2 ^ Module.finrank ℚ (maximalRealSubfield H) * relativeClassNumber H : ℕ) : ℂ) := by
  intro hFinG hFintypeHom
  rw [prod_odd_artinHeckeL_zero_eq_relativeClassNumber U c U_plus hU_plus]
  have hQ : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
  have hw : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  congr 1
  push_cast
  field_simp [hQ, hw]

/-- **Unconditional odd-`ℓ` valuation consequence for arbitrary abelian CM extensions (`H5`):**
for every odd prime `ℓ ≠ 2` and every natural number `n` satisfying
`w_H * ∏_{ψ odd} L_F(0, ψ) = n`, we have `ℓ ^ n.factorization ℓ = Nat.card (Cl(H)[ℓ^∞]⁻)` —
with ZERO `hL1`, `hFE`, or Conductor–Discriminant hypothesis.
Next consumer: `ERH.DKRibet.span_eq_of_character_product` (`CharacterIndexEquality.lean`) and
`ERH.DasguptaKakdeOddInput` (`OddClasses.lean`). -/
theorem pow_factorization_prod_odd_artinHeckeL_zero_eq_card_classGroupMinusPPart
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    {n : ℕ}
    (hn :
      let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
      let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
      (NumberField.Units.torsionOrder H : ℂ) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) = (n : ℂ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    ℓ ^ n.factorization ℓ = Nat.card (classGroupMinusPPart H ℓ) := by
  let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
  let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
  obtain ⟨-, -, -, hP1_re, hP0_re⟩ := New.prod_odd_artinHeckeL_zero_and_one_real U c U_plus hU_plus
  have hL1 : Filter.Tendsto (fun s : ℝ ↦
      (NumberField.dedekindZeta H (s : ℂ) /
        NumberField.dedekindZeta (maximalRealSubfield H) (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1))
      (nhds (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 1).re) := by
    rw [hP1_re]
    have ht := tendsto_dedekindZeta_cm_div H
    rw [← dedekindZeta_residue_cm_div_eq H] at ht
    simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp ht
  have hn_re : (NumberField.Units.torsionOrder H : ℝ) *
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0).re = (n : ℝ) := by
    have h1 := congrArg Complex.re hn
    simpa using h1
  exact pow_factorization_eq_card_classGroupMinusPPart H _ _ n hL1 hP0_re hn_re ℓ hℓ

/-! ### 2. Smoothed and `Σ_c`-depleted abelian CM analytic class number formula (`H5.4`) -/

/-- **Smoothed abelian CM analytic class number formula (`H5.4`, DK Lemma 2.1 (22)–(23)):**
for any finite set `T : Finset (FinPlace F)` of primes unramified in `H / F`, multiplying each
odd character's `L(0, ψ)` by `∏ v ∈ T, (1 - χ_ψ(v) * N(v))` multiplies the relative class number
formula by the exact ratio of smoothing factors `∏_{w | T in H} (1 - N(w)) / ∏_{w⁺ | T in H⁺} (1 - N(w⁺))`.
Next consumer: `ERH.DasguptaKakdeOddInput` & `ERH.DKSWAtTwoInput` (`OddClasses.lean`). -/
theorem smoothed_prod_odd_artinHeckeL_zero_mul_eq
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    (c : Gal(New.Ω / F) ⧸ U.toSubgroup)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (T : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ∃ (w₀ : New.FinPlace F → New.FinPlace H)
      (w₀p : New.FinPlace F → New.FinPlace (maximalRealSubfield H)),
      (∀ v ∈ T, (w₀ v).below F = v ∧ (w₀p v).below F = v) ∧
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) *
        (∏ v ∈ T, (1 - (v.q : ℂ) ^ (w₀p v).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below F = v}.ncard) =
      (∏ v ∈ T, (1 - (v.q : ℂ) ^ (w₀ v).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace H | u.below F = v}.ncard) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  intro hFinG hFintypeHom
  choose w₀ w₀p hbelow1 hbelow2 hfac using fun v (hv : v ∈ T) ↦
    New.prod_odd_smoothing_mul_even_of_unramified U c U_plus hU_plus (hT_unr v hv) (v.q : ℂ)
  obtain ⟨w_def⟩ : Nonempty (New.FinPlace H) :=
    let ⟨v⟩ : Nonempty (New.FinPlace F) := ⟨Classical.arbitrary _⟩
    let ⟨w, _, _⟩ := v.isPlaceOver_placeOver.exists_above (L := H)
    ⟨w⟩
  obtain ⟨wp_def⟩ : Nonempty (New.FinPlace (maximalRealSubfield H)) :=
    let ⟨v⟩ : Nonempty (New.FinPlace F) := ⟨Classical.arbitrary _⟩
    let ⟨w, _, _⟩ := v.isPlaceOver_placeOver.exists_above (L := maximalRealSubfield H)
    ⟨w⟩
  refine ⟨fun v ↦ if hv : v ∈ T then w₀ v hv else w_def,
    fun v ↦ if hv : v ∈ T then w₀p v hv else wp_def,
    fun v hv ↦ by simp [hv, hbelow1 v hv, hbelow2 v hv], ?_⟩
  rw [Finset.prod_mul_distrib,
    prod_odd_artinHeckeL_zero_eq_relativeClassNumber U c U_plus hU_plus,
    Finset.prod_comm]
  have hprod_T :
      (∏ v ∈ T, ∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
        (∏ v ∈ T, (1 - (v.q : ℂ) ^ (if hv : v ∈ T then w₀p v hv else wp_def).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below F = v}.ncard) =
      ∏ v ∈ T, (1 - (v.q : ℂ) ^ (if hv : v ∈ T then w₀ v hv else w_def).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace H | u.below F = v}.ncard := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp only [hv, ↓reduceDIte]
    exact hfac v hv
  calc (∏ v ∈ T, ∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) *
        (∏ v ∈ T, (1 - (v.q : ℂ) ^ (if hv : v ∈ T then w₀p v hv else wp_def).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below F = v}.ncard)
      = ((∏ v ∈ T, ∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
        (∏ v ∈ T, (1 - (v.q : ℂ) ^ (if hv : v ∈ T then w₀p v hv else wp_def).asIdeal.inertiaDeg (𝓞 F)) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below F = v}.ncard)) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hprod_T]

/-- **`Σ_c`-depleted abelian CM analytic class number formula (DKSW Lemma 2.12):**
multiplying each odd character's `L(0, ψ)` by `∏ v ∈ Σ_c, (1 - χ_ψ(v))` for a finite set `Σ_c` of
unramified primes of `F` that do not split in `H / H⁺` (`c ∈ D_v`) multiplies the relative class
number formula by `(2 : ℂ) ^ (∑ v ∈ Σ_c, #{w : FinPlace H | w.below F = v})`.
Next consumer: `New.BrumerStark.DyadicCounting` & `ERH.DKSWAtTwoInput`. -/
theorem depleted_prod_odd_artinHeckeL_zero_eq
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (Sc : Finset (New.FinPlace F))
    (hSc_unr : ∀ v ∈ Sc, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (hSc_inert : ∀ v ∈ Sc, c ∈ (New.decompGroup Gal(New.Ω / F) (New.placeOver v)).map (QuotientGroup.mk' U.toSubgroup)) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ Sc, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      (2 : ℂ) ^ (∑ v ∈ Sc, {u : New.FinPlace H | u.below F = v}.ncard) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  intro hFinG hFintypeHom
  rw [Finset.prod_mul_distrib,
    prod_odd_artinHeckeL_zero_eq_relativeClassNumber U c U_plus hU_plus,
    Finset.prod_comm, ← Finset.prod_pow_eq_pow_sum]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  exact New.prod_odd_depletion_eq_two_pow_of_unramified_inert U hc2 hc1 (hSc_unr v hv) (hSc_inert v hv)

/-- **Combined CM-fixed-depleted (possibly ramified!) & `T`-smoothed abelian CM analytic class
number formula (`H5.4`, DKSW Lemmas 2.12–2.13):**
for any abelian CM extension `H / F`, any finite set `S_fix` of places of `F` whose places above in
`H` are all fixed by complex conjugation (allowing ramification in `H / F`, e.g. `v ∣ 2` in
`layerField 2 E b`), and any finite set `T` of unramified primes of `F`:
`‖∏_{ψ odd} (∏_{v ∈ S_fix} (1 - χ_ψ(v))) (∏_{v ∈ T} (1 - χ_ψ(v) N v)) L_F(0, ψ)‖ * (Q_H * w_H * ∏_{u ∈ T_Hp} (N u - 1)) = 2^[H⁺:ℚ] * h⁻(H) * (∏_{w ∈ U_H} f(w/w⁺)) * (∏_{w ∈ T_H} (N w - 1))`.
Next consumer: `New.BrumerStark.DyadicAnalyticClassNumber` (DKSW Lemmas 2.12–2.13). -/
theorem norm_prod_odd_cmFixed_depleted_smoothed_artinHeckeL_zero_mul_eq
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (S_fix : Finset (New.FinPlace F))
    (hS_fix : ∀ v ∈ S_fix, ∀ w : New.FinPlace H, w.below F = v → star w = w)
    (U_H : Finset (New.FinPlace H))
    (hU_H : ∀ w : New.FinPlace H, w ∈ U_H ↔ w.below F ∈ S_fix)
    (T : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (T_H : Finset (New.FinPlace H))
    (hT_H : ∀ w : New.FinPlace H, w ∈ T_H ↔ w.below F ∈ T)
    (T_Hp : Finset (New.FinPlace (maximalRealSubfield H)))
    (hT_Hp : ∀ u : New.FinPlace (maximalRealSubfield H), u ∈ T_Hp ↔ u.below F ∈ T) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
        ((∏ v ∈ S_fix, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
         (∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
        ∏ u ∈ T_Hp, ((u.q - 1 : ℕ) : ℝ)) =
    (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) *
      (∏ w ∈ U_H, (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ)) *
      (∏ w ∈ T_H, ((w.q - 1 : ℕ) : ℝ)) := by
  intro hFinG hFintypeHom
  -- Helper: in a Galois extension `L / F`, all places over `v` have the same residue cardinality `u.q`.
  have hq_eq_of_below {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
      {u₁ u₂ : New.FinPlace L} (h : u₁.below F = u₂.below F) : u₁.q = u₂.q := by
    obtain ⟨σ, hσ⟩ := New.FinPlace.exists_gal_comap_eq h
    let f : 𝓞 L ≃+* 𝓞 L := NumberField.RingOfIntegers.mapRingEquiv σ
    have hmap : Ideal.map f.toRingHom (u₁.comap σ.toRingHom).asIdeal = u₁.asIdeal :=
      Ideal.map_comap_of_surjective f.toRingHom f.surjective u₁.asIdeal
    let e := Ideal.quotientEquiv (u₁.comap σ.toRingHom).asIdeal u₁.asIdeal f hmap.symm
    have h1 : (u₁.comap σ.toRingHom).q = u₁.q := by
      change Ideal.absNorm (u₁.comap σ.toRingHom).asIdeal = Ideal.absNorm u₁.asIdeal
      rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
      exact Nat.card_congr e.toEquiv
    exact h1.symm.trans (congrArg New.FinPlace.q hσ)
  -- Helper: fiber cardinality in `Finset` equals `Set.ncard`.
  have hcard_fiber {L : Type} [Field L] [NumberField L] [Algebra F L]
      {S : Finset (New.FinPlace F)} {S_L : Finset (New.FinPlace L)}
      (hSL : ∀ u : New.FinPlace L, u ∈ S_L ↔ u.below F ∈ S) {v : New.FinPlace F} (hv : v ∈ S) :
      (S_L.filter (fun u ↦ u.below F = v)).card = {u : New.FinPlace L | u.below F = v}.ncard := by
    have hset : ((S_L.filter (fun u ↦ u.below F = v) : Finset (New.FinPlace L)) : Set (New.FinPlace L)) =
        {u : New.FinPlace L | u.below F = v} := by
      ext u
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hSL]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
    rw [← hset, Set.ncard_coe_finset]
  -- Step 1: Depletion factor over `S_fix`.
  have hdepl :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_fix, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ =
      ∏ w ∈ U_H, (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ) := by
    rw [Finset.prod_comm, norm_prod]
    have hpart : (∏ w ∈ U_H, (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ)) =
        ∏ v ∈ S_fix, ∏ w ∈ U_H.filter (fun w ↦ w.below F = v),
          (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ) := by
      rw [Finset.prod_fiberwise_of_maps_to (fun w hw ↦ (hU_H w).1 hw)]
    rw [hpart]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨w₀, hw₀'⟩ := New.FinPlace.comap_surjective (algebraMap F H) v
    have hw₀ : w₀.below F = v := hw₀'
    have hdep := New.prod_odd_depletion_eq_inertiaDeg_pow_of_cmFixed
      U c hc2 hc1 U_plus hU_plus (hS_fix v hv)
    have hnorm_v : ‖∏ ψ ∈ Finset.univ.filter
          (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ =
        (w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ) ^
          {u : New.FinPlace H | u.below F = v}.ncard := by
      rw [hdep w₀ hw₀, norm_pow, Complex.norm_natCast]
    have hconst : ∀ w ∈ U_H.filter (fun w ↦ w.below F = v),
        (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ) =
          (w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ) := by
      intro w hw
      have hwb : w.below F = v := (Finset.mem_filter.1 hw).2
      have hne0 : 0 < {u : New.FinPlace H | u.below F = v}.ncard := by
        rw [← hcard_fiber hU_H hv]
        exact Finset.card_pos.2 ⟨w₀, Finset.mem_filter.2 ⟨(hU_H w₀).2 (hw₀ ▸ hv), hw₀⟩⟩
      have heq_pow : (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℂ) ^
            {u : New.FinPlace H | u.below F = v}.ncard =
          (w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℂ) ^
            {u : New.FinPlace H | u.below F = v}.ncard :=
        (hdep w hwb).symm.trans (hdep w₀ hw₀)
      have heq_nat : w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^
            {u : New.FinPlace H | u.below F = v}.ncard =
          w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) ^
            {u : New.FinPlace H | u.below F = v}.ncard := by
        exact_mod_cast heq_pow
      exact_mod_cast Nat.pow_left_injective hne0.ne' heq_nat
    rw [hnorm_v, Finset.prod_congr rfl hconst, Finset.prod_const, hcard_fiber hU_H hv]
  -- Step 2: Smoothing factor over `T`.
  have hsmooth :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))‖ *
        (∏ u ∈ T_Hp, ((u.q - 1 : ℕ) : ℝ)) =
      ∏ w ∈ T_H, ((w.q - 1 : ℕ) : ℝ) := by
    rw [Finset.prod_comm, norm_prod]
    have hpart_H : (∏ w ∈ T_H, ((w.q - 1 : ℕ) : ℝ)) =
        ∏ v ∈ T, ∏ w ∈ T_H.filter (fun w ↦ w.below F = v), ((w.q - 1 : ℕ) : ℝ) := by
      rw [Finset.prod_fiberwise_of_maps_to (fun w hw ↦ (hT_H w).1 hw)]
    have hpart_Hp : (∏ u ∈ T_Hp, ((u.q - 1 : ℕ) : ℝ)) =
        ∏ v ∈ T, ∏ u ∈ T_Hp.filter (fun u ↦ u.below F = v), ((u.q - 1 : ℕ) : ℝ) := by
      rw [Finset.prod_fiberwise_of_maps_to (fun u hu ↦ (hT_Hp u).1 hu)]
    rw [hpart_H, hpart_Hp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    obtain ⟨w₀, w₀p, hw₀, hw₀p, hsm_v⟩ := New.norm_prod_odd_smoothing_mul_even_of_unramified
      U c U_plus hU_plus (hT_unr v hv)
    have hfib_H : (∏ w ∈ T_H.filter (fun w ↦ w.below F = v), ((w.q - 1 : ℕ) : ℝ)) =
        ((w₀.q - 1 : ℕ) : ℝ) ^ {u : New.FinPlace H | u.below F = v}.ncard := by
      rw [Finset.prod_congr rfl (fun w hw ↦ by
        rw [hq_eq_of_below ((Finset.mem_filter.1 hw).2.trans hw₀.symm)]),
        Finset.prod_const, hcard_fiber hT_H hv]
    have hfib_Hp : (∏ u ∈ T_Hp.filter (fun u ↦ u.below F = v), ((u.q - 1 : ℕ) : ℝ)) =
        ((w₀p.q - 1 : ℕ) : ℝ) ^ {u : New.FinPlace (maximalRealSubfield H) | u.below F = v}.ncard := by
      rw [Finset.prod_congr rfl (fun u hu ↦ by
        rw [hq_eq_of_below ((Finset.mem_filter.1 hu).2.trans hw₀p.symm)]),
        Finset.prod_const, hcard_fiber hT_Hp hv]
    rw [hfib_H, hfib_Hp]
    exact hsm_v
  -- Step 3: Base `L(0, ψ)` factor.
  have hL0 :
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0‖ *
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) =
      (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) := by
    rw [prod_odd_artinHeckeL_zero_eq_relativeClassNumber U c U_plus hU_plus, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hQ0 : (hasseUnitIndex H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hasseUnitIndex_pos H).ne'
    have hw0 : (NumberField.Units.torsionOrder H : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (NumberField.Units.torsionOrder_ne_zero H)
    field_simp [hQ0, hw0]
  -- Step 4: Combine all three factors.
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, norm_mul, norm_mul, hdepl]
  calc (∏ w ∈ U_H, (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ)) *
        ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            ∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))‖ *
        ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0‖ *
        ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ) *
          ∏ u ∈ T_Hp, ((u.q - 1 : ℕ) : ℝ))
      = (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0‖ *
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ))) *
        (∏ w ∈ U_H, (w.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield H)) : ℝ)) *
        (‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦ ψ c ≠ 1),
            ∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))‖ *
          ∏ u ∈ T_Hp, ((u.q - 1 : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hL0, hsmooth]

omit [IsGalois F H] [IsGalois F (maximalRealSubfield H)] in
/-- **Subfield abelian CM analytic class number formula (`H5` / DK §5.2):**
for any abelian CM extension `H / F` (`U, c, U_plus`) and any subgroup `K ≤ Gal(Ω / F) ⧸ U`
with `c ∉ K`, the fixed field `H_K = New.abelianQuotSubfield U K` is a CM field abelian over `F`, and
`∏_{ψ odd, K ≤ ker ψ} L_F(0, ψ) = 2^[H_K⁺ : ℚ] * h⁻(H_K) / (Q_{H_K} * w_{H_K})`.
Next consumer: `norm_prod_nonvanishing_smoothed_artinHeckeL_zero_mul_odd_eq_even`. -/
theorem prod_odd_ker_ge_artinHeckeL_zero_eq_relativeClassNumber
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(New.Ω / F) ⧸ U.toSubgroup)) (hcK : c ∉ K) :
    let _ : NumberField (New.abelianQuotSubfield U K) := New.numberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (New.abelianQuotSubfield U K) :=
      New.isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
          ψ c ≠ 1 ∧ K ≤ ψ.ker),
        New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) =
      (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield (New.abelianQuotSubfield U K)) *
          (relativeClassNumber (New.abelianQuotSubfield U K) : ℝ) /
        ((hasseUnitIndex (New.abelianQuotSubfield U K) : ℝ) *
          (NumberField.Units.torsionOrder (New.abelianQuotSubfield U K) : ℝ)) : ℝ) : ℂ) := by
  intro hNFK hCMK hFinG hFintypeHom
  let _ : New.EmbeddedNumberField (New.abelianQuotSubfield U K) :=
    New.embeddedNumberField_abelianQuotSubfield (H := H) U K
  let _ : Algebra F (maximalRealSubfield (New.abelianQuotSubfield U K)) :=
    New.algebra_F_maxReal_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (New.abelianQuotSubfield U K)) (New.abelianQuotSubfield U K) :=
    New.isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (New.abelianQuotSubfield U K)) New.Ω :=
    New.isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
  let _ : New.IsProGalois (New.abelianSubgroupPlus U c K).toSubgroup
      (maximalRealSubfield (New.abelianQuotSubfield U K)) New.Ω :=
    New.isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus K hc2 hc1
  let _ : IsGalois F (maximalRealSubfield (New.abelianQuotSubfield U K)) :=
    New.isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc2 hc1
  rw [New.prod_odd_ker_ge_eq_prod_odd_subfield U c K (fun χ ↦ New.QZChar.artinHeckeL χ 0)]
  exact prod_odd_artinHeckeL_zero_eq_relativeClassNumber (F := F) (H := New.abelianQuotSubfield U K)
    (New.abelianSubgroup U K) (New.abelianSubgroupConj U c K) (New.abelianSubgroupPlus U c K) rfl

omit [IsGalois F H] [IsGalois F (maximalRealSubfield H)] in
/-- **Subfield `T`-smoothed abelian CM analytic class number formula (`H5` / DK §5.2):**
for any subgroup `K ≤ Gal(Ω / F) ⧸ U` with `c ∉ K` and any finite unramified smoothing set `T`
(unramified in `H / F`, hence in `H_K / F`), the norm of `∏_{ψ odd, K ≤ ker ψ} L_T(0, ψ)` equals
`2^[H_K⁺:ℚ] * h⁻(H_K) * ∏_{w ∈ T_{H_K}} (N w - 1) / (Q_{H_K} * w_{H_K} * ∏_{u ∈ T_{H_K⁺}} (N u - 1))`.
Next consumer: `New.BrumerStark.NonvanishingRayClassIndex`. -/
theorem norm_prod_odd_ker_ge_smoothed_artinHeckeL_zero_mul_eq
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (K : Subgroup (Gal(New.Ω / F) ⧸ U.toSubgroup)) (hcK : c ∉ K)
    (T : Finset (New.FinPlace F))
    (hT_unr : ∀ v ∈ T, New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ U.toSubgroup)
    (T_HK : Finset (New.FinPlace (New.abelianQuotSubfield U K)))
    (hT_HK : ∀ w : New.FinPlace (New.abelianQuotSubfield U K), w ∈ T_HK ↔ w.below F ∈ T) :
    let _ : NumberField (New.abelianQuotSubfield U K) := New.numberField_abelianQuotSubfield (H := H) U K
    let _ : IsCMField (New.abelianQuotSubfield U K) :=
      New.isCMField_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc1 hcK
    let _ : Algebra F (maximalRealSubfield (New.abelianQuotSubfield U K)) :=
      New.algebra_F_maxReal_abelianQuotSubfield (H := H) U K
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    ∀ (T_HKp : Finset (New.FinPlace (maximalRealSubfield (New.abelianQuotSubfield U K)))),
      (∀ u : New.FinPlace (maximalRealSubfield (New.abelianQuotSubfield U K)), u ∈ T_HKp ↔ u.below F ∈ T) →
      ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
            ψ c ≠ 1 ∧ K ≤ ψ.ker),
          ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
        ((hasseUnitIndex (New.abelianQuotSubfield U K) : ℝ) *
          (NumberField.Units.torsionOrder (New.abelianQuotSubfield U K) : ℝ) *
          ∏ u ∈ T_HKp, ((u.q - 1 : ℕ) : ℝ)) =
      (2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield (New.abelianQuotSubfield U K)) *
        (relativeClassNumber (New.abelianQuotSubfield U K) : ℝ) *
        (∏ w ∈ T_HK, ((w.q - 1 : ℕ) : ℝ)) := by
  intro hNFK hCMK hAlgF hFinG hFintypeHom T_HKp hT_HKp
  let _ : New.EmbeddedNumberField (New.abelianQuotSubfield U K) :=
    New.embeddedNumberField_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (New.abelianQuotSubfield U K)) (New.abelianQuotSubfield U K) :=
    New.isScalarTower_F_maxReal_abelianQuotSubfield (H := H) U K
  let _ : IsScalarTower F (maximalRealSubfield (New.abelianQuotSubfield U K)) New.Ω :=
    New.isScalarTower_F_maxReal_abelianQuotSubfield_Ω (H := H) U K
  let _ : New.IsProGalois (New.abelianSubgroupPlus U c K).toSubgroup
      (maximalRealSubfield (New.abelianQuotSubfield U K)) New.Ω :=
    New.isProGalois_abelianSubgroupPlus (H := H) U c U_plus hU_plus K hc2 hc1
  let _ : IsGalois F (maximalRealSubfield (New.abelianQuotSubfield U K)) :=
    New.isGalois_maxReal_abelianQuotSubfield (H := H) U c U_plus hU_plus K hc2 hc1
  rw [New.prod_odd_ker_ge_eq_prod_odd_subfield U c K
    (fun χ ↦ (∏ v ∈ T, (1 - New.QZChar.artinHeckeChar χ v.asIdeal * (v.q : ℂ))) *
      New.QZChar.artinHeckeL χ 0)]
  have hmain := norm_prod_odd_cmFixed_depleted_smoothed_artinHeckeL_zero_mul_eq
    (F := F) (H := New.abelianQuotSubfield U K)
    (New.abelianSubgroup U K) (New.abelianSubgroupConj_mul_self U hc2 K)
    (New.abelianSubgroupConj_ne_one U hcK) (New.abelianSubgroupPlus U c K) rfl
    ∅ (by simp) ∅ (by simp) T (fun v hv ↦ (hT_unr v hv).trans (New.le_abelianSubgroup U K))
    T_HK hT_HK T_HKp hT_HKp
  simpa only [Finset.prod_empty, one_mul, mul_one] using hmain

omit [IsGalois F H] [IsGalois F (maximalRealSubfield H)] in
/-- **Complete EXPLICIT nonvanishing odd-character smoothed & depleted analytic class number comparison
(`H5` / DK §5.1–5.2, handling arbitrary trivial-zero sets `S` with ZERO opaque existentials!):**
for ANY abelian CM extension `H / F`, ANY finite depleted set `S` (ramified OR unramified, with
OR without trivial zeros), and ANY finite unramified smoothing set `T`:
let `Ω_S = {ψ odd | ∀ v ∈ S, ¬ D_v ≤ ker χ_ψ}` be the exact set of odd characters where
`L_{S, T}(0, ψ) ≠ 0`, and let `E_odd(S), E_even(S)` be the explicit products over `v ∈ S` and
`I ⊆ S \ {v}` (`c ∉ D_I`) of `New.abelianQuotDepletionFactor`. Then
`‖∏_{ψ ∈ Ω_S} L_{S, T}(0, ψ)‖ * (E_odd(S) : ℝ) * (∏_{I ⊆ S, Odd |I|, c ∉ D_I} ‖∏_{ψ odd of H_I} L_T(0, ψ)‖) =`
`  (E_even(S) : ℝ) * (∏_{I ⊆ S, Even |I|, c ∉ D_I} ‖∏_{ψ odd of H_I} L_T(0, ψ)‖)`.
Next consumer: `New.BrumerStark.NonvanishingRayClassIndex` and `carbon-11` odd-prime H5. -/
theorem norm_prod_nonvanishing_smoothed_depleted_artinHeckeL_zero_mul_eq
    (U : OpenSubgroup Gal(New.Ω / F)) [U.toSubgroup.Normal] [New.IsProGalois U.toSubgroup H New.Ω]
    [IsMulCommutative (Gal(New.Ω / F) ⧸ U.toSubgroup)]
    {c : Gal(New.Ω / F) ⧸ U.toSubgroup} (hc2 : c * c = 1) (hc1 : c ≠ 1)
    (U_plus : OpenSubgroup Gal(New.Ω / F)) [U_plus.toSubgroup.Normal]
    [New.IsProGalois U_plus.toSubgroup (maximalRealSubfield H) New.Ω]
    (hU_plus : U_plus.toSubgroup = (Subgroup.zpowers c).comap (QuotientGroup.mk' U.toSubgroup))
    (S T : Finset (New.FinPlace F)) :
    let _ : Finite (Gal(New.Ω / F) ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype ((Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ) := Fintype.ofFinite _
    let E_odd : ℕ := ∏ v ∈ S, ∏ I ∈ (S.erase v).powerset.filter
      (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus (New.decompSubgroupFinset U I) v
    let E_even : ℕ := ∏ v ∈ S, ∏ I ∈ (S.erase v).powerset.filter
      (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U hc2 hc1 U_plus hU_plus (New.decompSubgroupFinset U I) v
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
          ψ c ≠ 1 ∧ ∀ v ∈ S, ¬ New.decompGroup Gal(New.Ω / F) (New.placeOver v) ≤
            New.QZChar.ker (New.pullbackQZChar U ψ)),
        ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
         (∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
      (E_odd : ℝ) *
      (∏ I ∈ S.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / F) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / F) ⧸ U_I.toSubgroup) →* Multiplicative New.QZ) :=
          Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / F) ⧸ U_I.toSubgroup) →* Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) =
    (E_even : ℝ) *
      (∏ I ∈ S.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / F) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / F) ⧸ U_I.toSubgroup) →* Multiplicative New.QZ) :=
          Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / F) ⧸ U_I.toSubgroup) →* Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) := by
  intro hFinG hFintypeHom E_odd E_even
  let Ω_S := Finset.univ.filter (fun ψ : (Gal(New.Ω / F) ⧸ U.toSubgroup) →* Multiplicative New.QZ ↦
    ψ c ≠ 1 ∧ ∀ v ∈ S, ¬ New.decompGroup Gal(New.Ω / F) (New.placeOver v) ≤
      New.QZChar.ker (New.pullbackQZChar U ψ))
  have hdep_prod :
      ‖∏ ψ ∈ Ω_S, ∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
        (E_odd : ℝ) = (E_even : ℝ) := by
    have hC : (∏ ψ ∈ Ω_S, ∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (E_odd : ℂ) = (E_even : ℂ) := by
      dsimp only [E_odd, E_even]
      rw [Finset.prod_comm, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v hv ↦
        New.prod_nonvanishing_depletion_mul_odd_eq_even (H := H) U hc2 hc1 U_plus hU_plus S hv
    have hN := congrArg norm hC
    rwa [norm_mul, Complex.norm_natCast, Complex.norm_natCast] at hN
  have hLT := congrArg norm (New.prod_nonvanishing_odd_mul_odd_subfields_eq_even_subfields U c S
    (fun χ ↦ (∏ v ∈ T, (1 - New.QZChar.artinHeckeChar χ v.asIdeal * (v.q : ℂ))) *
      New.QZChar.artinHeckeL χ 0))
  rw [norm_mul,
    norm_prod (s := S.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I)),
    norm_prod (s := S.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I))] at hLT
  have hsplit : (∏ ψ ∈ Ω_S,
        ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
         (∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) =
      (∏ ψ ∈ Ω_S,
        ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)) *
      (∏ ψ ∈ Ω_S, ∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ _ ↦ by ring
  rw [show (∏ ψ ∈ Ω_S, _) = _ from hsplit, norm_mul]
  calc ‖∏ ψ ∈ Ω_S, ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
        ‖∏ ψ ∈ Ω_S, ∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
        (E_odd : ℝ) *
        (∏ I ∈ S.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I), _)
      = (‖∏ ψ ∈ Ω_S, ∏ v ∈ S, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)‖ *
          (E_odd : ℝ)) *
        (‖∏ ψ ∈ Ω_S, ((∏ v ∈ T, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0)‖ *
          (∏ I ∈ S.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I), _)) := by ring
    _ = _ := by rw [hdep_prod, hLT]

end AbelianCMClassNumber

/-! ### 3. Cyclotomic layer `H_b = layerField ℓ E b / E⁺` and literal Stickelberger `classCoeff` bridge -/

section CyclotomicLayerH5

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- The quadratic sign character `Gal(Ω / E⁺) →* ℤˣ` cutting out `E / E⁺` (taking `+1` on
`Gal(Ω / E)` and `-1` on the nontrivial coset `c · Gal(Ω / E)`). -/
def galPlusSignChar (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω] :
    Gal(New.Ω / maximalRealSubfield E) →* ℤˣ where
  toFun σ := if σ ∈ (New.Selmer.toGalPlus E).range then 1 else -1
  map_one' := by simp [(New.Selmer.toGalPlus E).range.one_mem]
  map_mul' σ τ := by
    have hidx : (New.Selmer.toGalPlus E).range.index = 2 := New.Selmer.index_range_toGalPlus
    by_cases hσ : σ ∈ (New.Selmer.toGalPlus E).range <;>
      by_cases hτ : τ ∈ (New.Selmer.toGalPlus E).range
    · simp [hσ, hτ, Subgroup.mul_mem _ hσ hτ]
    · have hnot : σ * τ ∉ (New.Selmer.toGalPlus E).range := fun h ↦
        hτ (by simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ hσ) h)
      simp [hσ, hτ, hnot]
    · have hnot : σ * τ ∉ (New.Selmer.toGalPlus E).range := fun h ↦
        hσ (by simpa using Subgroup.mul_mem _ h (Subgroup.inv_mem _ hτ))
      simp [hσ, hτ, hnot]
    · have hmem : σ * τ ∈ (New.Selmer.toGalPlus E).range :=
        (Subgroup.mul_mem_iff_of_index_two hidx).2 (iff_of_false hσ hτ)
      simp [hσ, hτ, hmem]

lemma galPlusSignChar_eq_one_iff (σ : Gal(New.Ω / maximalRealSubfield E)) :
    galPlusSignChar E σ = 1 ↔ σ ∈ (New.Selmer.toGalPlus E).range := by
  dsimp only [galPlusSignChar, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs with h
  · simp [h]
  · simp [h, show (-1 : ℤˣ) ≠ 1 by decide]

lemma galPlusSignChar_conjPlus : galPlusSignChar E (New.Selmer.conjPlus E) = -1 := by
  dsimp only [galPlusSignChar, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [ite_eq_right (New.Selmer.notMem_range_toGalPlus New.Selmer.isComplexConj_conjPlus)]

/-- The canonical abelian layer homomorphism
`layerPlusHom ℓ E b : Gal(Ω / E⁺) →* (ZMod (ℓ ^ b))ˣ × ℤˣ` sending
`σ ↦ (cyclotomicCharMod Ω (ℓ ^ b) σ, galPlusSignChar E σ)`.
Its kernel cuts out `H_b = layerField ℓ E b`, and its values on `toGalPlus E g` /
`conjPlus E * toGalPlus E g` match `New.OddPart.layerClass ℓ E b g false` / `true` verbatim.
Next consumer: `New.BrumerStark.sum_qzToComplex_mul_theta_eq` & `New.OddPart.OddClasses`. -/
def layerPlusHom (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] (b : ℕ) :
    Gal(New.Ω / maximalRealSubfield E) →* (ZMod (ℓ ^ b))ˣ × ℤˣ :=
  let _ : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  (New.cyclotomicCharMod New.Ω (ℓ ^ b)).prod (galPlusSignChar E)

lemma layerPlusHom_toGalPlus (b : ℕ) (g : Gal(New.Ω / E)) :
    layerPlusHom ℓ E b (New.Selmer.toGalPlus E g) = New.OddPart.layerClass ℓ E b g false := by
  have h1 : galPlusSignChar E (New.Selmer.toGalPlus E g) = 1 :=
    (galPlusSignChar_eq_one_iff _).2 ⟨g, rfl⟩
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change ((New.cyclotomicCharMod New.Ω (ℓ ^ b) (New.Selmer.toGalPlus E g) : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = _
    simp only [New.OddPart.layerClass, Bool.cond_false, mul_one]
    rfl
  · simp [layerPlusHom, h1, New.OddPart.layerClass]

lemma layerPlusHom_conjPlus (b : ℕ) :
    layerPlusHom ℓ E b (New.Selmer.conjPlus E) = (-1, -1) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · change ((New.cyclotomicCharMod New.Ω (ℓ ^ b) (New.Selmer.conjPlus E) : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = _
    rw [New.Selmer.isComplexConj_conjPlus.cyclotomicCharMod_eq_neg_one]
  · simp [layerPlusHom, galPlusSignChar_conjPlus]

lemma layerPlusHom_ker_eq (b : ℕ) :
    (layerPlusHom ℓ E b).ker = (New.OddPart.layerKer ℓ E b).map (New.Selmer.toGalPlus E) := by
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  ext σ
  simp only [MonoidHom.mem_ker, Subgroup.mem_map, Prod.ext_iff, layerPlusHom, MonoidHom.prod_apply,
    Prod.fst_one, Prod.snd_one, galPlusSignChar_eq_one_iff]
  constructor
  · rintro ⟨hcyc, ⟨g, rfl⟩⟩
    exact ⟨g, hcyc, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨hg, ⟨g, rfl⟩⟩

/-- The open normal subgroup `layerPlusSubgroup ℓ E b ≤ Gal(Ω / E⁺)` cutting out `H_b = layerField ℓ E b`. -/
def layerPlusSubgroup (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] (b : ℕ) : OpenSubgroup Gal(New.Ω / maximalRealSubfield E) where
  toSubgroup := (layerPlusHom ℓ E b).ker
  isOpen' := by
    rw [layerPlusHom_ker_eq]
    exact (New.Selmer.isOpenEmbedding_toGalPlus (E := E)).isOpenMap _
      (New.OddPart.isOpen_layerKer (ℓ := ℓ) (E := E) b).out

instance normal_layerPlusSubgroup (b : ℕ) :
    (layerPlusSubgroup ℓ E b).toSubgroup.Normal :=
  MonoidHom.normal_ker (layerPlusHom ℓ E b)

/-- The canonical injective embedding of `Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b` into the finite
abelian group `(ZMod (ℓ ^ b))ˣ × ℤˣ`. -/
def layerPlusEmb (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] (b : ℕ) :
    (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →*
      (ZMod (ℓ ^ b))ˣ × ℤˣ :=
  QuotientGroup.lift (layerPlusSubgroup ℓ E b).toSubgroup (layerPlusHom ℓ E b) (fun _ hx ↦ hx)

lemma layerPlusEmb_injective (b : ℕ) : Function.Injective (layerPlusEmb ℓ E b) := by
  refine (injective_iff_map_eq_one (layerPlusEmb ℓ E b)).2 fun x hx ↦ ?_
  induction x using QuotientGroup.induction_on with
  | H σ => exact (QuotientGroup.eq_one_iff σ).2 hx

lemma layerPlusEmb_mk (b : ℕ) (σ : Gal(New.Ω / maximalRealSubfield E)) :
    layerPlusEmb ℓ E b (QuotientGroup.mk σ) = layerPlusHom ℓ E b σ := rfl

instance isMulCommutative_layerPlusQuotient (b : ℕ) :
    IsMulCommutative (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
  ⟨⟨fun x y ↦ layerPlusEmb_injective b (by rw [map_mul, mul_comm, map_mul])⟩⟩

/-- Complex conjugation in `Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b`. -/
def layerPlusConj (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E] [IsCMField E]
    [Algebra E New.Ω] (b : ℕ) :
    Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup :=
  QuotientGroup.mk (New.Selmer.conjPlus E)

lemma layerPlusConj_mul_self (b : ℕ) : layerPlusConj ℓ E b * layerPlusConj ℓ E b = 1 := by
  change QuotientGroup.mk (New.Selmer.conjPlus E * New.Selmer.conjPlus E) = 1
  rw [New.Selmer.conjPlus_mul_self, QuotientGroup.mk_one]

lemma layerPlusConj_ne_one (b : ℕ) : layerPlusConj ℓ E b ≠ 1 := by
  intro h
  have h1 := congrArg (layerPlusEmb ℓ E b) h
  unfold layerPlusConj at h1
  rw [layerPlusEmb_mk, map_one, layerPlusHom_conjPlus] at h1
  have h2 := congrArg Prod.snd h1
  exact (by decide : (-1 : ℤˣ) ≠ 1) h2

/-- The open normal subgroup `layerPlusMaxRealSubgroup ℓ E b ≤ Gal(Ω / E⁺)` cutting out the maximal
totally real subfield `H_b⁺ = maximalRealSubfield (layerField ℓ E b)`. -/
def layerPlusMaxRealSubgroup (ℓ : ℕ) [New.ThePrime ℓ] (E : Type) [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ) : OpenSubgroup Gal(New.Ω / maximalRealSubfield E) where
  toSubgroup := (Subgroup.zpowers (layerPlusConj ℓ E b)).comap
    (QuotientGroup.mk' (layerPlusSubgroup ℓ E b).toSubgroup)
  isOpen' := Subgroup.isOpen_mono (fun g hg ↦ by
    change QuotientGroup.mk g ∈ Subgroup.zpowers (layerPlusConj ℓ E b)
    rw [(QuotientGroup.eq_one_iff g).2 hg]
    exact Subgroup.one_mem _) (layerPlusSubgroup ℓ E b).isOpen'

instance normal_layerPlusMaxRealSubgroup (b : ℕ) :
    (layerPlusMaxRealSubgroup ℓ E b).toSubgroup.Normal := by
  have : (Subgroup.zpowers (layerPlusConj ℓ E b)).Normal :=
    ⟨fun n hn g ↦ by
      rw [IsMulCommutative.is_comm.comm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
  exact Subgroup.normal_comap _

/-- `maximalRealSubfield (layerField ℓ E b)` as an `Algebra` over `maximalRealSubfield E`. -/
instance algebra_maxReal_maxReal_layerField (b : ℕ) :
    Algebra (maximalRealSubfield E) (maximalRealSubfield (New.OddPart.layerField ℓ E b)) :=
  ((algebraMap (maximalRealSubfield E) (New.OddPart.layerField ℓ E b)).codRestrict
    (maximalRealSubfield (New.OddPart.layerField ℓ E b)) fun x ↦ by
      rw [New.mem_maximalRealSubfield_iff_star_eq, ← New.OddPart.twistAutLayerField_star b]
      exact New.OddPart.twistAutLayerField_fixes_maxReal (ℓ := ℓ) (b := b) 1 true x).toAlgebra

instance isScalarTower_maxReal_maxReal_layerField (b : ℕ) :
    IsScalarTower (maximalRealSubfield E)
      (maximalRealSubfield (New.OddPart.layerField ℓ E b))
      (New.OddPart.layerField ℓ E b) :=
  ⟨fun a x y ↦ by
    rw [Subfield.smul_def, Algebra.smul_def, Subfield.smul_def, Subfield.smul_def]
    change (algebraMap (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) a * x.1) * y =
      a.1 • (x.1 * y)
    rw [Algebra.smul_def, mul_assoc]
    rfl⟩

instance isScalarTower_maxReal_maxReal_layerField_Ω (b : ℕ) :
    IsScalarTower (maximalRealSubfield E)
      (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω :=
  ⟨fun a x z ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    change ((algebraMap (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) a * x.1 :
      New.OddPart.layerField ℓ E b) : New.Ω) * z =
      algebraMap E New.Ω a.1 * (x.1.1 * z)
    rw [Subalgebra.coe_mul, mul_assoc]
    rfl⟩

private lemma mem_layerField_iff_fixed_by_layerPlusSubgroup (b : ℕ) (x : New.Ω) :
    x ∈ New.OddPart.layerField ℓ E b ↔
      ∀ σ ∈ (layerPlusSubgroup ℓ E b).toSubgroup, σ • x = x := by
  change (∀ g : New.OddPart.layerKer ℓ E b, g • x = x) ↔ _
  constructor
  · intro hx σ hσ
    have hσ' : σ ∈ (New.OddPart.layerKer ℓ E b).map (New.Selmer.toGalPlus E) := by
      rwa [← layerPlusHom_ker_eq]
    obtain ⟨g, hg, rfl⟩ := hσ'
    exact hx ⟨g, hg⟩
  · rintro hx ⟨g, hg⟩
    have hmem : New.Selmer.toGalPlus E g ∈ (layerPlusSubgroup ℓ E b).toSubgroup := by
      change New.Selmer.toGalPlus E g ∈ (layerPlusHom ℓ E b).ker
      rw [layerPlusHom_ker_eq]
      exact ⟨g, hg, rfl⟩
    exact hx _ hmem

/-- `layerPlusSubgroup ℓ E b` is the profinite Galois group of `Ω / layerField ℓ E b`. -/
instance isProGalois_layerPlusSubgroup (b : ℕ) :
    New.IsProGalois (layerPlusSubgroup ℓ E b).toSubgroup (New.OddPart.layerField ℓ E b) New.Ω := by
  let U := (layerPlusSubgroup ℓ E b).toSubgroup
  have : IsClosed (U : Set Gal(New.Ω / maximalRealSubfield E)) :=
    U.isClosed_of_isOpen (layerPlusSubgroup ℓ E b).isOpen'
  have hbase : New.IsProGalois U (New.fixedFieldOf U) New.Ω := inferInstance
  have hgal : IsGaloisGroup U (New.OddPart.layerField ℓ E b) New.Ω :=
    { faithful := hbase.faithful
      commutes := ⟨fun σ x z ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
        congr 1
        exact (mem_layerField_iff_fixed_by_layerPlusSubgroup b x.1).1 x.2 σ.1 σ.2⟩
      isInvariant := ⟨fun x hx ↦
        ⟨⟨x, (mem_layerField_iff_fixed_by_layerPlusSubgroup b x).2 fun σ hσ ↦ hx ⟨σ, hσ⟩⟩, rfl⟩⟩ }
  exact { toIsGaloisGroup := hgal
          isOpen_stabilizer := fun x ↦ hbase.isOpen_stabilizer x }

/-- `layerField ℓ E b` is Galois over `maximalRealSubfield E`. -/
instance isGalois_maxReal_layerField (b : ℕ) :
    IsGalois (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) := by
  let U := (layerPlusSubgroup ℓ E b).toSubgroup
  have : IsClosed (U : Set Gal(New.Ω / maximalRealSubfield E)) :=
    U.isClosed_of_isOpen (layerPlusSubgroup ℓ E b).isOpen'
  let e : New.fixedFieldOf U ≃ₐ[maximalRealSubfield E] New.OddPart.layerField ℓ E b :=
    { toFun := fun x ↦ ⟨x.1, (mem_layerField_iff_fixed_by_layerPlusSubgroup b x.1).2 fun σ hσ ↦
        x.2 ⟨σ, hσ⟩⟩
      invFun := fun x ↦ ⟨x.1, fun ⟨σ, hσ⟩ ↦
        (mem_layerField_iff_fixed_by_layerPlusSubgroup b x.1).1 x.2 σ hσ⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : Normal (maximalRealSubfield E) (New.OddPart.layerField ℓ E b) := Normal.of_algEquiv e
  exact ⟨⟩

private lemma mem_maxReal_layerField_iff_fixed_by_layerPlusMaxRealSubgroup (b : ℕ) (x : New.Ω) :
    x ∈ Set.range (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω) ↔
      ∀ σ ∈ (layerPlusMaxRealSubgroup ℓ E b).toSubgroup, σ • x = x := by
  constructor
  · rintro ⟨⟨⟨y, hy⟩, hy_real⟩, rfl⟩ σ hσ
    change QuotientGroup.mk σ ∈ Subgroup.zpowers (layerPlusConj ℓ E b) at hσ
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hσ
    have hpow : (layerPlusConj ℓ E b) ^ (2 : ℤ) = 1 := by
      simpa [sq] using layerPlusConj_mul_self (ℓ := ℓ) (E := E) b
    have hrem : (layerPlusConj ℓ E b) ^ n = (layerPlusConj ℓ E b) ^ (n % 2) := by
      conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
      rw [zpow_add, zpow_mul, hpow, one_zpow, one_mul]
    rw [hrem] at hn
    have h0 : 0 ≤ n % 2 := Int.emod_nonneg n (by norm_num)
    have h2 : n % 2 < 2 := Int.emod_lt_of_pos n (by norm_num)
    have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
    have hfix_U : ∀ τ ∈ (layerPlusSubgroup ℓ E b).toSubgroup, τ • y = y :=
      (mem_layerField_iff_fixed_by_layerPlusSubgroup b y).1 hy
    have hfix_c : New.Selmer.conjPlus E • y = y := by
      have hst : star (⟨y, hy⟩ : New.OddPart.layerField ℓ E b) = ⟨y, hy⟩ :=
        New.mem_maximalRealSubfield_iff_star_eq.1 hy_real
      rw [← New.OddPart.twistAutLayerField_star b] at hst
      have hval := congrArg Subtype.val hst
      change New.cmConj y = y
      simpa [New.OddPart.twistAutLayerField_val, New.OddPart.twistAutΩ_apply_true] using hval
    rcases hcases with hmod | hmod
    · rw [hmod, zpow_zero] at hn
      exact hfix_U σ ((QuotientGroup.eq_one_iff σ).1 hn.symm)
    · rw [hmod, zpow_one] at hn
      have hmemU : (New.Selmer.conjPlus E)⁻¹ * σ ∈ (layerPlusSubgroup ℓ E b).toSubgroup :=
        (QuotientGroup.eq (a := New.Selmer.conjPlus E) (b := σ)).1 hn
      calc σ • y
          = (New.Selmer.conjPlus E * ((New.Selmer.conjPlus E)⁻¹ * σ)) • y := by rw [mul_inv_cancel_left]
        _ = New.Selmer.conjPlus E • (((New.Selmer.conjPlus E)⁻¹ * σ) • y) := mul_smul _ _ _
        _ = y := by rw [hfix_U _ hmemU, hfix_c]
  · intro hx
    have hxH : x ∈ New.OddPart.layerField ℓ E b := by
      rw [mem_layerField_iff_fixed_by_layerPlusSubgroup]
      intro σ hσ
      refine hx σ ?_
      change QuotientGroup.mk σ ∈ Subgroup.zpowers (layerPlusConj ℓ E b)
      rw [(QuotientGroup.eq_one_iff σ).2 hσ]
      exact Subgroup.one_mem _
    have hc_mem : New.Selmer.conjPlus E ∈ (layerPlusMaxRealSubgroup ℓ E b).toSubgroup :=
      Subgroup.mem_zpowers (layerPlusConj ℓ E b)
    have hxc : New.cmConj x = x := hx _ hc_mem
    have hx_real : (⟨x, hxH⟩ : New.OddPart.layerField ℓ E b) ∈
        maximalRealSubfield (New.OddPart.layerField ℓ E b) := by
      rw [New.mem_maximalRealSubfield_iff_star_eq, ← New.OddPart.twistAutLayerField_star b]
      apply Subtype.ext
      simpa [New.OddPart.twistAutLayerField_val, New.OddPart.twistAutΩ_apply_true] using hxc
    exact ⟨⟨⟨x, hxH⟩, hx_real⟩, rfl⟩

/-- `layerPlusMaxRealSubgroup ℓ E b` is the profinite Galois group of
`Ω / maximalRealSubfield (layerField ℓ E b)`. -/
instance isProGalois_layerPlusMaxRealSubgroup (b : ℕ) :
    New.IsProGalois (layerPlusMaxRealSubgroup ℓ E b).toSubgroup
      (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω := by
  let Up := (layerPlusMaxRealSubgroup ℓ E b).toSubgroup
  have : IsClosed (Up : Set Gal(New.Ω / maximalRealSubfield E)) :=
    Up.isClosed_of_isOpen (layerPlusMaxRealSubgroup ℓ E b).isOpen'
  have hbase : New.IsProGalois Up (New.fixedFieldOf Up) New.Ω := inferInstance
  have hgal : IsGaloisGroup Up (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω :=
    { faithful := hbase.faithful
      commutes := ⟨fun σ x z ↦ by
        rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
        congr 1
        exact (mem_maxReal_layerField_iff_fixed_by_layerPlusMaxRealSubgroup b _).1 ⟨x, rfl⟩ σ.1 σ.2⟩
      isInvariant := ⟨fun x hx ↦
        (mem_maxReal_layerField_iff_fixed_by_layerPlusMaxRealSubgroup b x).2 fun σ hσ ↦ hx ⟨σ, hσ⟩⟩ }
  exact { toIsGaloisGroup := hgal
          isOpen_stabilizer := fun x ↦ hbase.isOpen_stabilizer x }

/-- `maximalRealSubfield (layerField ℓ E b)` is Galois over `maximalRealSubfield E`. -/
instance isGalois_maxReal_maxReal_layerField (b : ℕ) :
    IsGalois (maximalRealSubfield E) (maximalRealSubfield (New.OddPart.layerField ℓ E b)) := by
  let Up := (layerPlusMaxRealSubgroup ℓ E b).toSubgroup
  have : IsClosed (Up : Set Gal(New.Ω / maximalRealSubfield E)) :=
    Up.isClosed_of_isOpen (layerPlusMaxRealSubgroup ℓ E b).isOpen'
  have hmem_iff (x : New.Ω) :
      x ∈ New.fixedFieldOf Up ↔
        x ∈ Set.range (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω) := by
    rw [mem_maxReal_layerField_iff_fixed_by_layerPlusMaxRealSubgroup]
    exact ⟨fun hx σ hσ ↦ hx ⟨σ, hσ⟩, fun hx ⟨σ, hσ⟩ ↦ hx σ hσ⟩
  let e : New.fixedFieldOf Up ≃ₐ[maximalRealSubfield E]
      maximalRealSubfield (New.OddPart.layerField ℓ E b) :=
    { toFun := fun x ↦ ((hmem_iff x.1).1 x.2).choose
      invFun := fun x ↦ ⟨algebraMap _ New.Ω x, (hmem_iff _).2 ⟨x, rfl⟩⟩
      left_inv := fun x ↦ Subtype.ext ((hmem_iff x.1).1 x.2).choose_spec
      right_inv := fun x ↦ (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω).injective
        ((hmem_iff _).1 ((hmem_iff _).2 ⟨x, rfl⟩)).choose_spec
      map_mul' := fun x y ↦ (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω).injective (by
        rw [map_mul, ((hmem_iff (x * y).1).1 (x * y).2).choose_spec,
          ((hmem_iff x.1).1 x.2).choose_spec, ((hmem_iff y.1).1 y.2).choose_spec]; rfl)
      map_add' := fun x y ↦ (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω).injective (by
        rw [map_add, ((hmem_iff (x + y).1).1 (x + y).2).choose_spec,
          ((hmem_iff x.1).1 x.2).choose_spec, ((hmem_iff y.1).1 y.2).choose_spec]; rfl)
      commutes' := fun a ↦ (algebraMap (maximalRealSubfield (New.OddPart.layerField ℓ E b)) New.Ω).injective (by
        rw [((hmem_iff (algebraMap (maximalRealSubfield E) (New.fixedFieldOf Up) a).1).1
          (algebraMap (maximalRealSubfield E) (New.fixedFieldOf Up) a).2).choose_spec]; rfl) }
  have : Normal (maximalRealSubfield E) (maximalRealSubfield (New.OddPart.layerField ℓ E b)) :=
    Normal.of_algEquiv e
  exact ⟨⟩

/-- **Unramifiedness & exact Frobenius evaluation of `layerPlusHom` for any `IsRelSymbol ℓ E η`:**
if `v : FinPlace E⁺` satisfies `η v.asIdeal ≠ 0`, then:
1. `v` is unramified in `H_b = layerField ℓ E b / E⁺` (`inertiaGroup ≤ layerPlusSubgroup ℓ E b`), and
2. for EVERY Frobenius `φ : Gal(Ω / E⁺)` at `placeOver v`,
   `((layerPlusHom ℓ E b φ).1 : ZMod (ℓ ^ b)) = (v.q : ZMod (ℓ ^ b))` and
   `((layerPlusHom ℓ E b φ).2 : ℤ) = η v.asIdeal`.
Next consumer: `New.BrumerStark.sum_qzToComplex_mul_z_eq_euler_mul_artinHeckeL`. -/
theorem layerPlusHom_frob_eq_of_relSymbol {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ) {v : New.FinPlace (maximalRealSubfield E)}
    (hv : η v.asIdeal ≠ 0) :
    New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤
        (layerPlusSubgroup ℓ E b).toSubgroup ∧
      ∀ φ : Gal(New.Ω / maximalRealSubfield E), New.IsFrob (New.placeOver v) v.q φ →
        (((layerPlusHom ℓ E b φ).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (v.q : ZMod (ℓ ^ b)) ∧
        (((layerPlusHom ℓ E b φ).2 : ℤˣ) : ℤ) = η v.asIdeal := by
  let F := maximalRealSubfield E
  let A := New.placeOver v
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  have hℓ_notMem : (ℓ : 𝓞 F) ∉ v.asIdeal := fun hmem ↦ hv (hη.apply_of_dvd v hmem)
  have hA_ℓ : A.valuation (ℓ : New.Ω) = 1 := by
    have hmem : (ℓ : New.Ω) ∈ A := by
      have := New.Cohomology.algebraMap_ringOfIntegers_mem A (ℓ : 𝓞 F)
      simp
    have hle : A.valuation (ℓ : New.Ω) ≤ 1 := (A.valuation_le_one_iff _).2 hmem
    have hnotlt : ¬ A.valuation (ℓ : New.Ω) < 1 := by
      intro hlt
      apply hℓ_notMem
      rw [← v.isPlaceOver_placeOver (ℓ : 𝓞 F)]
      simpa using hlt
    exact le_antisymm hle (not_lt.1 hnotlt)
  have hA_pow : A.valuation ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA_ℓ, one_pow]
  -- Pick `w : FinPlace E` lying under `A` and above `v`.
  obtain ⟨w, hwA, hw_below⟩ := v.isPlaceOver_placeOver.exists_above (L := E)
  -- `toGalPlus E` range is open and acts as `Gal(Ω/E)` on `Ω`.
  have : Fact (IsOpen ((New.Selmer.toGalPlus E).range : Set Gal(New.Ω / F))) :=
    ⟨(New.Selmer.isOpenEmbedding_toGalPlus (E := E)).isOpen_range⟩
  have hproE : New.IsProGalois (New.Selmer.toGalPlus E).range E New.Ω := by
    have : IsClosed ((New.Selmer.toGalPlus E).range : Set Gal(New.Ω / F)) :=
      Subgroup.isClosed_of_isOpen _ (Fact.out)
    have hbase : New.IsProGalois (New.Selmer.toGalPlus E).range
        (New.fixedFieldOf (New.Selmer.toGalPlus E).range) New.Ω := inferInstance
    refine { toIsGaloisGroup :=
              { faithful := hbase.faithful
                commutes := ⟨fun ⟨_, g, rfl⟩ x z ↦ by
                  rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
                  congr 1
                  exact g.commutes x⟩
                isInvariant := ⟨fun x hx ↦
                  IsGaloisGroup.isInvariant.isInvariant (G := Gal(New.Ω / E)) x
                    fun g ↦ hx ⟨New.Selmer.toGalPlus E g, ⟨g, rfl⟩⟩⟩ }
             isOpen_stabilizer := fun x ↦ hbase.isOpen_stabilizer x }
  -- Helper: if `τ ∈ (toGalPlus E).range` and `IsFrob A v.q τ`, then `w.q ≤ v.q`.
  have hq_le_of_mem (τ : Gal(New.Ω / F)) (hτ_mem : τ ∈ (New.Selmer.toGalPlus E).range)
      (hτ_frob : New.IsFrob A v.q τ) : w.q ≤ v.q := by
    obtain ⟨g, rfl⟩ := hτ_mem
    have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
    let : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    let : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
    have hcard : Fintype.card (𝓞 E ⧸ w.asIdeal) = w.q := by
      rw [← Nat.card_eq_fintype_card, New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    let P : Polynomial (𝓞 E ⧸ w.asIdeal) := Polynomial.X ^ v.q - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have h1 : P.natDegree = v.q := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow v.q
        · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact v.one_lt_q
      rw [h1, Polynomial.natDegree_zero] at hdeg
      have := v.one_lt_q; omega
    have hroot (a : 𝓞 E) : a ^ v.q - a ∈ w.asIdeal := by
      rw [← hwA (a ^ v.q - a)]
      have hfix : (New.Selmer.toGalPlus E g) • algebraMap E New.Ω (a : E) = algebraMap E New.Ω (a : E) :=
        g.commutes (a : E)
      have hle : A.valuation (algebraMap E New.Ω (a : E)) ≤ 1 :=
        (A.valuation_le_one_iff _).2 (New.Cohomology.algebraMap_ringOfIntegers_mem A a)
      have h1 := hτ_frob.valuation_sub_pow_lt_one hle
      rw [hfix] at h1
      have h2 : algebraMap E New.Ω ((a ^ v.q - a : 𝓞 E) : E) =
          -(algebraMap E New.Ω (a : E) - algebraMap E New.Ω (a : E) ^ v.q) := by
        change algebraMap E New.Ω ((a : E) ^ v.q - (a : E)) = _
        rw [map_sub, map_pow]; ring
      rw [h2, Valuation.map_neg]
      exact h1
    have hsub : (Finset.univ : Finset (𝓞 E ⧸ w.asIdeal)) ⊆ P.roots.toFinset := by
      intro y _
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← map_pow, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hroot a
    calc w.q = Fintype.card (𝓞 E ⧸ w.asIdeal) := hcard.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ v.q := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
          (by rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; exact v.one_lt_q),
          Polynomial.natDegree_X_pow]
  -- Case split on split vs inert in `E / F` (ramified is excluded by `hv : η v.asIdeal ≠ 0`).
  have hcases : New.inertiaGroup Gal(New.Ω / F) A ≤ (New.Selmer.toGalPlus E).range ∧
      ∀ φ : Gal(New.Ω / F), New.IsFrob A v.q φ →
        (((galPlusSignChar E φ : ℤˣ) : ℤ)) = η v.asIdeal := by
    by_cases hsplit : star w ≠ w
    · have hη_eq : η v.asIdeal = 1 := by
        rw [← hw_below]; exact hη.apply_of_split w (by rwa [hw_below]) hsplit
      have hstar_below : (star w).below F = v := by
        rw [← hw_below]
        exact New.Selmer.primeBelowPlus_star w
      have hncard_ge : 2 ≤ {u : New.FinPlace E | u.below F = v}.ncard := by
        have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) (L := E) (w := w)
        rw [hw_below] at hefg
        have hfin : ({u : New.FinPlace E | u.below F = v} : Set (New.FinPlace E)).Finite :=
          Set.finite_of_ncard_ne_zero fun h0 ↦ by
            rw [h0, zero_mul] at hefg; exact Module.finrank_pos.ne hefg
        have hsub : ({w, star w} : Set (New.FinPlace E)) ⊆ {u : New.FinPlace E | u.below F = v} := by
          rintro u (rfl | rfl)
          · exact hw_below
          · exact hstar_below
        have h2 : ({w, star w} : Set (New.FinPlace E)).ncard = 2 := Set.ncard_pair hsplit.symm
        exact h2 ▸ Set.ncard_le_ncard hsub hfin
      have hefg := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) (L := E) (w := w)
      rw [hw_below, Algebra.IsQuadraticExtension.finrank_eq_two F E] at hefg
      have he_pos : 0 < w.asIdeal.ramificationIdx (𝓞 F) := w.asIdeal.ramificationIdx_pos (𝓞 F)
      have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := w.asIdeal.inertiaDeg_pos (𝓞 F)
      have hef_eq : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
        have hpos : 0 < w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) :=
          mul_pos he_pos hf_pos
        nlinarith
      obtain ⟨he1, hf1⟩ := mul_eq_one.1 hef_eq
      have hD_le : New.decompGroup Gal(New.Ω / F) A ≤ (New.Selmer.toGalPlus E).range :=
        v.isPlaceOver_placeOver.decompGroup_le_of_ramificationIdx_eq_one_of_inertiaDeg_eq_one
          (New.Selmer.toGalPlus E).range hwA he1 hf1
      refine ⟨fun σ hσ ↦ hD_le hσ.1, fun φ hφ ↦ ?_⟩
      rw [hη_eq, (galPlusSignChar_eq_one_iff φ).2 (hD_le hφ.1), Units.val_one]
    · rw [not_not] at hsplit
      have hq_ne : w.q ≠ v.q := fun hq ↦
        hv (by rw [← hw_below]; exact hη.apply_of_ramified w hsplit (by rwa [hw_below]))
      have hη_eq : η v.asIdeal = -1 := by
        rw [← hw_below]
        exact hη.apply_of_inert w (by rwa [hw_below]) hsplit (by rwa [hw_below])
      have hw_lies : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_below.symm⟩
      have hq_pow : v.q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q :=
        Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal
      have hf_ge2 : 2 ≤ w.asIdeal.inertiaDeg (𝓞 F) := by
        have hf_pos := w.asIdeal.inertiaDeg_pos (𝓞 F)
        have hf_ne1 : w.asIdeal.inertiaDeg (𝓞 F) ≠ 1 := fun h1 ↦ by
          rw [h1, pow_one] at hq_pow; exact hq_ne hq_pow.symm
        omega
      have hvq_lt : v.q < w.q := by
        rw [← hq_pow]
        calc v.q = v.q ^ 1 := (pow_one _).symm
          _ < v.q ^ w.asIdeal.inertiaDeg (𝓞 F) :=
            Nat.pow_lt_pow_right v.one_lt_q (by omega)
      have hnot_frob : ∀ φ : Gal(New.Ω / F), New.IsFrob A v.q φ →
          φ ∉ (New.Selmer.toGalPlus E).range := fun φ hφ hmem ↦
        not_le_of_gt hvq_lt (hq_le_of_mem φ hmem hφ)
      refine ⟨fun σ hσ ↦ ?_, fun φ hφ ↦ ?_⟩
      · by_contra hσ_not
        obtain ⟨φ₀, hφ₀⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F)
        have hφ₀_not : φ₀ ∉ (New.Selmer.toGalPlus E).range := hnot_frob φ₀ hφ₀
        have hprod_mem : φ₀ * σ⁻¹ ∈ (New.Selmer.toGalPlus E).range := by
          rw [Subgroup.mul_mem_iff_of_index_two New.Selmer.index_range_toGalPlus]
          exact iff_of_false hφ₀_not (fun h ↦ hσ_not (by simpa using Subgroup.inv_mem _ h))
        have hprod_frob : New.IsFrob A v.q (φ₀ * σ⁻¹) := by
          have := (hφ₀.mul_iff (q' := 1) (τ := σ⁻¹)).2 ((New.inertiaGroup Gal(New.Ω / F) A).inv_mem hσ)
          simpa using this
        exact hnot_frob _ hprod_frob hprod_mem
      · have hsign : galPlusSignChar E φ = -1 := by
          dsimp only [galPlusSignChar, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [ite_eq_right (hnot_frob φ hφ)]
        rw [hη_eq, hsign]; rfl
  refine ⟨fun σ hσ ↦ ?_, fun φ hφ ↦ ?_⟩
  · change σ ∈ (layerPlusHom ℓ E b).ker
    rw [MonoidHom.mem_ker]
    refine Prod.ext ?_ ?_
    · exact New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hσ hA_pow
    · exact (galPlusSignChar_eq_one_iff σ).2 (hcases.1 hσ)
  · refine ⟨?_, hcases.2 φ hφ⟩
    exact hφ.cyclotomicCharMod_eq hA_pow

/-- Every nonzero ideal `I` of `𝓞 E⁺` with `η I ≠ 0` maps into `(layerPlusHom ℓ E b).range`. -/
lemma class_mem_layerPlusHom_range_of_ne_zero {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {I : Ideal (𝓞 (maximalRealSubfield E))} (hI : I ≠ ⊥) (hηI : η I ≠ 0) :
    ∃ p ∈ (layerPlusHom ℓ E b).range,
      ((p.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (Ideal.absNorm I : ZMod (ℓ ^ b)) ∧
      ((p.2 : ℤˣ) : ℤ) = η I := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hI
  | h₂ K hK =>
    obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
    exact ⟨1, (layerPlusHom ℓ E b).range.one_mem, by simp, by rw [map_one]; rfl⟩
  | h₃ K P hK hP ih =>
    have hP_ne : P ≠ ⊥ := hP.ne_zero
    have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne).1 hP
    have hηK : η K ≠ 0 := fun h ↦ hηI (by rw [map_mul, h, mul_zero])
    have hηP : η P ≠ 0 := fun h ↦ hηI (by rw [map_mul, h, zero_mul])
    obtain ⟨pK, hpK_mem, hpK1, hpK2⟩ := ih hK hηK
    let v : New.FinPlace (maximalRealSubfield E) := ⟨P, hP_prime, hP_ne⟩
    obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / maximalRealSubfield E)
    obtain ⟨hpP1, hpP2⟩ := (layerPlusHom_frob_eq_of_relSymbol hη b (v := v) hηP).2 φ hφ
    refine ⟨layerPlusHom ℓ E b φ * pK,
      Subgroup.mul_mem _ ⟨φ, rfl⟩ hpK_mem, ?_, ?_⟩
    · simp only [Prod.fst_mul, Units.val_mul, hpK1, hpP1, map_mul, Nat.cast_mul]; rfl
    · simp only [Prod.snd_mul, Units.val_mul, hpK2, hpP2, map_mul]; rfl

/-- **Support of partial zeta values on `Gal(H_b / E⁺)`:**
for every `p : (ZMod (ℓ ^ b))ˣ × ℤˣ` NOT in `(layerPlusHom ℓ E b).range`,
`New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) k z` forces `z = 0` (for every `k ≠ 1`).
Next consumer: `New.BrumerStark.sum_qzToComplex_mul_z_eq_euler_mul_artinHeckeL` &
`New.OddPart.StickelbergerDepletion`. -/
theorem isDirichletValue_classCoeff_eq_zero_of_notMem_range
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} (hp : p ∉ (layerPlusHom ℓ E b).range)
    {k z : ℂ} (hk : k ≠ 1) (hz : New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) k z) :
    z = 0 := by
  have hzero : New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) k 0 := by
    refine (New.IsDirichletValue.zero k).congr fun I hI ↦ ?_
    symm
    unfold New.OddPart.classCoeff
    rw [ite_eq_right]
    rintro ⟨h2, h1⟩
    have hηI : η I ≠ 0 := by
      rw [h2]; exact Units.ne_zero p.2
    obtain ⟨p', hp'_mem, hp'1, hp'2⟩ := class_mem_layerPlusHom_range_of_ne_zero hη b hI hηI
    have heq : p = p' := Prod.ext
      (Units.ext (by rw [← h1, hp'1]))
      (Units.ext (by rw [← h2, hp'2]))
    exact hp (heq ▸ hp'_mem)
  exact hz.unique hk hzero

/-- **Exact character evaluation of literal `OddClasses.lean` partial zeta values at `s = 0` (`H5`):**
for any finite set `S_bad : Finset (New.FinPlace E⁺)` containing all primes where `η v = 0`,
any nontrivial character `ψ : (Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b) →* Multiplicative QZ`,
and any `z` with `∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p)`:
`∑ g, qzToComplex (ψ g) * z (layerPlusEmb g) = (∏ v ∈ S_bad, (1 - artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) * artinHeckeL (pullbackQZChar U ψ) 0`.
Next consumer: `New.BrumerStark.sum_qzToComplex_mul_theta_eq` & `ERH.DasguptaKakdeOddInput`. -/
theorem sum_qzToComplex_mul_z_eq_euler_mul_artinHeckeL
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →*
      Multiplicative New.QZ)
    (hψ : ψ ≠ 1) :
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
      (layerPlusSubgroup ℓ E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup ℓ E b).isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
      Fintype.ofFinite _
    (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g)) =
      (∏ v ∈ S_bad,
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar (layerPlusSubgroup ℓ E b) ψ) v.asIdeal)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar (layerPlusSubgroup ℓ E b) ψ) 0 := by
  intro hFinG hFintypeG
  let F := maximalRealSubfield E
  let U := layerPlusSubgroup ℓ E b
  let χ : New.QZChar Gal(New.Ω / F) := New.pullbackQZChar U ψ
  have hχ_ne : χ ≠ 0 := mt (New.pullbackQZChar_eq_zero_iff U ψ).1 hψ
  -- 1. `New.QZChar.artinHeckeL χ 0` is a Dirichlet value of `New.QZChar.artinHeckeChar χ`.
  have hL_dv : New.IsDirichletValue (fun I ↦ New.QZChar.artinHeckeChar χ I) 0
      (New.QZChar.artinHeckeL χ 0) :=
    ⟨New.QZChar.artinHeckeL χ, (New.QZChar.differentiable_artinHeckeL χ).differentiableOn,
      fun s hs ↦ New.QZChar.hasSum_artinHeckeL hχ_ne hs, rfl⟩
  -- 2. Remove the finite set `T := S_bad.image asIdeal` of primes from `artinHeckeChar χ`.
  let T : Finset (Ideal (𝓞 F)) := S_bad.image HeightOneSpectrum.asIdeal
  have hT_prime : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨v.isPrime, v.ne_bot⟩
  have hrem := New.IsDirichletValue.remove_primes T hT_prime
    (c := fun I ↦ New.QZChar.artinHeckeChar χ I) (fun P _ J ↦ map_mul _ P J) hL_dv
  have hprod_T : (∏ P ∈ T, (1 - New.QZChar.artinHeckeChar χ P * (Ideal.absNorm P : ℂ) ^ (-(0 : ℂ)))) =
      ∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar χ v.asIdeal) := by
    rw [Finset.prod_image (fun v₁ _ v₂ _ h ↦ HeightOneSpectrum.ext h)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp
  rw [hprod_T] at hrem
  -- 3. The LHS is a Dirichlet value of `∑ g, qzToComplex (ψ g) * classCoeff ℓ η b (layerPlusEmb g)`.
  have hlhs_dv : New.IsDirichletValue
      (fun I ↦ ∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * New.OddPart.classCoeff ℓ η b (layerPlusEmb ℓ E b g) I)
      0 (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g)) :=
    New.IsDirichletValue.sum Finset.univ fun g _ ↦ (hz (layerPlusEmb ℓ E b g)).const_mul _
  -- 4. Compare the two Dirichlet coefficients on every nonzero ideal `I : Ideal (𝓞 F)`.
  have hcoeff_eq : ∀ I : Ideal (𝓞 F), I ≠ ⊥ →
      (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * New.OddPart.classCoeff ℓ η b (layerPlusEmb ℓ E b g) I) =
      if ∃ P ∈ T, P ∣ I then 0 else New.QZChar.artinHeckeChar χ I := by
    intro I hI
    have hdvd_iff : (∃ P ∈ T, P ∣ I) ↔ η I = 0 := by
      constructor
      · rintro ⟨P, hP, J, rfl⟩
        obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.1 hP
        rw [map_mul, (hS_bad v).1 hvS, zero_mul]
      · intro hη0
        by_contra hnot
        have hne : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → (¬ ∃ Q ∈ T, Q ∣ J) → η J ≠ 0 := by
          intro J hJ hnotJ
          induction J using UniqueFactorizationMonoid.induction_on_prime with
          | h₁ => exact absurd rfl hJ
          | h₂ K hK =>
            obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
            rw [map_one]; exact one_ne_zero
          | h₃ K P hK hP ih =>
            have hP_ne : P ≠ ⊥ := hP.ne_zero
            have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne).1 hP
            let v : New.FinPlace F := ⟨P, hP_prime, hP_ne⟩
            have hv_notS : v ∉ S_bad := fun hvS ↦
              hnotJ ⟨v.asIdeal, Finset.mem_image.2 ⟨v, hvS, rfl⟩, dvd_mul_right _ _⟩
            have hηP : η P ≠ 0 := mt (hS_bad v).2 hv_notS
            have hnotK : ¬ ∃ Q ∈ T, Q ∣ K := fun ⟨Q, hQ, hd⟩ ↦ hnotJ ⟨Q, hQ, dvd_mul_of_dvd_right hd P⟩
            rw [map_mul]
            exact mul_ne_zero hηP (ih hK hnotK)
        exact hne I hI hnot hη0
    by_cases hbad : ∃ P ∈ T, P ∣ I
    · rw [ite_eq_left hbad]
      have hη0 : η I = 0 := hdvd_iff.1 hbad
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      have hc0 : New.OddPart.classCoeff ℓ η b (layerPlusEmb ℓ E b g) I = 0 := by
        unfold New.OddPart.classCoeff
        rw [ite_eq_right]
        rintro ⟨h2, -⟩
        exact Units.ne_zero (layerPlusEmb ℓ E b g).2 (h2.symm.trans hη0)
      rw [hc0, mul_zero]
    · rw [ite_eq_right hbad]
      have hηI : η I ≠ 0 := mt hdvd_iff.2 hbad
      -- By multiplicativity on `I`, construct `gI : Gal(Ω / F) ⧸ U` matching both `layerPlusEmb` and `artinHeckeChar χ I`.
      have hprod_I : ∀ J : Ideal (𝓞 F), J ≠ ⊥ → η J ≠ 0 →
          ∃ gJ : Gal(New.Ω / F) ⧸ U.toSubgroup,
            (((layerPlusEmb ℓ E b gJ).1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (Ideal.absNorm J : ZMod (ℓ ^ b)) ∧
            (((layerPlusEmb ℓ E b gJ).2 : ℤˣ) : ℤ) = η J ∧
            New.QZChar.artinHeckeChar χ J = (New.qzToComplex (ψ gJ) : ℂ) := by
        intro J hJ hηJ
        induction J using UniqueFactorizationMonoid.induction_on_prime with
        | h₁ => exact absurd rfl hJ
        | h₂ K hK =>
          obtain rfl : K = 1 := isUnit_iff_eq_one.1 hK
          exact ⟨1, by simp, by rw [map_one, map_one]; rfl, by rw [map_one, map_one, map_one]; rfl⟩
        | h₃ K P hK hP ih =>
          have hP_ne : P ≠ ⊥ := hP.ne_zero
          have hP_prime : P.IsPrime := (Ideal.prime_iff_isPrime hP_ne).1 hP
          have hηK : η K ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, mul_zero])
          have hηP : η P ≠ 0 := fun h ↦ hηJ (by rw [map_mul, h, zero_mul])
          obtain ⟨gK, hgK1, hgK2, hgK3⟩ := ih hK hηK
          let v : New.FinPlace F := ⟨P, hP_prime, hP_ne⟩
          obtain ⟨hunr, hfrob_eq⟩ := layerPlusHom_frob_eq_of_relSymbol hη b (v := v) hηP
          obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F)
          obtain ⟨hp1, hp2⟩ := hfrob_eq φ hφ
          have hunr_χ : New.inertiaGroup Gal(New.Ω / F) (New.placeOver v) ≤ New.QZChar.ker χ := by
            intro σ hσ
            rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
              New.pullbackQZChar_apply, (QuotientGroup.eq_one_iff σ).2 (hunr hσ), map_one]
          have hchar_P : New.QZChar.artinHeckeChar χ P =
              (New.qzToComplex (ψ (QuotientGroup.mk φ)) : ℂ) := by
            change New.QZChar.artinHeckeChar χ v.asIdeal = _
            rw [New.QZChar.artinHeckeChar_prime_of_unramified χ hunr_χ hφ, New.pullbackQZChar_apply]
          refine ⟨QuotientGroup.mk φ * gK, ?_, ?_, ?_⟩
          · rw [map_mul, Prod.fst_mul, Units.val_mul, layerPlusEmb_mk, hp1, hgK1, map_mul, Nat.cast_mul]
          · rw [map_mul, Prod.snd_mul, Units.val_mul, layerPlusEmb_mk, hp2, hgK2, map_mul]
          · rw [map_mul, hchar_P, hgK3, map_mul, map_mul, Units.val_mul]
      obtain ⟨gI, hgI1, hgI2, hgI3⟩ := hprod_I I hI hηI
      rw [Finset.sum_eq_single gI]
      · have hc1 : New.OddPart.classCoeff ℓ η b (layerPlusEmb ℓ E b gI) I = 1 := by
          unfold New.OddPart.classCoeff
          rw [ite_eq_left ⟨hgI2.symm, hgI1.symm⟩]
        rw [hc1, mul_one, hgI3]
      · intro g _ hne
        have hc0 : New.OddPart.classCoeff ℓ η b (layerPlusEmb ℓ E b g) I = 0 := by
          unfold New.OddPart.classCoeff
          rw [ite_eq_right]
          rintro ⟨h2, h1⟩
          apply hne
          apply layerPlusEmb_injective b
          exact Prod.ext (Units.ext (by rw [← h1, hgI1])) (Units.ext (by rw [← h2, hgI2]))
        rw [hc0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_univ gI) hmem
  exact (hlhs_dv.congr hcoeff_eq).unique (by norm_num) hrem

/-- **Exact character evaluation of literal `OddClasses.lean` `𝔮`-smoothed Stickelberger coefficients
`θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ` (`H5 → S1/S2`):**
for every nontrivial character `ψ` of `Gal(H_b / E⁺)`,
`∑ g, qzToComplex (ψ g) * θ (layerPlusEmb g) = (1 - artinHeckeChar (pullbackQZChar U ψ) 𝔮.asIdeal * N𝔮) * (∏ v ∈ S_bad, (1 - artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) * artinHeckeL (pullbackQZChar U ψ) 0`.
Next consumer: `New.BrumerStark.prod_odd_sum_theta_mul_eq_relativeClassNumber` &
`ERH.DasguptaKakdeOddInput` / `ERH.DKSWAtTwoInput`. -/
theorem sum_qzToComplex_mul_theta_eq
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →*
      Multiplicative New.QZ)
    (hψ : ψ ≠ 1) :
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
      (layerPlusSubgroup ℓ E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup ℓ E b).isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) :=
      Fintype.ofFinite _
    (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) =
      (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar (layerPlusSubgroup ℓ E b) ψ) 𝔮.asIdeal *
          (𝔮.q : ℂ)) *
        (∏ v ∈ S_bad,
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar (layerPlusSubgroup ℓ E b) ψ) v.asIdeal)) *
        New.QZChar.artinHeckeL (New.pullbackQZChar (layerPlusSubgroup ℓ E b) ψ) 0 := by
  intro hFinG hFintypeG
  let F := maximalRealSubfield E
  let U := layerPlusSubgroup ℓ E b
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  obtain ⟨hunr_𝔮, hfrob_𝔮⟩ := layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮
  obtain ⟨φ, hφ⟩ := 𝔮.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / F)
  obtain ⟨hp1, hp2⟩ := hfrob_𝔮 φ hφ
  let g₀ : Gal(New.Ω / F) ⧸ U.toSubgroup := QuotientGroup.mk φ
  have hg₀_emb : layerPlusEmb ℓ E b g₀ = q₀ :=
    Prod.ext (Units.ext (hp1.trans hq₁.symm)) (Units.ext (hp2.trans hq₂.symm))
  have hunr_χ : New.inertiaGroup Gal(New.Ω / F) (New.placeOver 𝔮) ≤
      New.QZChar.ker (New.pullbackQZChar U ψ) := by
    intro σ hσ
    rw [New.QZChar.mem_ker_iff, ← ofAdd_eq_one, ← New.QZChar.toHom_apply,
      New.pullbackQZChar_apply, (QuotientGroup.eq_one_iff σ).2 (hunr_𝔮 hσ), map_one]
  have hchar_𝔮 : New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal =
      (New.qzToComplex (ψ g₀) : ℂ) := by
    rw [New.QZChar.artinHeckeChar_prime_of_unramified _ hunr_χ hφ, New.pullbackQZChar_apply]
  have hshift :
      (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g * q₀⁻¹)) =
        (New.qzToComplex (ψ g₀) : ℂ) *
          ∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun g _ ↦ g * g₀⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun g₁ _ g₂ _ h ↦ mul_right_cancel h)
      (fun r _ ↦ ⟨r * g₀, Finset.mem_univ _, by group⟩)
      (fun g _ ↦ ?_)
    have hmul_ψ : (New.qzToComplex (ψ g) : ℂ) =
        (New.qzToComplex (ψ g₀) : ℂ) * (New.qzToComplex (ψ (g * g₀⁻¹)) : ℂ) := by
      rw [← Units.val_mul, ← map_mul, ← map_mul, IsMulCommutative.is_comm.comm g₀, inv_mul_cancel_right]
    have hmul_emb : layerPlusEmb ℓ E b g * q₀⁻¹ = layerPlusEmb ℓ E b (g * g₀⁻¹) := by
      rw [map_mul, map_inv, hg₀_emb]
    rw [hmul_ψ, hmul_emb, mul_assoc]
  have hsum_θ :
      (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) =
        (1 - (New.qzToComplex (ψ g₀) : ℂ) * (𝔮.q : ℂ)) *
          ∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g) := by
    calc (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ))
        = ∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
            ((New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g) -
              (𝔮.q : ℂ) * ((New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g * q₀⁻¹))) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hθ (layerPlusEmb ℓ E b g)]; ring
      _ = (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
              (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g)) -
            (𝔮.q : ℂ) * (∑ g : Gal(New.Ω / F) ⧸ U.toSubgroup,
              (New.qzToComplex (ψ g) : ℂ) * z (layerPlusEmb ℓ E b g * q₀⁻¹)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = _ := by rw [hshift]; ring
  rw [hsum_θ, hchar_𝔮, sum_qzToComplex_mul_z_eq_euler_mul_artinHeckeL hη b S_bad hS_bad hz ψ hψ]
  ring

/-- **COMPLETE END-TO-END CYCLOTOMIC-LAYER `H5` ANALYTIC CLASS NUMBER FORMULA FOR LITERAL `θ`:**
for ANY CM field `E`, ANY prime `ℓ` (odd or `ℓ = 2`), ANY layer `b : ℕ`, ANY `IsRelSymbol ℓ E η`,
ANY smoothing prime `𝔮` with `q₀`, and ANY literal `OddClasses.lean` partial zeta values `z` and
`𝔮`-smoothed Stickelberger coefficients `θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ`:
the product over ALL odd characters `ψ` of `Gal(H_b / E⁺)` of `∑ g, ψ(g) · θ(g)` satisfies the
exact smoothed & `S_bad`-depleted analytic class number formula for `H_b = layerField ℓ E b`, with
ZERO unproved hypotheses (`h_res`, `h_fe`, `hL1`, `hcond` ALL discharged!).
Next consumer: `ERH.DasguptaKakdeOddInput` (`StrongBrumerStarkStatement`) and
`ERH.DKSWAtTwoInput` (`LocalizedAnnihilationStatement`). -/
theorem prod_odd_sum_theta_mul_eq_relativeClassNumber
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) :
    let U := layerPlusSubgroup ℓ E b
    let c := layerPlusConj ℓ E b
    let H := New.OddPart.layerField ℓ E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ) :=
      Fintype.ofFinite _
    ∃ (w₀ : New.FinPlace H) (w₀p : New.FinPlace (maximalRealSubfield H)),
      w₀.below (maximalRealSubfield E) = 𝔮 ∧ w₀p.below (maximalRealSubfield E) = 𝔮 ∧
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) *
        (1 - (𝔮.q : ℂ) ^ w₀p.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below (maximalRealSubfield E) = 𝔮}.ncard =
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - (𝔮.q : ℂ) ^ w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
          {u : New.FinPlace H | u.below (maximalRealSubfield E) = 𝔮}.ncard *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  intro U c H hFinG hFintypeG hFintypeHom
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  have hunr_𝔮 : New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver 𝔮) ≤ U.toSubgroup :=
    (layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮).1
  obtain ⟨w₀, w₀p, hw₀, hw₀p, hsmooth⟩ := New.prod_odd_smoothing_mul_even_of_unramified
    (F := maximalRealSubfield E) (H := H) U c (layerPlusMaxRealSubgroup ℓ E b) rfl hunr_𝔮 (𝔮.q : ℂ)
  have hL0 := prod_odd_artinHeckeL_zero_eq_relativeClassNumber
    (F := maximalRealSubfield E) (H := H) U c (layerPlusMaxRealSubgroup ℓ E b) rfl
  refine ⟨w₀, w₀p, hw₀, hw₀p, ?_⟩
  have hprod_eval :
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) =
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ))) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
    have hψ_ne : ψ ≠ 1 := fun h1 ↦ (Finset.mem_filter.1 hψ).2 (by simp [h1])
    exact sum_qzToComplex_mul_theta_eq hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hψ_ne
  rw [hprod_eval, hL0]
  calc (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ))) *
        (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) *
        (1 - (𝔮.q : ℂ) ^ w₀p.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below (maximalRealSubfield E) = 𝔮}.ncard
      = (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        ((∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) 𝔮.asIdeal * (𝔮.q : ℂ))) *
          (1 - (𝔮.q : ℂ) ^ w₀p.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
            {u : New.FinPlace (maximalRealSubfield H) | u.below (maximalRealSubfield E) = 𝔮}.ncard) *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by ring
    _ = _ := by rw [hsmooth]

/-- **Support of the `𝔮`-smoothed Stickelberger coefficients `θ` on `Gal(H_b / E⁺)`:**
for every `p ∉ (layerPlusHom ℓ E b).range`, `θ p = 0`.
Next consumer: `New.BrumerStark.sum_qzToComplex_full_eq_sum_layerPlus` & `New.OddPart.StickelbergerDepletion`. -/
theorem theta_eq_zero_of_notMem_range
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    {p : (ZMod (ℓ ^ b))ˣ × ℤˣ} (hp : p ∉ (layerPlusHom ℓ E b).range) :
    θ p = 0 := by
  have hη𝔮 : η 𝔮.asIdeal ≠ 0 := by rw [← hq₂]; exact Units.ne_zero q₀.2
  obtain ⟨φ, hφ⟩ := 𝔮.isPlaceOver_placeOver.exists_isFrob Gal(New.Ω / maximalRealSubfield E)
  obtain ⟨hp1, hp2⟩ := (layerPlusHom_frob_eq_of_relSymbol hη b (v := 𝔮) hη𝔮).2 φ hφ
  have hq₀_mem : q₀ ∈ (layerPlusHom ℓ E b).range := by
    refine ⟨φ, ?_⟩
    exact Prod.ext (Units.ext (hp1.trans hq₁.symm)) (Units.ext (hp2.trans hq₂.symm))
  have hpq_not : p * q₀⁻¹ ∉ (layerPlusHom ℓ E b).range := fun h ↦
    hp (by simpa using Subgroup.mul_mem _ h hq₀_mem)
  have hz1 : z p = 0 := isDirichletValue_classCoeff_eq_zero_of_notMem_range hη b hp (by norm_num) (hz p)
  have hz2 : z (p * q₀⁻¹) = 0 :=
    isDirichletValue_classCoeff_eq_zero_of_notMem_range hη b hpq_not (by norm_num) (hz (p * q₀⁻¹))
  have hθ0 : (θ p : ℂ) = 0 := by rw [hθ p, hz1, hz2]; ring
  exact_mod_cast hθ0

/-- For any character `χ_G : ((ZMod (ℓ ^ b))ˣ × ℤˣ) →* Multiplicative QZ`, evaluating the
Stickelberger sum over the full ambient group `(ZMod (ℓ ^ b))ˣ × ℤˣ` equals evaluating over
`Gal(H_b / E⁺) ≅ Gal(Ω / E⁺) ⧸ layerPlusSubgroup ℓ E b`.
Next consumer: `New.BrumerStark.CharacterGroupRing` / `ERH.DasguptaKakdeOddInput`. -/
theorem sum_qzToComplex_full_eq_sum_layerPlus
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (χ_G : ((ZMod (ℓ ^ b))ˣ × ℤˣ) →* Multiplicative New.QZ) :
    let U := layerPlusSubgroup ℓ E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    (∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (New.qzToComplex (χ_G p) : ℂ) * (θ p : ℂ)) =
      ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
        (New.qzToComplex (χ_G (layerPlusEmb ℓ E b g)) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ) := by
  intro U hFinG hFintypeG
  have hsub : (∑ p : (ZMod (ℓ ^ b))ˣ × ℤˣ, (New.qzToComplex (χ_G p) : ℂ) * (θ p : ℂ)) =
      ∑ p ∈ Finset.univ.filter (fun p : (ZMod (ℓ ^ b))ˣ × ℤˣ ↦ p ∈ (layerPlusHom ℓ E b).range),
        (New.qzToComplex (χ_G p) : ℂ) * (θ p : ℂ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ p ∈ (layerPlusHom ℓ E b).range)]
    have h0 : (∑ p ∈ Finset.univ.filter (fun p : (ZMod (ℓ ^ b))ˣ × ℤˣ ↦ p ∉ (layerPlusHom ℓ E b).range),
        (New.qzToComplex (χ_G p) : ℂ) * (θ p : ℂ)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [theta_eq_zero_of_notMem_range hη b hq₁ hq₂ hz hθ (Finset.mem_filter.1 hp).2,
          Int.cast_zero, mul_zero]
    rw [h0, add_zero]
  rw [hsub]
  refine Finset.sum_bij (fun p hp ↦ QuotientGroup.mk ((Finset.mem_filter.1 hp).2.choose))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ hp₁ p₂ hp₂ h ↦ by
      have h1 := congrArg (layerPlusEmb ℓ E b) h
      rw [layerPlusEmb_mk, layerPlusEmb_mk,
        (Finset.mem_filter.1 hp₁).2.choose_spec, (Finset.mem_filter.1 hp₂).2.choose_spec] at h1
      exact h1)
    (fun g _ ↦ by
      induction g using QuotientGroup.induction_on with
      | H σ =>
        refine ⟨layerPlusHom ℓ E b σ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, rfl⟩⟩, ?_⟩
        apply layerPlusEmb_injective b
        rw [layerPlusEmb_mk, layerPlusEmb_mk]
        exact (⟨σ, rfl⟩ : layerPlusHom ℓ E b σ ∈ (layerPlusHom ℓ E b).range).choose_spec)
    (fun p hp ↦ by
      rw [layerPlusEmb_mk, (Finset.mem_filter.1 hp).2.choose_spec])

/-- **Parameter-free `[New.HasUnitSubStar E]` cyclotomic-layer `H5` analytic class number formula
(covering EVERY `P.E s` of `ERH.DKSWAtTwoInput` & `ERH.DasguptaKakdeOddInput`):**
under `[New.HasUnitSubStar E]`, `E / E⁺` is unramified at all finite places (`DyadicSmoothness.lean`),
so `S_bad` is explicitly `New.placesDividing E⁺ ℓ` (no `S_bad` argument needed!).
Next consumer: `ERH.DasguptaKakdeOddInput` (`StrongBrumerStarkStatement`) and
`ERH.DKSWAtTwoInput` (`LocalizedAnnihilationStatement`). -/
theorem prod_odd_sum_theta_mul_eq_of_hasUnitSubStar [New.HasUnitSubStar E]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) :
    let U := layerPlusSubgroup ℓ E b
    let c := layerPlusConj ℓ E b
    let H := New.OddPart.layerField ℓ E b
    let S_ℓ : Finset (New.FinPlace (maximalRealSubfield E)) :=
      (New.placesDividing (maximalRealSubfield E) ℓ).toFinite.toFinset
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ) :=
      Fintype.ofFinite _
    ∃ (w₀ : New.FinPlace H) (w₀p : New.FinPlace (maximalRealSubfield H)),
      w₀.below (maximalRealSubfield E) = 𝔮 ∧ w₀p.below (maximalRealSubfield E) = 𝔮 ∧
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) *
        (1 - (𝔮.q : ℂ) ^ w₀p.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
          {u : New.FinPlace (maximalRealSubfield H) | u.below (maximalRealSubfield E) = 𝔮}.ncard =
      (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
            Multiplicative New.QZ ↦ ψ c ≠ 1),
          ∏ v ∈ S_ℓ, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
        (1 - (𝔮.q : ℂ) ^ w₀.asIdeal.inertiaDeg (𝓞 (maximalRealSubfield E))) ^
          {u : New.FinPlace H | u.below (maximalRealSubfield E) = 𝔮}.ncard *
        (((2 : ℝ) ^ Module.finrank ℚ (maximalRealSubfield H) * (relativeClassNumber H : ℝ) /
          ((hasseUnitIndex H : ℝ) * (NumberField.Units.torsionOrder H : ℝ)) : ℝ) : ℂ) := by
  intro U c H S_ℓ hFinG hFintypeG hFintypeHom
  have hS_ℓ : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_ℓ ↔ η v.asIdeal = 0 := by
    intro v
    rw [Set.Finite.mem_toFinset, New.OddPart.isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar hη v]
    rfl
  exact prod_odd_sum_theta_mul_eq_relativeClassNumber hη b S_ℓ hS_ℓ hq₁ hq₂ hz hθ

/-- **Exact nonvanishing characterization of literal `OddClasses.lean` Stickelberger `θ` (`H5` / DK §5.2):**
for any odd character `ψ` of `Gal(H_b / E⁺)`, `∑ g, ψ(g) · θ(g) ≠ 0` if and only if
`∀ v ∈ S_bad, ¬ decompGroup (placeOver v) ≤ ker (pullbackQZChar U ψ)`.
Next consumer: `prod_nonvanishing_sum_theta_mul_eq` and `carbon-11` odd-prime H5. -/
theorem sum_qzToComplex_mul_theta_ne_zero_iff
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹))
    (ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ (layerPlusSubgroup ℓ E b).toSubgroup) →*
      Multiplicative New.QZ) (hψ : ψ (layerPlusConj ℓ E b) ≠ 1) :
    let U := layerPlusSubgroup ℓ E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
        (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) ≠ 0 ↔
      ∀ v ∈ S_bad, ¬ New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤
        New.QZChar.ker (New.pullbackQZChar U ψ) := by
  intro U hFinG hFintypeG
  have hψ_ne : ψ ≠ 1 := fun h1 ↦ hψ (by simp [h1])
  rw [sum_qzToComplex_mul_theta_eq hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hψ_ne]
  simpa only [Finset.prod_singleton] using
    New.smoothed_depleted_artinHeckeL_zero_ne_zero_iff
      (F := maximalRealSubfield E) (H := New.OddPart.layerField ℓ E b)
      U (layerPlusConj ℓ E b) (layerPlusMaxRealSubgroup ℓ E b) rfl S_bad {𝔮} hψ

/-- **Explicit nonvanishing odd-character cyclotomic-layer `H5` inclusion–exclusion formula for
literal `θ` (`H5` / DK §5.1–5.2, handling trivial zeros unconditionally with ZERO opaque existentials!):**
on `H_b = layerField ℓ E b`, taking the product over ONLY the nonvanishing odd characters
`Ω_{S_bad} = {ψ odd | ∑ g, ψ(g) θ(g) ≠ 0}` yields the exact explicit inclusion–exclusion comparison
against the subfield smoothed `L`-values `H_I` (`I ⊆ S_bad`, `c ∉ D_I`) and `New.abelianQuotDepletionFactor`.
Next consumer: `New.BrumerStark.NonvanishingRayClassIndex` and `carbon-11` odd-prime H5. -/
theorem prod_nonvanishing_sum_theta_mul_eq
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : New.OddPart.IsRelSymbol ℓ E η) (b : ℕ)
    (S_bad : Finset (New.FinPlace (maximalRealSubfield E)))
    (hS_bad : ∀ v : New.FinPlace (maximalRealSubfield E), v ∈ S_bad ↔ η v.asIdeal = 0)
    {𝔮 : New.FinPlace (maximalRealSubfield E)} {q₀ : (ZMod (ℓ ^ b))ˣ × ℤˣ}
    (hq₁ : ((q₀.1 : (ZMod (ℓ ^ b))ˣ) : ZMod (ℓ ^ b)) = (𝔮.q : ZMod (ℓ ^ b)))
    (hq₂ : ((q₀.2 : ℤˣ) : ℤ) = η 𝔮.asIdeal)
    {z : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℂ}
    (hz : ∀ p, New.IsDirichletValue (New.OddPart.classCoeff ℓ η b p) 0 (z p))
    {θ : (ZMod (ℓ ^ b))ˣ × ℤˣ → ℤ}
    (hθ : ∀ p, (θ p : ℂ) = z p - (𝔮.q : ℂ) * z (p * q₀⁻¹)) :
    let U := layerPlusSubgroup ℓ E b
    let c := layerPlusConj ℓ E b
    let H := New.OddPart.layerField ℓ E b
    let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) :=
      U.toSubgroup.quotient_finite_of_isOpen U.isOpen'
    let _ : Fintype (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) := Fintype.ofFinite _
    let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →* Multiplicative New.QZ) :=
      Fintype.ofFinite _
    let E_odd : ℕ := ∏ v ∈ S_bad, ∏ I ∈ (S_bad.erase v).powerset.filter
      (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup ℓ E b) rfl (New.decompSubgroupFinset U I) v
    let E_even : ℕ := ∏ v ∈ S_bad, ∏ I ∈ (S_bad.erase v).powerset.filter
      (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
      New.abelianQuotDepletionFactor (H := H) U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
        (layerPlusMaxRealSubgroup ℓ E b) rfl (New.decompSubgroupFinset U I) v
    ‖∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ ↦ ψ c ≠ 1 ∧
            (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
              (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) ≠ 0),
        ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)‖ *
      (E_odd : ℝ) *
      (∏ I ∈ S_bad.powerset.filter (fun I ↦ Odd I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ) :=
          Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) =
    (E_even : ℝ) *
      (∏ I ∈ S_bad.powerset.filter (fun I ↦ Even I.card ∧ c ∉ New.decompSubgroupFinset U I),
        let U_I := New.abelianSubgroup U (New.decompSubgroupFinset U I)
        let _ : Finite (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) :=
          U_I.toSubgroup.quotient_finite_of_isOpen U_I.isOpen'
        let _ : Fintype ((Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ) :=
          Fintype.ofFinite _
        ‖∏ ψI ∈ Finset.univ.filter (fun ψI : (Gal(New.Ω / maximalRealSubfield E) ⧸ U_I.toSubgroup) →*
              Multiplicative New.QZ ↦
            ψI (New.abelianSubgroupConj U c (New.decompSubgroupFinset U I)) ≠ 1),
          ((1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U_I ψI) 𝔮.asIdeal * (𝔮.q : ℂ)) *
            New.QZChar.artinHeckeL (New.pullbackQZChar U_I ψI) 0)‖) := by
  intro U c H hFinG hFintypeG hFintypeHom E_odd E_even
  have hmain :=
    norm_prod_nonvanishing_smoothed_depleted_artinHeckeL_zero_mul_eq
      (F := maximalRealSubfield E) (H := H)
      U (layerPlusConj_mul_self b) (layerPlusConj_ne_one b)
      (layerPlusMaxRealSubgroup ℓ E b) rfl S_bad {𝔮}
  have hfilter : Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
        Multiplicative New.QZ ↦ ψ c ≠ 1 ∧
          (∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
            (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) ≠ 0) =
      Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
        Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ ∀ v ∈ S_bad,
          ¬ New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤
            New.QZChar.ker (New.pullbackQZChar U ψ)) := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun hψ ↦
      sum_qzToComplex_mul_theta_ne_zero_iff hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hψ
  have hprod_eq : (∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ ∀ v ∈ S_bad,
            ¬ New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤
              New.QZChar.ker (New.pullbackQZChar U ψ)),
        ∑ g : Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup,
          (New.qzToComplex (ψ g) : ℂ) * (θ (layerPlusEmb ℓ E b g) : ℂ)) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : (Gal(New.Ω / maximalRealSubfield E) ⧸ U.toSubgroup) →*
          Multiplicative New.QZ ↦ ψ c ≠ 1 ∧ ∀ v ∈ S_bad,
            ¬ New.decompGroup Gal(New.Ω / maximalRealSubfield E) (New.placeOver v) ≤
              New.QZChar.ker (New.pullbackQZChar U ψ)),
        ((∏ v ∈ ({𝔮} : Finset _),
            (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal * (v.q : ℂ))) *
         (∏ v ∈ S_bad, (1 - New.QZChar.artinHeckeChar (New.pullbackQZChar U ψ) v.asIdeal)) *
          New.QZChar.artinHeckeL (New.pullbackQZChar U ψ) 0) := by
    refine Finset.prod_congr rfl fun ψ hψ ↦ ?_
    have hψ_ne : ψ ≠ 1 := fun h1 ↦ (Finset.mem_filter.1 hψ).2.1 (by simp [h1])
    rw [Finset.prod_singleton]
    exact sum_qzToComplex_mul_theta_eq hη b S_bad hS_bad hq₁ hq₂ hz hθ ψ hψ_ne
  rw [hfilter, hprod_eq]
  simpa only [Finset.prod_singleton] using hmain

end CyclotomicLayerH5

end New.BrumerStark
