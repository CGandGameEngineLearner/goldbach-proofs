import New.Congruences.BrumerStark.SelmerModule
import New.Congruences.FirstOrder.OddClasses

/-!
# Dyadic Brumer–Stark smoothness (`μ(H_b) ∩ (1 + 𝔓) = {1}`), DKSW condition `(A)`, and minus-quotient injection

This file proves three unconditional arithmetic-algebraic prerequisites for the dyadic track
(DKSW `arXiv:2310.16399` Theorem 1.2 under `(A)` → `ERH.DKSWAtTwoInput k`, `OddClasses.lean:6166`)
and the odd track (Dasgupta–Kakde *Ann. of Math.* 197 (2023), Lemma 2.1 & Theorem 1.3 →
`ERH.DasguptaKakdeOddInput k`, `OddClasses.lean:6177`):

1. **Torsion-freeness of `Σ'`-smoothed units (`μ(H_b) ∩ (1 + 𝔓) = {1}`):**
   for EVERY prime `ℓ` (both `ℓ = 2` and odd `ℓ`), EVERY CM field `E`, EVERY layer `b : ℕ`,
   and EVERY smoothing prime `𝔮` of `E⁺` satisfying `η 𝔮 ≠ 0` and
   `∀ r, r.Prime → (r : 𝓞 E⁺) ∈ 𝔮.asIdeal → [E⁺ : ℚ] + 1 < r`:
   * `New.OddPart.exists_layerKer_cyclotomicCharMod_ne_one_of_unram`: `cyclotomicCharMod r` is
     nontrivial on `layerKer ℓ E b = Gal(Ω / H_b)`.
   * `New.OddPart.not_exists_isPrimitiveRoot_layerField`: `H_b = layerField ℓ E b` contains NO
     primitive `r`-th root of unity.
   * `New.OddPart.eq_one_of_pow_eq_one_of_sub_one_mem_layerField`: for EVERY finite place `𝔓` of
     `H_b` above `𝔮` and every root of unity `ζ : 𝓞 H_b` (`ζ ^ n = 1`, `0 < n`),
     `ζ - 1 ∈ 𝔓.asIdeal → ζ = 1`.
   * `New.OddPart.eq_one_of_isOfFinOrder_of_sub_one_mem_layerField` &
     `New.OddPart.eq_one_of_isOfFinOrder_unit_sub_one_mem_layerField`: the `Σ'`-smoothed unit
     group of `H_b` (units congruent to `1` modulo `𝔓`) is **torsion-free**.

2. **Unconditional DKSW Condition `(A)` for `H_b = layerField 2 E b / E⁺` (`[New.HasPrimitiveRoot5040 E]`):**
   * `New.OddPart.inertiaGroup_fixes_E_of_not_dvd_two_of_hasPrimitiveRoot5040` &
     `New.OddPart.inertiaGroup_fixes_layerField_of_not_dvd_two`: for EVERY non-dyadic finite
     place `v` of `E⁺` (`(2 : 𝓞 E⁺) ∉ v.asIdeal`) and EVERY `A : New.ClosurePlace` over `v`,
     `inertiaGroup Gal(Ω / E⁺) A` fixes `H_b = layerField 2 E b` pointwise (complete unramifiedness
     of `H_b / E⁺` outside `2`, certifying DKSW `(A)` with `Σ = S_∞ ∪ S_2` and `Σ' = {𝔮}` for
     every `P : New.Parameters k` and every stage `s`).
   * `New.OddPart.dyadicSigmaPlace`: the concrete place set `InfinitePlace H_b ⊕ {w | 2 ∈ w}`
     above `Σ = S_∞ ∪ S_2`, with nonempty infinite-place locus fixed by complex conjugation.

3. **Concrete under-`(A)` minus-quotient injection `A / (1 + c) A ↪ B / (1 + c) B`:**
   * `New.OddPart.minusQuotient`, `New.OddPart.minusQuotientMap`,
     `New.OddPart.minusQuotientMap_injective_of_add_conj_mem`, and
     `New.OddPart.minusQuotientMap_injective_of_dyadicSigma_exact`: packages the exact sequence
     `0 → A → B → X_Σ → 0` over `dyadicSigmaPlace` into an explicit injective additive homomorphism
     `minusQuotient cA →+ minusQuotient cB` (DKSW Prop. 4.7 case `(A)`).
-/

noncomputable section

open NumberField Finset

namespace New.OddPart

local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

section SmoothUnitsTorsionFree

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω]

private lemma eq_of_natCast_mem_prime {F : Type} [Field F] [NumberField F]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (v : FinPlace F)
    (hpv : (p : 𝓞 F) ∈ v.asIdeal) (hqv : (q : 𝓞 F) ∈ v.asIdeal) : p = q := by
  by_contra hne
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (by
      simpa [Int.natAbs_natCast] using (Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    have hsum : ((a : 𝓞 F) * (p : 𝓞 F) + (b : 𝓞 F) * (q : 𝓞 F)) ∈ v.asIdeal :=
      v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpv) (v.asIdeal.mul_mem_left _ hqv)
    have heq : (a : 𝓞 F) * (p : 𝓞 F) + (b : 𝓞 F) * (q : 𝓞 F) = 1 := by
      have hcast : ((a * (p : ℤ) + b * (q : ℤ) : ℤ) : 𝓞 F) = ((1 : ℤ) : 𝓞 F) :=
        congrArg (Int.cast : ℤ → 𝓞 F) hab
      simpa using hcast
    rwa [heq] at hsum
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)

/-- Every finite place `v` of a number field `F` contains a unique rational prime `r : ℕ`. -/
lemma exists_prime_natCast_mem {F : Type} [Field F] [NumberField F] (v : FinPlace F) :
    ∃ r : ℕ, r.Prime ∧ (r : 𝓞 F) ∈ v.asIdeal := by
  have hq_mem : (v.q : 𝓞 F) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd v.one_lt_q.ne'
  -- Since `v.asIdeal` is prime and `v.q ∈ v.asIdeal`, some prime factor of `v.q` lies in `v.asIdeal`.
  have hmem_of_dvd : ∀ n : ℕ, 0 < n → (n : 𝓞 F) ∈ v.asIdeal →
      ∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn hnv
      by_cases h1 : n = 1
      · subst h1
        exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using hnv)) v.isPrime.ne_top
      · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
        obtain ⟨m, rfl⟩ := hpn
        have hm0 : 0 < m := Nat.pos_of_mul_pos_left hn
        rw [Nat.cast_mul] at hnv
        rcases v.isPrime.mem_or_mem hnv with hpm | hmm
        · exact ⟨p, hp, hpm⟩
        · have hm_lt : m < p * m := lt_mul_of_one_lt_left hm0 hp.one_lt
          exact ih m hm_lt hm0 hmm
  exact hmem_of_dvd v.q (lt_trans zero_lt_one v.one_lt_q) hq_mem

/-- **Public ramification non-containment of `μ_r` in `H_b = E(μ_{ℓ^b})` (`r > [E⁺ : ℚ] + 1`):**
if `𝔮` is a finite place of `E⁺` unramified in `E / E⁺` and away from `ℓ` (`η 𝔮 ≠ 0`) lying over
a rational prime `r > [E⁺ : ℚ] + 1`, then `cyclotomicCharMod r` is nontrivial on
`layerKer ℓ E b = Gal(Ω / H_b)`. -/
theorem exists_layerKer_cyclotomicCharMod_ne_one_of_unram {r : ℕ} [Fact r.Prime] {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hr_mem : (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal)
    (hr_gt : Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    ∃ g ∈ New.OddPart.layerKer ℓ E b,
      New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g ≠ 1 := by
  classical
  let F := maximalRealSubfield E
  have hr : r.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hr_ge3 : 3 ≤ r := by
    have := Module.finrank_pos (R := ℚ) (M := maximalRealSubfield E)
    omega
  have hl𝔮 : (ℓ : 𝓞 F) ∉ 𝔮.asIdeal := fun h ↦ hη𝔮 (hη.apply_of_dvd 𝔮 h)
  have h2𝔮 : ((2 : ℕ) : 𝓞 F) ∉ 𝔮.asIdeal := fun h ↦ by
    have h_eq : (2 : ℕ) = r := eq_of_natCast_mem_prime Nat.prime_two hr 𝔮 h hr_mem
    omega
  obtain ⟨w, hw_below⟩ : ∃ w : FinPlace E, w.below F = 𝔮 := FinPlace.comap_surjective _ 𝔮
  let A : New.ClosurePlace := New.placeOver w
  have hAw : New.IsPlaceOver A w := w.isPlaceOver_placeOver
  have hA𝔮 : New.IsPlaceOver A 𝔮 := hw_below ▸ hAw.isPlaceOver_below
  have hAr : A (r : New.Ω) < 1 := by
    have h1 := (hA𝔮 (r : 𝓞 F)).2 hr_mem
    simpa using h1
  by_contra h_all
  push Not at h_all
  have h_ex (a : (ZMod r)ˣ) : ∃ γ : Gal(New.Ω / ℚ), γ ∈ New.inertiaGroup Gal(New.Ω / ℚ) A ∧
      New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r γ = a := by
    have hval_ne : ((a : ZMod r).val) ≠ 0 := by
      intro h0
      have h_z : (a : ZMod r) = 0 := (ZMod.val_eq_zero _).1 h0
      have h_u := a.isUnit
      rw [h_z] at h_u
      have : Nontrivial (ZMod r) := ZMod.nontrivial_iff.2 hr.ne_one
      exact not_isUnit_zero h_u
    have hcop : r.Coprime (a : ZMod r).val :=
      hr.coprime_iff_not_dvd.2 fun hd ↦
        absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hval_ne) hd) (not_le.2 (ZMod.val_lt _))
    obtain ⟨γ, hγ_in, hγ_cyc⟩ := New.OddPart.exists_inertia_cyclotomicChar_eq hAr hcop
    refine ⟨γ, hγ_in, Units.ext ?_⟩
    have h1 : (New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω (r ^ 1) γ : ZMod (r ^ 1)) =
        (((a : ZMod r).val : ℕ) : ZMod (r ^ 1)) := by
      rw [New.cyclotomicCharMod_prime_pow_eq]
      change PadicInt.toZModPow 1 ((New.cyclotomicChar New.Ω r γ : ℤ_[r]ˣ) : ℤ_[r]) = _
      rw [hγ_cyc, map_natCast]
    have h2 := New.cyclotomicCharMod_eq_of_dvd (M := r) (N := r ^ 1)
      (dvd_of_eq (pow_one r).symm) h1
    simpa [ZMod.natCast_zmod_val] using h2
  choose γ hγ_in hγ_cyc using h_ex
  let Φ : (ZMod r)ˣ → (F →ₐ[ℚ] New.Ω) :=
    fun a ↦ (γ a).toAlgHom.comp (IsScalarTower.toAlgHom ℚ F New.Ω)
  have hΦ_inj : Function.Injective Φ := by
    intro a₁ a₂ hΦ
    let δ : Gal(New.Ω / ℚ) := (γ a₁)⁻¹ * γ a₂
    have hδ_in : δ ∈ New.inertiaGroup Gal(New.Ω / ℚ) A :=
      (New.inertiaGroup Gal(New.Ω / ℚ) A).mul_mem
        ((New.inertiaGroup Gal(New.Ω / ℚ) A).inv_mem (hγ_in a₁)) (hγ_in a₂)
    have hδ_fixF : ∀ x : F, δ (algebraMap F New.Ω x) = algebraMap F New.Ω x := by
      intro x
      have hx : γ a₁ (algebraMap F New.Ω x) = γ a₂ (algebraMap F New.Ω x) :=
        congrArg (fun f : F →ₐ[ℚ] New.Ω ↦ f x) hΦ
      change (γ a₁)⁻¹ (γ a₂ (algebraMap F New.Ω x)) = algebraMap F New.Ω x
      rw [← hx]
      exact (γ a₁).symm_apply_apply _
    obtain ⟨δF, hδF⟩ : ∃ δF : Gal(New.Ω / F), ∀ x : New.Ω, δF x = (δ : New.Ω ≃+* New.Ω) x :=
      exists_gal_eq_of_fix (δ : New.Ω ≃+* New.Ω) hδ_fixF
    have hδF_in : δF ∈ New.inertiaGroup Gal(New.Ω / F) A := by
      refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
      · rw [show δF • x = δ • x from hδF x]; exact New.mem_decompGroup_iff.1 hδ_in.1 x
      · rw [show δF • x = δ • x from hδF x]; exact hδ_in.2 x hx
    have hδF_fixE : ∀ x : E, δF (algebraMap E New.Ω x) = algebraMap E New.Ω x := by
      rcases fix_or_star_of_galPlus (E := E) δF with h_one | h_star
      · exact h_one
      · exfalso
        have h_mem_A : ∀ y : New.Ω, δF • y ∈ A ↔ y ∈ A := New.mem_decompGroup_iff.1 hδF_in.1
        have h_lt_iff (y : New.Ω) : A.valuation (δF • y) < 1 ↔ A.valuation y < 1 := by
          by_cases hy : y = 0
          · subst hy; simp [show δF • (0 : New.Ω) = 0 from map_zero δF]
          · have hτy : δF • y ≠ 0 := fun h0 ↦ hy (δF.injective (h0.trans (map_zero δF).symm))
            have h_iff (z : New.Ω) (hz : z ≠ 0) : A.valuation z < 1 ↔ z⁻¹ ∉ A := by
              rw [← not_le, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
                inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff A.valuation).2 hz))]
            rw [h_iff (δF • y) hτy, h_iff y hy,
              show (δF • y)⁻¹ = δF • y⁻¹ from (map_inv₀ δF y).symm]
            exact not_congr (h_mem_A y⁻¹)
        have hw_star : star w = w := by
          refine IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
          rw [New.mem_star_place, ← hAw (star x), ← hAw x]
          have h1 := h_lt_iff (algebraMap E New.Ω (x : E))
          have h2 : δF • algebraMap E New.Ω (x : E) = algebraMap E New.Ω ((star x : 𝓞 E) : E) :=
            h_star x
          rwa [h2] at h1
        have h_star_sub (x : 𝓞 E) : star x - x ∈ w.asIdeal := by
          rw [← hAw (star x - x)]
          have hxA : A.valuation (algebraMap E New.Ω (x : E)) ≤ 1 :=
            A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A x⟩
          have h_in := hδF_in.2 (algebraMap E New.Ω (x : E)) hxA
          rw [pow_one] at h_in
          have h_eq : δF • algebraMap E New.Ω (x : E) - algebraMap E New.Ω (x : E) =
              algebraMap E New.Ω ((star x - x : 𝓞 E) : E) := by
            change δF (algebraMap E New.Ω (x : E)) - algebraMap E New.Ω (x : E) = _
            rw [h_star (x : E)]
            simp [map_sub]
          rwa [h_eq] at h_in
        have h_le : 𝔮.asIdeal ≤ w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) := by
          rw [← hw_below]; exact le_rfl
        let qMap : 𝓞 F ⧸ 𝔮.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
          Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 E)) h_le
        have hqMap_surj : Function.Surjective qMap := by
          intro y
          obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
          have h_sym_mem : (x : E) + star (x : E) ∈ F := by
            show (x : E) + star (x : E) ∈ maximalRealSubfield E
            rw [New.mem_maximalRealSubfield_iff_star_eq]
            simp [add_comm]
          have h_sym_int : IsIntegral ℤ (⟨(x : E) + star (x : E), h_sym_mem⟩ : F) := by
            have h1 : IsIntegral ℤ ((x + star x : 𝓞 E) : E) := (x + star x).2
            exact (isIntegral_algebraMap_iff (R := ℤ) (A := F) (B := E)).1 h1
          let u : 𝓞 F := ⟨⟨(x : E) + star (x : E), h_sym_mem⟩, h_sym_int⟩
          have hu_eq : algebraMap (𝓞 F) (𝓞 E) u = x + star x := by
            apply RingOfIntegers.coe_injective
            rfl
          have : 𝔮.asIdeal.IsMaximal := 𝔮.isPrime.isMaximal 𝔮.ne_bot
          let _ : Field (𝓞 F ⧸ 𝔮.asIdeal) := Ideal.Quotient.field 𝔮.asIdeal
          have h2_ne : (Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F)) ≠ 0 := by
            intro h0
            exact h2𝔮 (by simpa using Ideal.Quotient.eq_zero_iff_mem.1 h0)
          refine ⟨(Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F))⁻¹ * Ideal.Quotient.mk 𝔮.asIdeal u, ?_⟩
          have h2q : qMap (Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F)) =
              Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) := by
            rw [show (2 : 𝓞 F) = ((2 : ℕ) : 𝓞 F) by norm_num, map_natCast, map_natCast,
              show (2 : 𝓞 E) = ((2 : ℕ) : 𝓞 E) by norm_num, map_natCast]
          have h2w_ne : Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) ≠ 0 := by
            intro h0
            have h1 : (2 : 𝓞 E) ∈ w.asIdeal := Ideal.Quotient.eq_zero_iff_mem.1 h0
            have h3 : ((2 : ℕ) : 𝓞 F) ∈ 𝔮.asIdeal := by
              rw [← hw_below, FinPlace.below, FinPlace.mem_comap, map_natCast]
              simpa using h1
            exact h2𝔮 h3
          have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
          let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
          have h_mul2 : Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) *
              qMap ((Ideal.Quotient.mk 𝔮.asIdeal (2 : 𝓞 F))⁻¹ * Ideal.Quotient.mk 𝔮.asIdeal u) =
              Ideal.Quotient.mk w.asIdeal (2 : 𝓞 E) * Ideal.Quotient.mk w.asIdeal x := by
            rw [← h2q, ← map_mul, ← mul_assoc, mul_inv_cancel₀ h2_ne, one_mul]
            have hq_u : qMap (Ideal.Quotient.mk 𝔮.asIdeal u) =
                Ideal.Quotient.mk w.asIdeal (x + star x) := by
              simp [qMap, hu_eq]
            rw [hq_u, h2q, ← map_mul]
            apply Ideal.Quotient.eq.2
            have h_eq : x + star x - (2 : 𝓞 E) * x = star x - x := by ring
            rw [h_eq]
            exact h_star_sub x
          exact mul_left_cancel₀ h2w_ne h_mul2
        have hq_le : w.q ≤ 𝔮.q := by
          have : Finite (𝓞 F ⧸ 𝔮.asIdeal) := by
            have hpos : 0 < 𝔮.q := lt_trans zero_lt_one 𝔮.one_lt_q
            rw [FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] at hpos
            exact Nat.finite_of_card_ne_zero hpos.ne'
          rw [FinPlace.q, FinPlace.q, Ideal.absNorm_apply, Ideal.absNorm_apply,
            Submodule.cardQuot_apply, Submodule.cardQuot_apply]
          exact Nat.card_le_card_of_surjective qMap hqMap_surj
        have hq_ge : 𝔮.q ≤ w.q := by
          have h_pow : 𝔮.q ^ w.asIdeal.inertiaDeg (𝓞 F) = w.q := by
            rw [← hw_below]; exact (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
          have h_f_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := by
            by_contra h0
            rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h_pow
            have := w.one_lt_q; omega
          rw [← h_pow]
          exact Nat.le_self_pow h_f_pos.ne' _
        have hq_eq : w.q = (w.below F).q := by rw [hw_below]; omega
        exact hη𝔮 (hw_below ▸ hη.apply_of_ramified w hw_star hq_eq)
    obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ x : New.Ω, g x = (δF : New.Ω ≃+* New.Ω) x :=
      exists_gal_eq_of_fix (δF : New.Ω ≃+* New.Ω) hδF_fixE
    have hg_in : g ∈ New.inertiaGroup Gal(New.Ω / E) A := by
      refine ⟨New.mem_decompGroup_iff.2 fun x ↦ ?_, fun x hx ↦ ?_⟩
      · change g • x ∈ A ↔ x ∈ A; rw [show g • x = δF • x from hg x]
        exact New.mem_decompGroup_iff.1 hδF_in.1 x
      · rw [show g • x = δF • x from hg x]
        exact hδF_in.2 x hx
    have hNℓ : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
      rw [Nat.cast_pow, map_pow, hA𝔮.valuation_natCast_eq_one_iff.2 hl𝔮, one_pow]
    have hg_ker : g ∈ New.OddPart.layerKer ℓ E b :=
      New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg_in hNℓ
    have hg_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g = 1 := h_all g hg_ker
    have hδ_r : New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r δ = 1 := by
      have h_eq : New.cyclotomicCharMod (Γ := Gal(New.Ω / ℚ)) New.Ω r δ =
          New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g :=
        New.cyclotomicCharMod_eq_of_equivariant (j := RingHom.id New.Ω) fun x ↦ by
          change δ x = g x; rw [hg x]; exact (hδF x).symm
      exact h_eq.trans hg_r
    have h_a : a₁⁻¹ * a₂ = 1 := by
      rw [← hγ_cyc a₁, ← hγ_cyc a₂, ← map_inv, ← map_mul]
      exact hδ_r
    exact eq_of_inv_mul_eq_one h_a
  have hcard_le : Fintype.card (ZMod r)ˣ ≤ Fintype.card (F →ₐ[ℚ] New.Ω) :=
    Fintype.card_le_of_injective Φ hΦ_inj
  have hcard_zmod : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
  have hcard_emb : Fintype.card (F →ₐ[ℚ] New.Ω) = Module.finrank ℚ (maximalRealSubfield E) :=
    AlgHom.card ℚ F New.Ω
  omega

/-- **Non-containment of `μ_r` in `H_b = E(μ_{ℓ^b})`:** under the exact smoothing-prime
hypothesis `η 𝔮 ≠ 0` and residue characteristic `r > [E⁺ : ℚ] + 1`, the cyclotomic layer
`H_b = layerField ℓ E b` contains NO primitive `r`-th root of unity. -/
theorem not_exists_isPrimitiveRoot_layerField {r : ℕ} [Fact r.Prime] {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hr_mem : (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal)
    (hr_gt : Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    ¬∃ ζ : New.OddPart.layerField ℓ E b, IsPrimitiveRoot ζ r := by
  have hr : r.Prime := Fact.out
  have : NeZero r := ⟨hr.ne_zero⟩
  rintro ⟨ζ, hζ⟩
  obtain ⟨g, hg_ker, hg_ne⟩ :=
    exists_layerKer_cyclotomicCharMod_ne_one_of_unram hη hη𝔮 hr_mem hr_gt
  have hζ_Ω : IsPrimitiveRoot (ζ : New.Ω) r :=
    hζ.map_of_injective (algebraMap (New.OddPart.layerField ℓ E b) New.Ω).injective
  have hg_fix : g • (ζ : New.Ω) = (ζ : New.Ω) := ζ.2 ⟨g, hg_ker⟩
  have h_one : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω r g = 1 := by
    apply Units.ext
    rw [Units.val_one, show (1 : ZMod r) = ((1 : ℕ) : ZMod r) by simp, New.cyclotomicCharMod_eq_iff]
    intro z hz
    obtain ⟨k, -, rfl⟩ := hζ_Ω.eq_pow_of_pow_eq_one hz
    rw [pow_one, smul_pow', hg_fix]
  exact hg_ne h_one

/-- **Torsion-freeness of `Σ'`-smoothed roots of unity (`μ(H_b) ∩ (1 + 𝔓) = {1}`):**
for EVERY prime `ℓ` (dyadic or odd), CM field `E`, layer `b : ℕ`, smoothing prime `𝔮` of `E⁺`
satisfying `η 𝔮 ≠ 0` and `∀ r, r.Prime → (r : 𝓞 E⁺) ∈ 𝔮.asIdeal → [E⁺ : ℚ] + 1 < r`, and EVERY
finite place `𝔓` of `H_b = layerField ℓ E b` lying over `𝔮`: any root of unity `ζ : 𝓞 H_b` with
`ζ - 1 ∈ 𝔓.asIdeal` equals `1`. -/
theorem eq_one_of_pow_eq_one_of_sub_one_mem_layerField {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {𝔓 : FinPlace (New.OddPart.layerField ℓ E b)}
    (h𝔓 : (𝔓.below E).below (maximalRealSubfield E) = 𝔮)
    {ζ : 𝓞 (New.OddPart.layerField ℓ E b)} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1)
    (hsub : ζ - 1 ∈ 𝔓.asIdeal) : ζ = 1 := by
  by_contra hne
  obtain ⟨r, hr_prime, hr_mem⟩ := exists_prime_natCast_mem 𝔮
  have hr_gt : Module.finrank ℚ (maximalRealSubfield E) + 1 < r := hq_char r hr_prime hr_mem
  have hr_mem_𝔓 : (r : 𝓞 (New.OddPart.layerField ℓ E b)) ∈ 𝔓.asIdeal := by
    have h1 : algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (r : 𝓞 (maximalRealSubfield E)) ∈
        (𝔓.below E).asIdeal := by
      rw [← h𝔓] at hr_mem
      exact hr_mem
    have h2 : algebraMap (𝓞 E) (𝓞 (New.OddPart.layerField ℓ E b))
        (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) (r : 𝓞 (maximalRealSubfield E))) ∈
        𝔓.asIdeal := h1
    simpa [map_natCast] using h2
  -- Extract a prime-order root of unity `ω = ζ ^ (orderOf ζ / p)` still congruent to `1` mod `𝔓`.
  have hord_pos : 0 < orderOf ζ :=
    orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, hζ⟩)
  have hord_ne_one : orderOf ζ ≠ 1 := fun h1 ↦ hne (orderOf_eq_one_iff.1 h1)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hord_ne_one
  obtain ⟨m, hm⟩ := hp_dvd
  let ω : 𝓞 (New.OddPart.layerField ℓ E b) := ζ ^ m
  have hω_pow : ω ^ p = 1 := by
    change (ζ ^ m) ^ p = 1
    rw [← pow_mul, mul_comm, ← hm]
    exact pow_orderOf_eq_one ζ
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    have h_le : orderOf ζ ≤ m := Nat.le_of_dvd (Nat.pos_of_mul_pos_left (hm ▸ hord_pos))
      (orderOf_dvd_of_pow_eq_one h1)
    have h_lt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left (hm ▸ hord_pos))
      hp_prime.one_lt
    omega
  have hω_sub : ω - 1 ∈ 𝔓.asIdeal := by
    have hdvd : ζ - 1 ∣ ζ ^ m - 1 := by
      simpa using sub_dvd_pow_sub_pow ζ 1 m
    exact 𝔓.asIdeal.mem_of_dvd hdvd hsub
  -- `∑_{k < p} ω^k = 0`, while each `ω^k ≡ 1 (mod 𝔓)`, forcing `p ∈ 𝔓.asIdeal`, hence `p = r`.
  have hsum_zero : ∑ k ∈ range p, ω ^ k = 0 := by
    have hmul : (ω - 1) * ∑ k ∈ range p, ω ^ k = 0 := by
      rw [mul_geom_sum, hω_pow, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_left (sub_ne_zero.2 hω_ne_one)
  have hp_mem_𝔓 : (p : 𝓞 (New.OddPart.layerField ℓ E b)) ∈ 𝔓.asIdeal := by
    have hdiff : ∑ k ∈ range p, (ω ^ k - 1) ∈ 𝔓.asIdeal :=
      𝔓.asIdeal.sum_mem fun k _ ↦
        𝔓.asIdeal.mem_of_dvd (by simpa using sub_dvd_pow_sub_pow ω 1 k) hω_sub
    rw [Finset.sum_sub_distrib, hsum_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, zero_sub] at hdiff
    exact 𝔓.asIdeal.neg_mem_iff.1 hdiff
  have hp_eq_r : p = r := eq_of_natCast_mem_prime hp_prime hr_prime 𝔓 hp_mem_𝔓 hr_mem_𝔓
  subst hp_eq_r
  -- Then `(ω : layerField ℓ E b)` is a primitive `r`-th root of unity in `layerField ℓ E b`.
  have hprim : IsPrimitiveRoot (ω : New.OddPart.layerField ℓ E b) p := by
    refine (IsPrimitiveRoot.iff_def _ p).2 ⟨?_, fun d hd ↦ ?_⟩
    · change (algebraMap (𝓞 (New.OddPart.layerField ℓ E b)) (New.OddPart.layerField ℓ E b) ω) ^ p = 1
      rw [← map_pow, hω_pow, map_one]
    · by_contra hndvd
      have hcop : Nat.Coprime d p := (hp_prime.coprime_iff_not_dvd.2 hndvd).symm
      have hωd : ω ^ d = 1 := RingOfIntegers.coe_injective (by
        rw [map_pow, map_one]; exact hd)
      have h1 : ω ^ Nat.gcd d p = 1 := pow_gcd_eq_one.2 ⟨hωd, hω_pow⟩
      rw [hcop.gcd_eq_one, pow_one] at h1
      exact hω_ne_one h1
  have : Fact p.Prime := ⟨hp_prime⟩
  exact not_exists_isPrimitiveRoot_layerField hη hη𝔮 hr_mem hr_gt ⟨(ω : New.OddPart.layerField ℓ E b), hprim⟩

/-- **Torsion-freeness of `Σ'`-smoothed integral units (`(𝓞 H_b)ˣ`):** any finite-order unit of
`𝓞 (layerField ℓ E b)` congruent to `1` modulo a place `𝔓` above `𝔮` is `1`. -/
theorem eq_one_of_isOfFinOrder_of_sub_one_mem_layerField {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {𝔓 : FinPlace (New.OddPart.layerField ℓ E b)}
    (h𝔓 : (𝔓.below E).below (maximalRealSubfield E) = 𝔮)
    {u : (𝓞 (New.OddPart.layerField ℓ E b))ˣ} (hu : IsOfFinOrder u)
    (hsub : (u : 𝓞 (New.OddPart.layerField ℓ E b)) - 1 ∈ 𝔓.asIdeal) : u = 1 := by
  obtain ⟨n, hn, hun⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have hval : (u : 𝓞 (New.OddPart.layerField ℓ E b)) ^ n = 1 := by
    rw [← Units.val_pow_eq_pow_val, hun, Units.val_one]
  exact Units.ext (eq_one_of_pow_eq_one_of_sub_one_mem_layerField hη hη𝔮 hq_char h𝔓 hn hval hsub)

/-- **Torsion-freeness of `Σ'`-smoothed field units (`H_bˣ`):** any finite-order element
`x : (layerField ℓ E b)ˣ` that is integral and congruent to `1` modulo a place `𝔓` above `𝔮`
equals `1`. -/
theorem eq_one_of_isOfFinOrder_unit_sub_one_mem_layerField {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {𝔓 : FinPlace (New.OddPart.layerField ℓ E b)}
    (h𝔓 : (𝔓.below E).below (maximalRealSubfield E) = 𝔮)
    {x : (New.OddPart.layerField ℓ E b)ˣ} (hx : IsOfFinOrder x)
    (hx_int : IsIntegral ℤ (x : New.OddPart.layerField ℓ E b))
    (hsub : (⟨(x : New.OddPart.layerField ℓ E b), hx_int⟩ :
      𝓞 (New.OddPart.layerField ℓ E b)) - 1 ∈ 𝔓.asIdeal) : x = 1 := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  let ζ : 𝓞 (New.OddPart.layerField ℓ E b) := ⟨(x : New.OddPart.layerField ℓ E b), hx_int⟩
  have hζ : ζ ^ n = 1 := RingOfIntegers.coe_injective (by
    rw [map_pow, map_one]
    change (x : New.OddPart.layerField ℓ E b) ^ n = 1
    rw [← Units.val_pow_eq_pow_val, hxn, Units.val_one])
  have h1 : ζ = 1 := eq_one_of_pow_eq_one_of_sub_one_mem_layerField hη hη𝔮 hq_char h𝔓 hn hζ hsub
  exact Units.ext (congrArg Subtype.val h1)

/-- **Torsion-freeness of `New.BrumerStark.smoothUnits` (exact interface for `Sel.exists_char_eq`
and DKSW admissibility):** whenever `S'` contains at least one finite place `𝔓` of
`H_b = layerField ℓ E b` lying over a smoothing prime `𝔮` of `E⁺` (`η 𝔮 ≠ 0` and residue
characteristic `r > [E⁺ : ℚ] + 1`), every finite-order element of `smoothUnits H_b S'` is `1`. -/
theorem smoothUnits_torsionFree_layerField {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)
    {S' : Set (FinPlace (New.OddPart.layerField ℓ E b))}
    (hS' : ∃ 𝔓 ∈ S', (𝔓.below E).below (maximalRealSubfield E) = 𝔮) :
    ∀ α : New.BrumerStark.smoothUnits (New.OddPart.layerField ℓ E b) S',
      ∀ m : ℕ, 0 < m → α ^ m = 1 → α = 1 := by
  obtain ⟨𝔓, h𝔓S', h𝔓⟩ := hS'
  intro α m hm hαm
  have hx_pow : (α : (New.OddPart.layerField ℓ E b)ˣ) ^ m = 1 := by
    exact_mod_cast congrArg Subtype.val hαm
  have hx_val_pow : ((α : (New.OddPart.layerField ℓ E b)ˣ) : New.OddPart.layerField ℓ E b) ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val, hx_pow, Units.val_one]
  have hx_int : IsIntegral ℤ
      ((α : (New.OddPart.layerField ℓ E b)ˣ) : New.OddPart.layerField ℓ E b) :=
    ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', by
      simp [hx_val_pow]⟩
  let ζ : 𝓞 (New.OddPart.layerField ℓ E b) :=
    ⟨((α : (New.OddPart.layerField ℓ E b)ˣ) : New.OddPart.layerField ℓ E b), hx_int⟩
  have hlt : 𝔓.valuation (New.OddPart.layerField ℓ E b)
      (algebraMap (𝓞 (New.OddPart.layerField ℓ E b)) (New.OddPart.layerField ℓ E b) (ζ - 1)) < 1 := by
    rw [map_sub, map_one]
    exact α.2 𝔓 h𝔓S'
  have hsub : ζ - 1 ∈ 𝔓.asIdeal := by
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at hlt
    exact (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem 𝔓 (ζ - 1)).1 hlt
  have hx1 : (α : (New.OddPart.layerField ℓ E b)ˣ) = 1 :=
    eq_one_of_isOfFinOrder_unit_sub_one_mem_layerField hη hη𝔮 hq_char h𝔓
      (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hx_pow⟩) hx_int hsub
  exact Subtype.ext hx1

/-- **Torsion-freeness of `smoothUnits H_b {𝔓 ∣ 𝔮}`:** specialization to the exact set of places
of `H_b = layerField ℓ E b` lying over `𝔮` (no extra nonemptiness hypothesis needed). -/
theorem smoothUnits_torsionFree_above_prime {b : ℕ}
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    {𝔮 : FinPlace (maximalRealSubfield E)} (hη𝔮 : η 𝔮.asIdeal ≠ 0)
    (hq_char : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ 𝔮.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) :
    ∀ α : New.BrumerStark.smoothUnits (New.OddPart.layerField ℓ E b)
      {𝔓 : FinPlace (New.OddPart.layerField ℓ E b) |
        (𝔓.below E).below (maximalRealSubfield E) = 𝔮},
      ∀ m : ℕ, 0 < m → α ^ m = 1 → α = 1 := by
  obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) 𝔮
  obtain ⟨𝔓, h𝔓⟩ := FinPlace.comap_surjective (algebraMap E (New.OddPart.layerField ℓ E b)) w
  have h𝔓_below : (𝔓.below E).below (maximalRealSubfield E) = 𝔮 := by
    change FinPlace.comap _ (FinPlace.comap _ 𝔓) = 𝔮
    rw [h𝔓, hw]
  exact smoothUnits_torsionFree_layerField hη hη𝔮 hq_char ⟨𝔓, h𝔓_below, h𝔓_below⟩

end SmoothUnitsTorsionFree

section UnramifiednessAndConditionA

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]

/-- **Every finite place of `E⁺` is unramified in `E / E⁺` under `[New.HasUnitSubStar E]`**
(in particular under `[New.HasPrimitiveRoot5040 E]`, hence for `E = P.E s` at every stage `s`,
INCLUDING primes above `2` and `3`): every inertia element `τ ∈ inertiaGroup Gal(Ω / E⁺) A`
fixes `E` pointwise. -/
theorem inertiaGroup_fixes_E_of_hasUnitSubStar [New.HasUnitSubStar E]
    (A : New.ClosurePlace) {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : τ ∈ New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) A) :
    ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x := by
  rcases fix_or_star_of_galPlus (E := E) τ with h_fix | h_star
  · exact h_fix
  · exfalso
    obtain ⟨y, hy_unit⟩ := New.HasUnitSubStar.exists_isUnit_sub_star (E := E)
    obtain ⟨z, hzy⟩ := hy_unit.exists_right_inv
    have hyA : A.valuation (algebraMap E New.Ω (y : E)) ≤ 1 :=
      A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A y⟩
    have hzA : A.valuation (algebraMap E New.Ω (z : E)) ≤ 1 :=
      A.valuation_le_one ⟨_, New.Cohomology.algebraMap_ringOfIntegers_mem A z⟩
    have h_in := hτ.2 (algebraMap E New.Ω (y : E)) hyA
    rw [pow_one] at h_in
    have h_eq : τ • algebraMap E New.Ω (y : E) - algebraMap E New.Ω (y : E) =
        -(algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) := by
      change τ (algebraMap E New.Ω (y : E)) - algebraMap E New.Ω (y : E) = _
      rw [h_star (y : E)]
      have hsy : ((y - star y : 𝓞 E) : E) = (y : E) - star (y : E) := rfl
      rw [hsy, map_sub]
      ring
    rw [h_eq, Valuation.map_neg] at h_in
    have h_prod_one : A.valuation (algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) *
        A.valuation (algebraMap E New.Ω (z : E)) = 1 := by
      rw [← map_mul, ← map_mul]
      have hmul : (((y - star y : 𝓞 E) : E) * (z : E)) = 1 := by
        simpa only [map_mul, map_one] using congrArg (algebraMap (𝓞 E) E) hzy
      rw [hmul, map_one, map_one]
    have h_prod_lt : A.valuation (algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) *
        A.valuation (algebraMap E New.Ω (z : E)) < 1 := by
      calc A.valuation (algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) *
            A.valuation (algebraMap E New.Ω (z : E))
          ≤ A.valuation (algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) * 1 :=
            mul_le_mul_of_nonneg_left hzA zero_le
        _ = A.valuation (algebraMap E New.Ω (((y - star y : 𝓞 E) : E))) := mul_one _
        _ < 1 := h_in
    exact ne_of_lt h_prod_lt h_prod_one

/-- **Complete unramifiedness of `H_b = layerField ℓ E b / E⁺` away from `ℓ` (ALL primes `ℓ`,
including `ℓ = 2` and odd `ℓ`):** under `[New.HasUnitSubStar E]` (automatic for
`[New.HasPrimitiveRoot5040 E]`, hence for every `P.E s`), for EVERY finite place `v` of `E⁺` not
dividing `ℓ` and EVERY `A : New.ClosurePlace` over `v`, every inertia element
`τ ∈ inertiaGroup Gal(Ω / E⁺) A` fixes `H_b = layerField ℓ E b` pointwise.
Certifies BOTH DKSW condition `(A)` at `ℓ = 2` AND `S_ram(E / E⁺) = ∅` (so `Σ' = T`) for odd `ℓ`. -/
theorem inertiaGroup_fixes_layerField_of_not_dvd_prime {ℓ : ℕ} [New.ThePrime ℓ]
    [New.HasUnitSubStar E] (b : ℕ) {v : FinPlace (maximalRealSubfield E)}
    (hvℓ : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : τ ∈ New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) A) :
    ∀ x : New.OddPart.layerField ℓ E b, τ (x : New.Ω) = (x : New.Ω) := by
  have hτE : ∀ y : E, τ (algebraMap E New.Ω y) = algebraMap E New.Ω y :=
    inertiaGroup_fixes_E_of_hasUnitSubStar A hτ
  obtain ⟨g, hg⟩ : ∃ g : Gal(New.Ω / E), ∀ y : New.Ω, g y = (τ : New.Ω ≃+* New.Ω) y :=
    exists_gal_eq_of_fix (τ : New.Ω ≃+* New.Ω) hτE
  have hg_in : g ∈ New.inertiaGroup Gal(New.Ω / E) A := by
    refine ⟨New.mem_decompGroup_iff.2 fun y ↦ ?_, fun y hy ↦ ?_⟩
    · change g • y ∈ A ↔ y ∈ A
      rw [show g • y = τ • y from hg y]
      exact New.mem_decompGroup_iff.1 hτ.1 y
    · rw [show g • y = τ • y from hg y]
      exact hτ.2 y hy
  have hNℓ : A ((ℓ ^ b : ℕ) : New.Ω) = 1 := by
    rw [Nat.cast_pow, map_pow, hA.valuation_natCast_eq_one_iff.2 hvℓ, one_pow]
  have hg_ker : g ∈ New.OddPart.layerKer ℓ E b :=
    New.cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg_in hNℓ
  intro x
  have hgx : g (x : New.Ω) = τ (x : New.Ω) := hg (x : New.Ω)
  rw [← hgx]
  exact x.2 ⟨g, hg_ker⟩

omit [Algebra E New.Ω] in
/-- **No finite place of `E` ramifies over `E⁺` under `[New.HasUnitSubStar E]`** (including primes
above `2` and `3`). -/
theorem not_ramified_of_hasUnitSubStar [New.HasUnitSubStar E] (w : FinPlace E) :
    ¬(star w = w ∧ w.q = (w.below (maximalRealSubfield E)).q) := by
  classical
  rintro ⟨h_star, h_q⟩
  obtain ⟨y, hy_unit⟩ := New.HasUnitSubStar.exists_isUnit_sub_star (E := E)
  let v := w.below (maximalRealSubfield E)
  let _ : Field (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  let _ : Fintype (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) := Fintype.ofFinite _
  let _ : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  let f : 𝓞 (maximalRealSubfield E) ⧸ v.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.Quotient.lift v.asIdeal
      ((Ideal.Quotient.mk w.asIdeal).comp (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E)))
      fun a ha ↦ (Ideal.Quotient.eq_zero_iff_mem).2 ha
  have h_card : Fintype.card (𝓞 (maximalRealSubfield E) ⧸ v.asIdeal) =
      Fintype.card (𝓞 E ⧸ w.asIdeal) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply,
      ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← Ideal.absNorm_apply]
    exact h_q.symm
  have h_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, h_card⟩ |>.2
  obtain ⟨a_bar, ha_bar⟩ := h_surj (Ideal.Quotient.mk w.asIdeal y)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a_bar
  have h_sub_mem : y - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a ∈ w.asIdeal := by
    have h_eq : Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) =
        Ideal.Quotient.mk w.asIdeal y := ha_bar
    exact (Ideal.Quotient.eq_zero_iff_mem).1 (by rw [map_sub, h_eq, sub_self])
  have h_star_a : star (algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) =
      algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a :=
    Subtype.ext (New.mem_maximalRealSubfield_iff_star_eq.1 (a : maximalRealSubfield E).2)
  have h_sub_star : star y - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a ∈ w.asIdeal := by
    have h1 : star (y - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) ∈ (star w).asIdeal :=
      New.mem_star_place.2 (by rwa [star_star])
    rw [h_star, star_sub, h_star_a] at h1
    exact h1
  have h_diff : y - star y ∈ w.asIdeal := by
    have h := Ideal.sub_mem w.asIdeal h_sub_mem h_sub_star
    have h_alg : (y - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) -
        (star y - algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a) = y - star y := by ring
    rwa [h_alg] at h
  exact w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem w.asIdeal h_diff hy_unit)

omit [Algebra E New.Ω] in
/-- **`S_ram(E / E⁺) = ∅` for EVERY prime `ℓ` under `[New.HasUnitSubStar E]`:**
`η v = 0 ↔ (ℓ : 𝓞 E⁺) ∈ v.asIdeal`. -/
theorem isRelSymbol_eq_zero_iff_dvd_prime_of_hasUnitSubStar {ℓ : ℕ} [New.HasUnitSubStar E]
    {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ} (hη : IsRelSymbol ℓ E η)
    (v : FinPlace (maximalRealSubfield E)) :
    η v.asIdeal = 0 ↔ (ℓ : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal := by
  refine ⟨fun h0 ↦ ?_, fun hℓ ↦ hη.apply_of_dvd v hℓ⟩
  by_contra hℓ
  obtain ⟨w, rfl⟩ := FinPlace.comap_surjective (algebraMap (maximalRealSubfield E) E) v
  by_cases h_split : star w ≠ w
  · rw [hη.apply_of_split w hℓ h_split] at h0; norm_num at h0
  · rw [not_not] at h_split
    have hq : w.q ≠ (w.below (maximalRealSubfield E)).q :=
      fun h ↦ not_ramified_of_hasUnitSubStar w ⟨h_split, h⟩
    rw [hη.apply_of_inert w hℓ h_split hq] at h0; norm_num at h0

/-- **Unramifiedness of `E / E⁺` away from `2` under `[New.HasPrimitiveRoot5040 E]`:**
specialization of `inertiaGroup_fixes_E_of_hasUnitSubStar`. -/
theorem inertiaGroup_fixes_E_of_not_dvd_two_of_hasPrimitiveRoot5040
    [New.HasPrimitiveRoot5040 E] {v : FinPlace (maximalRealSubfield E)}
    (_hv2 : (2 : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal)
    {A : New.ClosurePlace} (_hA : New.IsPlaceOver A v)
    {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : τ ∈ New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) A) :
    ∀ x : E, τ (algebraMap E New.Ω x) = algebraMap E New.Ω x :=
  inertiaGroup_fixes_E_of_hasUnitSubStar A hτ

/-- **Unconditional DKSW Condition `(A)` unramifiedness away from `2`:**
specialization of `inertiaGroup_fixes_layerField_of_not_dvd_prime` at `ℓ = 2`. -/
theorem inertiaGroup_fixes_layerField_of_not_dvd_two [New.HasPrimitiveRoot5040 E]
    (b : ℕ) {v : FinPlace (maximalRealSubfield E)}
    (hv2 : (2 : 𝓞 (maximalRealSubfield E)) ∉ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v)
    {τ : Gal(New.Ω / maximalRealSubfield E)}
    (hτ : τ ∈ New.inertiaGroup Gal(New.Ω / maximalRealSubfield E) A) :
    ∀ x : New.OddPart.layerField 2 E b, τ (x : New.Ω) = (x : New.Ω) :=
  inertiaGroup_fixes_layerField_of_not_dvd_prime (ℓ := 2) b (by simpa using hv2) hA hτ

/-- Variable-archimedean-set dyadic places of `H_b = layerField 2 E b`: a chosen subset `S_inf` of
infinite places (e.g. a single real place `{w}` as in DKSW Thm. 2.4, or all infinite places)
together with the finite places dividing `2`. -/
abbrev dyadicSigmaPlaceOf (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) (S_inf : Set (InfinitePlace (New.OddPart.layerField 2 E b))) : Type :=
  S_inf ⊕
    {w : FinPlace (New.OddPart.layerField 2 E b) // (2 : 𝓞 (New.OddPart.layerField 2 E b)) ∈ w.asIdeal}

/-- Any nonempty subset `S_inf` of infinite places of `H_b` gives a fixed point for any involution
on `dyadicSigmaPlaceOf E b S_inf` that fixes `S_inf` (certifying DKSW condition `(A)` for any
archimedean choice `S_inf`, including a single real place `{w}`). -/
lemma exists_fixed_dyadicSigmaPlaceOf (b : ℕ)
    {S_inf : Set (InfinitePlace (New.OddPart.layerField 2 E b))} (hS_ne : S_inf.Nonempty)
    (cS : dyadicSigmaPlaceOf E b S_inf → dyadicSigmaPlaceOf E b S_inf)
    (h_fix_inf : ∀ w : S_inf, cS (Sum.inl w) = Sum.inl w) :
    ∃ ω₀ : dyadicSigmaPlaceOf E b S_inf, cS ω₀ = ω₀ := by
  obtain ⟨w₀, hw₀⟩ := hS_ne
  exact ⟨Sum.inl ⟨w₀, hw₀⟩, h_fix_inf ⟨w₀, hw₀⟩⟩

/-- The concrete set of places of `H_b = layerField 2 E b` above `Σ = S_∞ ∪ S_2`:
all infinite places of `H_b` together with all finite places of `H_b` dividing `2`. -/
abbrev dyadicSigmaPlace (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
    (b : ℕ) : Type :=
  InfinitePlace (New.OddPart.layerField 2 E b) ⊕
    {w : FinPlace (New.OddPart.layerField 2 E b) // (2 : 𝓞 (New.OddPart.layerField 2 E b)) ∈ w.asIdeal}

/-- Every infinite place of `H_b = layerField 2 E b` lies in `dyadicSigmaPlace`, providing a
nonempty locus fixed by complex conjugation (certifying DKSW condition `(A)`). -/
lemma exists_fixed_dyadicSigmaPlace (b : ℕ)
    (cS : dyadicSigmaPlace E b → dyadicSigmaPlace E b)
    (h_fix_inf : ∀ w : InfinitePlace (New.OddPart.layerField 2 E b),
      cS (Sum.inl w) = Sum.inl w) :
    ∃ ω₀ : dyadicSigmaPlace E b, cS ω₀ = ω₀ := by
  let w₀ : InfinitePlace (New.OddPart.layerField 2 E b) := Classical.arbitrary _
  exact ⟨Sum.inl w₀, h_fix_inf w₀⟩

end UnramifiednessAndConditionA

section MinusQuotient

/-- The minus-part quotient `M / (1 + c) M` of an additive group `M` equipped with an
involution `c : M →+ M` (the exact minus-part functor of DKSW at `ℓ = 2`). -/
abbrev minusQuotient {M : Type*} [AddCommGroup M] (c : M →+ M) : Type _ :=
  M ⧸ (AddMonoidHom.id M + c).range

/-- Induced additive map `A / (1 + c_A) A →+ B / (1 + c_B) B` from a `c`-equivariant homomorphism
`f : A →+ B`. -/
def minusQuotientMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {cA : A →+ A} {cB : B →+ B} (f : A →+ B) (hf : ∀ a, f (cA a) = cB (f a)) :
    minusQuotient cA →+ minusQuotient cB :=
  QuotientAddGroup.map (AddMonoidHom.id A + cA).range (AddMonoidHom.id B + cB).range f <| by
    rintro _ ⟨a, rfl⟩
    refine ⟨f a, ?_⟩
    simp [hf a]

/-- **Injectivity criterion for `minusQuotientMap`:** if `f : A →+ B` is injective and satisfies
`f(A) ∩ (1 + c_B) B ⊆ (1 + c_B) f(A)`, then `minusQuotientMap f : A / (1 + c_A) A →+ B / (1 + c_B) B`
is injective. -/
theorem minusQuotientMap_injective_of_add_conj_mem {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {cA : A →+ A} {cB : B →+ B} (f : A →+ B) (hf_inj : Function.Injective f)
    (hf : ∀ a, f (cA a) = cB (f a))
    (h_inter : ∀ b : B, b + cB b ∈ f.range → ∃ a : A, b + cB b = f a + cB (f a)) :
    Function.Injective (minusQuotientMap f hf) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  induction q using QuotientAddGroup.induction_on with
  | H a =>
    rw [minusQuotientMap, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff] at hq
    obtain ⟨b, hb⟩ := hq
    change b + cB b = f a at hb
    obtain ⟨a', ha'⟩ := h_inter b ⟨a, hb.symm⟩
    rw [← hf a', ← map_add] at ha'
    have h_eq : a = a' + cA a' := hf_inj (hb.symm.trans ha')
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨a', h_eq.symm⟩

private lemma exists_sub_conj_eq_of_add_conj_eq_zero_aux {Ω M : Type*} [AddCommGroup M]
    (h2 : ∀ a : M, a + a = 0 → a = 0) {c : Ω → Ω} (hc : Function.Involutive c)
    {ω₀ : Ω} (hω₀ : c ω₀ = ω₀) (x : Ω →₀ M) (hx : ∀ ω, x ω + x (c ω) = 0) :
    ∃ y : Ω →₀ M, (y.sum fun _ a ↦ a) = 0 ∧ ∀ ω, x ω = y ω - y (c ω) := by
  classical
  let _ : LinearOrder Ω := linearOrderOfSTO WellOrderingRel
  let z : Ω →₀ M :=
    Finsupp.onFinset x.support (fun ω ↦ if ω < c ω then x ω else 0) fun ω hω ↦ by
      by_contra hns
      have h0 : x ω = 0 := Finsupp.notMem_support_iff.1 hns
      simp [h0] at hω
  let s : M := z.sum fun _ a ↦ a
  let y : Ω →₀ M := z - Finsupp.single ω₀ s
  refine ⟨y, ?_, fun ω ↦ ?_⟩
  · have hsum_sub : (y.sum fun _ a ↦ a) =
        (z.sum fun _ a ↦ a) - ((Finsupp.single ω₀ s).sum fun _ a ↦ a) :=
      Finsupp.sum_sub_index (fun _ _ _ ↦ rfl)
    rw [hsum_sub, Finsupp.sum_single_index rfl, sub_self]
  · have hy_sub : y ω - y (c ω) = z ω - z (c ω) := by
      simp only [y, Finsupp.sub_apply]
      by_cases hω : ω = ω₀
      · subst hω; rw [hω₀]; abel
      · have hcω : c ω ≠ ω₀ := fun h ↦ hω (by rw [← hc ω, h, hω₀])
        rw [Finsupp.single_eq_of_ne hω, Finsupp.single_eq_of_ne hcω]
        abel
    rw [hy_sub]
    rcases lt_trichotomy ω (c ω) with hlt | heq | hgt
    · have hnot : ¬c ω < c (c ω) := by rw [hc ω]; exact not_lt.2 hlt.le
      simp [z, hlt, hnot]
    · have h0 : x ω = 0 := h2 (x ω) (by simpa [← heq] using hx ω)
      simp [z, ← heq, h0]
    · have hnot : ¬ω < c ω := not_lt.2 hgt.le
      have hlt' : c ω < c (c ω) := by rwa [hc ω]
      have hneg : x ω = -x (c ω) := eq_neg_of_add_eq_zero_left (hx ω)
      simp [z, hnot, hlt', hneg]

/-- **Concrete under-`(A)` Ritter–Weiss minus-part injection for ANY nonempty archimedean subset
`S_inf` (including a single real place `{w}` as in DKSW Thm. 2.4):** given any exact sequence
`0 → A →f B →ρ X_Σ → 0` over `dyadicSigmaPlaceOf E b S_inf`, `minusQuotientMap f` is injective. -/
theorem minusQuotientMap_injective_of_dyadicSigmaOf_exact {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ)
    {S_inf : Set (InfinitePlace (New.OddPart.layerField 2 E b))} (hS_ne : S_inf.Nonempty)
    {A B M : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (h2 : ∀ a : M, a + a = 0 → a = 0)
    {cA : A →+ A} {cB : B →+ B} (hcB : ∀ x, cB (cB x) = x)
    (f : A →+ B) (hf_inj : Function.Injective f) (hf : ∀ a, f (cA a) = cB (f a))
    (ρ : B →+ (dyadicSigmaPlaceOf E b S_inf →₀ M))
    (hρker : ∀ x : B, ρ x = 0 ↔ x ∈ f.range)
    (hρsurj : ∀ y : dyadicSigmaPlaceOf E b S_inf →₀ M,
      (y.sum fun _ a ↦ a) = 0 → ∃ x : B, ρ x = y)
    {cS : dyadicSigmaPlaceOf E b S_inf → dyadicSigmaPlaceOf E b S_inf}
    (hcS : Function.Involutive cS)
    (h_fix_inf : ∀ w : S_inf, cS (Sum.inl w) = Sum.inl w)
    (hρc : ∀ x ω, ρ (cB x) ω = ρ x (cS ω)) :
    Function.Injective (minusQuotientMap f hf) := by
  obtain ⟨ω₀, hω₀⟩ := exists_fixed_dyadicSigmaPlaceOf (E := E) b hS_ne cS h_fix_inf
  refine minusQuotientMap_injective_of_add_conj_mem f hf_inj hf fun x hx ↦ ?_
  have hsum_zero : ∀ ω, ρ x ω + ρ x (cS ω) = 0 := fun ω ↦ by
    have h0 := (hρker (x + cB x)).2 hx
    rw [map_add] at h0
    have h1 := DFunLike.congr_fun h0 ω
    rw [Finsupp.add_apply, hρc] at h1
    exact h1
  obtain ⟨y, hy0, hy⟩ := exists_sub_conj_eq_of_add_conj_eq_zero_aux h2 hcS hω₀ (ρ x) hsum_zero
  obtain ⟨x', hx'⟩ := hρsurj y hy0
  have hmem : x - (x' - cB x') ∈ f.range := by
    rw [← hρker]
    ext ω
    rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, hρc, hx', hy ω]
    simp
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ?_⟩
  rw [ha, map_sub, map_sub, hcB]
  abel

/-- **Concrete under-`(A)` Ritter–Weiss minus-part injection on `dyadicSigmaPlace`:**
given any exact sequence `0 → A →f B →ρ X_Σ → 0` (where `X_Σ` is the degree-zero divisors on
`dyadicSigmaPlace E b` with coefficients in a `2`-torsion-free abelian group `M`, e.g. `ℤ` or
`ℤ_[2]`) compatible with complex conjugation fixing infinite places, the induced map
`minusQuotientMap f : A / (1 + c_A) A →+ B / (1 + c_B) B` is **injective**. -/
theorem minusQuotientMap_injective_of_dyadicSigma_exact {E : Type} [Field E] [NumberField E]
    [IsCMField E] [Algebra E New.Ω] (b : ℕ)
    {A B M : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M]
    (h2 : ∀ a : M, a + a = 0 → a = 0)
    {cA : A →+ A} {cB : B →+ B} (hcB : ∀ x, cB (cB x) = x)
    (f : A →+ B) (hf_inj : Function.Injective f) (hf : ∀ a, f (cA a) = cB (f a))
    (ρ : B →+ (dyadicSigmaPlace E b →₀ M))
    (hρker : ∀ x : B, ρ x = 0 ↔ x ∈ f.range)
    (hρsurj : ∀ y : dyadicSigmaPlace E b →₀ M, (y.sum fun _ a ↦ a) = 0 → ∃ x : B, ρ x = y)
    {cS : dyadicSigmaPlace E b → dyadicSigmaPlace E b} (hcS : Function.Involutive cS)
    (h_fix_inf : ∀ w : InfinitePlace (New.OddPart.layerField 2 E b), cS (Sum.inl w) = Sum.inl w)
    (hρc : ∀ x ω, ρ (cB x) ω = ρ x (cS ω)) :
    Function.Injective (minusQuotientMap f hf) := by
  obtain ⟨ω₀, hω₀⟩ := exists_fixed_dyadicSigmaPlace (E := E) b cS h_fix_inf
  refine minusQuotientMap_injective_of_add_conj_mem f hf_inj hf fun x hx ↦ ?_
  have hsum_zero : ∀ ω, ρ x ω + ρ x (cS ω) = 0 := fun ω ↦ by
    have h0 := (hρker (x + cB x)).2 hx
    rw [map_add] at h0
    have h1 := DFunLike.congr_fun h0 ω
    rw [Finsupp.add_apply, hρc] at h1
    exact h1
  obtain ⟨y, hy0, hy⟩ := exists_sub_conj_eq_of_add_conj_eq_zero_aux h2 hcS hω₀ (ρ x) hsum_zero
  obtain ⟨x', hx'⟩ := hρsurj y hy0
  have hmem : x - (x' - cB x') ∈ f.range := by
    rw [← hρker]
    ext ω
    rw [map_sub, map_sub, Finsupp.sub_apply, Finsupp.sub_apply, hρc, hx', hy ω]
    simp
  obtain ⟨a, ha⟩ := hmem
  refine ⟨a, ?_⟩
  rw [ha, map_sub, map_sub, hcB]
  abel

/-- For any involution `c`, a fixed element `c x = x` satisfies `2 • x ∈ range (1 + c)`. -/
lemma two_smul_mem_range_add_conj_of_fix {M : Type*} [AddCommGroup M] {c : M →+ M}
    {x : M} (hx : c x = x) : (2 : ℕ) • x ∈ (AddMonoidHom.id M + c).range :=
  ⟨x, by simp [two_nsmul, hx]⟩

/-- For any additive endomorphism `c`, if `x - c x ∈ range (1 + c)` then `2 • x ∈ range (1 + c)`
(so `ker (1 - c)` on `M / (1 + c) M` is `2`-torsion). -/
lemma two_smul_mem_range_add_conj_of_sub_mem {M : Type*} [AddCommGroup M] {c : M →+ M}
    {x : M} (hx : x - c x ∈ (AddMonoidHom.id M + c).range) :
    (2 : ℕ) • x ∈ (AddMonoidHom.id M + c).range := by
  obtain ⟨y, hy⟩ := hx
  change y + c y = x - c x at hy
  refine ⟨x + y, ?_⟩
  change (x + y) + c (x + y) = (2 : ℕ) • x
  rw [map_add, two_nsmul]
  have h1 : x + y + (c x + c y) = x + c x + (y + c y) := by abel
  rw [h1, hy]
  abel

end MinusQuotient

end New.OddPart
