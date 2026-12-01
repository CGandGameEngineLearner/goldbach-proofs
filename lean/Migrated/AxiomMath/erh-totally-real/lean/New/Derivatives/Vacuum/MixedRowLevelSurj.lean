import New.Derivatives.Vacuum.FieldThreeLevelGeneral
import New.Derivatives.Vacuum.GeneralLevelSurj
import New.Derivatives.Vacuum.JointStageRealization
import New.Reduction.Data.ReflexRayArtin

/-!
# General-`k` Mixed-Row Field 3 (`level`) Surjectivity for `ERH.ThetaModel`

Discharges `h_oneCopy_lower` (exact signature of `carbon-24`'s
`ERH.ThetaModel.exists_of_principalModel_and_etaleStageCharts` in `StageThetaUpper.lean`) for
**every totally real number field `k`** and **all `2 ^ [k : ℚ]` mixed and pure rows `β`**
simultaneously, via:

1. **Section 1 — Chebotarev Split-Prime Principalizer (`exists_splitPrime_principalizer` &
   `mixedRow_chebotarev_factorization`):**
   Given `(βE) = I_A * I_B * I_q` (`GeneralLevelSurj.mixedRow_level_factorization`), applies
   `New.exists_prime_ray_representative` to choose a degree-1 prime ideal `𝔟 = w.asIdeal` of odd
   prime norm `r ∉ {2, 3, p, q}` with `𝔟 ⊔ starIdeal 𝔟 = ⊤` and `I_A * I_q * 𝔟 = Ideal.span {γ}`
   such that:
   - `IsCoprime γ (star γ)`, `γ ≠ star γ`, `γ ≠ 0`;
   - `∀ τ : P.Φ s, ‖ιₚ (Φ τ (star γ))‖ = 1` and `‖ιₚ (Φ τ βE / Φ τ γ)‖ = 1`;
   - `‖ιₚ (∏ τ, Φ τ γ)‖ = ‖ιₚ D_β‖`;
   - `J_int := starIdeal I_q * starIdeal 𝔟 * 𝔟_compl` (with `𝔟 * 𝔟_compl = (r)`) satisfies
     `J_int * starIdeal J_int = Ideal.span {(q * r ^ 2 : 𝓞 (P.E s))}` with `p ∤ q * r ^ 2`.
-/

noncomputable section

namespace New.MixedRowLevelSurj

open NumberField RingOfIntegers Ideal Complex ComplexConjugate Fintype Finset Submodule Space
open IsDedekindDomain.HeightOneSpectrum New.GeneralLevelSurj New.stdLattice
open scoped Pointwise NNReal nonZeroDivisors

/-! ## Section 1: Chebotarev Split-Prime Principalizer & Mixed-Row Ideal Factorization -/

section ChebotarevPrincipalizer

/-- A prime `p` splitting completely in a CM field `E` with `[HasPrimitiveRoot5040 E]` is neither
`2` nor `3` (hence `p.Coprime 6` and `Odd p`). -/
lemma splitsCompletely_coprime_six {E : Type} [Field E] [CMType E] [HasPrimitiveRoot5040 E]
    {p : ℕ} [hp : Fact p.Prime] (hsplit : SplitsCompletely E p) :
    p.Coprime 6 ∧ Odd p := by
  obtain ⟨w, hw_mem⟩ := New.FinPlace.exists_natCast_mem E p
  have hp2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨i, hi, _⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
    have hs : (1 - i) ^ 2 = -2 * i := by linear_combination hi
    have hm : 1 - i ∈ w.asIdeal :=
      w.isPrime.mem_of_pow_mem 2 (hs ▸ w.asIdeal.mul_mem_right i (neg_mem hw_mem))
    apply hsplit.notMem_sq hw_mem
    have heq : (2 : 𝓞 E) = i * (1 - i) ^ 2 := by rw [hs]; linear_combination 2 * hi
    change (2 : 𝓞 E) ∈ w.asIdeal ^ 2
    rw [heq]
    exact (w.asIdeal ^ 2).mul_mem_left i (Ideal.pow_mem_pow hm 2)
  have hp3 : p ≠ 3 := by
    intro h3; subst h3
    obtain ⟨ζ, hζ⟩ : ∃ ζ : 𝓞 E, IsPrimitiveRoot ζ 3 :=
      HasPrimitiveRoot5040.exists_isPrimitiveRoot_of_dvd (by norm_num)
    have hζ_ne1 : ζ ≠ 1 := by
      intro h1; have := hζ.eq_orderOf; rw [h1, orderOf_one] at this; omega
    have hζ3 : ζ ^ 3 = 1 := hζ.pow_eq_one
    have hpoly : ζ ^ 2 + ζ + 1 = 0 := by
      have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hζ3
      exact (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hζ_ne1)
    have hsq : (1 - ζ) ^ 2 = -3 * ζ := by linear_combination hpoly
    have hm : 1 - ζ ∈ w.asIdeal :=
      w.isPrime.mem_of_pow_mem 2 (hsq ▸ w.asIdeal.mul_mem_right ζ (neg_mem hw_mem))
    apply hsplit.notMem_sq hw_mem
    have heq : (3 : 𝓞 E) = -(ζ ^ 2) * (1 - ζ) ^ 2 := by
      rw [hsq]; linear_combination -3 * hζ3
    change (3 : 𝓞 E) ∈ w.asIdeal ^ 2
    rw [heq]
    exact (w.asIdeal ^ 2).mul_mem_left (-(ζ ^ 2)) (Ideal.pow_mem_pow hm 2)
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hcop6 : p.Coprime 6 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl]
    exact (hp.out.coprime_iff_not_dvd.2 fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h)).mul_right
      (hp.out.coprime_iff_not_dvd.2 fun h ↦
        hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 h))
  exact ⟨hcop6, hodd⟩

/-- **Chebotarev Split-Prime Principalizer (`exists_splitPrime_principalizer`):**
For any CM field `E` with `[CMType E] [HasPrimitiveRoot5040 E] [Algebra E Ω]`, any nonzero
integral ideal `I : Ideal (𝓞 E)`, and any finite set `S` of finite places of `E`, there exist:
- a finite place `w ∉ S` of odd prime norm `r := w.q` (`w.asIdeal.absNorm = r`),
- `w ≠ star w` (so `w.asIdeal ⊔ starIdeal w.asIdeal = ⊤`),
- an integral ideal `𝔟_compl` with `w.asIdeal * 𝔟_compl = Ideal.span {(r : 𝓞 E)}`, and
- a nonzero element `γ : 𝓞 E` with `I * w.asIdeal = Ideal.span {γ}`. -/
theorem exists_splitPrime_principalizer {E : Type} [Field E] [CMType E]
    [HasPrimitiveRoot5040 E] [Algebra E Ω]
    {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    {S : Set (FinPlace E)} (hS : S.Finite) :
    ∃ (w : FinPlace E) (𝔟_compl : Ideal (𝓞 E)) (γ : 𝓞 E),
      w ∉ S ∧
      w.q.Prime ∧
      w.asIdeal.absNorm = w.q ∧
      w ≠ star w ∧
      w.asIdeal ⊔ starIdeal w.asIdeal = ⊤ ∧
      w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 E)} ∧
      γ ≠ 0 ∧
      I * w.asIdeal = Ideal.span {γ} := by
  classical
  obtain ⟨d, -, hd_ker, hd_loc, hd_pr⟩ := New.exists_idele_divisor_hom (K := E)
  have h_ex_idele : ∃ b_I : (𝔸f E)ˣ,
      d b_I = FractionalIdeal.mk0 E ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩ := by
    have h_fac := UniqueFactorizationMonoid.prod_normalizedFactors hI
    have h_norm_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
      associated_iff_eq.1 h_fac
    have h_rec : ∀ m : Multiset (Ideal (𝓞 E)), (∀ q ∈ m, Prime q) →
        ∃ (hm : m.prod ≠ ⊥) (b : (𝔸f E)ˣ),
          d b = FractionalIdeal.mk0 E ⟨m.prod, mem_nonZeroDivisors_of_ne_zero hm⟩ := by
      intro m
      induction m using Multiset.induction_on with
      | empty =>
        intro _
        refine ⟨by simp, 1, ?_⟩
        apply Units.ext
        simp
      | cons q m ih =>
        intro hpr
        have hq_pr : Prime q := hpr q (Multiset.mem_cons_self q m)
        have hq_ne : q ≠ ⊥ := hq_pr.ne_zero
        let v : FinPlace E := ⟨q, Ideal.isPrime_of_prime hq_pr, hq_ne⟩
        obtain ⟨hm, b_m, hb_m⟩ := ih fun q' hq' ↦ hpr q' (Multiset.mem_cons_of_mem hq')
        refine ⟨by rw [Multiset.prod_cons]; exact mul_ne_zero hq_ne hm,
          locIdele v (uniformizer v) * b_m, ?_⟩
        apply Units.ext
        rw [map_mul, Units.val_mul, hd_loc v, hb_m]
        simp [FractionalIdeal.coeIdeal_mul, v]
    obtain ⟨_, b, hb⟩ := h_rec (UniqueFactorizationMonoid.normalizedFactors I)
      (fun q hq ↦ UniqueFactorizationMonoid.prime_of_normalized_factor q hq)
    refine ⟨b, ?_⟩
    apply Units.ext
    rw [hb]
    simp [h_norm_eq]
  obtain ⟨b_I, hb_I⟩ := h_ex_idele
  let S' : Set (FinPlace E) := S ∪ {v : FinPlace E | (2 : 𝓞 E) ∈ v.asIdeal}
  have hS' : S'.Finite := hS.union (New.finite_natCast_mem (K := E) 2)
  obtain ⟨w, hw_notMem, hw_pr, hw_class, -⟩ :=
    New.exists_prime_ray_representative (K := E) 1 b_I⁻¹ hS'
  have hw_notS : w ∉ S := fun h ↦ hw_notMem (Set.mem_union_left _ h)
  have hw_ne_star : w ≠ star w := (New.isSplit_of_q_prime (E := E) hw_pr).symm
  have hw_cop : w.asIdeal ⊔ starIdeal w.asIdeal = ⊤ := by
    have h_max1 : w.asIdeal.IsMaximal := w.isMaximal
    have h_max2 : (starIdeal w.asIdeal).IsMaximal := by
      have heq : starIdeal w.asIdeal = (star w).asIdeal := by
        ext x; rw [mem_starIdeal_iff, mem_star_place]
      rw [heq]; exact (star w).isMaximal
    have h_ne_id : w.asIdeal ≠ starIdeal w.asIdeal := by
      intro h
      apply hw_ne_star
      apply IsDedekindDomain.HeightOneSpectrum.ext
      rw [h]
      ext x; rw [mem_starIdeal_iff, mem_star_place]
    exact Ideal.IsMaximal.coprime_of_ne h_max1 h_max2 h_ne_id
  have h_mem_sup : locIdele w (uniformizer w) * b_I ∈
      principalIdele.range ⊔ finiteRayUnits E 1 := by
    have h1 := QuotientGroup.eq.1 hw_class.symm
    have h2 : (b_I⁻¹)⁻¹ * locIdele w (uniformizer w) ∈
        principalIdele.range ⊔ finiteRayUnits E 1 := h1
    simpa [mul_comm] using h2
  obtain ⟨_, ⟨x, rfl⟩, u, hu, hxu⟩ := Subgroup.mem_sup.1 h_mem_sup
  have hdu : d u = 1 := MonoidHom.mem_ker.1 (hd_ker.symm ▸
    New.mem_idelesUnitOff.2 fun t _ ↦ (hu t).1)
  have h_frac : FractionalIdeal.spanSingleton (𝓞 E)⁰ (x : E) =
      ((I * w.asIdeal : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) := by
    have h1 := congrArg d hxu
    rw [map_mul, map_mul, hd_pr x, hdu, mul_one, hd_loc w, hb_I] at h1
    have h2 := congrArg Units.val h1
    simpa [FractionalIdeal.coeIdeal_mul, mul_comm] using h2
  obtain ⟨γ, _, hγ_eq⟩ :=
    (FractionalIdeal.mem_coeIdeal _).1
      (h_frac ▸ FractionalIdeal.mem_spanSingleton_self (𝓞 E)⁰ (x : E))
  have hγ_ne : γ ≠ 0 := by
    intro h0
    have hx0 : (x : E) = 0 := by rw [← hγ_eq, h0, map_zero]
    exact x.ne_zero hx0
  have h_span : I * w.asIdeal = Ideal.span {γ} := by
    apply FractionalIdeal.coeIdeal_injective' (P := E) (le_refl (𝓞 E)⁰)
    change ((I * w.asIdeal : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E) =
      ((Ideal.span {γ} : Ideal (𝓞 E)) : FractionalIdeal (𝓞 E)⁰ E)
    rw [FractionalIdeal.coeIdeal_span_singleton, hγ_eq, h_frac]
  have h_abs : w.asIdeal.absNorm = w.q := rfl
  have h_dvd_r : w.asIdeal ∣ Ideal.span {(w.q : 𝓞 E)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, ← h_abs]
    exact Ideal.absNorm_mem w.asIdeal
  obtain ⟨𝔟_compl, h𝔟_compl⟩ := h_dvd_r
  exact ⟨w, 𝔟_compl, γ, hw_notS, hw_pr, h_abs, hw_ne_star, hw_cop, h𝔟_compl.symm, hγ_ne, h_span⟩

/-- For any `E : Type` with `[Field E] [CMType E]`, `p` prime, `[PadicPlace p]`, and
`SplitsCompletely E p`, if `γ : 𝓞 E` generates `I_A * J` where `J` is coprime to `(p)` and
`I_A = ∏ τ ∈ A, (placeOfEmb (ιₚ ∘ Φ τ)).asIdeal`, then:
- `‖ιₚ (Φ τ γ)‖ = p⁻¹` for `τ ∈ A`,
- `‖ιₚ (Φ τ γ)‖ = 1` for `τ ∉ A`,
- `‖ιₚ (Φ τ (star γ))‖ = 1` for EVERY `τ : InfinitePlace E`. -/
lemma norm_iota_phi_of_span_eq_wild_mul_coprime {E : Type} [Field E] [CMType E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (hsplit : SplitsCompletely E p)
    (A : Finset (InfinitePlace E))
    {J : Ideal (𝓞 E)} (hJ_cop : J ⊔ Ideal.span {(p : 𝓞 E)} = ⊤)
    {γ : 𝓞 E}
    (hγ : Ideal.span ({γ} : Set (𝓞 E)) =
      (∏ τ ∈ A, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal) * J) :
    (∀ τ : InfinitePlace E,
      ‖ιₚ (Φ τ (γ : E))‖ = if τ ∈ A then (p : ℝ)⁻¹ else 1) ∧
    (∀ τ : InfinitePlace E,
      ‖ιₚ (Φ τ ((star γ : 𝓞 E) : E))‖ = 1) := by
  classical
  obtain ⟨hS_sub, hS_disj, -, -, -⟩ := splitsCompletely_cmHalfPlaces_spec (E := E) hsplit
  obtain ⟨h_inj, -, -⟩ := splitsCompletely_finPlacesAbove_props (E := E) hsplit
  let wEmb : InfinitePlace E → FinPlace E := fun τ ↦ placeOfEmb (p := p) (ιₚ.comp (Φ τ))
  have hw_above (τ : InfinitePlace E) : wEmb τ ∈ finPlacesAbove E p :=
    hS_sub _ (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, rfl⟩)
  have hw_star_above (τ : InfinitePlace E) : star (wEmb τ) ∈ finPlacesAbove E p :=
    (mem_finPlacesAbove_iff hp.out).2 (by
      rw [mem_star_place, star_natCast]
      exact (mem_finPlacesAbove_iff hp.out).1 (hw_above τ))
  have h_not_mem_J (w : FinPlace E) (hw : w ∈ finPlacesAbove E p) : ¬ J ≤ w.asIdeal := by
    intro hle
    have hp_w : Ideal.span {(p : 𝓞 E)} ≤ w.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).2 ((mem_finPlacesAbove_iff hp.out).1 hw)
    exact w.isMaximal.ne_top (eq_top_iff.2 (hJ_cop ▸ sup_le hle hp_w))
  have h_not_mem_w (τ : InfinitePlace E) (w : FinPlace E) (hw : w ≠ wEmb τ) :
      ¬ (wEmb τ).asIdeal ≤ w.asIdeal := fun hle ↦
    hw (IsDedekindDomain.HeightOneSpectrum.ext ((wEmb τ).isMaximal.eq_of_le w.isPrime.ne_top hle).symm)
  have h_norm_le_one (x : 𝓞 E) (τ : InfinitePlace E) : ‖ιₚ (Φ τ (x : E))‖ ≤ 1 :=
    norm_le_one_of_isIntegral ιₚ ((NumberField.RingOfIntegers.isIntegral_coe x).map (Φ τ).toIntAlgHom)
  have h_norm_eq_one_iff (x : 𝓞 E) (τ : InfinitePlace E) :
      ‖ιₚ (Φ τ (x : E))‖ = 1 ↔ x ∉ (wEmb τ).asIdeal := by
    rw [mem_placeOfEmb]
    change ‖ιₚ (Φ τ (x : E))‖ = 1 ↔ ¬ ‖ιₚ (Φ τ (x : E))‖ < 1
    exact ⟨fun h ↦ not_lt.2 h.ge, fun h ↦ le_antisymm (h_norm_le_one x τ) (not_lt.1 h)⟩
  have h_norm_eq_inv_of_exact (x : 𝓞 E) (τ : InfinitePlace E)
      (hx1 : x ∈ (wEmb τ).asIdeal) (hx2 : x ∉ (wEmb τ).asIdeal ^ 2) :
      ‖ιₚ (Φ τ (x : E))‖ = (p : ℝ)⁻¹ := by
    have hp_mem : (p : 𝓞 E) ∈ (wEmb τ).asIdeal :=
      (mem_finPlacesAbove_iff hp.out).1 (hw_above τ)
    have hp_not_sq : (p : 𝓞 E) ∉ (wEmb τ).asIdeal ^ 2 := hsplit.notMem_sq hp_mem
    obtain ⟨I_p, hIp⟩ : (wEmb τ).asIdeal ∣ Ideal.span {(p : 𝓞 E)} :=
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hp_mem)
    have hIp_not_le : ¬ I_p ≤ (wEmb τ).asIdeal := fun hle ↦
      hp_not_sq ((Ideal.span_singleton_le_iff_mem _).1
        (hIp ▸ (sq (wEmb τ).asIdeal ▸ Ideal.mul_mono le_rfl hle)))
    obtain ⟨b, hb_Ip, hb_not_w⟩ := IsConcreteLE.not_le_iff_exists.1 hIp_not_le
    have hbx_mem : b * x ∈ Ideal.span {(p : 𝓞 E)} := by
      rw [hIp, mul_comm]
      exact Ideal.mul_mem_mul hb_Ip hx1
    obtain ⟨a, ha_eq⟩ := Ideal.mem_span_singleton.1 hbx_mem
    have hbx : b * x = a * (p : 𝓞 E) := by simpa [mul_comm] using ha_eq
    have ha_not_w : a ∉ (wEmb τ).asIdeal := by
      intro ha_w
      have h_sq : b * x ∈ (wEmb τ).asIdeal ^ 2 := by
        rw [hbx, sq]; exact Ideal.mul_mem_mul ha_w hp_mem
      have hb_sup : Ideal.span {b} ⊔ (wEmb τ).asIdeal = ⊤ := by
        by_contra hne
        have h1 := (wEmb τ).isMaximal.eq_of_le hne le_sup_right
        exact hb_not_w ((Ideal.span_singleton_le_iff_mem _).1 (le_sup_left.trans h1.symm.le))
      have hb_cop : Ideal.span {b} ⊔ (wEmb τ).asIdeal ^ 2 = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hb_sup).pow_right)
      rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hb_cop
      obtain ⟨u, hu, v, hv, huv⟩ := hb_cop
      obtain ⟨r_u, rfl⟩ := Ideal.mem_span_singleton.1 hu
      have hx_sq : x ∈ (wEmb τ).asIdeal ^ 2 := by
        have h1 : x = r_u * (b * x) + v * x := by linear_combination x * huv.symm
        rw [h1]
        exact add_mem (Ideal.mul_mem_left _ _ h_sq) (Ideal.mul_mem_right _ _ hv)
      exact hx2 hx_sq
    have h_emb_eq : ιₚ (Φ τ (b : E)) * ιₚ (Φ τ (x : E)) = ιₚ (Φ τ (a : E)) * (p : ℂ_[p]) := by
      have h1 := congrArg (fun z : 𝓞 E ↦ ιₚ (Φ τ (z : E))) hbx
      simpa [map_mul, map_natCast] using h1
    have h_norm_eq := congrArg norm h_emb_eq
    rw [norm_mul, norm_mul, (h_norm_eq_one_iff b τ).2 hb_not_w,
      (h_norm_eq_one_iff a τ).2 ha_not_w, one_mul, one_mul, New.norm_p_eq_inv] at h_norm_eq
    exact h_norm_eq
  constructor
  · intro τ
    split_ifs with hτA
    · have hγ_in_w : γ ∈ (wEmb τ).asIdeal := by
        have hle : Ideal.span ({γ} : Set (𝓞 E)) ≤ (wEmb τ).asIdeal := by
          rw [hγ, ← Finset.mul_prod_erase A (fun σ ↦ (wEmb σ).asIdeal) hτA, mul_assoc]
          exact Ideal.mul_le_left
        exact hle (Ideal.subset_span rfl)
      have hγ_not_sq : γ ∉ (wEmb τ).asIdeal ^ 2 := by
        intro hsq
        have h_dvd : (wEmb τ).asIdeal ^ 2 ∣ (∏ σ ∈ A, (wEmb σ).asIdeal) * J := by
          rw [← hγ, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hsq
        rw [← Finset.mul_prod_erase A (fun σ ↦ (wEmb σ).asIdeal) hτA, mul_assoc, sq] at h_dvd
        have h_dvd' : (wEmb τ).asIdeal ∣ (∏ σ ∈ A.erase τ, (wEmb σ).asIdeal) * J :=
          (mul_dvd_mul_iff_left (wEmb τ).ne_bot).1 h_dvd
        have h_le' : (∏ σ ∈ A.erase τ, (wEmb σ).asIdeal) * J ≤ (wEmb τ).asIdeal :=
          Ideal.le_of_dvd h_dvd'
        rcases (wEmb τ).isPrime.mul_le.1 h_le' with hprod | hJle
        · rw [Ideal.IsPrime.prod_le (wEmb τ).isPrime] at hprod
          obtain ⟨σ, hσ_er, hσ_le⟩ := hprod
          exact h_not_mem_w σ (wEmb τ) (fun h ↦ (Finset.mem_erase.1 hσ_er).1 (h_inj h.symm)) hσ_le
        · exact h_not_mem_J (wEmb τ) (hw_above τ) hJle
      exact h_norm_eq_inv_of_exact γ τ hγ_in_w hγ_not_sq
    · rw [h_norm_eq_one_iff]
      intro hmem
      have hle : (∏ σ ∈ A, (wEmb σ).asIdeal) * J ≤ (wEmb τ).asIdeal := by
        rw [← hγ, Ideal.span_singleton_le_iff_mem]; exact hmem
      rcases (wEmb τ).isPrime.mul_le.1 hle with hprod | hJle
      · rw [Ideal.IsPrime.prod_le (wEmb τ).isPrime] at hprod
        obtain ⟨σ, hσA, hσ_le⟩ := hprod
        exact h_not_mem_w σ (wEmb τ) (fun h ↦ hτA (h_inj h.symm ▸ hσA)) hσ_le
      · exact h_not_mem_J (wEmb τ) (hw_above τ) hJle
  · intro τ
    rw [h_norm_eq_one_iff]
    intro hmem
    have h_star_mem : γ ∈ (star (wEmb τ)).asIdeal := by
      rw [mem_star_place]; exact hmem
    have hle : (∏ σ ∈ A, (wEmb σ).asIdeal) * J ≤ (star (wEmb τ)).asIdeal := by
      rw [← hγ, Ideal.span_singleton_le_iff_mem]; exact h_star_mem
    rcases (star (wEmb τ)).isPrime.mul_le.1 hle with hprod | hJle
    · rw [Ideal.IsPrime.prod_le (star (wEmb τ)).isPrime] at hprod
      obtain ⟨σ, -, hσ_le⟩ := hprod
      have h_ne : star (wEmb τ) ≠ wEmb σ := fun h ↦
        hS_disj (wEmb τ) (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, rfl⟩)
          (h ▸ Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩)
      exact h_not_mem_w σ (star (wEmb τ)) h_ne hσ_le
    · exact h_not_mem_J (star (wEmb τ)) (hw_star_above τ) hJle

open Classical in
/-- **General-`k` Mixed-Row Chebotarev Factorization (`mixedRow_chebotarev_factorization`):**
For EVERY totally real number field `k`, stage `s`, distinct completely split primes `p₀ ≠ p₁`,
`p ∈ {p₀, p₁}` (with `q` the other prime), and EVERY mixed or pure row `β : 𝓞 P.F` with
`β * star β = p₀ * p₁` and `(β) ⊔ (star β) = ⊤`, produces a degree-1 prime `𝔟 = w.asIdeal`
of odd prime norm `r ∉ {2, 3, p, q}`, complement `𝔟_compl` (`𝔟 * 𝔟_compl = (r)`), and `γ : 𝓞 (P.E s)`
satisfying ALL arithmetic properties needed for our mixed-row partial-Fourier reduction! -/
theorem mixedRow_chebotarev_factorization {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤) :
    let q : ℕ := if p = p₀ then p₁ else p₀
    let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
    let I_A := levelWildIdeal P s (p := p) β
    let I_q := levelTameIdeal P s β q
    ∃ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))) (γ : 𝓞 (P.E s)),
      let 𝔟 := w.asIdeal
      let r := w.q
      let J_𝔟 := starIdeal 𝔟 * 𝔟_compl
      let J_int := starIdeal I_q * J_𝔟
      r.Prime ∧ Odd r ∧ r.Coprime 6 ∧ r ≠ p ∧ r ≠ q ∧
      𝔟.absNorm = r ∧
      𝔟 ⊔ starIdeal 𝔟 = ⊤ ∧
      𝔟 ⊔ Ideal.span {(p : 𝓞 (P.E s))} = ⊤ ∧
      𝔟 ⊔ Ideal.span {(q : 𝓞 (P.E s))} = ⊤ ∧
      𝔟 * 𝔟_compl = Ideal.span {(r : 𝓞 (P.E s))} ∧
      γ ≠ 0 ∧ γ ≠ star γ ∧ IsCoprime γ (star γ) ∧
      I_A * I_q * 𝔟 = Ideal.span {γ} ∧
      (∀ τ : P.Φ s, ‖ιₚ (Φ τ ((star γ : 𝓞 (P.E s)) : P.E s))‖ = 1) ∧
      (∀ τ : P.Φ s, ‖ιₚ (Φ τ (βE : P.E s) / Φ τ (γ : P.E s))‖ = 1) ∧
      ‖ιₚ (∏ τ : P.Φ s, Φ τ (γ : P.E s))‖ = ‖ιₚ (∏ τ : P.Φ s, Φ τ (βE : P.E s))‖ ∧
      J_𝔟 * starIdeal J_𝔟 = Ideal.span {((r ^ 2 : ℕ) : 𝓞 (P.E s))} ∧
      J_int * starIdeal J_int = Ideal.span {((q * r ^ 2 : ℕ) : 𝓞 (P.E s))} := by
  intro q βE I_A I_q
  have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p ∧ SplitsCompletely (P.E s) q := by
    rcases hp_lvl with rfl | rfl
    · have hq_eq : q = p₁ := ite_eq_left rfl
      rw [hq_eq]; exact ⟨hp₁, hne, hspl₀, hspl₁⟩
    · have hq_eq : q = p₀ := ite_eq_right hne.symm
      rw [hq_eq]; exact ⟨hp₀, hne.symm, hspl₁, hspl₀⟩
  obtain ⟨hq_pr, hpq, hsplit_p, hsplit_q⟩ := hq_facts
  have hIA_ne : I_A ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
  have hIq_ne : I_q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1
      (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  have hIAIq_ne : I_A * I_q ≠ ⊥ := mul_ne_zero hIA_ne hIq_ne
  let S_bad : Set (FinPlace (P.E s)) :=
    {v | (2 : 𝓞 (P.E s)) ∈ v.asIdeal} ∪ {v | (3 : 𝓞 (P.E s)) ∈ v.asIdeal} ∪
      {v | (p : 𝓞 (P.E s)) ∈ v.asIdeal} ∪ {v | (q : 𝓞 (P.E s)) ∈ v.asIdeal}
  have : NeZero q := ⟨hq_pr.ne_zero⟩
  have hS_bad : S_bad.Finite :=
    (((New.finite_natCast_mem (K := P.E s) 2).union (New.finite_natCast_mem (K := P.E s) 3)).union
      (New.finite_natCast_mem (K := P.E s) p)).union (New.finite_natCast_mem (K := P.E s) q)
  obtain ⟨w, 𝔟_compl, γ, hw_notS, hr_pr, hr_abs, hw_ne_star, h𝔟_cop, h𝔟_mul, hγ_ne, hγ_span⟩ :=
    exists_splitPrime_principalizer (E := P.E s) hIAIq_ne hS_bad
  set 𝔟 := w.asIdeal
  set r := w.q
  have hr_mem : (r : 𝓞 (P.E s)) ∈ 𝔟 := hr_abs ▸ Ideal.absNorm_mem 𝔟
  have hw2 : (2 : 𝓞 (P.E s)) ∉ 𝔟 := fun h ↦ hw_notS (Or.inl (Or.inl (Or.inl h)))
  have hw3 : (3 : 𝓞 (P.E s)) ∉ 𝔟 := fun h ↦ hw_notS (Or.inl (Or.inl (Or.inr h)))
  have hwp : (p : 𝓞 (P.E s)) ∉ 𝔟 := fun h ↦ hw_notS (Or.inl (Or.inr h))
  have hwq : (q : 𝓞 (P.E s)) ∉ 𝔟 := fun h ↦ hw_notS (Or.inr h)
  have hr2 : r ≠ 2 := fun h ↦ hw2 (by simpa [h] using hr_mem)
  have hr3 : r ≠ 3 := fun h ↦ hw3 (by simpa [h] using hr_mem)
  have hrp : r ≠ p := fun h ↦ hwp (by rw [← h]; exact hr_mem)
  have hrq : r ≠ q := fun h ↦ hwq (by rw [← h]; exact hr_mem)
  have hr_odd : Odd r := hr_pr.odd_of_ne_two hr2
  have hr_cop6 : r.Coprime 6 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl]
    exact (hr_pr.coprime_iff_not_dvd.2 fun h ↦
      hr2 ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).1 h)).mul_right
      (hr_pr.coprime_iff_not_dvd.2 fun h ↦
        hr3 ((Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_three).1 h))
  have h_star_mul (X Y : Ideal (𝓞 (P.E s))) : starIdeal (X * Y) = starIdeal X * starIdeal Y :=
    Ideal.map_mul _ X Y
  have h_star_sup (X Y : Ideal (𝓞 (P.E s))) : starIdeal (X ⊔ Y) = starIdeal X ⊔ starIdeal Y :=
    Ideal.map_sup _ X Y
  have h_star_span (x : 𝓞 (P.E s)) :
      starIdeal (Ideal.span ({x} : Set (𝓞 (P.E s)))) = Ideal.span ({star x} : Set (𝓞 (P.E s))) := by
    rw [starIdeal, Ideal.map_span, Set.image_singleton]; rfl
  have h_star_top : starIdeal (⊤ : Ideal (𝓞 (P.E s))) = ⊤ := Ideal.map_top _
  have h_cop_of_notMem (x : 𝓞 (P.E s)) (hx : x ∉ 𝔟) : 𝔟 ⊔ Ideal.span {x} = ⊤ := by
    by_contra hne
    have h1 := w.isMaximal.eq_of_le hne le_sup_left
    exact hx ((Ideal.span_singleton_le_iff_mem _).1 (le_sup_right.trans h1.symm.le))
  have h𝔟_cop_p : 𝔟 ⊔ Ideal.span {(p : 𝓞 (P.E s))} = ⊤ := h_cop_of_notMem (p : 𝓞 (P.E s)) hwp
  have h𝔟_cop_q : 𝔟 ⊔ Ideal.span {(q : 𝓞 (P.E s))} = ⊤ := h_cop_of_notMem (q : 𝓞 (P.E s)) hwq
  have hstar_𝔟_cop_p : starIdeal 𝔟 ⊔ Ideal.span {(p : 𝓞 (P.E s))} = ⊤ := by
    have h1 := congrArg starIdeal h𝔟_cop_p
    rw [h_star_sup, h_star_span, star_natCast, h_star_top] at h1
    exact h1
  have hstar_𝔟_cop_q : starIdeal 𝔟 ⊔ Ideal.span {(q : 𝓞 (P.E s))} = ⊤ := by
    have h1 := congrArg starIdeal h𝔟_cop_q
    rw [h_star_sup, h_star_span, star_natCast, h_star_top] at h1
    exact h1
  have hIA_cop_star : I_A ⊔ starIdeal I_A = ⊤ := by
    obtain ⟨_, hS_disj, -, -, -⟩ := splitsCompletely_cmHalfPlaces_spec (E := P.E s) hsplit_p
    have h_map_prod : ∀ T : Finset (P.Φ s),
        starIdeal (∏ τ ∈ T, (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal) =
          ∏ τ ∈ T, (star (placeOfEmb (p := p) (ιₚ.comp (Φ τ)))).asIdeal := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp [Ideal.one_eq_top, h_star_top]
      | insert a T ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, h_star_mul, ih]
        congr 1; ext x; rw [mem_starIdeal_iff, mem_star_place]
    dsimp only [I_A, levelWildIdeal]
    rw [h_map_prod]
    refine Ideal.isCoprime_iff_sup_eq.1 (IsCoprime.prod_left fun τ _ ↦ IsCoprime.prod_right fun σ _ ↦ ?_)
    rw [Ideal.isCoprime_iff_sup_eq]
    refine Ideal.IsMaximal.coprime_of_ne (placeOfEmb _).isMaximal (star (placeOfEmb _)).isMaximal ?_
    intro h_eq
    have h_pl : placeOfEmb (p := p) (ιₚ.comp (Φ τ)) = star (placeOfEmb (p := p) (ιₚ.comp (Φ σ))) :=
      IsDedekindDomain.HeightOneSpectrum.ext h_eq
    exact hS_disj _ (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩)
      (h_pl ▸ Finset.mem_image.2 ⟨τ, Finset.mem_univ _, rfl⟩)
  have hIq_cop_star : I_q ⊔ starIdeal I_q = ⊤ := by
    have hβE_cop : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ := by
      have h1 := congrArg (Ideal.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) hβ_cop
      rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
        Ideal.map_top, ← algebraMap_star_F_E P s β] at h1
      exact h1
    have hle1 : Ideal.span ({βE} : Set (𝓞 (P.E s))) ≤ I_q :=
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Set.mem_insert _ _))
    have hle2 : Ideal.span ({star βE} : Set (𝓞 (P.E s))) ≤ starIdeal I_q := by
      rw [Ideal.span_singleton_le_iff_mem, mem_starIdeal_iff, star_star]
      exact Ideal.subset_span (Set.mem_insert _ _)
    exact eq_top_iff.2 (hβE_cop ▸ sup_le_sup hle1 hle2)
  have h_p_cop_q : Ideal.span {(p : 𝓞 (P.E s))} ⊔ Ideal.span {(q : 𝓞 (P.E s))} = ⊤ := by
    obtain ⟨u, v, huv⟩ := (hp.out.coprime_iff_not_dvd.2 fun h ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq_pr).1 h)).isCoprime
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup]
    refine ⟨(u : 𝓞 (P.E s)) * (p : 𝓞 (P.E s)), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (v : 𝓞 (P.E s)) * (q : 𝓞 (P.E s)), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    have h1 := congrArg (Int.cast (R := 𝓞 (P.E s))) huv
    simpa [mul_comm] using h1
  have h_p_le_IA : Ideal.span {(p : 𝓞 (P.E s))} ≤ I_A :=
    (Ideal.span_singleton_le_iff_mem _).2 hfact.2.2.2.2.2.2.2.2.1
  have h_p_le_starIA : Ideal.span {(p : 𝓞 (P.E s))} ≤ starIdeal I_A := by
    rw [Ideal.span_singleton_le_iff_mem, mem_starIdeal_iff, star_natCast]
    exact hfact.2.2.2.2.2.2.2.2.1
  have h_q_le_Iq : Ideal.span {(q : 𝓞 (P.E s))} ≤ I_q :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
  have h_q_le_starIq : Ideal.span {(q : 𝓞 (P.E s))} ≤ starIdeal I_q := by
    rw [Ideal.span_singleton_le_iff_mem, mem_starIdeal_iff, star_natCast]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  have hγ_span_cop : Ideal.span ({γ} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star γ} : Set (𝓞 (P.E s))) = ⊤ := by
    have hstar_γ : Ideal.span ({star γ} : Set (𝓞 (P.E s))) = starIdeal I_A * starIdeal I_q * starIdeal 𝔟 := by
      rw [← h_star_span, ← hγ_span, h_star_mul, h_star_mul]
    rw [← hγ_span, hstar_γ, ← Ideal.isCoprime_iff_sup_eq]
    have hc (X Y : Ideal (𝓞 (P.E s))) (h : X ⊔ Y = ⊤) : IsCoprime X Y :=
      Ideal.isCoprime_iff_sup_eq.2 h
    refine ((hc I_A (starIdeal I_A) hIA_cop_star).mul_right
      (hc I_A (starIdeal I_q) (eq_top_iff.2 (h_p_cop_q ▸ sup_le_sup h_p_le_IA h_q_le_starIq))) |>.mul_right
      (hc I_A (starIdeal 𝔟) (eq_top_iff.2 (by rw [sup_comm]; exact hstar_𝔟_cop_p ▸ sup_le_sup le_rfl h_p_le_IA)))).mul_left
      (((hc I_q (starIdeal I_A) (eq_top_iff.2 (by rw [sup_comm]; exact h_p_cop_q ▸ sup_le_sup h_p_le_starIA h_q_le_Iq))).mul_right
        (hc I_q (starIdeal I_q) hIq_cop_star)).mul_right
        (hc I_q (starIdeal 𝔟) (eq_top_iff.2 (by rw [sup_comm]; exact hstar_𝔟_cop_q ▸ sup_le_sup le_rfl h_q_le_Iq)))) |>.mul_left
      (((hc 𝔟 (starIdeal I_A) (eq_top_iff.2 (h𝔟_cop_p ▸ sup_le_sup le_rfl h_p_le_starIA))).mul_right
        (hc 𝔟 (starIdeal I_q) (eq_top_iff.2 (h𝔟_cop_q ▸ sup_le_sup le_rfl h_q_le_starIq)))).mul_right
        (hc 𝔟 (starIdeal 𝔟) h𝔟_cop))
  have hγ_cop : IsCoprime γ (star γ) := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hγ_span_cop
    obtain ⟨a, ha, b, hb, hab⟩ := hγ_span_cop
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.1 ha
    obtain ⟨v, rfl⟩ := Ideal.mem_span_singleton.1 hb
    exact ⟨u, v, by simpa [mul_comm] using hab⟩
  have hγ_ne_star : γ ≠ star γ := by
    intro h_eq
    rw [← h_eq, sup_idem] at hγ_span_cop
    have h_le : Ideal.span ({γ} : Set (𝓞 (P.E s))) ≤ 𝔟 := by
      rw [← hγ_span]
      exact Ideal.mul_le_right
    exact w.isMaximal.ne_top (eq_top_iff.2 (hγ_span_cop ▸ h_le))
  have hIq𝔟_cop_p : (I_q * 𝔟) ⊔ Ideal.span {(p : 𝓞 (P.E s))} = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq]
    exact (Ideal.isCoprime_iff_sup_eq.2
      (eq_top_iff.2 (by rw [sup_comm]; exact h_p_cop_q ▸ sup_le_sup le_rfl h_q_le_Iq))).mul_left
      (Ideal.isCoprime_iff_sup_eq.2 h𝔟_cop_p)
  have hγ_norms := norm_iota_phi_of_span_eq_wild_mul_coprime hsplit_p
    (ERH.levelDefect P s (p := p) β) hIq𝔟_cop_p (by rw [← hγ_span, mul_assoc]; rfl)
  have hβ_norm_eq (τ : P.Φ s) :
      ‖ιₚ (Φ τ (βE : P.E s))‖ = if τ ∈ ERH.levelDefect P s (p := p) β then (p : ℝ)⁻¹ else 1 := by
    have h_coe_β : (βE : P.E s) = algebraMap P.F (P.E s) (β : P.F) := rfl
    have h_def_iff : τ ∈ ERH.levelDefect P s (p := p) β ↔ ‖ιₚ (Φ τ (βE : P.E s))‖ < 1 := by
      simp [ERH.levelDefect, h_coe_β]
    have hβ_le : ‖ιₚ (Φ τ (βE : P.E s))‖ ≤ 1 :=
      norm_le_one_of_isIntegral ιₚ ((NumberField.RingOfIntegers.isIntegral_coe βE).map (Φ τ).toIntAlgHom)
    have hstarβ_le : ‖ιₚ (Φ τ ((star βE : 𝓞 (P.E s)) : P.E s))‖ ≤ 1 :=
      norm_le_one_of_isIntegral ιₚ ((NumberField.RingOfIntegers.isIntegral_coe (star βE)).map (Φ τ).toIntAlgHom)
    have hprod_norm : ‖ιₚ (Φ τ (βE : P.E s))‖ * ‖ιₚ (Φ τ ((star βE : 𝓞 (P.E s)) : P.E s))‖ = (p : ℝ)⁻¹ := by
      have hpq_mul : p₀ * p₁ = p * q := by
        rcases hp_lvl with rfl | rfl
        · simp [q]
        · simp [q, hne.symm, mul_comm]
      have hβE_pq : βE * star βE = (p : 𝓞 (P.E s)) * (q : 𝓞 (P.E s)) := by
        have h1 := congrArg (algebraMap (𝓞 P.F) (𝓞 (P.E s))) hβ_norm
        rw [map_mul, ← algebraMap_star_F_E P s β, hpq_mul, map_natCast, Nat.cast_mul] at h1
        exact h1
      have h2 : ιₚ (Φ τ (βE : P.E s)) * ιₚ (Φ τ ((star βE : 𝓞 (P.E s)) : P.E s)) =
          (p : ℂ_[p]) * (q : ℂ_[p]) := by
        have h1 := congrArg (fun z : 𝓞 (P.E s) ↦ ιₚ (Φ τ (z : P.E s))) hβE_pq
        simpa [map_mul, map_natCast] using h1
      have h3 := congrArg norm h2
      rw [norm_mul, norm_mul, New.norm_p_eq_inv,
        (hp.out.coprime_iff_not_dvd.2 fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq_pr).1 h)).norm_natCast_eq_one ℂ_[p],
        mul_one] at h3
      exact h3
    split_ifs with hτ
    · have hβE_cop : Ideal.span ({βE} : Set (𝓞 (P.E s))) ⊔ Ideal.span ({star βE} : Set (𝓞 (P.E s))) = ⊤ := by
        have h1 := congrArg (Ideal.map (algebraMap (𝓞 P.F) (𝓞 (P.E s)))) hβ_cop
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
          Ideal.map_top, ← algebraMap_star_F_E P s β] at h1
        exact h1
      have hstar_norm1 : ‖ιₚ (Φ τ ((star βE : 𝓞 (P.E s)) : P.E s))‖ = 1 := by
        apply le_antisymm hstarβ_le
        by_contra hlt
        push Not at hlt
        have hm1 : βE ∈ (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal :=
          (mem_placeOfEmb _ _).2 (h_def_iff.1 hτ)
        have hm2 : star βE ∈ (placeOfEmb (p := p) (ιₚ.comp (Φ τ))).asIdeal :=
          (mem_placeOfEmb _ _).2 hlt
        exact (placeOfEmb _).isMaximal.ne_top (eq_top_iff.2 (hβE_cop ▸
          sup_le ((Ideal.span_singleton_le_iff_mem _).2 hm1)
            ((Ideal.span_singleton_le_iff_mem _).2 hm2)))
      rw [hstar_norm1, mul_one] at hprod_norm
      exact hprod_norm
    · exact le_antisymm hβ_le (not_lt.1 (mt h_def_iff.2 hτ))
  have h_ratio_norm (τ : P.Φ s) : ‖ιₚ (Φ τ (βE : P.E s) / Φ τ (γ : P.E s))‖ = 1 := by
    rw [map_div₀, norm_div, hβ_norm_eq τ, hγ_norms.1 τ]
    split_ifs
    · exact div_self (inv_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero))
    · simp
  have h_prod_norm : ‖ιₚ (∏ τ : P.Φ s, Φ τ (γ : P.E s))‖ = ‖ιₚ (∏ τ : P.Φ s, Φ τ (βE : P.E s))‖ := by
    rw [map_prod, map_prod, norm_prod, norm_prod]
    exact Finset.prod_congr rfl fun τ _ ↦ (hγ_norms.1 τ).trans (hβ_norm_eq τ).symm
  have hJ𝔟_mul : (starIdeal 𝔟 * 𝔟_compl) * starIdeal (starIdeal 𝔟 * 𝔟_compl) =
      Ideal.span {((r ^ 2 : ℕ) : 𝓞 (P.E s))} := by
    rw [h_star_mul, starIdeal_starIdeal]
    have hre : (starIdeal 𝔟 * 𝔟_compl) * (𝔟 * starIdeal 𝔟_compl) =
        (𝔟 * 𝔟_compl) * (starIdeal 𝔟 * starIdeal 𝔟_compl) := by ring
    rw [hre, ← h_star_mul, h𝔟_mul, h_star_span, star_natCast,
      Ideal.span_singleton_mul_span_singleton, ← sq, Nat.cast_pow]
  have hJint_mul : (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)) *
      starIdeal (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)) =
      Ideal.span {((q * r ^ 2 : ℕ) : 𝓞 (P.E s))} := by
    rw [h_star_mul, starIdeal_starIdeal]
    have hre : (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)) *
        (I_q * starIdeal (starIdeal 𝔟 * 𝔟_compl)) =
        (I_q * starIdeal I_q) * ((starIdeal 𝔟 * 𝔟_compl) * starIdeal (starIdeal 𝔟 * 𝔟_compl)) := by
      ring
    rw [hre, hfact.2.2.2.2.1, hJ𝔟_mul, Ideal.span_singleton_mul_span_singleton, Nat.cast_mul]
  exact ⟨w, 𝔟_compl, γ, hr_pr, hr_odd, hr_cop6, hrp, hrq, hr_abs, h𝔟_cop, h𝔟_cop_p, h𝔟_cop_q,
    h𝔟_mul, hγ_ne, hγ_ne_star, hγ_cop, hγ_span, hγ_norms.2, h_ratio_norm, h_prod_norm,
    hJ𝔟_mul, hJint_mul⟩

end ChebotarevPrincipalizer

/-! ## Section 2: Mixed-Row Partial-Fourier Reduction to `L_int` Degree-`q` Surjectivity -/

section MixedRowPartialFourier

private lemma absNorm_span_eq_prod_cmType {E : Type} [Field E] [CMType E] (β : 𝓞 E) :
    (Ideal.absNorm (Ideal.span ({β} : Set (𝓞 E))) : ℂ) =
      (∏ τ : InfinitePlace E, Φ τ (β : E)) * ∏ τ : InfinitePlace E, Φ τ (star β : E) := by
  classical
  rw [Ideal.absNorm_span_singleton]
  have h_alg : ((Algebra.norm ℤ β : ℤ) : ℂ) =
      (∏ τ : InfinitePlace E, Φ τ (β : E)) * ∏ τ : InfinitePlace E, Φ τ (star β : E) := by
    have h_nQ : ((Algebra.norm ℤ β : ℤ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ (β : E)) := by
      rw [← Algebra.coe_norm_int β, map_intCast]
    rw [h_nQ, Algebra.norm_eq_prod_embeddings ℚ ℂ (β : E)]
    let e_emb : (InfinitePlace E × Bool) ≃ (E →ₐ[ℚ] ℂ) :=
      { toFun := fun p ↦ if p.2 then (Φ p.1).toRatAlgHom else ((starRingEnd ℂ).comp (Φ p.1)).toRatAlgHom
        invFun := fun σ ↦ (InfinitePlace.mk σ.toRingHom, decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom))
        left_inv := fun ⟨τ, b⟩ ↦ by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hmk : InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ)) = τ := by
              have h1 : InfinitePlace.mk ((starRingEnd ℂ).comp (Φ τ)) = InfinitePlace.mk (Φ τ) :=
                InfinitePlace.mk_eq_iff.2 (Or.inr (by ext x; simp [ComplexEmbedding.conjugate]))
              rwa [mk_Φ τ] at h1
            have hne : Φ τ ≠ (starRingEnd ℂ).comp (Φ τ) := fun h_r ↦
              IsTotallyComplex.complexEmbedding_not_isReal (Φ τ)
                (ComplexEmbedding.isReal_iff.2 h_r.symm)
            simp [hmk, hne]
          · simp [mk_Φ τ]
        right_inv := fun σ ↦ by
          obtain h1 | h2 := InfinitePlace.mk_eq_iff.1 (mk_Φ (InfinitePlace.mk σ.toRingHom))
          · ext x
            change (if decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom) then
              (Φ (InfinitePlace.mk σ.toRingHom)).toRatAlgHom else
              ((starRingEnd ℂ).comp (Φ (InfinitePlace.mk σ.toRingHom))).toRatAlgHom) x = σ x
            rw [h1]; simp
          · have hne : Φ (InfinitePlace.mk σ.toRingHom) ≠ σ.toRingHom := fun h_eq ↦ by
              rw [h_eq] at h2
              exact IsTotallyComplex.complexEmbedding_not_isReal σ.toRingHom
                (ComplexEmbedding.isReal_iff.2 h2)
            ext x
            change (if decide (Φ (InfinitePlace.mk σ.toRingHom) = σ.toRingHom) then
              (Φ (InfinitePlace.mk σ.toRingHom)).toRatAlgHom else
              ((starRingEnd ℂ).comp (Φ (InfinitePlace.mk σ.toRingHom))).toRatAlgHom) x = σ x
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact congrArg (fun f : E →+* ℂ ↦ f x) h2 }
    rw [← Fintype.prod_equiv e_emb _ _ (fun _ ↦ rfl), Fintype.prod_prod_type]
    have h_pair : (∏ τ : InfinitePlace E, ∏ b : Bool, e_emb (τ, b) (β : E)) =
        ∏ τ : InfinitePlace E, (Φ τ (β : E) * Φ τ (star β : E)) := by
      refine Finset.prod_congr rfl fun τ _ ↦ ?_
      rw [Fintype.prod_bool]
      change Φ τ (β : E) * (starRingEnd ℂ) (Φ τ (β : E)) = Φ τ (β : E) * Φ τ (star (β : E))
      rw [map_star_complex]; rfl
    rw [h_pair, Finset.prod_mul_distrib]
  have h_conj : (∏ τ : InfinitePlace E, Φ τ (star β : E)) =
      conj (∏ τ : InfinitePlace E, Φ τ (β : E)) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ ↦ ?_
    change Φ τ (star (β : E)) = star (Φ τ (β : E))
    exact map_star_complex (Φ τ) (β : E)
  have h_pos : (0 : ℝ) ≤ ((Algebra.norm ℤ β : ℤ) : ℝ) := by
    have h_re := congrArg Complex.re h_alg
    rw [Complex.intCast_re, h_conj, Complex.mul_conj, Complex.ofReal_re] at h_re
    rw [h_re]
    exact Complex.normSq_nonneg _
  have h_int_nn : (0 : ℤ) ≤ Algebra.norm ℤ β := by exact_mod_cast h_pos
  have h_abs : ((Algebra.norm ℤ β).natAbs : ℂ) = ((Algebra.norm ℤ β : ℤ) : ℂ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg h_int_nn]
  rw [h_abs, h_alg]

/-- Generalized `Space.norm_iota_modDatum_scalar_eq_inv_prod`: holds for EVERY nonzero `γ : 𝓞 E`
(no `γ * star γ ∈ ℚ` assumption!). -/
lemma norm_iota_modDatum_scalar_eq_inv_prod_of_ne_zero {E n n' : Type} [Field E] [CMType E]
    [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {γ : 𝓞 E} (hγ : γ ≠ 0)
    {𝔪 : Modulus E} (h𝔪 : 𝔪.ideal = Ideal.span ({γ} : Set (𝓞 E)))
    {μ : ℂ} (hμ : μ ^ 8 = (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star γ : E)) ^ 8) :
    ‖ιₚ (μ / (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ))‖ =
      ‖ιₚ (∏ τ : InfinitePlace E, Φ τ (γ : E))‖⁻¹ ^ (Fintype.card n' * Fintype.card n) := by
  let D_γ : ℂ := ∏ τ : InfinitePlace E, Φ τ (γ : E)
  let D_star : ℂ := ∏ τ : InfinitePlace E, Φ τ (star γ : E)
  have hγ_E : (γ : E) ≠ 0 := fun h0 ↦ hγ (RingOfIntegers.coe_injective (by simpa using h0))
  have hstar_E : (star γ : E) ≠ 0 := star_ne_zero.2 hγ_E
  have h_res_card : (Fintype.card 𝔪.ResidueRing : ℂ) = D_γ * D_star := by
    have h1 : Fintype.card 𝔪.ResidueRing = Ideal.absNorm 𝔪.ideal := by
      change Fintype.card (𝓞 E ⧸ 𝔪.ideal) = Ideal.absNorm 𝔪.ideal
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [h1, h𝔪, absNorm_span_eq_prod_cmType]
  have h_card_mat : (Fintype.card (Matrix n' n 𝔪.ResidueRing) : ℂ) =
      (D_γ * D_star) ^ (Fintype.card n' * Fintype.card n) := by
    have h_eq : Fintype.card (Matrix n' n 𝔪.ResidueRing) =
        Fintype.card 𝔪.ResidueRing ^ (Fintype.card n' * Fintype.card n) := by
      change Fintype.card (n' → n → 𝔪.ResidueRing) = _
      rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, mul_comm]
    rw [h_eq, Nat.cast_pow, h_res_card]
  have h_norm_μ : ‖ιₚ μ‖ = ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) := by
    have h_rhs : (∏ x : InfinitePlace E × (n' × n), Φ x.1 (star γ : E)) =
        D_star ^ (Fintype.card n' * Fintype.card n) := by
      rw [Fintype.prod_prod_type_right]
      simp [Finset.prod_const, Finset.card_univ, Fintype.card_prod, D_star]
    rw [h_rhs] at hμ
    have h8 : ‖ιₚ μ‖ ^ 8 = (‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n)) ^ 8 := by
      rw [← norm_pow, ← map_pow, hμ, map_pow, map_pow, norm_pow, norm_pow]
    exact (pow_left_inj₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) _) (by norm_num)).1 h8
  have h_Dstar_ne : ‖ιₚ D_star‖ ≠ 0 := by
    have h_ne0 : D_star ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ ↦ (map_ne_zero (Φ τ)).2 hstar_E
    exact norm_ne_zero_iff.2 ((map_ne_zero ιₚ).2 h_ne0)
  rw [map_div₀, norm_div, h_card_mat, map_pow, map_mul, norm_pow, norm_mul, h_norm_μ, mul_pow,
    inv_pow]
  have h_pow_ne : ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) ≠ 0 := pow_ne_zero _ h_Dstar_ne
  change ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n) /
      (‖ιₚ D_γ‖ ^ (Fintype.card n' * Fintype.card n) *
        ‖ιₚ D_star‖ ^ (Fintype.card n' * Fintype.card n)) =
    (‖ιₚ D_γ‖ ^ (Fintype.card n' * Fintype.card n))⁻¹
  field_simp [h_pow_ne]

/-- Canonical continuous `ℂ`-linear equivalence identifying `InfinitePlace E × Unit → ℂ` with
`InfinitePlace E × (Unit × Unit) → ℂ`. -/
def unitProdEquiv (E : Type) [Field E] [CMType E] :
    (InfinitePlace E × Unit → ℂ) ≃L[ℂ] (InfinitePlace E × (Unit × Unit) → ℂ) where
  toFun z p := z (p.1, ())
  invFun z p := z (p.1, (), ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := funext fun ⟨τ, u⟩ ↦ by cases u; rfl
  right_inv z := funext fun ⟨τ, u₁, u₂⟩ ↦ by cases u₁; cases u₂; rfl
  continuous_toFun := continuous_pi fun p ↦ continuous_apply (p.1, ())
  continuous_invFun := continuous_pi fun p ↦ continuous_apply (p.1, (), ())

lemma fockForm_unitProdEquiv {E : Type} [Field E] [CMType E]
    (u v : InfinitePlace E × Unit → ℂ) :
    fockForm (InfinitePlace E × (Unit × Unit)) (unitProdEquiv E u) (unitProdEquiv E v) =
      fockForm (InfinitePlace E × Unit) u v := by
  simp only [fockForm_apply, dotProduct, unitProdEquiv, ContinuousLinearEquiv.coe_mk,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  let e : InfinitePlace E × Unit ≃ InfinitePlace E × (Unit × Unit) :=
    { toFun := fun p ↦ (p.1, (), ())
      invFun := fun p ↦ (p.1, ())
      left_inv := fun ⟨_, u⟩ ↦ by cases u; rfl
      right_inv := fun ⟨_, u₁, u₂⟩ ↦ by cases u₁; cases u₂; rfl }
  exact (Fintype.sum_equiv e _ _ fun ⟨τ, u⟩ ↦ by cases u; rfl).symm

lemma realImage_unitProdEquiv {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit × Unit → E) :
    unitProdEquiv E (realImage (fun _ : Unit ↦ γ ((), ()))) = realImage γ := by
  ext ⟨τ, u₁, u₂⟩
  cases u₁; cases u₂; rfl

/-- Helper: `Unit → E` version of `v` vs `Unit × Unit → E` version have the exact same
`semichar (finiteImage _)`. -/
lemma semichar_finiteImage_unitProd {E : Type} [Field E] [CMType E] [WeilData E]
    (γ : Unit × Unit → E) :
    stdLattice.semichar (finiteImage (fun _ : Unit ↦ γ ((), ()))) =
      stdLattice.semichar (finiteImage γ) := by
  change selfDualAddChar E _ = selfDualAddChar E _
  congr 1

/-- Helper: `unitProdEquiv` transports `fockForm.thetaShift` to `fockForm.thetaShift`. -/
lemma thetaShift_unitProdEquiv {E : Type} [Field E] [CMType E]
    (a : InfinitePlace E × Unit → ℂ) (f : (InfinitePlace E × (Unit × Unit) → ℂ) → ℂ)
    (z : InfinitePlace E × Unit → ℂ) :
    (fockForm (InfinitePlace E × Unit)).thetaShift a (fun w ↦ f (unitProdEquiv E w)) z =
      (fockForm (InfinitePlace E × (Unit × Unit))).thetaShift (unitProdEquiv E a) f
        (unitProdEquiv E z) := by
  simp only [RealComplexForm.thetaShift_apply, fockForm_unitProdEquiv, map_add]

/-- Helper: rescaling by `r⁻¹` turns `fockForm.thetaShift a F ((r : ℂ)⁻¹ • z)` into
`(cmScaledFockForm E (r^2) L).thetaShift ((r : ℂ) • a) (fun w ↦ F ((r : ℂ)⁻¹ • w)) z`. -/
lemma thetaShift_cmScaledFockForm_sq_rescale {E : Type} [Field E] [CMType E]
    {r : ℕ} (hr : r ≠ 0) (L : Submodule ℤ (InfinitePlace E × Unit → ℂ))
    (a : InfinitePlace E × Unit → ℂ) (f : (InfinitePlace E × Unit → ℂ) → ℂ)
    (z : InfinitePlace E × Unit → ℂ) :
    (cmScaledFockForm E (r ^ 2) L).thetaShift ((r : ℂ) • a) (fun w ↦ f ((r : ℂ)⁻¹ • w)) z =
      (fockForm (InfinitePlace E × Unit)).thetaShift a f ((r : ℂ)⁻¹ • z) := by
  have hr_c : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have hB1 : cmScaledFockForm E (r ^ 2) L ((r : ℂ) • a) z =
      fockForm (InfinitePlace E × Unit) a ((r : ℂ)⁻¹ • z) := by
    simp only [cmScaledFockForm_apply, fockForm_apply, Complex.real_smul, dotProduct,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    field_simp [hr_c]
  have hB2 : cmScaledFockForm E (r ^ 2) L ((r : ℂ) • a) ((r : ℂ) • a) =
      fockForm (InfinitePlace E × Unit) a a := by
    simp only [cmScaledFockForm_apply, fockForm_apply, Complex.real_smul, dotProduct,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_natCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    field_simp [hr_c]
  have hadd : (r : ℂ)⁻¹ • (z + (r : ℂ) • a) = (r : ℂ)⁻¹ • z + a := by
    rw [smul_add, smul_smul, inv_mul_cancel₀ hr_c, one_smul]
  simp only [RealComplexForm.thetaShift_apply, hB1, hB2, hadd]

/-- Helper: `r • ((q * r^2)⁻¹ • fockForm)` relation `q • cmScaledFockForm E (q * r^2) L = cmScaledFockForm E (r^2) L`. -/
lemma q_nsmul_cmScaledFockForm_eq {E : Type} [Field E] [CMType E]
    {q r : ℕ} (hq : q ≠ 0) (L : Submodule ℤ (InfinitePlace E × Unit → ℂ)) :
    (q : ℕ) • cmScaledFockForm E (q * r ^ 2) L = cmScaledFockForm E (r ^ 2) L := by
  ext u v
  simp only [_root_.smul_apply, nsmul_eq_mul, cmScaledFockForm_apply, Complex.real_smul]
  have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq
  push_cast
  rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq_c, one_mul]

/-- Helper: `(cmScaledFockMultiplier E (q * r^2)) ^ q = cmScaledFockMultiplier E (r^2)`. -/
lemma cmScaledFockMultiplier_pow_q_eq {E : Type} [Field E] [CMType E] [WeilData E]
    {q r : ℕ} (hq : q ≠ 0) :
    cmScaledFockMultiplier E (q * r ^ 2) ^ q = cmScaledFockMultiplier E (r ^ 2) := by
  ext l
  simp only [Pi.pow_apply, cmScaledFockMultiplier, ThetaTori.canonicalMultiplier,
    ← Complex.exp_nat_mul]
  congr 1
  have hrf : (q : ℝ) * (cmScaledFockForm E (q * r ^ 2) ⊥).riemannForm
      (cmActionFock E Unit (traceOneStarInt E) l) l =
      (cmScaledFockForm E (r ^ 2) ⊥).riemannForm (cmActionFock E Unit (traceOneStarInt E) l) l := by
    rw [riemannForm_cmScaledFockForm, riemannForm_cmScaledFockForm]
    have hq_r : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq
    push_cast
    rw [mul_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hq_r, one_mul]
  have hrf_c := congrArg (Complex.ofReal) hrf
  push_cast at hrf_c
  linear_combination (Real.pi * Complex.I) * hrf_c

/-- Helper: `cmScaledFockMultiplier E (r^2)` on `(r : ℂ) • u` equals `h_std.multiplier u` (for
`r ≠ 0`). -/
lemma cmScaledFockMultiplier_sq_smul {E : Type} [Field E] [CMType E] [WeilData E]
    {r : ℕ} (hr : r ≠ 0) (u : InfinitePlace E × Unit → ℂ) :
    cmScaledFockMultiplier E (r ^ 2) ((r : ℂ) • u) =
      (isHermitianAction_realLattice E Unit).multiplier u := by
  have hr_r : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have h_rf : (cmScaledFockForm E (r ^ 2) ⊥).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) ((r : ℂ) • u)) ((r : ℂ) • u) =
      (fockForm (InfinitePlace E × Unit)).riemannForm
        (cmActionFock E Unit (traceOneStarInt E) u) u := by
    have h_cm : cmActionFock E Unit (traceOneStarInt E) ((r : ℂ) • u) =
        (r : ℂ) • cmActionFock E Unit (traceOneStarInt E) u := by
      ext x; simp [cmActionFock]
    rw [riemannForm_cmScaledFockForm, h_cm]
    have h_smul (a b : InfinitePlace E × Unit → ℂ) :
        (fockForm (InfinitePlace E × Unit)).riemannForm ((r : ℂ) • a) ((r : ℂ) • b) =
          (r : ℝ) ^ 2 * (fockForm (InfinitePlace E × Unit)).riemannForm a b := by
      have h1 : (r : ℂ) • a = (r : ℝ) • a := funext fun x ↦ by
        change (r : ℂ) * a x = ((r : ℝ) : ℂ) * a x; simp
      have h2 : (r : ℂ) • b = (r : ℝ) • b := funext fun x ↦ by
        change (r : ℂ) * b x = ((r : ℝ) : ℂ) * b x; simp
      rw [h1, h2, map_smul, map_smul]
      change (r : ℝ) * ((r : ℝ) * _) = _
      ring
    rw [h_smul]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr_r), one_mul]
  change Complex.exp (Real.pi * Complex.I * _) = Complex.exp (Real.pi * Complex.I * _)
  rw [h_rf]

/-- Helper: `IsLineTaylor` of a function `z ↦ f (fun x ↦ s_τ x.1 * z x.1)` equals the renamed
`jetSeriesPi` whenever `f = entireTheta φ` (`φ ∈ W₁.finitePart`). -/
lemma isLineTaylor_entireTheta_eq_rename_jetSeriesPi {E : Type} [Field E] [CMType E] [WeilData E]
    (s_τ : InfinitePlace E → ℂ) {φ : 𝒮 ((stdSpace E Unit).hom (stdSpace E Unit))}
    (hφ : φ ∈ ((stdSpace E Unit).hom (stdSpace E Unit)).finitePart) :
    New.IsLineTaylor
      (fun z : InfinitePlace E → ℂ ↦
        entireTheta φ (unitProdEquiv E (fun x : InfinitePlace E × Unit ↦ s_τ x.1 * z x.1)))
      (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
        (((stdSpace E Unit).hom (stdSpace E Unit)).jetSeriesPi s_τ φ)) := by
  let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
  intro v
  have h1 := W₁.taylor_line_eq_subst_jetSeriesPi hφ s_τ (fun x : InfinitePlace E × Unit × Unit ↦ v x.1)
  have h_hs : MvPowerSeries.HasSubst (fun i : InfinitePlace E ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]
  have h_sub : MvPowerSeries.subst (fun i : InfinitePlace E ↦ v i • (PowerSeries.X : PowerSeries ℂ))
      (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) (W₁.jetSeriesPi s_τ φ)) =
      MvPowerSeries.subst (fun x : InfinitePlace E × Unit × Unit ↦
          linearSeries (fun _ : Unit ↦ v x.1))
        (W₁.jetSeriesPi s_τ φ) := by
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.subst_comp_subst_apply (.X_comp _) h_hs]
    congr 1; funext x
    rw [Function.comp_apply, MvPowerSeries.subst_X h_hs x.1]
    simp [New.linearSeries, PowerSeries.X]
  rw [h_sub]
  exact (show taylorAtZero (fun t : ℂ ↦ entireTheta φ (unitProdEquiv E
      (fun x : InfinitePlace E × Unit ↦ s_τ x.1 * (t • v) x.1))) =
      taylorAtZero (fun t : ℂ ↦ entireTheta φ
        (fun x : InfinitePlace E × Unit × Unit ↦ s_τ x.1 * (t * v x.1))) from rfl).trans
      (W₁.taylor_line_eq_subst_jetSeriesPi hφ s_τ (fun x ↦ v x.1))

/-- Helper: `a • W₁.jetSeriesPi` renamed equals scalar multiplication by `a` on renamed `jetSeriesPi`. -/
private noncomputable def renameUnitJetMapMR {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) :
    JetModuleCriterion.JetSpace (InfinitePlace E × Unit × Unit) D ℂ_[p] →ₗ[ℂ_[p]]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] where
  toFun v α := v ⟨α.1.mapDomain (fun τ ↦ (τ, (), ())), by
    let emb : InfinitePlace E ↪ InfinitePlace E × Unit × Unit :=
      ⟨fun τ ↦ (τ, (), ()), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hdeg : (α.1.mapDomain emb).degree = α.1.degree := by
      rw [← Finsupp.embDomain_eq_mapDomain emb]
      change (Finsupp.embDomain emb α.1).sum (fun _ k ↦ k) = α.1.sum (fun _ k ↦ k)
      exact Finsupp.sum_embDomain
    exact hdeg ▸ α.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma renameUnitJetMapMR_jetTrunc {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ_[p]) :
    renameUnitJetMapMR (E := E) (p := p) D (JetModuleCriterion.jetTrunc D F) =
      JetModuleCriterion.jetTrunc D
        (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) F) := by
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  ext α
  change MvPowerSeries.coeff (α.1.mapDomain e) F =
    MvPowerSeries.coeff α.1 (MvPowerSeries.rename e.symm.toEmbedding F)
  have h_eq : α.1 = Finsupp.embDomain e.symm.toEmbedding (α.1.mapDomain e) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
      Finsupp.mapDomain_id]
  conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]

/-- **Per-place unit-rescaling invariance for `IsLineTaylor` jets of any family of functions `f`:**
if `jetTrunc D (monomial α.1 1)` lies in the `valRingCp p`-span of the `D`-jets of `S` at scale
`s₀`, and `∀ τ, ‖ιₚ (u τ)‖ = 1`, then `jetTrunc D (monomial α.1 1)` lies in the `valRingCp p`-span
of the `D`-jets of `S` rescaled by `u`! -/
lemma jetTrunc_monomial_mem_span_unit_rescale_series {X : Type} [Fintype X] [DecidableEq X]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (D : ℕ)
    (u : X → ℂ) (hu : ∀ τ : X, ‖ιₚ (u τ)‖ = 1)
    (S : Set (MvPowerSeries X ℂ))
    (α : JetModuleCriterion.JetIdx X D)
    (hmem : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace X D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D (F.map ιₚ)}) :
    JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {w : JetModuleCriterion.JetSpace X D ℂ_[p] |
          ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D ((MvPowerSeries.rescale u F).map ιₚ)} := by
  let R_u : JetModuleCriterion.JetSpace X D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace X D ℂ_[p] :=
    (LevelPrimeJetImage.jetRescaleMap D (fun τ : X ↦ ιₚ (u τ))).restrictScalars (valRingCp p)
  have h_mapped := Submodule.apply_mem_span_image_of_mem_span R_u hmem
  have h_img_sub :
      R_u '' {w : JetModuleCriterion.JetSpace X D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D (F.map ιₚ)} ⊆
      {w : JetModuleCriterion.JetSpace X D ℂ_[p] |
        ∃ F ∈ S, w = JetModuleCriterion.jetTrunc D ((MvPowerSeries.rescale u F).map ιₚ)} := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    refine ⟨F, hF, ?_⟩
    change LevelPrimeJetImage.jetRescaleMap D (fun τ ↦ ιₚ (u τ)) (JetModuleCriterion.jetTrunc D _) = _
    rw [LevelPrimeJetImage.jetRescaleMap_jetTrunc]
    congr 1
    ext β
    rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_rescale, map_mul, map_finsuppProd]
    congr 1
    exact Finsupp.prod_congr fun τ _ ↦ (map_pow ιₚ (u τ) _).symm
  have h_in := Submodule.span_mono h_img_sub h_mapped
  let c_α : ℂ_[p] := α.1.prod fun τ k ↦ ιₚ (u τ) ^ k
  have hc_norm : ‖c_α‖ = 1 := by
    dsimp only [c_α, Finsupp.prod]
    rw [norm_prod]
    exact Finset.prod_eq_one fun τ _ ↦ by rw [norm_pow, hu τ, one_pow]
  have hc_ne : c_α ≠ 0 := norm_pos_iff.1 (hc_norm.symm ▸ zero_lt_one)
  let inv_u : valRingCp p :=
    ⟨c_α⁻¹, by change ‖c_α⁻¹‖ ≤ 1; rw [norm_inv, hc_norm, inv_one]⟩
  have h_cancel : inv_u •
      R_u (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
    ext γ
    change c_α⁻¹ * ((γ.1.prod fun τ k ↦ ιₚ (u τ) ^ k) *
        MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      MvPowerSeries.coeff γ.1 (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))
    rw [MvPowerSeries.coeff_monomial]
    split_ifs with hγα
    · rw [hγα, mul_one]; exact inv_mul_cancel₀ hc_ne
    · simp
  rw [← h_cancel]
  exact Submodule.smul_mem _ inv_u h_in

/-- Ideal-division helper for `idealMulLattice`: if `u ∈ idealMulLattice E ι A`, `b ≠ 0`, and
`Ideal.span {a} * A ≤ Ideal.span {b} * B`, then `(b : E)⁻¹ • ((a : E) • u) ∈ idealMulLattice E ι B`. -/
private lemma mem_idealMulLattice_div {E ι : Type} [Field E] [CMType E] [WeilData E]
    {A B : Ideal (𝓞 E)} {a b : 𝓞 E} (hb : b ≠ 0)
    (hle : Ideal.span ({a} : Set (𝓞 E)) * A ≤ Ideal.span ({b} : Set (𝓞 E)) * B)
    {u : ι → E} (hu : u ∈ idealMulLattice E ι A) :
    (b : E)⁻¹ • ((a : E) • u) ∈ idealMulLattice E ι B := by
  have hb_E : (b : E) ≠ 0 := fun h0 ↦ hb (RingOfIntegers.coe_injective (by simpa using h0))
  have hb_unit : IsUnit (algebraMap E (𝔸f E) (b : E)) :=
    (IsUnit.mk0 (b : E) hb_E).map (algebraMap E (𝔸f E))
  intro i
  obtain ⟨u_i, hu_mem, hu_eq⟩ := hu i
  have h_mem2 : algebraMap (𝓞 E) (Ô E) a * u_i ∈
      Ideal.span {algebraMap (𝓞 E) (Ô E) b} * B.map (algebraMap (𝓞 E) (Ô E)) := by
    have hsp : Ideal.span ({algebraMap (𝓞 E) (Ô E) b} : Set (Ô E)) =
        (Ideal.span ({b} : Set (𝓞 E))).map (algebraMap (𝓞 E) (Ô E)) := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hsp, ← Ideal.map_mul]
    exact Ideal.map_mono hle (by
      rw [Ideal.map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)) hu_mem)
  obtain ⟨z, hz_mem, hz_eq⟩ := Ideal.mem_span_singleton_mul.1 h_mem2
  refine ⟨z, hz_mem, ?_⟩
  apply hb_unit.mul_left_cancel
  have hz_val : algebraMap E (𝔸f E) (b : E) * (z : 𝔸f E) =
      algebraMap E (𝔸f E) (a : E) * finiteImage u i := by
    have h1 := congrArg Subtype.val hz_eq
    change algebraMap E (𝔸f E) (b : E) * (z : 𝔸f E) = algebraMap E (𝔸f E) (a : E) * (u_i : 𝔸f E) at h1
    rwa [hu_eq] at h1
  rw [hz_val]
  have h_fin_smul (c : E) (v : ι → E) :
      finiteImage (c • v) i = algebraMap E (𝔸f E) c * finiteImage v i := by
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]
  rw [h_fin_smul, h_fin_smul, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hb_E, map_one,
    one_mul]

/-- Star-product integrality helper for `idealMulLattice`: if `u ∈ idealMulLattice E ι A`,
`v ∈ idealMulLattice E ι B`, `c₁ c₂ : 𝓞 E` are nonzero, and
`starIdeal A * B ≤ Ideal.span {star c₁ * c₂}`, then for every `i : ι`,
`star (finiteImage ((c₁ : E)⁻¹ • u) i) * finiteImage ((c₂ : E)⁻¹ • v) i ∈ Ô E`. -/
private lemma star_mul_mem_Ô_of_idealMulLattice {E ι : Type} [Field E] [CMType E] [WeilData E]
    {A B : Ideal (𝓞 E)} {c₁ c₂ : 𝓞 E} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hle : starIdeal A * B ≤ Ideal.span ({star c₁ * c₂} : Set (𝓞 E)))
    {u v : ι → E} (hu : u ∈ idealMulLattice E ι A) (hv : v ∈ idealMulLattice E ι B) (i : ι) :
    star (finiteImage ((c₁ : E)⁻¹ • u) i) * finiteImage ((c₂ : E)⁻¹ • v) i ∈ Ô E := by
  have hc₁_E : (c₁ : E) ≠ 0 := fun h0 ↦ hc₁ (RingOfIntegers.coe_injective (by simpa using h0))
  have hc₂_E : (c₂ : E) ≠ 0 := fun h0 ↦ hc₂ (RingOfIntegers.coe_injective (by simpa using h0))
  have hprod_E : star (c₁ : E) * (c₂ : E) ≠ 0 := mul_ne_zero (star_ne_zero.2 hc₁_E) hc₂_E
  have hprod_unit : IsUnit (algebraMap E (𝔸f E) (star (c₁ : E) * (c₂ : E))) :=
    (IsUnit.mk0 _ hprod_E).map (algebraMap E (𝔸f E))
  obtain ⟨a_u, hau_mem, hau_eq⟩ := hu i
  obtain ⟨a_v, hav_mem, hav_eq⟩ := hv i
  have hstar_au : star a_u ∈ (starIdeal A).map (algebraMap (𝓞 E) (Ô E)) := by
    have h_le : A.map (algebraMap (𝓞 E) (Ô E)) ≤
        ((starIdeal A).map (algebraMap (𝓞 E) (Ô E))).comap (starRingAut (R := Ô E)).toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro c hc
      have h_st : (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) c) =
          algebraMap (𝓞 E) (Ô E) (star c) := by
        apply Subtype.ext
        change star (algebraMap E (𝔸f E) (c : E)) = algebraMap E (𝔸f E) (star (c : E))
        exact star_algebraMap_finAdele (c : E)
      change (starRingAut (R := Ô E)) (algebraMap (𝓞 E) (Ô E) c) ∈
        (starIdeal A).map (algebraMap (𝓞 E) (Ô E))
      rw [h_st]
      exact Ideal.mem_map_of_mem _ (mem_starIdeal_iff.2 (by simpa using hc))
    exact h_le hau_mem
  have h_prod_in : star a_u * a_v ∈
      (Ideal.span ({star c₁ * c₂} : Set (𝓞 E))).map (algebraMap (𝓞 E) (Ô E)) :=
    Ideal.map_mono hle (by rw [Ideal.map_mul]; exact Ideal.mul_mem_mul hstar_au hav_mem)
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h_prod_in
  obtain ⟨z, hz_eq⟩ := h_prod_in
  have h_fin_smul (c : E) (w : ι → E) :
      finiteImage (c • w) i = algebraMap E (𝔸f E) c * finiteImage w i := by
    rw [map_smul, Pi.smul_apply, Algebra.smul_def]
  have h_eq : star (finiteImage ((c₁ : E)⁻¹ • u) i) * finiteImage ((c₂ : E)⁻¹ • v) i = (z : 𝔸f E) := by
    apply hprod_unit.mul_left_cancel
    have h1 : algebraMap E (𝔸f E) (star (c₁ : E) * (c₂ : E)) * (z : 𝔸f E) =
        star (finiteImage u i) * finiteImage v i := by
      have hz' := congrArg Subtype.val hz_eq
      change (z : 𝔸f E) * algebraMap E (𝔸f E) (star (c₁ : E) * (c₂ : E)) =
        star (a_u : 𝔸f E) * (a_v : 𝔸f E) at hz'
      rw [mul_comm, hz', hau_eq, hav_eq]
    rw [h1, h_fin_smul, h_fin_smul, star_mul', star_algebraMap_finAdele, map_mul]
    have hst_inv : star (c₁ : E) * star (c₁ : E)⁻¹ = 1 := by
      rw [star_inv₀, mul_inv_cancel₀ (star_ne_zero.2 hc₁_E)]
    have hc2_inv : (c₂ : E) * (c₂ : E)⁻¹ = 1 := mul_inv_cancel₀ hc₂_E
    have hA : algebraMap E (𝔸f E) (star (c₁ : E)) * algebraMap E (𝔸f E) (star (c₁ : E)⁻¹) = 1 := by
      rw [← map_mul, hst_inv, map_one]
    have hB : algebraMap E (𝔸f E) (c₂ : E) * algebraMap E (𝔸f E) (c₂ : E)⁻¹ = 1 := by
      rw [← map_mul, hc2_inv, map_one]
    calc algebraMap E (𝔸f E) (star (c₁ : E)) * algebraMap E (𝔸f E) (c₂ : E) *
          (algebraMap E (𝔸f E) (star (c₁ : E)⁻¹) * star (finiteImage u i) *
            (algebraMap E (𝔸f E) (c₂ : E)⁻¹ * finiteImage v i))
        = (algebraMap E (𝔸f E) (star (c₁ : E)) * algebraMap E (𝔸f E) (star (c₁ : E)⁻¹)) *
          ((algebraMap E (𝔸f E) (c₂ : E) * algebraMap E (𝔸f E) (c₂ : E)⁻¹) *
            (star (finiteImage u i) * finiteImage v i)) := by
            simp only [mul_assoc, mul_left_comm]
      _ = star (finiteImage u i) * finiteImage v i := by rw [hA, hB, one_mul, one_mul]
  rw [h_eq]
  exact z.2

/-- Relative index of `idealMulLattice E ι (I * J)` inside `idealMulLattice E ι J` equals
`I.absNorm ^ Fintype.card ι` for any nonzero ideals `I, J`. -/
private lemma relIndex_idealMulLattice_mul {E ι : Type} [Field E] [CMType E] [WeilData E]
    [Fintype ι] [DecidableEq ι] {I J : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    (idealMulLattice E ι (I * J)).relIndex (idealMulLattice E ι J) =
      Ideal.absNorm I ^ Fintype.card ι := by
  have h_rel_one (K : Ideal (𝓞 E)) (hK : K ≠ ⊥) :
      (idealMulLattice E ι K).relIndex (idealLattice E ι) =
        Ideal.absNorm K ^ Fintype.card ι := by
    obtain ⟨ρ, hρ_alg, hρ_ker, t, ⟨ht_mem, -, ht_ker⟩, -, -⟩ := exists_reduction_and_idele_generator hK
    have : Finite (𝓞 E ⧸ K) :=
      (Ideal.absNorm_ne_zero_iff K).1
        (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨K, mem_nonZeroDivisors_of_ne_zero hK⟩)
    let _ : Fintype (𝓞 E ⧸ K) := Fintype.ofFinite (𝓞 E ⧸ K)
    let φ : idealLattice E ι →+ (ι → 𝓞 E ⧸ K) :=
      { toFun := fun γ i ↦ ρ ⟨finiteImage γ.1 i, mem_idealLattice.1 γ.2 i⟩
        map_zero' := by
          ext i
          have h0 : (⟨finiteImage (0 : ι → E) i, mem_idealLattice.1 (zero_mem _) i⟩ : Ô E) = 0 :=
            Subtype.ext (by simp)
          change ρ ⟨finiteImage (0 : ι → E) i, _⟩ = 0
          rw [h0, map_zero]
        map_add' := fun x y ↦ by
          ext i
          have hadd : (⟨finiteImage (x.1 + y.1) i, mem_idealLattice.1 (add_mem x.2 y.2) i⟩ : Ô E) =
              ⟨finiteImage x.1 i, mem_idealLattice.1 x.2 i⟩ +
              ⟨finiteImage y.1 i, mem_idealLattice.1 y.2 i⟩ :=
            Subtype.ext (by simp [map_add])
          change ρ ⟨finiteImage (x.1 + y.1) i, _⟩ =
            ρ ⟨finiteImage x.1 i, _⟩ + ρ ⟨finiteImage y.1 i, _⟩
          rw [hadd, map_add] }
    have hφ_ker : φ.ker = (idealMulLattice E ι K).addSubgroupOf (idealLattice E ι) := by
      ext ⟨γ, hγ⟩
      simp only [AddMonoidHom.mem_ker, funext_iff, Pi.zero_apply, AddSubgroup.mem_addSubgroupOf]
      constructor
      · intro h i
        exact ⟨⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩, hρ_ker.1 (h i), rfl⟩
      · intro h i
        obtain ⟨a, ha, hai⟩ := h i
        have ha_eq : (⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩ : Ô E) = a := Subtype.ext hai.symm
        change ρ ⟨finiteImage γ i, mem_idealLattice.1 hγ i⟩ = 0
        rw [ha_eq]
        exact hρ_ker.2 ha
    have hφ_surj : Function.Surjective φ := by
      intro f
      have h_each (i : ι) : ∃ x : Ô E, ρ x = f i := by
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f i)
        exact ⟨algebraMap (𝓞 E) (Ô E) a, by rw [hρ_alg, ha]⟩
      choose x hx using h_each
      let U : Set (ι → 𝔸f E) := {z | ∀ i, ∃ d : Ô E,
        d ∈ K.map (algebraMap (𝓞 E) (Ô E)) ∧ (d : 𝔸f E) = z i - (x i : 𝔸f E)}
      have h_open : IsOpen U := by
        have hU_eq : U = {z | (fun i ↦ t⁻¹.val * (z i - (x i : 𝔸f E))) ∈ stdLattice E ι} := by
          ext z
          simp only [U, Set.mem_ofPred_eq]
          change (∀ i, ∃ d : Ô E, d ∈ K.map (algebraMap (𝓞 E) (Ô E)) ∧ (d : 𝔸f E) = z i - (x i : 𝔸f E)) ↔
            ∀ i, t⁻¹.val * (z i - (x i : 𝔸f E)) ∈ Ô E
          constructor
          · rintro h i
            obtain ⟨d, hd, hdeq⟩ := h i
            rw [← hdeq]
            exact (ht_ker d).1 (hρ_ker.2 hd)
          · intro h i
            have hdiff : z i - (x i : 𝔸f E) ∈ Ô E := by
              have h1 : z i - (x i : 𝔸f E) = t.val * (t⁻¹.val * (z i - (x i : 𝔸f E))) := by
                rw [← mul_assoc, Units.mul_inv, one_mul]
              rw [h1]
              exact mul_mem ht_mem (h i)
            exact ⟨⟨z i - (x i : 𝔸f E), hdiff⟩, hρ_ker.1 ((ht_ker ⟨z i - (x i : 𝔸f E), hdiff⟩).2 (h i)), rfl⟩
        rw [hU_eq]
        exact isOpen_stdLattice.preimage (continuous_pi fun i ↦
          continuous_const.mul ((continuous_apply i).sub continuous_const))
      have h_nonempty : U.Nonempty := ⟨fun i ↦ (x i : 𝔸f E), fun i ↦ ⟨0, zero_mem _, by simp⟩⟩
      obtain ⟨w_pt, hγU, γ, rfl⟩ := denseRange_finiteImage.inter_open_nonempty U h_open h_nonempty
      have hγ_lat : γ ∈ idealLattice E ι := by
        rw [mem_idealLattice]
        intro i
        obtain ⟨d, -, hd⟩ := hγU i
        have h1 : finiteImage γ i = (d : 𝔸f E) + (x i : 𝔸f E) := eq_add_of_sub_eq hd.symm
        rw [h1]
        exact add_mem d.2 (x i).2
      refine ⟨⟨γ, hγ_lat⟩, ?_⟩
      ext i
      obtain ⟨d, hd_mem, hd_eq⟩ := hγU i
      have hsub : (⟨finiteImage γ i, mem_idealLattice.1 hγ_lat i⟩ : Ô E) - x i = d :=
        Subtype.ext hd_eq.symm
      have h0 : ρ ⟨finiteImage γ i, mem_idealLattice.1 hγ_lat i⟩ - ρ (x i) = 0 := by
        rw [← map_sub, hsub]
        exact hρ_ker.2 hd_mem
      exact (sub_eq_zero.1 h0).trans (hx i)
    let e := (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ_surj)
    have hcard_eq : Nat.card (idealLattice E ι ⧸ φ.ker) = Fintype.card (ι → 𝓞 E ⧸ K) := by
      rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    have h_rel : (idealMulLattice E ι K).relIndex (idealLattice E ι) =
        Nat.card (idealLattice E ι ⧸ φ.ker) := by
      rw [AddSubgroup.relIndex, ← hφ_ker]
      exact AddSubgroup.index_eq_card φ.ker
    rw [h_rel, hcard_eq, Fintype.card_fun]
    have hK_card : Fintype.card (𝓞 E ⧸ K) = Ideal.absNorm K := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    rw [hK_card]
  have hle1 : idealMulLattice E ι (I * J) ≤ idealMulLattice E ι J := fun γ hγ i ↦ by
    obtain ⟨a, ha, ha_eq⟩ := hγ i
    exact ⟨a, Ideal.map_mono Ideal.mul_le_right ha, ha_eq⟩
  have hle2 : idealMulLattice E ι J ≤ idealLattice E ι := idealMulLattice_le_idealLattice J
  have hmul := AddSubgroup.relIndex_mul_relIndex _ _ _ hle1 hle2
  rw [h_rel_one (I * J) (mul_ne_zero hI hJ), h_rel_one J hJ, map_mul, mul_pow] at hmul
  have hJ_ne : Ideal.absNorm J ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Ideal.absNorm_ne_zero_of_nonZeroDivisors ⟨J, mem_nonZeroDivisors_of_ne_zero hJ⟩)
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hJ_ne) hmul

private lemma isLineTaylor_smul_aux {σ : Type*} [Fintype σ] (c : ℂ) {f : (σ → ℂ) → ℂ}
    {F : MvPowerSeries σ ℂ} (hf : Differentiable ℂ f) (hF : New.IsLineTaylor f F) :
    New.IsLineTaylor (c • f) (c • F) := fun v ↦ by
  have h1 : Differentiable ℂ (fun t : ℂ ↦ f (t • v)) := hf.comp (by fun_prop)
  change taylorAtZero (fun t : ℂ ↦ c * f (t • v)) = _
  rw [taylorAtZero_mul ((differentiable_const c).analyticAt 0) (h1.analyticAt 0),
    taylorAtZero_const, hF v, MvPowerSeries.smul_eq_C_mul,
    MvPowerSeries.subst_mul (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]),
    MvPowerSeries.subst_C]
  rfl

private def renameUnitJetMapCM_aux {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) :
    JetModuleCriterion.JetSpace (InfinitePlace E × Unit × Unit) D ℂ_[p] →ₗ[ℂ_[p]]
      JetModuleCriterion.JetSpace (InfinitePlace E) D ℂ_[p] :=
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  { toFun := fun v α ↦ v ⟨α.1.mapDomain e, by rw [Finsupp.degree_mapDomain]; exact α.2⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

private lemma renameUnitJetMapCM_aux_jetTrunc {E : Type} [Field E] [CMType E] {p : ℕ} [Fact p.Prime]
    (D : ℕ) (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ_[p]) :
    renameUnitJetMapCM_aux (E := E) (p := p) D (JetModuleCriterion.jetTrunc D F) =
      JetModuleCriterion.jetTrunc D
        (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1) F) := by
  let e : InfinitePlace E ≃ InfinitePlace E × Unit × Unit :=
    { toFun := fun τ ↦ (τ, (), ())
      invFun := fun x ↦ x.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  ext α
  change MvPowerSeries.coeff (α.1.mapDomain e) F =
    MvPowerSeries.coeff α.1 (MvPowerSeries.rename e.symm.toEmbedding F)
  have h_eq : α.1 = Finsupp.embDomain e.symm.toEmbedding (α.1.mapDomain e) := by
    rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
      show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
      Finsupp.mapDomain_id]
  conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]

private lemma differentiable_fockForm_apply {ι : Type} [Fintype ι] (a : ι → ℂ) :
    Differentiable ℂ (fun z : ι → ℂ ↦ fockForm ι a z) := by
  have h : (fun z : ι → ℂ ↦ fockForm ι a z) = fun z ↦ ∑ i : ι, star (a i) * z i :=
    funext fun z ↦ by simp [fockForm_apply, dotProduct]
  rw [h]
  exact Differentiable.fun_sum (u := Finset.univ) fun i _ ↦ (differentiable_apply i).const_mul _

open Classical in
private lemma mixedRow_G_b_mem_thetaSpace {E : Type} [Field E] [CMType E] [WeilData E]
    (a : ℂ) (I_A I_q 𝔟 𝔟_compl : Ideal (𝓞 E)) {r : ℕ} (hr_pr : r.Prime)
    (h𝔟_ne : 𝔟 ≠ ⊥) (h𝔟_mul : 𝔟 * 𝔟_compl = Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)))
    (hJ𝔟_mul : (starIdeal 𝔟 * 𝔟_compl) * starIdeal (starIdeal 𝔟 * 𝔟_compl) =
      Ideal.span ({((r ^ 2 : ℕ) : 𝓞 E)} : Set (𝓞 E)))
    {γ : 𝓞 E} (hγ_ne : γ ≠ 0) (hγ_cop : IsCoprime γ (star γ))
    (hγ_span : I_A * I_q * 𝔟 = Ideal.span ({γ} : Set (𝓞 E)))
    (𝔪_γ : Modulus E) (h𝔪_γ : 𝔪_γ.ideal = Ideal.span ({γ} : Set (𝓞 E)))
    [Fintype (𝓞 E ⧸ 𝔟)]
    (e_γ : 𝔪_γ.ResidueRing ≃+* (𝓞 E ⧸ (I_A * I_q)) × (𝓞 E ⧸ 𝔟))
    (r_𝔟 : (𝓞 E ⧸ 𝔟) → (Unit × Unit → E))
    (hr_𝔟_lat : ∀ y, r_𝔟 y ∈ idealLattice E (Unit × Unit))
    (hr_𝔟_red : ∀ y i, 𝔪_γ.reduction ⟨finiteImage (r_𝔟 y) i, mem_idealLattice.1 (hr_𝔟_lat y) i⟩ =
      e_γ.symm (0, y))
    (h_r_v𝔟_mem_J𝔟 : ∀ y,
      (r : E) • ((star γ : E) • ((γ : E)⁻¹ • r_𝔟 y)) ∈
        idealMulLattice E (Unit × Unit) (starIdeal 𝔟 * 𝔟_compl)) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    let J_𝔟 : Ideal (𝓞 E) := starIdeal 𝔟 * 𝔟_compl
    let L_𝔟_int : Submodule ℤ (InfinitePlace E × Unit → ℂ) := cmRealIdealLattice E J_𝔟
    let B_𝔟 : ThetaTori.LatticeForm L_𝔟_int := cmScaledFockForm E (r ^ 2) L_𝔟_int
    let χ_𝔟 : (InfinitePlace E × Unit → ℂ) → ℂ := cmScaledFockMultiplier E (r ^ 2)
    let v_𝔟 (y : 𝓞 E ⧸ 𝔟) : Unit × Unit → E := (star γ : E) • ((γ : E)⁻¹ • r_𝔟 y)
    let F_𝔟 : 𝒮 W₁ := ∑ y : 𝓞 E ⧸ 𝔟, W₁.finHeisenbergOp (finiteImage (-v_𝔟 y)) W₁.vacElem
    (fun z ↦ a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • z))) ∈ B_𝔟.thetaSpace χ_𝔟 := by
  intro W₁ J_𝔟 L_𝔟_int B_𝔟 χ_𝔟 v_𝔟 F_𝔟
  have hγ_E_ne : (γ : E) ≠ 0 := fun h0 ↦ hγ_ne (RingOfIntegers.coe_injective (by simpa using h0))
  have hr_E_ne : (r : E) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have h_r_ne_O : (r : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have h_r2_pos : 0 < r ^ 2 := pow_pos hr_pr.pos 2
  have h_r2_mem_J𝔟 : ((r ^ 2 : ℕ) : 𝓞 E) ∈ J_𝔟 :=
    (Ideal.mul_le_left (I := J_𝔟) (J := starIdeal J_𝔟)) (hJ𝔟_mul ▸ Ideal.subset_span rfl)
  have hJ𝔟_ne : J_𝔟 ≠ ⊥ := fun h0 ↦ by
    have h1 : ((r ^ 2 : ℕ) : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E)) := h0 ▸ h_r2_mem_J𝔟
    exact h_r2_pos.ne' (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 h1))
  have h_diff_F : Differentiable ℂ (entireTheta F_𝔟) := by
    change Differentiable ℂ (entireTheta (∑ y_𝔟 : 𝓞 E ⧸ 𝔟,
      W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem))
    rw [← W₁.entireThetaHom_apply, map_sum]
    have h_fn_sum : (∑ y_𝔟 : 𝓞 E ⧸ 𝔟, W₁.entireThetaHom (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem)) =
        fun z ↦ ∑ y_𝔟 : 𝓞 E ⧸ 𝔟, entireTheta (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) z :=
      funext fun z ↦ Finset.sum_apply z _ _
    rw [h_fn_sum]
    refine Differentiable.fun_sum (u := Finset.univ) fun y_𝔟 _ ↦ ?_
    rw [W₁.entireTheta_finHeisenbergOp, neg_neg]
    have h_fn : signedShift (v_𝔟 y_𝔟) (entireTheta W₁.vacElem) =
        fun z ↦ stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) *
          (Complex.exp (-(fockForm (InfinitePlace E × (Unit × Unit)) (realImage (v_𝔟 y_𝔟)) z +
            fockForm (InfinitePlace E × (Unit × Unit)) (realImage (v_𝔟 y_𝔟)) (realImage (v_𝔟 y_𝔟)) / 2)) *
            entireTheta W₁.vacElem (z + realImage (v_𝔟 y_𝔟))) :=
      funext fun z ↦ by
        rw [signedShift_apply, Pi.smul_apply, smul_eq_mul, ratShift, RealComplexForm.thetaShift_apply]
        congr 3; ring
    rw [h_fn]
    exact (((Complex.differentiable_exp.comp
      (((differentiable_fockForm_apply (realImage (v_𝔟 y_𝔟))).add (differentiable_const _)).neg)).mul
      (W₁.isThetaFunction_vacElem.1.comp (differentiable_id.add (differentiable_const _)))).const_mul _)
  refine ⟨(h_diff_F.comp ((unitProdEquiv E).differentiable.comp
    (differentiable_id.const_smul (r : ℂ)⁻¹))).const_mul a, ?_⟩
  rintro _ ⟨x_u, hx_u, rfl⟩ z
  let x_uu : Unit × Unit → E := fun _ ↦ x_u ()
  let t_l : Unit × Unit → E := (r : E)⁻¹ • x_uu
  have hx_uu_J𝔟 : x_uu ∈ idealMulLattice E (Unit × Unit) J_𝔟 := fun _ ↦ hx_u ()
  have h_fix_F𝔟 : W₁.finHeisenbergOp (finiteImage (-t_l)) F_𝔟 = F_𝔟 := by
    have h_𝔟J𝔟_eq : 𝔟 * J_𝔟 = Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)) * starIdeal 𝔟 := by
      dsimp only [J_𝔟]
      rw [← mul_assoc, mul_comm 𝔟 (starIdeal 𝔟), mul_assoc, h𝔟_mul, mul_comm]
    let sub_𝔟J := (idealMulLattice E (Unit × Unit) (𝔟 * J_𝔟)).addSubgroupOf
      (idealMulLattice E (Unit × Unit) J_𝔟)
    let φ_𝔟 : (𝓞 E ⧸ 𝔟) → (idealMulLattice E (Unit × Unit) J_𝔟) ⧸ sub_𝔟J :=
      fun y_𝔟 ↦ QuotientAddGroup.mk ⟨(r : E) • v_𝔟 y_𝔟, h_r_v𝔟_mem_J𝔟 y_𝔟⟩
    have hφ_inj : Function.Injective φ_𝔟 := by
      intro y₁ y₂ hEq
      have hdiff_mem : (r : E) • (v_𝔟 y₁ - v_𝔟 y₂) ∈
          idealMulLattice E (Unit × Unit) (𝔟 * J_𝔟) := by
        have h1 := (QuotientAddGroup.eq).1 hEq
        have h2 : -((r : E) • v_𝔟 y₁) + (r : E) • v_𝔟 y₂ ∈
            idealMulLattice E (Unit × Unit) (𝔟 * J_𝔟) := h1
        have h3 := neg_mem h2
        convert h3 using 1
        ext i; simp; ring
      have h_v_mem : v_𝔟 y₁ - v_𝔟 y₂ ∈ idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := by
        have hdiv := mem_idealMulLattice_div (a := (1 : 𝓞 E)) (b := (r : 𝓞 E)) h_r_ne_O
          (by rw [Ideal.span_singleton_one, Ideal.top_mul, h_𝔟J𝔟_eq]) hdiff_mem
        convert hdiv using 1
        ext i; simp only [map_one, one_smul, Pi.smul_apply, smul_eq_mul]
        push_cast; rw [← mul_assoc, inv_mul_cancel₀ hr_E_ne, one_mul]
      have h_v_lat : v_𝔟 y₁ - v_𝔟 y₂ ∈ idealLattice E (Unit × Unit) :=
        idealMulLattice_le_idealLattice _ h_v_mem
      have h_sg_mem : (star γ : E) • (r_𝔟 y₁ - r_𝔟 y₂) ∈
          idealMulLattice E (Unit × Unit) (Ideal.span {γ}) := by
        rw [idealMulLattice_span_singleton]
        refine ⟨v_𝔟 y₁ - v_𝔟 y₂, h_v_lat, ?_⟩
        ext i
        change (γ : E) * (v_𝔟 y₁ i - v_𝔟 y₂ i) = (star γ : E) * (r_𝔟 y₁ i - r_𝔟 y₂ i)
        simp only [v_𝔟, Pi.smul_apply, smul_eq_mul]
        field_simp [hγ_E_ne]
      have h0_red : 𝔪_γ.reduction ⟨finiteImage ((star γ : E) • (r_𝔟 y₁ - r_𝔟 y₂)) ((), ()),
          mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ = 0 := by
        obtain ⟨a_i, ha_mem, ha_eq⟩ := h_sg_mem ((), ())
        have hsub_eq : (⟨finiteImage ((star γ : E) • (r_𝔟 y₁ - r_𝔟 y₂)) ((), ()),
            mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ : Ô E) = a_i :=
          Subtype.ext ha_eq.symm
        rw [hsub_eq]; exact 𝔪_γ.reduction_eq_zero_iff.2 (h𝔪_γ.symm ▸ ha_mem)
      have h_fac_red : Ideal.Quotient.mk 𝔪_γ.ideal (star γ) * e_γ.symm (0, y₁ - y₂) = 0 := by
        have h_sub_Ô : (⟨finiteImage ((star γ : E) • (r_𝔟 y₁ - r_𝔟 y₂)) ((), ()),
              mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ : Ô E) =
            algebraMap (𝓞 E) (Ô E) (star γ) *
              (⟨finiteImage (r_𝔟 y₁) ((), ()), mem_idealLattice.1 (hr_𝔟_lat y₁) ((), ())⟩ -
                ⟨finiteImage (r_𝔟 y₂) ((), ()), mem_idealLattice.1 (hr_𝔟_lat y₂) ((), ())⟩) := by
          apply Subtype.ext
          change finiteImage ((star γ : E) • (r_𝔟 y₁ - r_𝔟 y₂)) ((), ()) =
            algebraMap E (𝔸f E) (star γ : E) * (finiteImage (r_𝔟 y₁) ((), ()) - finiteImage (r_𝔟 y₂) ((), ()))
          rw [map_smul, map_sub, Pi.smul_apply, Pi.sub_apply, Algebra.smul_def]
        rw [h_sub_Ô, map_mul, map_sub, 𝔪_γ.reduction_algebraMap, hr_𝔟_red y₁ ((), ()),
          hr_𝔟_red y₂ ((), ()), ← map_sub] at h0_red
        simpa using h0_red
      have h_unit_sg : IsUnit (Ideal.Quotient.mk 𝔪_γ.ideal (star γ)) := by
        obtain ⟨u₁, u₂, hu⟩ := hγ_cop
        refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk 𝔪_γ.ideal u₂, ?_⟩
        rw [← map_mul]
        have h1 : star γ * u₂ - 1 ∈ 𝔪_γ.ideal := by
          rw [h𝔪_γ, Ideal.mem_span_singleton]; exact ⟨-u₁, by linear_combination hu⟩
        exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h1))
      have h_sym0 : e_γ.symm (0, y₁ - y₂) = 0 := h_unit_sg.mul_right_eq_zero.1 h_fac_red
      have h_pair0 := congrArg e_γ h_sym0
      rw [RingEquiv.apply_symm_apply, map_zero] at h_pair0
      exact sub_eq_zero.1 (congrArg Prod.snd h_pair0)
    have hcard_Q : Nat.card ((idealMulLattice E (Unit × Unit) J_𝔟) ⧸ sub_𝔟J) =
        Fintype.card (𝓞 E ⧸ 𝔟) := by
      have h1 := relIndex_idealMulLattice_mul (E := E) (ι := Unit × Unit) h𝔟_ne hJ𝔟_ne
      rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at h1
      have h_abs : Fintype.card (𝓞 E ⧸ 𝔟) = 𝔟.absNorm := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      simpa [sub_𝔟J, h_abs] using h1
    have hQ_fin : Finite ((idealMulLattice E (Unit × Unit) J_𝔟) ⧸ sub_𝔟J) :=
      Nat.finite_of_card_ne_zero (hcard_Q.symm ▸ Fintype.card_ne_zero)
    let _ : Fintype ((idealMulLattice E (Unit × Unit) J_𝔟) ⧸ sub_𝔟J) := Fintype.ofFinite _
    have hφ_surj : Function.Surjective φ_𝔟 :=
      (Fintype.bijective_iff_injective_and_card φ_𝔟).2
        ⟨hφ_inj, by rw [← hcard_Q, Nat.card_eq_fintype_card]⟩ |>.2
    obtain ⟨δ_𝔟, hδ_eq⟩ := hφ_surj (QuotientAddGroup.mk ⟨x_uu, hx_uu_J𝔟⟩)
    have h_tl_sub : t_l - v_𝔟 δ_𝔟 ∈ idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := by
      have h1 := (QuotientAddGroup.eq).1 hδ_eq
      have h2 : -((r : E) • v_𝔟 δ_𝔟) + x_uu ∈ idealMulLattice E (Unit × Unit) (𝔟 * J_𝔟) := h1
      have hdiv := mem_idealMulLattice_div (a := (1 : 𝓞 E)) (b := (r : 𝓞 E)) h_r_ne_O
        (by rw [Ideal.span_singleton_one, Ideal.top_mul, h_𝔟J𝔟_eq]) h2
      convert hdiv using 1
      ext i; simp only [t_l, map_one, one_smul, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
        Pi.neg_apply, smul_eq_mul]
      push_cast; field_simp [hr_E_ne]; ring
    have h_term_fix (y_𝔟 : 𝓞 E ⧸ 𝔟) :
        W₁.finHeisenbergOp (finiteImage (-t_l))
            (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) =
          W₁.finHeisenbergOp (finiteImage (-v_𝔟 (y_𝔟 + δ_𝔟))) W₁.vacElem := by
      have h_ph1 : selfDualAddChar E
          (star traceOneAdele * star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (-t_l)) = 1 := by
        refine selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) (sum_mem fun i _ ↦ ?_))
        have h_neg_eq : star (finiteImage (-v_𝔟 y_𝔟) i) * finiteImage (-t_l) i =
            star (finiteImage ((r : E)⁻¹ • ((r : E) • v_𝔟 y_𝔟)) i) *
              finiteImage ((r : E)⁻¹ • x_uu) i := by
          have h1 : (r : E)⁻¹ • ((r : E) • v_𝔟 y_𝔟) = v_𝔟 y_𝔟 := by
            rw [smul_smul, inv_mul_cancel₀ hr_E_ne, one_smul]
          rw [h1, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, star_neg, neg_mul_neg]
        rw [Pi.star_apply, h_neg_eq]
        exact star_mul_mem_Ô_of_idealMulLattice (A := J_𝔟) (B := J_𝔟)
          (c₁ := (r : 𝓞 E)) (c₂ := (r : 𝓞 E)) h_r_ne_O h_r_ne_O
          (by rw [mul_comm, hJ𝔟_mul, star_natCast, ← sq, Nat.cast_pow])
          (h_r_v𝔟_mem_J𝔟 y_𝔟) hx_uu_J𝔟 i
      have h_add_r : r_𝔟 y_𝔟 + r_𝔟 δ_𝔟 - r_𝔟 (y_𝔟 + δ_𝔟) ∈
          idealMulLattice E (Unit × Unit) (Ideal.span {γ}) := by
        intro i
        have h0 : 𝔪_γ.reduction (⟨finiteImage (r_𝔟 y_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i⟩ +
            ⟨finiteImage (r_𝔟 δ_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat δ_𝔟) i⟩ -
            ⟨finiteImage (r_𝔟 (y_𝔟 + δ_𝔟)) i, mem_idealLattice.1 (hr_𝔟_lat (y_𝔟 + δ_𝔟)) i⟩) = 0 := by
          rw [map_sub, map_add, hr_𝔟_red y_𝔟 i, hr_𝔟_red δ_𝔟 i, hr_𝔟_red (y_𝔟 + δ_𝔟) i,
            ← map_add, Prod.mk_add_mk, zero_add]
          exact sub_self _
        exact ⟨_, h𝔪_γ ▸ 𝔪_γ.reduction_eq_zero_iff.1 h0, by simp [map_add, map_sub]⟩
      have h_add_v : v_𝔟 y_𝔟 + v_𝔟 δ_𝔟 - v_𝔟 (y_𝔟 + δ_𝔟) ∈
          idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := by
        have h_star_γ_mem : star γ ∈ starIdeal 𝔟 := by
          rw [mem_starIdeal_iff, star_star]
          have hle : Ideal.span ({γ} : Set (𝓞 E)) ≤ 𝔟 := by rw [← hγ_span]; exact Ideal.mul_le_right
          exact hle (Ideal.subset_span rfl)
        have hdiv := mem_idealMulLattice_div (B := starIdeal 𝔟) (a := star γ) (b := γ) hγ_ne
          (by
            rw [mul_comm (Ideal.span {star γ}) (Ideal.span {γ})]
            exact Ideal.mul_mono le_rfl ((Ideal.span_singleton_le_iff_mem _).2 h_star_γ_mem))
          h_add_r
        convert hdiv using 1
        ext i; simp only [v_𝔟, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          New.coe_star_ringOfIntegers]; ring
      let lam : Unit × Unit → E := (t_l + v_𝔟 y_𝔟) - v_𝔟 (y_𝔟 + δ_𝔟)
      have hlam_mem : lam ∈ idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := by
        have h_eq : lam = (t_l - v_𝔟 δ_𝔟) + (v_𝔟 y_𝔟 + v_𝔟 δ_𝔟 - v_𝔟 (y_𝔟 + δ_𝔟)) := by
          ext i; simp only [lam, Pi.add_apply, Pi.sub_apply]; ring
        rw [h_eq]; exact add_mem h_tl_sub h_add_v
      have hlam_std : finiteImage (-lam) ∈ stdLattice E (Unit × Unit) :=
        mem_idealLattice.1 (neg_mem (idealMulLattice_le_idealLattice _ hlam_mem))
      have h_ph2 : selfDualAddChar E
          (star traceOneAdele * star (finiteImage (-lam)) ⬝ᵥ finiteImage (-v_𝔟 (y_𝔟 + δ_𝔟))) = 1 := by
        refine selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) (sum_mem fun i _ ↦ ?_))
        have h_neg_eq : star (finiteImage (-lam) i) * finiteImage (-v_𝔟 (y_𝔟 + δ_𝔟)) i =
            star (finiteImage (((1 : 𝓞 E) : E)⁻¹ • lam) i) *
              finiteImage ((r : E)⁻¹ • ((r : E) • v_𝔟 (y_𝔟 + δ_𝔟))) i := by
          have h1 : (r : E)⁻¹ • ((r : E) • v_𝔟 (y_𝔟 + δ_𝔟)) = v_𝔟 (y_𝔟 + δ_𝔟) := by
            rw [smul_smul, inv_mul_cancel₀ hr_E_ne, one_smul]
          rw [h1, map_neg, map_neg, Pi.neg_apply, Pi.neg_apply, star_neg, neg_mul_neg]; simp
        rw [Pi.star_apply, h_neg_eq]
        exact star_mul_mem_Ô_of_idealMulLattice (A := starIdeal 𝔟) (B := J_𝔟)
          (c₁ := (1 : 𝓞 E)) (c₂ := (r : 𝓞 E)) one_ne_zero h_r_ne_O
          (by rw [starIdeal_starIdeal, h_𝔟J𝔟_eq, star_one, one_mul]; exact Ideal.mul_le_left)
          hlam_mem (h_r_v𝔟_mem_J𝔟 (y_𝔟 + δ_𝔟)) i
      have h_sum_eq : finiteImage (-t_l) + finiteImage (-v_𝔟 y_𝔟) =
          finiteImage (-v_𝔟 (y_𝔟 + δ_𝔟)) + finiteImage (-lam) := by
        rw [← map_add, ← map_add]; congr 1; ext i
        simp only [lam, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
      have h1 := W₁.finHeisenbergOp_finHeisenbergOp (finiteImage (-t_l)) (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem
      have h2 := W₁.finHeisenbergOp_finHeisenbergOp (finiteImage (-v_𝔟 (y_𝔟 + δ_𝔟))) (finiteImage (-lam)) W₁.vacElem
      rw [h_ph1, one_smul] at h1
      rw [finHeisenbergOp_vacElem hlam_std, h_ph2, one_smul] at h2
      rw [h1, h_sum_eq, ← h2]
    dsimp only [F_𝔟]
    rw [map_sum]
    simp_rw [h_term_fix]
    exact Fintype.sum_equiv (Equiv.addRight δ_𝔟) _ _ fun _ ↦ rfl
  have h_et_fix := congrArg entireTheta h_fix_F𝔟
  rw [W₁.entireTheta_finHeisenbergOp, neg_neg, signedShift_apply] at h_et_fix
  have h_ev := congrFun h_et_fix (unitProdEquiv E ((r : ℂ)⁻¹ • z))
  have h_t_real : realImage t_l = unitProdEquiv E ((r : ℂ)⁻¹ • realImage x_u) := by
    ext ⟨τ, u₁, u₂⟩; cases u₁; cases u₂
    simp only [t_l, x_uu, unitProdEquiv, ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, realImage_apply, map_mul,
      map_inv₀, map_natCast, mul_div_assoc]
  have h_semi_eq : stdLattice.semichar (finiteImage t_l) = (χ_𝔟 (realImage x_u))⁻¹ := by
    have h1 := cmScaledFockMultiplier_sq_smul (E := E) hr_pr.ne_zero ((r : ℂ)⁻¹ • realImage x_u)
    have h2 : (r : ℂ) • ((r : ℂ)⁻¹ • realImage x_u) = realImage x_u := by
      rw [smul_smul, mul_inv_cancel₀ hr_c_ne, one_smul]
    rw [h2] at h1
    have h3 : (r : ℂ)⁻¹ • realImage x_u = realImage (fun _ : Unit ↦ t_l ((), ())) := by
      ext ⟨τ, u⟩; cases u
      simp only [t_l, x_uu, Pi.smul_apply, smul_eq_mul, realImage_apply, map_mul, map_inv₀,
        map_natCast, mul_div_assoc]
    rw [h3] at h1
    rw [← semichar_finiteImage_unitProd t_l]
    dsimp only [χ_𝔟]
    rw [h1]
    have h4 := canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit)
      (fun _ : Unit ↦ t_l ((), ()))
    change _ = ((ThetaTori.canonicalMultiplier (fockForm _) (cmActionFock E Unit (traceOneStarInt E))
      (realImage (fun _ : Unit ↦ t_l ((), ()))))⁻¹)
    rw [h4, inv_inv]
  have h_sh : (fockForm (InfinitePlace E × (Unit × Unit))).thetaShift (realImage t_l) (entireTheta F_𝔟)
      (unitProdEquiv E ((r : ℂ)⁻¹ • z)) =
      (B_𝔟.thetaShift (realImage x_u) (fun w ↦ entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • w)))) z := by
    rw [h_t_real, ← thetaShift_unitProdEquiv, ← thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero]
    have h2 : (r : ℂ) • ((r : ℂ)⁻¹ • realImage x_u) = realImage x_u := by
      rw [smul_smul, mul_inv_cancel₀ hr_c_ne, one_smul]
    rw [h2]
  change stdLattice.semichar (finiteImage t_l) *
      (fockForm (InfinitePlace E × (Unit × Unit))).thetaShift (realImage t_l) (entireTheta F_𝔟)
        (unitProdEquiv E ((r : ℂ)⁻¹ • z)) =
    entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • z)) at h_ev
  rw [h_semi_eq, h_sh] at h_ev
  have h_ev_a := congrArg (a * ·) h_ev
  simp only [RealComplexForm.thetaShift_apply] at h_ev_a
  have h_chi_ne : χ_𝔟 (realImage x_u) ≠ 0 := by
    dsimp only [χ_𝔟, cmScaledFockMultiplier, ThetaTori.canonicalMultiplier]
    exact Complex.exp_ne_zero _
  set w_ex : ℂ := B_𝔟 (realImage x_u) z + B_𝔟 (realImage x_u) (realImage x_u) / 2
  have h_neg_w : -(B_𝔟 (realImage x_u) (realImage x_u) / 2) + -B_𝔟 (realImage x_u) z = -w_ex := by
    dsimp only [w_ex]; ring
  rw [h_neg_w] at h_ev_a
  have h_exp : Complex.exp w_ex * Complex.exp (-w_ex) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h_mul := congrArg ((χ_𝔟 (realImage x_u) * Complex.exp w_ex) * ·) h_ev_a
  have h_lhs : χ_𝔟 (realImage x_u) * Complex.exp w_ex *
      (a * ((χ_𝔟 (realImage x_u))⁻¹ * (Complex.exp (-w_ex) *
        entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • (z + realImage x_u)))))) =
      a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • (z + realImage x_u))) := by
    calc _ = (χ_𝔟 (realImage x_u) * (χ_𝔟 (realImage x_u))⁻¹) *
          (Complex.exp w_ex * Complex.exp (-w_ex)) *
          (a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • (z + realImage x_u)))) := by ring
      _ = _ := by rw [mul_inv_cancel₀ h_chi_ne, h_exp, one_mul, one_mul]
  rw [h_lhs] at h_mul
  exact h_mul



open Classical in
private lemma mixedRow_G_b_thetaNorm_eq_one {E : Type} [Field E] [CMType E] [WeilData E]
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    (a : ℂ)
    (h_vac_norm :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      ThetaTori.LatticeForm.thetaNorm (L := realLattice E Unit) (fockForm (InfinitePlace E × Unit))
        (padicPlaceValuation p)
        (fun z ↦ a * entireTheta W₁.vacElem (unitProdEquiv E z)) = 1)
    (I_A I_q 𝔟 𝔟_compl : Ideal (𝓞 E)) {r : ℕ} (hr_pr : r.Prime) (hrp : r ≠ p)
    (h𝔟_ne : 𝔟 ≠ ⊥) (hr_abs : 𝔟.absNorm = r)
    (h𝔟_mul : 𝔟 * 𝔟_compl = Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)))
    (hJ𝔟_mul : (starIdeal 𝔟 * 𝔟_compl) * starIdeal (starIdeal 𝔟 * 𝔟_compl) =
      Ideal.span ({((r ^ 2 : ℕ) : 𝓞 E)} : Set (𝓞 E)))
    {γ : 𝓞 E} (hγ_ne : γ ≠ 0) (hγ_cop : IsCoprime γ (star γ))
    (𝔪_γ : Modulus E) (h𝔪_γ : 𝔪_γ.ideal = Ideal.span ({γ} : Set (𝓞 E)))
    [Fintype (𝓞 E ⧸ 𝔟)]
    (e_γ : 𝔪_γ.ResidueRing ≃+* (𝓞 E ⧸ (I_A * I_q)) × (𝓞 E ⧸ 𝔟))
    (r_𝔟 : (𝓞 E ⧸ 𝔟) → (Unit × Unit → E))
    (hr_𝔟_lat : ∀ y, r_𝔟 y ∈ idealLattice E (Unit × Unit))
    (hr_𝔟_red : ∀ y i, 𝔪_γ.reduction ⟨finiteImage (r_𝔟 y) i, mem_idealLattice.1 (hr_𝔟_lat y) i⟩ =
      e_γ.symm (0, y))
    (h_r_v𝔟_mem_J𝔟 : ∀ y,
      (r : E) • ((star γ : E) • ((γ : E)⁻¹ • r_𝔟 y)) ∈
        idealMulLattice E (Unit × Unit) (starIdeal 𝔟 * 𝔟_compl))
    (hG_𝔟_mem :
      let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
      let J_𝔟 : Ideal (𝓞 E) := starIdeal 𝔟 * 𝔟_compl
      let L_𝔟_int : Submodule ℤ (InfinitePlace E × Unit → ℂ) := cmRealIdealLattice E J_𝔟
      let B_𝔟 : ThetaTori.LatticeForm L_𝔟_int := cmScaledFockForm E (r ^ 2) L_𝔟_int
      let χ_𝔟 : (InfinitePlace E × Unit → ℂ) → ℂ := cmScaledFockMultiplier E (r ^ 2)
      let v_𝔟 (y : 𝓞 E ⧸ 𝔟) : Unit × Unit → E := (star γ : E) • ((γ : E)⁻¹ • r_𝔟 y)
      let F_𝔟 : 𝒮 W₁ := ∑ y : 𝓞 E ⧸ 𝔟, W₁.finHeisenbergOp (finiteImage (-v_𝔟 y)) W₁.vacElem
      (fun z ↦ a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • z))) ∈ B_𝔟.thetaSpace χ_𝔟) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    let J_𝔟 : Ideal (𝓞 E) := starIdeal 𝔟 * 𝔟_compl
    let L_𝔟_int : Submodule ℤ (InfinitePlace E × Unit → ℂ) := cmRealIdealLattice E J_𝔟
    let B_𝔟 : ThetaTori.LatticeForm L_𝔟_int := cmScaledFockForm E (r ^ 2) L_𝔟_int
    let v_𝔟 (y : 𝓞 E ⧸ 𝔟) : Unit × Unit → E := (star γ : E) • ((γ : E)⁻¹ • r_𝔟 y)
    let F_𝔟 : 𝒮 W₁ := ∑ y : 𝓞 E ⧸ 𝔟, W₁.finHeisenbergOp (finiteImage (-v_𝔟 y)) W₁.vacElem
    B_𝔟.thetaNorm (padicPlaceValuation p)
      (fun z ↦ a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • z))) = 1 := by
  intro W₁ J_𝔟 L_𝔟_int B_𝔟 v_𝔟 F_𝔟
  let G_vac : (InfinitePlace E × Unit → ℂ) → ℂ := fun z ↦ a * entireTheta W₁.vacElem (unitProdEquiv E z)
  let G_𝔟 : (InfinitePlace E × Unit → ℂ) → ℂ :=
    fun z ↦ a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • z))
  have hγ_E_ne : (γ : E) ≠ 0 := fun h0 ↦ hγ_ne (RingOfIntegers.coe_injective (by simpa using h0))
  have hr_E_ne : (r : E) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have h_r_ne_O : (r : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have h_r2_pos : 0 < r ^ 2 := pow_pos hr_pr.pos 2
  have h_r2_mem_J𝔟 : ((r ^ 2 : ℕ) : 𝓞 E) ∈ J_𝔟 :=
    (Ideal.mul_le_left (I := J_𝔟) (J := starIdeal J_𝔟)) (hJ𝔟_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_𝔟_int := isFullRankLattice_cmRealIdealLattice h_r2_pos.ne' h_r2_mem_J𝔟
  have h_herm_𝔟 := isHermitianAction_cmScaledFockForm (E := E) h_r2_pos hJ𝔟_mul
  have h_herm_std := isHermitianAction_realLattice E Unit
  have h_semi_val (u : Unit × Unit → 𝔸f E) : padicPlaceValuation p (stdLattice.semichar u) = 1 := by
    obtain ⟨m, hm, hpow⟩ := (stdLattice.isOfFinOrder_semichar u).exists_pow_eq_one
    exact ThetaTori.valuation_eq_one_of_pow_eq_one hm.ne' hpow
  have h_G𝔟_sum (z : InfinitePlace E × Unit → ℂ) :
      G_𝔟 z = ∑ y_𝔟 : 𝓞 E ⧸ 𝔟,
        stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) *
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
            (fun w ↦ G_vac ((r : ℂ)⁻¹ • w)) z := by
    dsimp only [G_𝔟, F_𝔟]
    rw [← W₁.entireThetaHom_apply, map_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y_𝔟 _ ↦ ?_
    rw [W₁.entireThetaHom_apply, W₁.entireTheta_finHeisenbergOp, neg_neg, signedShift_apply,
      Pi.smul_apply, smul_eq_mul, ratShift]
    rw [thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero, ← realImage_unitProdEquiv (v_𝔟 y_𝔟),
      ← thetaShift_unitProdEquiv]
    change a * (stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) *
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
          (fun w ↦ entireTheta W₁.vacElem (unitProdEquiv E w)) ((r : ℂ)⁻¹ • z)) =
      stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) *
        (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ()))) G_vac
          ((r : ℂ)⁻¹ • z)
    simp only [G_vac, RealComplexForm.thetaShift_apply]; ring
  let B_std : ThetaTori.LatticeForm (realLattice E Unit) := fockForm (InfinitePlace E × Unit)
  have hGvac_mem : G_vac ∈ B_std.thetaSpace h_herm_std.multiplier := by
    refine ⟨(W₁.isThetaFunction_vacElem.1.comp (unitProdEquiv E).differentiable).const_mul a, ?_⟩
    rintro _ ⟨γ₀, hγ₀, rfl⟩ z
    let γ_uu : Unit × Unit → E := fun _ ↦ γ₀ ()
    have hγ_uu : γ_uu ∈ idealLattice E (Unit × Unit) := fun _ ↦ hγ₀ ()
    have h_ev := congrFun (W₁.isThetaFunction_vacElem.2 γ_uu hγ_uu) (unitProdEquiv E z)
    rw [signedShift_apply, Pi.smul_apply, smul_eq_mul, ratShift, ← realImage_unitProdEquiv γ_uu,
      ← thetaShift_unitProdEquiv] at h_ev
    have h_semi : stdLattice.semichar (finiteImage γ_uu) = (h_herm_std.multiplier (realImage γ₀))⁻¹ := by
      rw [← semichar_finiteImage_unitProd γ_uu,
        show (fun _ : Unit ↦ γ_uu ((), ())) = γ₀ from funext fun _ ↦ rfl]
      change stdLattice.semichar (finiteImage γ₀) =
        (ThetaTori.canonicalMultiplier (fockForm (InfinitePlace E × Unit))
          (cmActionFock E Unit (traceOneStarInt E)) (realImage γ₀))⁻¹
      rw [canonicalMultiplier_realImage (cmActionFock_traceOneStarInt E Unit) γ₀, inv_inv]
    dsimp only [G_vac]
    have h_ev_a := congrArg (a * ·) h_ev
    simp only [RealComplexForm.thetaShift_apply,
      show (fun _ : Unit ↦ γ_uu ((), ())) = γ₀ from funext fun _ ↦ rfl] at h_ev_a
    rw [h_semi] at h_ev_a
    have h_chi_ne : h_herm_std.multiplier (realImage γ₀) ≠ 0 := by
      rw [ThetaTori.IsHermitianAction.multiplier, ThetaTori.canonicalMultiplier]
      exact Complex.exp_ne_zero _
    set w_ex : ℂ := B_std (realImage γ₀) z + B_std (realImage γ₀) (realImage γ₀) / 2
    have h_neg_w : -(B_std (realImage γ₀) (realImage γ₀) / 2) + -B_std (realImage γ₀) z = -w_ex := by
      dsimp only [w_ex]; ring
    rw [show -(fockForm (InfinitePlace E × Unit) (realImage γ₀) (realImage γ₀) / 2) +
        -fockForm (InfinitePlace E × Unit) (realImage γ₀) z = -w_ex from h_neg_w] at h_ev_a
    have h_exp : Complex.exp w_ex * Complex.exp (-w_ex) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h_mul := congrArg ((h_herm_std.multiplier (realImage γ₀) * Complex.exp w_ex) * ·) h_ev_a
    have h_lhs : h_herm_std.multiplier (realImage γ₀) * Complex.exp w_ex *
        (a * ((h_herm_std.multiplier (realImage γ₀))⁻¹ *
          (Complex.exp (-w_ex) * entireTheta W₁.vacElem (unitProdEquiv E (z + realImage γ₀))))) =
        a * entireTheta W₁.vacElem (unitProdEquiv E (z + realImage γ₀)) := by
      calc _ = (h_herm_std.multiplier (realImage γ₀) * (h_herm_std.multiplier (realImage γ₀))⁻¹) *
            (Complex.exp w_ex * Complex.exp (-w_ex)) *
            (a * entireTheta W₁.vacElem (unitProdEquiv E (z + realImage γ₀))) := by ring
        _ = _ := by rw [mul_inv_cancel₀ h_chi_ne, h_exp, one_mul, one_mul]
    rw [h_lhs] at h_mul; exact h_mul
  have hG𝔟_norm_le : B_𝔟.thetaNorm (padicPlaceValuation p) G_𝔟 ≤ 1 := by
    refine ciSup_le fun t ↦ ?_
    change padicPlaceValuation p (B_𝔟.thetaShift t.1 G_𝔟 0) ≤ 1
    have hG_fn : G_𝔟 = ∑ y_𝔟 : 𝓞 E ⧸ 𝔟,
        stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) •
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
            (fun w ↦ G_vac ((r : ℂ)⁻¹ • w)) := funext fun z ↦ by
      rw [Finset.sum_apply]; exact h_G𝔟_sum z
    rw [hG_fn, map_sum, Finset.sum_apply]
    refine (padicPlaceValuation p).map_sum_le fun y_𝔟 _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, h_semi_val, one_mul]
    have ht_eq : t.1 = (r : ℂ) • ((r : ℂ)⁻¹ • t.1) := by
      rw [smul_smul, mul_inv_cancel₀ hr_c_ne, one_smul]
    have ht_tor : (r : ℂ)⁻¹ • t.1 ∈ ThetaTori.torsionPoints (realLattice E Unit) := by
      obtain ⟨m, hm, hmt⟩ := t.2
      refine ⟨m * r, mul_ne_zero hm hr_pr.ne_zero, ?_⟩
      have h1 : (m * r) • ((r : ℂ)⁻¹ • t.1) = m • t.1 := by
        rw [mul_smul, show r • ((r : ℂ)⁻¹ • t.1) = (r : ℂ) • ((r : ℂ)⁻¹ • t.1) from by
          ext i; simp [nsmul_eq_mul], ← ht_eq]
      rw [h1]; exact cmRealIdealLattice_le_realLattice J_𝔟 hmt
    have hv_tor : realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())) ∈
        ThetaTori.torsionPoints (realLattice E Unit) := by
      refine ⟨r, hr_pr.ne_zero, ?_⟩
      have h1 : r • realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())) =
          realImage (fun _ : Unit ↦ ((r : E) • v_𝔟 y_𝔟) ((), ())) := by
        ext ⟨τ, u⟩; cases u
        simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, realImage_apply, map_mul,
          map_natCast, mul_div_assoc]
      rw [h1]
      exact cmRealIdealLattice_le_realLattice J_𝔟 ⟨fun _ ↦ ((r : E) • v_𝔟 y_𝔟) ((), ()),
        fun _ ↦ h_r_v𝔟_mem_J𝔟 y_𝔟 ((), ()), rfl⟩
    have h_sh_eq : B_𝔟.thetaShift t.1
        (B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
          (fun w ↦ G_vac ((r : ℂ)⁻¹ • w))) 0 =
        (fockForm (InfinitePlace E × Unit)).thetaShift ((r : ℂ)⁻¹ • t.1)
          ((fockForm (InfinitePlace E × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ()))) G_vac) 0 := by
      have h_inner : B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
            (fun w ↦ G_vac ((r : ℂ)⁻¹ • w)) =
          fun w ↦ (fockForm (InfinitePlace E × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())))
            G_vac ((r : ℂ)⁻¹ • w) :=
        funext fun w ↦ thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero L_𝔟_int _ G_vac w
      rw [h_inner]; conv_lhs => rw [ht_eq]
      rw [thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero L_𝔟_int, smul_zero]
    rw [h_sh_eq]
    have h_val_sh : padicPlaceValuation p
        ((fockForm (InfinitePlace E × Unit)).thetaShift ((r : ℂ)⁻¹ • t.1)
          ((fockForm (InfinitePlace E × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ()))) G_vac) 0) =
        B_std.sizeAt (padicPlaceValuation p) G_vac (⟨(r : ℂ)⁻¹ • t.1, ht_tor⟩ +
            ⟨realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())), hv_tor⟩) := by
      simpa [ThetaTori.LatticeForm.sizeAt] using h_herm_std.isAppellHumbert.sizeAt_thetaShift
        (v := padicPlaceValuation p) (f := G_vac)
        ⟨realImage (fun _ : Unit ↦ v_𝔟 y_𝔟 ((), ())), hv_tor⟩ ⟨(r : ℂ)⁻¹ • t.1, ht_tor⟩
    rw [h_val_sh, ← h_vac_norm]
    exact ThetaTori.le_iSup_of_mem_sizes
      (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace h_herm_std.isAmpleType hGvac_mem) _
  have hstar𝔟_ne : starIdeal 𝔟 ≠ ⊥ := fun h0 ↦ h𝔟_ne (by
    have := congrArg starIdeal h0; rwa [starIdeal_starIdeal, starIdeal, Ideal.map_bot] at this)
  have : Finite (𝓞 E ⧸ starIdeal 𝔟) := Ideal.finiteQuotientOfFreeOfNeBot _ hstar𝔟_ne
  let : Fintype (𝓞 E ⧸ starIdeal 𝔟) := Fintype.ofFinite _
  obtain ⟨ρ_st, hρ_alg, hρ_ker, t_st, ⟨ht_mem, -, ht_ker⟩, -, -⟩ :=
    exists_reduction_and_idele_generator hstar𝔟_ne
  have h_lift_star𝔟 (x : 𝓞 E ⧸ starIdeal 𝔟) :
      ∃ (u : Unit × Unit → E) (hu : u ∈ idealLattice E (Unit × Unit)),
        ∀ i : Unit × Unit, ρ_st ⟨finiteImage u i, mem_idealLattice.1 hu i⟩ = x := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x
    let xO : Ô E := algebraMap (𝓞 E) (Ô E) a
    let U : Set (Unit × Unit → 𝔸f E) :=
      {z | (fun i ↦ t_st⁻¹.val * (z i - (xO : 𝔸f E))) ∈ stdLattice E (Unit × Unit)}
    have hU_open : IsOpen U :=
      isOpen_stdLattice.preimage (continuous_pi fun i ↦
        continuous_const.mul ((continuous_apply i).sub continuous_const))
    have hU_ne : U.Nonempty := ⟨fun _ ↦ (xO : 𝔸f E), fun _ ↦ by simp⟩
    obtain ⟨_, hγU, γ₀, rfl⟩ := denseRange_finiteImage.inter_open_nonempty U hU_open hU_ne
    have hγ₀_lat : γ₀ ∈ idealLattice E (Unit × Unit) := by
      rw [mem_idealLattice]; intro i
      have hdiff : finiteImage γ₀ i - (xO : 𝔸f E) ∈ Ô E := by
        have h1 : finiteImage γ₀ i - (xO : 𝔸f E) =
            t_st.val * (t_st⁻¹.val * (finiteImage γ₀ i - (xO : 𝔸f E))) := by
          rw [← mul_assoc, Units.mul_inv, one_mul]
        rw [h1]; exact mul_mem ht_mem (hγU i)
      have h2 : finiteImage γ₀ i = (finiteImage γ₀ i - (xO : 𝔸f E)) + (xO : 𝔸f E) := by abel
      rw [h2]; exact add_mem hdiff xO.2
    refine ⟨γ₀, hγ₀_lat, fun i ↦ ?_⟩
    have h0 : ρ_st (⟨finiteImage γ₀ i, mem_idealLattice.1 hγ₀_lat i⟩ - xO) = 0 :=
      (ht_ker _).2 (hγU i)
    rw [map_sub, sub_eq_zero] at h0
    rw [h0, hρ_alg, ha]
  choose u_lift hu_lift_lat hu_lift_red using h_lift_star𝔟
  have h_dual_sum : ∑ x : 𝓞 E ⧸ starIdeal 𝔟,
      W₁.finHeisenbergOp (finiteImage (u_lift x)) F_𝔟 = (r : ℂ) • W₁.vacElem := by
    have h_comm_term (x : 𝓞 E ⧸ starIdeal 𝔟) (y_𝔟 : 𝓞 E ⧸ 𝔟) :
        W₁.finHeisenbergOp (finiteImage (u_lift x))
            (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) =
          selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (u_lift x)) •
            W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem := by
      rw [W₁.finHeisenbergOp_comm, finHeisenbergOp_vacElem (mem_idealLattice.1 (hu_lift_lat x))]
    dsimp only [F_𝔟]
    simp_rw [map_sum, h_comm_term]
    rw [Finset.sum_comm]
    have h_card_star𝔟 : Fintype.card (𝓞 E ⧸ starIdeal 𝔟) = r := by
      have h1 : Fintype.card (𝓞 E ⧸ starIdeal 𝔟) = (starIdeal 𝔟).absNorm := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      rw [h1, absNorm_starIdeal, hr_abs]
    have h_inner (y_𝔟 : 𝓞 E ⧸ 𝔟) :
        ∑ x : 𝓞 E ⧸ starIdeal 𝔟,
          selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (u_lift x)) =
          if y_𝔟 = 0 then (r : ℂ) else 0 := by
      have h_sd_mem (u : Unit × Unit → E) (hu : u ∈ idealMulLattice E (Unit × Unit) (starIdeal 𝔟)) :
          selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage u) = 1 := by
        refine selfDualAddChar_eq_one_of_mem (sum_mem fun i _ ↦ ?_)
        have h_neg_eq : star (finiteImage (-v_𝔟 y_𝔟) i) * finiteImage u i =
            -(star (finiteImage ((r : E)⁻¹ • ((r : E) • v_𝔟 y_𝔟)) i) *
              finiteImage (((1 : 𝓞 E) : E)⁻¹ • u) i) := by
          have h1 : (r : E)⁻¹ • ((r : E) • v_𝔟 y_𝔟) = v_𝔟 y_𝔟 := by
            rw [smul_smul, inv_mul_cancel₀ hr_E_ne, one_smul]
          rw [h1, map_neg, Pi.neg_apply, star_neg, neg_mul]; simp
        rw [Pi.star_apply, h_neg_eq]
        exact neg_mem (star_mul_mem_Ô_of_idealMulLattice (A := J_𝔟) (B := starIdeal 𝔟)
          (c₁ := (r : 𝓞 E)) (c₂ := (1 : 𝓞 E)) h_r_ne_O one_ne_zero
          (by
            have h_st_mul : starIdeal 𝔟 * starIdeal 𝔟_compl =
                Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)) := by
              rw [show starIdeal 𝔟 * starIdeal 𝔟_compl = starIdeal (𝔟 * 𝔟_compl) from
                (Ideal.map_mul _ 𝔟 𝔟_compl).symm, h𝔟_mul, starIdeal, Ideal.map_span, Set.image_singleton]
              simp
            have h_eq : starIdeal J_𝔟 * starIdeal 𝔟 =
                Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)) * 𝔟 := by
              dsimp only [J_𝔟]
              rw [show starIdeal (starIdeal 𝔟 * 𝔟_compl) = starIdeal (starIdeal 𝔟) * starIdeal 𝔟_compl from
                Ideal.map_mul _ _ _, starIdeal_starIdeal]
              calc 𝔟 * starIdeal 𝔟_compl * starIdeal 𝔟
                  = (starIdeal 𝔟 * starIdeal 𝔟_compl) * 𝔟 := by ring
                _ = _ := by rw [h_st_mul]
            rw [h_eq, star_natCast, mul_one]; exact Ideal.mul_le_left)
          (h_r_v𝔟_mem_J𝔟 y_𝔟) hu i)
      let ψ_y : AddChar (𝓞 E ⧸ starIdeal 𝔟) ℂ :=
        { toFun := fun x ↦ selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (u_lift x))
          map_zero_eq_one' := h_sd_mem (u_lift 0) fun i ↦
            ⟨⟨finiteImage (u_lift 0) i, mem_idealLattice.1 (hu_lift_lat 0) i⟩,
              hρ_ker.1 (hu_lift_red 0 i), rfl⟩
          map_add_eq_mul' := fun x₁ x₂ ↦ by
            have hdiff : u_lift (x₁ + x₂) - (u_lift x₁ + u_lift x₂) ∈
                idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := fun i ↦ by
              have h0 : ρ_st (⟨finiteImage (u_lift (x₁ + x₂)) i, mem_idealLattice.1 (hu_lift_lat (x₁ + x₂)) i⟩ -
                  (⟨finiteImage (u_lift x₁) i, mem_idealLattice.1 (hu_lift_lat x₁) i⟩ +
                    ⟨finiteImage (u_lift x₂) i, mem_idealLattice.1 (hu_lift_lat x₂) i⟩)) = 0 := by
                rw [map_sub, map_add, hu_lift_red (x₁ + x₂) i, hu_lift_red x₁ i, hu_lift_red x₂ i, sub_self]
              exact ⟨_, hρ_ker.1 h0, by simp [map_sub, map_add]⟩
            have h_fn : u_lift (x₁ + x₂) = u_lift x₁ + u_lift x₂ + (u_lift (x₁ + x₂) - (u_lift x₁ + u_lift x₂)) := by
              abel
            rw [h_fn, map_add, map_add, dotProduct_add, dotProduct_add,
              AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, h_sd_mem _ hdiff, mul_one] }
      change ∑ x : 𝓞 E ⧸ starIdeal 𝔟, ψ_y x = if y_𝔟 = 0 then (r : ℂ) else 0
      by_cases hy0 : y_𝔟 = 0
      · subst hy0
        simp only [↓reduceIte]
        have h_all1 (x : 𝓞 E ⧸ starIdeal 𝔟) : ψ_y x = 1 := by
          have hr0 : r_𝔟 0 ∈ idealMulLattice E (Unit × Unit) (Ideal.span {γ}) := by
            intro i
            have h0 := hr_𝔟_red 0 i
            rw [show e_γ.symm (0, 0) = 0 from map_zero e_γ.symm] at h0
            exact ⟨⟨finiteImage (r_𝔟 0) i, mem_idealLattice.1 (hr_𝔟_lat 0) i⟩,
              h𝔪_γ ▸ 𝔪_γ.reduction_eq_zero_iff.1 h0, rfl⟩
          have hdiv := mem_idealMulLattice_div (B := ⊤) (a := star γ) (b := γ) hγ_ne
            (by rw [mul_comm (Ideal.span {star γ})]; exact Ideal.mul_mono le_rfl le_top) hr0
          have hv0 : v_𝔟 0 ∈ idealLattice E (Unit × Unit) :=
            idealMulLattice_le_idealLattice ⊤ (by
              convert hdiv using 1
              ext i; simp only [v_𝔟, Pi.smul_apply, smul_eq_mul, New.coe_star_ringOfIntegers]; ring)
          exact selfDualAddChar_eq_one_of_mem (sum_mem fun i _ ↦
            mul_mem (star_mem_Ô (mem_idealLattice.1 (neg_mem hv0) i))
              (mem_idealLattice.1 (hu_lift_lat x) i))
        simp [h_all1, h_card_star𝔟]
      · simp only [hy0, ↓reduceIte]
        have h_ne1 : ∃ x₀ : 𝓞 E ⧸ starIdeal 𝔟, ψ_y x₀ ≠ 1 := by
          by_contra hall; push Not at hall
          have h_all_std : ∀ z ∈ stdLattice E (Unit × Unit),
              selfDualAddChar E (star z ⬝ᵥ finiteImage (-v_𝔟 y_𝔟)) = 1 := by
            have h_closed : IsClosed {z : Unit × Unit → 𝔸f E |
                z ∈ stdLattice E (Unit × Unit) →
                  selfDualAddChar E (star z ⬝ᵥ finiteImage (-v_𝔟 y_𝔟)) = 1} :=
              isClosed_imp isOpen_stdLattice (isClosed_eq (by fun_prop) continuous_const)
            refine fun z hz ↦ denseRange_finiteImage.induction_on z h_closed ?_ hz
            intro γ₀ hγ₀_std
            have hγ₀_lat : γ₀ ∈ idealLattice E (Unit × Unit) := mem_idealLattice.2 hγ₀_std
            let x := ρ_st ⟨finiteImage γ₀ ((), ()), mem_idealLattice.1 hγ₀_lat ((), ())⟩
            have hdiff : γ₀ - u_lift x ∈ idealMulLattice E (Unit × Unit) (starIdeal 𝔟) := fun ⟨u₁, u₂⟩ ↦ by
              cases u₁; cases u₂
              have h0 : ρ_st (⟨finiteImage γ₀ ((), ()), mem_idealLattice.1 hγ₀_lat ((), ())⟩ -
                  ⟨finiteImage (u_lift x) ((), ()), mem_idealLattice.1 (hu_lift_lat x) ((), ())⟩) = 0 := by
                rw [map_sub, hu_lift_red x ((), ()), sub_self]
              exact ⟨_, hρ_ker.1 h0, by simp [map_sub]⟩
            have h_eq1 : selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage γ₀) = 1 := by
              have h_fn : γ₀ = u_lift x + (γ₀ - u_lift x) := by abel
              rw [h_fn, map_add, dotProduct_add, AddChar.map_add_eq_mul]
              change ψ_y x * selfDualAddChar E (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (γ₀ - u_lift x)) = 1
              rw [hall x, h_sd_mem _ hdiff, one_mul]
            have h_st : selfDualAddChar E (star (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage γ₀)) = 1 := by
              rw [selfDualAddChar_star, AddChar.map_neg_eq_inv, h_eq1, inv_one]
            have h_dp : star (star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage γ₀) =
                star (finiteImage γ₀) ⬝ᵥ finiteImage (-v_𝔟 y_𝔟) := by
              simp [dotProduct, star_mul', mul_comm]
            rwa [h_dp] at h_st
          have hv_lat : v_𝔟 y_𝔟 ∈ idealLattice E (Unit × Unit) := by
            simpa using neg_mem (mem_idealLattice.2 (mem_stdLattice_iff_selfDualAddChar.2 h_all_std))
          have h_sg_mem : (star γ : E) • r_𝔟 y_𝔟 ∈ idealMulLattice E (Unit × Unit) (Ideal.span {γ}) := by
            rw [idealMulLattice_span_singleton]
            refine ⟨v_𝔟 y_𝔟, hv_lat, ?_⟩
            ext i
            change (γ : E) * v_𝔟 y_𝔟 i = (star γ : E) * r_𝔟 y_𝔟 i
            simp only [v_𝔟, Pi.smul_apply, smul_eq_mul]; field_simp [hγ_E_ne]
          have h0_red : 𝔪_γ.reduction ⟨finiteImage ((star γ : E) • r_𝔟 y_𝔟) ((), ()),
              mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ = 0 := by
            obtain ⟨a_i, ha_mem, ha_eq⟩ := h_sg_mem ((), ())
            have hsub_eq : (⟨finiteImage ((star γ : E) • r_𝔟 y_𝔟) ((), ()),
                mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ : Ô E) = a_i :=
              Subtype.ext ha_eq.symm
            rw [hsub_eq]; exact 𝔪_γ.reduction_eq_zero_iff.2 (h𝔪_γ.symm ▸ ha_mem)
          have h_sub_Ô : (⟨finiteImage ((star γ : E) • r_𝔟 y_𝔟) ((), ()),
                mem_idealLattice.1 (idealMulLattice_le_idealLattice _ h_sg_mem) ((), ())⟩ : Ô E) =
              algebraMap (𝓞 E) (Ô E) (star γ) *
                ⟨finiteImage (r_𝔟 y_𝔟) ((), ()), mem_idealLattice.1 (hr_𝔟_lat y_𝔟) ((), ())⟩ := by
            apply Subtype.ext
            change finiteImage ((star γ : E) • r_𝔟 y_𝔟) ((), ()) =
              algebraMap E (𝔸f E) (star γ : E) * finiteImage (r_𝔟 y_𝔟) ((), ())
            rw [map_smul, Pi.smul_apply, Algebra.smul_def]
          rw [h_sub_Ô, map_mul, 𝔪_γ.reduction_algebraMap, hr_𝔟_red y_𝔟 ((), ())] at h0_red
          have h_unit_sg : IsUnit (Ideal.Quotient.mk 𝔪_γ.ideal (star γ)) := by
            obtain ⟨u₁, u₂, hu⟩ := hγ_cop
            refine isUnit_iff_exists_inv.2 ⟨Ideal.Quotient.mk 𝔪_γ.ideal u₂, ?_⟩
            rw [← map_mul]
            have h1 : star γ * u₂ - 1 ∈ 𝔪_γ.ideal := by
              rw [h𝔪_γ, Ideal.mem_span_singleton]; exact ⟨-u₁, by linear_combination hu⟩
            exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 h1))
          have h_pair0 := congrArg e_γ (h_unit_sg.mul_right_eq_zero.1 h0_red)
          rw [RingEquiv.apply_symm_apply, map_zero] at h_pair0
          exact hy0 (congrArg Prod.snd h_pair0)
        obtain ⟨x₀, hx₀⟩ := h_ne1
        set S : ℂ := ∑ x : 𝓞 E ⧸ starIdeal 𝔟, ψ_y x
        have hshift : ψ_y x₀ * S = S := by
          dsimp only [S]; rw [Finset.mul_sum]
          refine (Fintype.sum_equiv (Equiv.addLeft x₀) _ _ fun x ↦ ?_).trans rfl
          exact (AddChar.map_add_eq_mul ψ_y x₀ x).symm
        have hzero : (ψ_y x₀ - 1) * S = 0 := by linear_combination hshift
        exact (mul_eq_zero.1 hzero).resolve_left (sub_ne_zero.2 hx₀)
    have h_v0_vac : W₁.finHeisenbergOp (finiteImage (-v_𝔟 0)) W₁.vacElem = W₁.vacElem := by
      have hr0 : r_𝔟 0 ∈ idealMulLattice E (Unit × Unit) (Ideal.span {γ}) := by
        intro i
        have h0 := hr_𝔟_red 0 i
        rw [show e_γ.symm (0, 0) = 0 from map_zero e_γ.symm] at h0
        exact ⟨⟨finiteImage (r_𝔟 0) i, mem_idealLattice.1 (hr_𝔟_lat 0) i⟩,
          h𝔪_γ ▸ 𝔪_γ.reduction_eq_zero_iff.1 h0, rfl⟩
      have hdiv := mem_idealMulLattice_div (B := ⊤) (a := star γ) (b := γ) hγ_ne
        (by rw [mul_comm (Ideal.span {star γ})]; exact Ideal.mul_mono le_rfl le_top) hr0
      have hv0_lat : v_𝔟 0 ∈ idealLattice E (Unit × Unit) :=
        idealMulLattice_le_idealLattice ⊤ (by
          convert hdiv using 1
          ext i; simp only [v_𝔟, Pi.smul_apply, smul_eq_mul, New.coe_star_ringOfIntegers]; ring)
      exact finHeisenbergOp_vacElem (mem_idealLattice.1 (neg_mem hv0_lat))
    simp_rw [← Finset.sum_smul, h_inner]
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h_v0_vac]
  have hG𝔟_norm_ge : 1 ≤ B_𝔟.thetaNorm (padicPlaceValuation p) G_𝔟 := by
    rw [← h_vac_norm]
    refine ciSup_le fun w ↦ ?_
    have h_rw_tor : (r : ℂ) • w.1 ∈ ThetaTori.torsionPoints L_𝔟_int := by
      obtain ⟨m, hm, hmw⟩ := w.2
      refine ⟨m * r, mul_ne_zero hm hr_pr.ne_zero, ?_⟩
      have h1 : (m * r) • ((r : ℂ) • w.1) = ((r ^ 2 : ℕ) : ℤ) • (m • w.1) := by
        ext i; simp [nsmul_eq_mul, zsmul_eq_mul]; ring
      rw [h1]
      exact nsmul_realLattice_le_cmRealIdealLattice h_r2_mem_J𝔟
        (Submodule.smul_mem_pointwise_smul (m • w.1) ((r ^ 2 : ℕ) : ℤ) _ hmw)
    have h_et_dual := congrArg (fun φ : 𝒮 W₁ ↦ fun z : InfinitePlace E × Unit → ℂ ↦
        a * entireTheta φ (unitProdEquiv E ((r : ℂ)⁻¹ • z))) h_dual_sum
    have h_fn_dual : (fun z : InfinitePlace E × Unit → ℂ ↦ (r : ℂ) * G_vac ((r : ℂ)⁻¹ • z)) =
        ∑ x : 𝓞 E ⧸ starIdeal 𝔟,
          stdLattice.semichar (finiteImage (-u_lift x)) •
            B_𝔟.thetaShift (-(r : ℂ) • realImage (fun _ : Unit ↦ u_lift x ((), ()))) G_𝔟 := by
      ext z
      have hz := (congrFun h_et_dual z).symm
      rw [← W₁.entireThetaHom_apply, map_smul, W₁.entireThetaHom_apply] at hz
      have h_lhs : a * ((r : ℂ) • entireTheta W₁.vacElem) (unitProdEquiv E ((r : ℂ)⁻¹ • z)) =
          (r : ℂ) * G_vac ((r : ℂ)⁻¹ • z) := by
        dsimp only [G_vac, Pi.smul_apply, smul_eq_mul]; ring
      rw [h_lhs] at hz
      rw [hz, ← W₁.entireThetaHom_apply, map_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [W₁.entireThetaHom_apply, W₁.entireTheta_finHeisenbergOp, signedShift_apply,
        Pi.smul_apply, smul_eq_mul, ratShift]
      have h_neg_r : -(r : ℂ) • realImage (fun _ : Unit ↦ u_lift x ((), ())) =
          (r : ℂ) • realImage (fun _ : Unit ↦ (-u_lift x) ((), ())) := by
        ext ⟨τ, u⟩; cases u
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, realImage_apply, map_neg, neg_div,
          mul_neg, neg_mul]
      rw [h_neg_r]
      have h_sc := thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero L_𝔟_int
        (realImage (fun _ : Unit ↦ (-u_lift x) ((), ())))
        (fun w ↦ a * entireTheta F_𝔟 (unitProdEquiv E w)) z
      change a * (stdLattice.semichar (finiteImage (-u_lift x)) *
          (fockForm (InfinitePlace E × (Unit × Unit))).thetaShift (realImage (-u_lift x)) (entireTheta F_𝔟)
            (unitProdEquiv E ((r : ℂ)⁻¹ • z))) =
        stdLattice.semichar (finiteImage (-u_lift x)) *
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ (-u_lift x) ((), ())))
            (fun w ↦ a * entireTheta F_𝔟 (unitProdEquiv E ((r : ℂ)⁻¹ • w))) z
      rw [h_sc, ← realImage_unitProdEquiv (-u_lift x), ← thetaShift_unitProdEquiv]
      simp only [RealComplexForm.thetaShift_apply]; ring
    have hr_val : padicPlaceValuation p (r : ℂ) = 1 :=
      padicPlaceValuation_natCast_eq_one (hp.out.coprime_iff_not_dvd.2 fun h ↦
        hrp ((Nat.prime_dvd_prime_iff_eq hp.out hr_pr).1 h).symm)
    have h_size_eq : B_std.sizeAt (padicPlaceValuation p) G_vac w =
        B_𝔟.sizeAt (padicPlaceValuation p) (fun z ↦ (r : ℂ) * G_vac ((r : ℂ)⁻¹ • z))
          ⟨(r : ℂ) • w.1, h_rw_tor⟩ := by
      rw [ThetaTori.LatticeForm.sizeAt, ThetaTori.LatticeForm.sizeAt]
      have h_sh : B_𝔟.thetaShift ((r : ℂ) • w.1) (fun z ↦ (r : ℂ) * G_vac ((r : ℂ)⁻¹ • z)) 0 =
          (r : ℂ) * (fockForm (InfinitePlace E × Unit)).thetaShift w.1 G_vac 0 := by
        have h1 : (fun z : InfinitePlace E × Unit → ℂ ↦ (r : ℂ) * G_vac ((r : ℂ)⁻¹ • z)) =
            (r : ℂ) • fun z ↦ G_vac ((r : ℂ)⁻¹ • z) := rfl
        rw [h1, map_smul, Pi.smul_apply, smul_eq_mul,
          thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero L_𝔟_int, smul_zero]
      rw [h_sh, map_mul, hr_val, one_mul]
    rw [h_size_eq, h_fn_dual, ThetaTori.LatticeForm.sizeAt, map_sum, Finset.sum_apply]
    refine (padicPlaceValuation p).map_sum_le fun x _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, h_semi_val, one_mul]
    have hu_tor : -(r : ℂ) • realImage (fun _ : Unit ↦ u_lift x ((), ())) ∈
        ThetaTori.torsionPoints L_𝔟_int := by
      refine ⟨r, hr_pr.ne_zero, ?_⟩
      have h1 : r • (-(r : ℂ) • realImage (fun _ : Unit ↦ u_lift x ((), ()))) =
          -((r ^ 2 : ℕ) : ℤ) • realImage (fun _ : Unit ↦ u_lift x ((), ())) := by
        ext i; simp [nsmul_eq_mul, zsmul_eq_mul]; ring
      rw [h1, neg_smul]
      exact neg_mem (nsmul_realLattice_le_cmRealIdealLattice h_r2_mem_J𝔟
        (Submodule.smul_mem_pointwise_smul _ ((r ^ 2 : ℕ) : ℤ) _
          ⟨fun _ ↦ u_lift x ((), ()), fun _ ↦ hu_lift_lat x ((), ()), rfl⟩))
    have h_st := h_herm_𝔟.isAppellHumbert.sizeAt_thetaShift (v := padicPlaceValuation p)
      (f := G_𝔟) ⟨-(r : ℂ) • realImage (fun _ : Unit ↦ u_lift x ((), ())), hu_tor⟩
      ⟨(r : ℂ) • w.1, h_rw_tor⟩
    change B_𝔟.sizeAt (padicPlaceValuation p) _ _ ≤ _
    rw [h_st]
    exact ThetaTori.le_iSup_of_mem_sizes
      (ThetaTori.LatticeForm.sizes.of_mem_thetaSpace h_herm_𝔟.isAmpleType hG_𝔟_mem) _
  exact le_antisymm hG𝔟_norm_le hG𝔟_norm_ge



open Classical in
private lemma mixedRow_dualLattice_coset {E : Type} [Field E] [CMType E] [WeilData E]
    (I_A I_q 𝔟 𝔟_compl : Ideal (𝓞 E)) {q r : ℕ} (hq_pr : q.Prime) (hr_pr : r.Prime) (hrq : r ≠ q)
    (_hIA_ne : I_A ≠ ⊥) (hIq_ne : I_q ≠ ⊥)
    (hq_mem_Iq : (q : 𝓞 E) ∈ I_q)
    (hIq_mul : I_q * starIdeal I_q = Ideal.span ({(q : 𝓞 E)} : Set (𝓞 E)))
    (h𝔟_mul : 𝔟 * 𝔟_compl = Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)))
    (hIA_cop_𝔟 : I_A ⊔ 𝔟 = ⊤)
    (hJint_mul : (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)) *
        starIdeal (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)) =
      Ideal.span ({((q * r ^ 2 : ℕ) : 𝓞 E)} : Set (𝓞 E)))
    {γ : 𝓞 E} (hγ_ne : γ ≠ 0) (hγ_cop : IsCoprime γ (star γ))
    (hγ_span : I_A * I_q * 𝔟 = Ideal.span ({γ} : Set (𝓞 E)))
    (𝔪_γ 𝔪_Aq : Modulus E)
    (_h𝔪_γ : 𝔪_γ.ideal = Ideal.span ({γ} : Set (𝓞 E)))
    (_h𝔪_Aq : 𝔪_Aq.ideal = I_A * I_q)
    (h_γ_le_Aq : 𝔪_γ.ideal ≤ 𝔪_Aq.ideal)
    (h_Aq_le_IA : 𝔪_Aq.ideal ≤ I_A)
    (h_Aq_le_Iq : 𝔪_Aq.ideal ≤ I_q)
    (h_γ_le_𝔟 : 𝔪_γ.ideal ≤ 𝔟)
    (e_γ : 𝔪_γ.ResidueRing ≃+* 𝔪_Aq.ResidueRing × (𝓞 E ⧸ 𝔟))
    (e_Aq : 𝔪_Aq.ResidueRing ≃+* (𝓞 E ⧸ I_A) × (𝓞 E ⧸ I_q))
    (he_γ_fst : ∀ x : 𝔪_γ.ResidueRing, (e_γ x).1 = Ideal.Quotient.factor h_γ_le_Aq x)
    (he_γ_snd : ∀ x : 𝔪_γ.ResidueRing, (e_γ x).2 = Ideal.Quotient.factor h_γ_le_𝔟 x)
    (he_Aq_fst : ∀ x : 𝔪_Aq.ResidueRing, (e_Aq x).1 = Ideal.Quotient.factor h_Aq_le_IA x)
    (he_Aq_snd : ∀ x : 𝔪_Aq.ResidueRing, (e_Aq x).2 = Ideal.Quotient.factor h_Aq_le_Iq x)
    (r_q : (𝓞 E ⧸ I_q) → (Unit × Unit → E))
    (hr_q_lat : ∀ y, r_q y ∈ idealLattice E (Unit × Unit))
    (hr_q_red : ∀ y i, 𝔪_γ.reduction ⟨finiteImage (r_q y) i, mem_idealLattice.1 (hr_q_lat y) i⟩ =
      e_γ.symm (e_Aq.symm (0, y), 0))
    (u : InfinitePlace E × Unit → ℂ)
    (hu : u ∈ (q • cmScaledFockForm E (q * r ^ 2)
        (cmRealIdealLattice E (starIdeal I_q * (starIdeal 𝔟 * 𝔟_compl)))).dualLattice) :
    let J_𝔟 : Ideal (𝓞 E) := starIdeal 𝔟 * 𝔟_compl
    let v_q (y_q : 𝓞 E ⧸ I_q) : Unit × Unit → E := (star γ : E) • ((γ : E)⁻¹ • r_q y_q)
    ∃ (y_q : 𝓞 E ⧸ I_q) (l : InfinitePlace E × Unit → ℂ),
      l ∈ cmRealIdealLattice E J_𝔟 ∧
      u = (r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l := by
  intro J_𝔟 v_q
  let J_int : Ideal (𝓞 E) := starIdeal I_q * J_𝔟
  let L_int : Submodule ℤ (InfinitePlace E × Unit → ℂ) := cmRealIdealLattice E J_int
  have hγ_E_ne : (γ : E) ≠ 0 := fun h0 ↦ hγ_ne (RingOfIntegers.coe_injective (by simpa using h0))
  have h_q_ne_O : (q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hq_pr.ne_zero
  have hq_E_ne : (q : E) ≠ 0 := Nat.cast_ne_zero.2 hq_pr.ne_zero
  have hq_c_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq_pr.ne_zero
  have h_qr2_pos : 0 < q * r ^ 2 := Nat.mul_pos hq_pr.pos (pow_pos hr_pr.pos 2)
  have h_qr2_mem_Jint : ((q * r ^ 2 : ℕ) : 𝓞 E) ∈ J_int :=
    (Ideal.mul_le_left (I := J_int) (J := starIdeal J_int)) (hJint_mul ▸ Ideal.subset_span rfl)
  have hJint_ne : J_int ≠ ⊥ := fun h0 ↦ by
    have h1 : ((q * r ^ 2 : ℕ) : 𝓞 E) ∈ (⊥ : Ideal (𝓞 E)) := h0 ▸ h_qr2_mem_Jint
    exact h_qr2_pos.ne' (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 h1))
  have : Finite (𝓞 E ⧸ I_q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  let : Fintype (𝓞 E ⧸ I_q) := Fintype.ofFinite _
  have h_γ_cop_star : Ideal.span ({γ} : Set (𝓞 E)) ⊔ Ideal.span ({star γ} : Set (𝓞 E)) = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff γ (star γ)).2 hγ_cop)
  have hr_q_mem_IA𝔟 (y_q : 𝓞 E ⧸ I_q) :
      r_q y_q ∈ idealMulLattice E (Unit × Unit) (I_A * 𝔟) := by
    intro i
    have hIA : r_q y_q ∈ idealMulLattice E (Unit × Unit) I_A := by
      intro j
      have h_le_IA : 𝔪_γ.ideal ≤ I_A := h_γ_le_Aq.trans h_Aq_le_IA
      have h1 : (e_Aq (Ideal.Quotient.factor h_γ_le_Aq
          (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩))).1 = 0 := by
        rw [← he_γ_fst, hr_q_red y_q j, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
      have h_mk : Ideal.Quotient.factor h_le_IA
          (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩) = 0 := by
        have h_fac_eq : ∀ x : 𝔪_γ.ResidueRing,
            (e_Aq (Ideal.Quotient.factor h_γ_le_Aq x)).1 = Ideal.Quotient.factor h_le_IA x := fun x ↦ by
          rw [he_Aq_fst]
          obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
        rwa [h_fac_eq] at h1
      obtain ⟨a_O, ha_O⟩ := Ideal.Quotient.mk_surjective
        (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩)
      have ha_diff : ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ -
          algebraMap (𝓞 E) (Ô E) a_O ∈ 𝔪_γ.ideal.map (algebraMap (𝓞 E) (Ô E)) :=
        𝔪_γ.reduction_eq_zero_iff.1 (by rw [map_sub, 𝔪_γ.reduction_algebraMap, ha_O, sub_self])
      have ha_in_IA : a_O ∈ I_A := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h_eq : Ideal.Quotient.mk I_A a_O =
            Ideal.Quotient.factor h_le_IA
              (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩) := by
          rw [← ha_O]; rfl
        rw [h_eq, h_mk]
      have h_add : (⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ : Ô E) =
          (⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ - algebraMap (𝓞 E) (Ô E) a_O) +
          algebraMap (𝓞 E) (Ô E) a_O := by abel
      refine ⟨⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩, ?_, rfl⟩
      rw [h_add]; exact add_mem (Ideal.map_mono h_le_IA ha_diff) (Ideal.mem_map_of_mem _ ha_in_IA)
    have h𝔟_m : r_q y_q ∈ idealMulLattice E (Unit × Unit) 𝔟 := by
      intro j
      have h_mk : Ideal.Quotient.factor h_γ_le_𝔟
          (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩) = 0 := by
        rw [← he_γ_snd, hr_q_red y_q j, RingEquiv.apply_symm_apply]
      obtain ⟨a_O, ha_O⟩ := Ideal.Quotient.mk_surjective
        (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩)
      have ha_diff : ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ -
          algebraMap (𝓞 E) (Ô E) a_O ∈ 𝔪_γ.ideal.map (algebraMap (𝓞 E) (Ô E)) :=
        𝔪_γ.reduction_eq_zero_iff.1 (by rw [map_sub, 𝔪_γ.reduction_algebraMap, ha_O, sub_self])
      have ha_in_𝔟 : a_O ∈ 𝔟 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        have h_eq : Ideal.Quotient.mk 𝔟 a_O =
            Ideal.Quotient.factor h_γ_le_𝔟
              (𝔪_γ.reduction ⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩) := by
          rw [← ha_O]; rfl
        rw [h_eq, h_mk]
      have h_add : (⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ : Ô E) =
          (⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩ - algebraMap (𝓞 E) (Ô E) a_O) +
          algebraMap (𝓞 E) (Ô E) a_O := by abel
      refine ⟨⟨finiteImage (r_q y_q) j, mem_idealLattice.1 (hr_q_lat y_q) j⟩, ?_, rfl⟩
      rw [h_add]; exact add_mem (Ideal.map_mono h_γ_le_𝔟 ha_diff) (Ideal.mem_map_of_mem _ ha_in_𝔟)
    obtain ⟨u_A, hu_A, hu_A_eq⟩ := hIA i
    obtain ⟨u_𝔟, hu_𝔟, hu_𝔟_eq⟩ := h𝔟_m i
    have hu_same : u_A = u_𝔟 := Subtype.ext (hu_A_eq.trans hu_𝔟_eq.symm)
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Submodule.mem_sup.1 (hIA_cop_𝔟.symm ▸ Submodule.mem_top (x := (1 : 𝓞 E)))
    refine ⟨u_A, ?_, hu_A_eq⟩
    have h_one : u_A = algebraMap (𝓞 E) (Ô E) a₁ * u_𝔟 + algebraMap (𝓞 E) (Ô E) b₁ * u_A := by
      rw [← hu_same, ← add_mul, ← map_add, hab₁, map_one, one_mul]
    rw [h_one, Ideal.map_mul]
    exact add_mem (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ ha₁) hu_𝔟)
      (mul_comm (algebraMap (𝓞 E) (Ô E) b₁) u_A ▸ Ideal.mul_mem_mul hu_A (Ideal.mem_map_of_mem _ hb₁))
  have h_qr_vq_mem_Jint (y_q : 𝓞 E ⧸ I_q) :
      ((q * r : ℕ) : E) • v_q y_q ∈ idealMulLattice E (Unit × Unit) J_int := by
    have hstar_γ : Ideal.span ({star γ} : Set (𝓞 E)) = starIdeal I_A * starIdeal I_q * starIdeal 𝔟 := by
      have h1 : starIdeal (Ideal.span ({γ} : Set (𝓞 E))) = Ideal.span {star γ} := by
        rw [starIdeal, Ideal.map_span, Set.image_singleton]; rfl
      rw [← h1, ← hγ_span]
      simp only [starIdeal, Ideal.map_mul]
    have hle : Ideal.span ({((q * r : ℕ) : 𝓞 E) * star γ} : Set (𝓞 E)) * (I_A * 𝔟) ≤
        Ideal.span ({γ} : Set (𝓞 E)) * J_int := by
      rw [← Ideal.span_singleton_mul_span_singleton, Nat.cast_mul,
        ← Ideal.span_singleton_mul_span_singleton, ← hIq_mul, ← h𝔟_mul, hstar_γ, ← hγ_span]
      have hre : I_q * starIdeal I_q * (𝔟 * 𝔟_compl) *
          (starIdeal I_A * starIdeal I_q * starIdeal 𝔟) * (I_A * 𝔟) =
          (I_A * I_q * 𝔟) * J_int * (starIdeal I_A * starIdeal I_q * 𝔟) := by
        dsimp only [J_int, J_𝔟]; ring
      rw [hre]; exact Ideal.mul_le_left
    have hdiv := mem_idealMulLattice_div (B := J_int) (a := ((q * r : ℕ) : 𝓞 E) * star γ) (b := γ) hγ_ne hle
      (hr_q_mem_IA𝔟 y_q)
    convert hdiv using 1
    ext i
    simp only [v_q, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hqu_mem : (q : ℕ) • u ∈ L_int := by
    have h_dual := dualLattice_cmScaledFockForm_eq_self (E := E) h_qr2_pos hJint_mul
    change (q : ℕ) • u ∈ cmRealIdealLattice E J_int
    rw [← h_dual]
    exact ThetaTori.mem_dualLattice_nsmul.mp hu
  obtain ⟨z_u, hz_u_mem, hz_u_eq⟩ := hqu_mem
  let z_uu : Unit × Unit → E := fun _ ↦ z_u ()
  have hz_uu_mem : z_uu ∈ idealMulLattice E (Unit × Unit) J_int := fun _ ↦ hz_u_mem ()
  have hIq_Jint_eq : I_q * J_int = Ideal.span ({(q : 𝓞 E)} : Set (𝓞 E)) * J_𝔟 := by
    dsimp only [J_int]; rw [← mul_assoc, hIq_mul]
  let sub_IqJ := (idealMulLattice E (Unit × Unit) (I_q * J_int)).addSubgroupOf
    (idealMulLattice E (Unit × Unit) J_int)
  let φ_q : (𝓞 E ⧸ I_q) → (idealMulLattice E (Unit × Unit) J_int) ⧸ sub_IqJ :=
    fun y_q ↦ QuotientAddGroup.mk ⟨((q * r : ℕ) : E) • v_q y_q, h_qr_vq_mem_Jint y_q⟩
  have hφq_inj : Function.Injective φ_q := by
    intro y₁ y₂ hEq
    have hdiff_mem : ((q * r : ℕ) : E) • (v_q y₁ - v_q y₂) ∈
        idealMulLattice E (Unit × Unit) (I_q * J_int) := by
      have h1 := (QuotientAddGroup.eq).1 hEq
      have h2 : -(((q * r : ℕ) : E) • v_q y₁) + ((q * r : ℕ) : E) • v_q y₂ ∈
          idealMulLattice E (Unit × Unit) (I_q * J_int) := h1
      have h3 := neg_mem h2
      convert h3 using 1; ext i; simp; ring
    have h_rv_mem : (r : E) • (v_q y₁ - v_q y₂) ∈ idealMulLattice E (Unit × Unit) J_𝔟 := by
      have hdiv := mem_idealMulLattice_div (B := J_𝔟) (a := (1 : 𝓞 E)) (b := (q : 𝓞 E)) h_q_ne_O
        (by rw [Ideal.span_singleton_one, Ideal.top_mul, hIq_Jint_eq]) hdiff_mem
      convert hdiv using 1
      ext i; simp only [map_one, one_smul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      push_cast; field_simp [hq_E_ne]
    have h_prod_mem : ((r : 𝓞 E) * star γ : 𝓞 E) • (r_q y₁ - r_q y₂) ∈
        idealMulLattice E (Unit × Unit) I_q := by
      have hle : Ideal.span ({γ} : Set (𝓞 E)) * J_𝔟 ≤
          Ideal.span ({(1 : 𝓞 E)} : Set (𝓞 E)) * I_q := by
        rw [Ideal.span_singleton_one, Ideal.top_mul, ← hγ_span]
        calc I_A * I_q * 𝔟 * J_𝔟 = I_q * (I_A * 𝔟 * J_𝔟) := by ring
          _ ≤ I_q := Ideal.mul_le_left
      have hdiv := mem_idealMulLattice_div (B := I_q) (a := γ) (b := (1 : 𝓞 E)) one_ne_zero hle h_rv_mem
      convert hdiv using 1
      ext i
      change ((r : E) * (star γ : E)) * (r_q y₁ i - r_q y₂ i) =
        (1 : E)⁻¹ * ((γ : E) * ((r : E) * ((star γ : E) * ((γ : E)⁻¹ * r_q y₁ i) -
          (star γ : E) * ((γ : E)⁻¹ * r_q y₂ i))))
      field_simp [hγ_E_ne]
    have h_cop_rsg : IsCoprime (Ideal.span ({(r : 𝓞 E) * star γ} : Set (𝓞 E))) I_q := by
      rw [← Ideal.span_singleton_mul_span_singleton]
      refine IsCoprime.mul_left ?_ ?_
      · rw [Ideal.isCoprime_iff_sup_eq]
        have h_r_in_q : Ideal.span ({(r : 𝓞 E)} : Set (𝓞 E)) ⊔ Ideal.span ({(q : 𝓞 E)} : Set (𝓞 E)) = ⊤ := by
          rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
          have hcop_nat : Nat.Coprime r q :=
            hr_pr.coprime_iff_not_dvd.2 fun h ↦ hrq ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).1 h)
          simpa using (Nat.isCoprime_iff_coprime.2 hcop_nat).map (Int.castRingHom (𝓞 E))
        exact eq_top_iff.2 (h_r_in_q ▸ sup_le_sup le_rfl ((Ideal.span_singleton_le_iff_mem _).2 hq_mem_Iq))
      · rw [Ideal.isCoprime_iff_sup_eq]
        have h1 : Ideal.span ({star γ} : Set (𝓞 E)) ⊔ Ideal.span ({γ} : Set (𝓞 E)) = ⊤ := by
          rw [sup_comm]; exact h_γ_cop_star
        have hle : Ideal.span ({γ} : Set (𝓞 E)) ≤ I_q := by
          rw [← hγ_span]; calc I_A * I_q * 𝔟 = I_q * (I_A * 𝔟) := by ring
            _ ≤ I_q := Ideal.mul_le_left
        exact eq_top_iff.2 (h1 ▸ sup_le_sup le_rfl hle)
    obtain ⟨a₁, ha₁, b₁, hb₁, hab₁⟩ := Submodule.mem_sup.1
      ((Ideal.isCoprime_iff_sup_eq.1 h_cop_rsg).symm ▸ Submodule.mem_top (x := (1 : 𝓞 E)))
    obtain ⟨c₁, hc₁⟩ := Ideal.mem_span_singleton.1 ha₁
    have h_in_Iq : r_q y₁ - r_q y₂ ∈ idealMulLattice E (Unit × Unit) I_q := by
      have h_eq : r_q y₁ - r_q y₂ =
          (c₁ : E) • (((r : 𝓞 E) * star γ : 𝓞 E) • (r_q y₁ - r_q y₂)) +
          (b₁ : E) • (r_q y₁ - r_q y₂) := by
        ext i
        have h_id : ((c₁ : E) * ((r : E) * (star γ : E)) + (b₁ : E)) = 1 := by
          have h1 := congrArg (algebraMap (𝓞 E) E) hab₁
          rw [map_add, map_one, hc₁, map_mul, map_mul, map_natCast] at h1
          have hst : (algebraMap (𝓞 E) E) (star γ) = (star γ : E) := New.coe_star_ringOfIntegers γ
          change (r : E) * (algebraMap (𝓞 E) E) (star γ) * (c₁ : E) + (b₁ : E) = 1 at h1
          rw [hst] at h1
          linear_combination h1
        change (r_q y₁ i - r_q y₂ i) =
          (c₁ : E) * (((r : E) * (star γ : E)) * (r_q y₁ i - r_q y₂ i)) +
            (b₁ : E) * (r_q y₁ i - r_q y₂ i)
        linear_combination -(r_q y₁ i - r_q y₂ i) * h_id
      rw [h_eq]
      exact add_mem (mul_mem_idealMulLattice_cm c₁ h_prod_mem)
        (smul_mem_idealMulLattice_of_mem hb₁ (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)))
    obtain ⟨a_i, ha_mem, ha_eq⟩ := h_in_Iq ((), ())
    have h_le_Iq : 𝔪_γ.ideal ≤ I_q := h_γ_le_Aq.trans h_Aq_le_Iq
    have h_diff_mk : Ideal.Quotient.factor h_le_Iq
        (𝔪_γ.reduction ⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
          mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩) = y₁ - y₂ := by
      have h_fac_eq : ∀ x : 𝔪_γ.ResidueRing,
          (e_Aq (Ideal.Quotient.factor h_γ_le_Aq x)).2 = Ideal.Quotient.factor h_le_Iq x := fun x ↦ by
        rw [he_Aq_snd]
        obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
      rw [← h_fac_eq]
      have hsub : (⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
          mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩ : Ô E) =
          ⟨finiteImage (r_q y₁) ((), ()), mem_idealLattice.1 (hr_q_lat y₁) ((), ())⟩ -
          ⟨finiteImage (r_q y₂) ((), ()), mem_idealLattice.1 (hr_q_lat y₂) ((), ())⟩ :=
        Subtype.ext (by simp [map_sub])
      rw [hsub, map_sub, hr_q_red y₁ ((), ()), hr_q_red y₂ ((), ()), ← map_sub,
        ← he_γ_fst, RingEquiv.apply_symm_apply, Prod.fst_sub, map_sub,
        RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]; rfl
    have h_zero_mk : Ideal.Quotient.factor h_le_Iq
        (𝔪_γ.reduction ⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
          mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩) = 0 := by
      obtain ⟨a_O, ha_O⟩ := Ideal.Quotient.mk_surjective
        (𝔪_γ.reduction ⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
          mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩)
      have ha_diff : ⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
          mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩ -
          algebraMap (𝓞 E) (Ô E) a_O ∈ 𝔪_γ.ideal.map (algebraMap (𝓞 E) (Ô E)) :=
        𝔪_γ.reduction_eq_zero_iff.1 (by rw [map_sub, 𝔪_γ.reduction_algebraMap, ha_O, sub_self])
      have ha_in_Iq : algebraMap (𝓞 E) (Ô E) a_O ∈ I_q.map (algebraMap (𝓞 E) (Ô E)) := by
        have h_sub_a : (⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
            mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩ : Ô E) = a_i :=
          Subtype.ext ha_eq.symm
        have h1 : algebraMap (𝓞 E) (Ô E) a_O =
            a_i - (⟨finiteImage (r_q y₁ - r_q y₂) ((), ()),
              mem_idealLattice.1 (sub_mem (hr_q_lat y₁) (hr_q_lat y₂)) ((), ())⟩ -
              algebraMap (𝓞 E) (Ô E) a_O) := by rw [← h_sub_a]; abel
        rw [h1]; exact sub_mem ha_mem (Ideal.map_mono h_le_Iq ha_diff)
      obtain ⟨ρ_q, hρ_alg, hρ_ker, -, -, -⟩ := exists_reduction_and_idele_generator hIq_ne
      have h_aO_Iq : a_O ∈ I_q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, ← hρ_alg]; exact hρ_ker.2 ha_in_Iq
      rw [← ha_O]; exact Ideal.Quotient.eq_zero_iff_mem.2 h_aO_Iq
    exact sub_eq_zero.1 (h_diff_mk.symm.trans h_zero_mk)
  have hcard_Qq : Nat.card ((idealMulLattice E (Unit × Unit) J_int) ⧸ sub_IqJ) =
      Fintype.card (𝓞 E ⧸ I_q) := by
    have h1 := relIndex_idealMulLattice_mul (E := E) (ι := Unit × Unit) hIq_ne hJint_ne
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card] at h1
    have h_abs : Fintype.card (𝓞 E ⧸ I_q) = I_q.absNorm := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
    simpa [sub_IqJ, h_abs] using h1
  have hQq_fin : Finite ((idealMulLattice E (Unit × Unit) J_int) ⧸ sub_IqJ) :=
    Nat.finite_of_card_ne_zero (hcard_Qq.symm ▸ Fintype.card_ne_zero)
  let _ : Fintype ((idealMulLattice E (Unit × Unit) J_int) ⧸ sub_IqJ) := Fintype.ofFinite _
  have hφq_surj : Function.Surjective φ_q :=
    (Fintype.bijective_iff_injective_and_card φ_q).2
      ⟨hφq_inj, by rw [← hcard_Qq, Nat.card_eq_fintype_card]⟩ |>.2
  obtain ⟨y_q, hy_q_eq⟩ := hφq_surj (QuotientAddGroup.mk ⟨z_uu, hz_uu_mem⟩)
  have h_l_mem : (q : E)⁻¹ • (z_uu - ((q * r : ℕ) : E) • v_q y_q) ∈
      idealMulLattice E (Unit × Unit) J_𝔟 := by
    have h1 := (QuotientAddGroup.eq).1 hy_q_eq
    have h2 : -(((q * r : ℕ) : E) • v_q y_q) + z_uu ∈
        idealMulLattice E (Unit × Unit) (I_q * J_int) := h1
    have hdiv := mem_idealMulLattice_div (B := J_𝔟) (a := (1 : 𝓞 E)) (b := (q : 𝓞 E)) h_q_ne_O
      (by rw [Ideal.span_singleton_one, Ideal.top_mul, hIq_Jint_eq]) h2
    convert hdiv using 1
    ext i; simp only [map_one, one_smul, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      Pi.neg_apply, smul_eq_mul]
    push_cast; field_simp [hq_E_ne]; ring
  let l_u : Unit → E := fun _ ↦ ((q : E)⁻¹ • (z_uu - ((q * r : ℕ) : E) • v_q y_q)) ((), ())
  refine ⟨y_q, realImage l_u, ⟨l_u, fun _ ↦ h_l_mem ((), ()), rfl⟩, ?_⟩
  ext ⟨τ, u_idx⟩; cases u_idx
  apply mul_left_cancel₀ hq_c_ne
  have hz_pt := congrFun hz_u_eq (τ, ())
  simp only [Pi.smul_apply, nsmul_eq_mul] at hz_pt
  rw [← hz_pt]
  change Φ τ (z_u ()) / (WeilData.scaleIdele E : 𝔸 E).1 τ =
    (q : ℂ) * ((r : ℂ) * (Φ τ (v_q y_q ((), ())) / (WeilData.scaleIdele E : 𝔸 E).1 τ) +
      Φ τ (l_u ()) / (WeilData.scaleIdele E : 𝔸 E).1 τ)
  have h_l_val : Φ τ (l_u ()) = (q : ℂ)⁻¹ * (Φ τ (z_u ()) - (q : ℂ) * (r : ℂ) * Φ τ (v_q y_q ((), ()))) := by
    simp only [l_u, z_uu, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_inv₀, map_sub,
      map_natCast, Nat.cast_mul]
  rw [h_l_val]; field_simp [hq_c_ne]; ring

/-- Opaque-lattice helper: shifting `G ∈ B.thetaSpace χ` by `b + l` (`l ∈ L`) multiplies
`B.thetaShift b G` by the `p`-adic unit `exp(π i E_B(l, b)) * χ(l)`. -/
private lemma thetaShift_add_mem_lattice_eq {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {B : ThetaTori.LatticeForm L} {χ : V → ℂ}
    (hAH : IsAppellHumbert B χ) {G : V → ℂ} (hG : G ∈ B.thetaSpace χ)
    {b l : V} (hl : l ∈ L) :
    B.thetaShift (b + l) G =
      (Complex.exp (Real.pi * Complex.I * B.riemannForm l b) * χ l) • B.thetaShift b G := by
  let ζ₁ : ℂ := Complex.exp (Real.pi * Complex.I * B.riemannForm l b)
  have h_l_G : B.thetaShift l G = χ l • G := by
    ext w
    simp only [RealComplexForm.thetaShift_apply, Pi.smul_apply, smul_eq_mul, hG.2 l hl w]
    set ww : ℂ := B l w + B l l / 2
    have h_neg : -((B l) l / 2) + -(B l) w = -ww := by dsimp only [ww]; ring
    have h_ex : Complex.exp (-ww) * Complex.exp ww = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [h_neg]
    calc Complex.exp (-ww) * (χ l * Complex.exp ww * G w)
        = χ l * (Complex.exp (-ww) * Complex.exp ww) * G w := by ring
      _ = χ l * G w := by rw [h_ex, mul_one]
  have h_comp2 : B.thetaShift b (B.thetaShift l G) = χ l • B.thetaShift b G := by
    rw [h_l_G, map_smul]
  have h_comp_swap := hAH.thetaShift_thetaShift b l (f := G)
  rw [h_comp2] at h_comp_swap
  have h_anti : B.riemannForm b l = -B.riemannForm l b := riemannForm_swap (B := B) l b
  have h_exp_inv : Complex.exp (Real.pi * Complex.I * B.riemannForm b l) = ζ₁⁻¹ := by
    dsimp only [ζ₁]; rw [h_anti, Complex.ofReal_neg, mul_neg, Complex.exp_neg]
  rw [h_exp_inv] at h_comp_swap
  ext z
  have h_pt := congrFun h_comp_swap z
  simp only [Pi.smul_apply, smul_eq_mul] at h_pt ⊢
  have h_mul := congrArg (ζ₁ * ·) h_pt.symm
  rw [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul] at h_mul
  rw [h_mul]; ring

open Classical in
/-- **Mixed-Row Partial-Fourier Bridge to `L_int` Degree-`q` Surjectivity
(`oneCopy_level_lower_of_L_int_degreeQ_surj`):**
For EVERY totally real number field `k`, EVERY stage `s`, EVERY split level primes `p₀ ≠ p₁`,
`p ∈ {p₀, p₁}` (`q` the other prime), EVERY mixed OR pure row `β : 𝓞 P.F` with
`β * star β = p₀ * p₁` and `(β) ⊔ (star β) = ⊤`, and EVERY `(w, 𝔟_compl, γ)` from
`mixedRow_chebotarev_factorization`:
Let `J_int := starIdeal I_q * (starIdeal w.asIdeal * 𝔟_compl)`, `L_int := cmRealIdealLattice (P.E s) J_int`,
`H_int := cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int`, and `χ_int := cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)`.
Assuming ONLY:
1. `(fockForm _).thetaNorm (padicPlaceValuation p) (fun z ↦ a * entireTheta W₁.vacElem (unitProdEquiv (P.E s) z)) = 1`, and
2. degree-`q` monomial jet surjectivity on `(L_int, H_int, χ_int)` at scale `s_upper`,

proves the EXACT mixed-row 1-copy lower inclusion (`StageThetaUpper.lean:2095` `h_oneCopy_lower`)
for EVERY `α : JetIdx (P.Φ s) D`! -/
theorem oneCopy_level_lower_of_L_int_degreeQ_surj {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] (P : Parameters k) (s : ℕ)
    {p : ℕ} [hp : Fact p.Prime] [PadicPlace p]
    {a : ℂ} (s_upper : P.Φ s → ℂ)
    (h_vac_norm :
      let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
      ThetaTori.LatticeForm.thetaNorm (L := realLattice (P.E s) Unit) (fockForm (P.Φ s × Unit))
        (padicPlaceValuation p)
        (fun z ↦ a * entireTheta W₁.vacElem (unitProdEquiv (P.E s) z)) = 1)
    {β : 𝓞 P.F} {p₀ p₁ : ℕ} (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hne : p₀ ≠ p₁)
    (hp_lvl : p = p₀ ∨ p = p₁)
    (hspl₀ : SplitsCompletely (P.E s) p₀) (hspl₁ : SplitsCompletely (P.E s) p₁)
    (hβ_norm : β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F))
    (hβ_cop : Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤)
    (𝔪 : Modulus (P.E s))
    (h𝔪 : 𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))))
    (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))) (γ : 𝓞 (P.E s))
    (hr_pr : w.q.Prime) (hrp : w.q ≠ p) (hrq : w.q ≠ (if p = p₀ then p₁ else p₀))
    (hr_abs : w.asIdeal.absNorm = w.q)
    (_h𝔟_cop : w.asIdeal ⊔ starIdeal w.asIdeal = ⊤)
    (h𝔟_cop_p : w.asIdeal ⊔ Ideal.span {(p : 𝓞 (P.E s))} = ⊤)
    (h𝔟_cop_q : w.asIdeal ⊔ Ideal.span {((if p = p₀ then p₁ else p₀ : ℕ) : 𝓞 (P.E s))} = ⊤)
    (h𝔟_mul : w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))})
    (hγ_ne : γ ≠ 0) (hγ_ne_star : γ ≠ star γ) (hγ_cop : IsCoprime γ (star γ))
    (hγ_span : levelWildIdeal P s (p := p) β *
      levelTameIdeal P s β (if p = p₀ then p₁ else p₀) * w.asIdeal = Ideal.span {γ})
    (hstarγ_unit : ∀ τ : P.Φ s, ‖ιₚ (Φ τ ((star γ : 𝓞 (P.E s)) : P.E s))‖ = 1)
    (hratio_unit : ∀ τ : P.Φ s,
      ‖ιₚ (Φ τ ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β : 𝓞 (P.E s)) : P.E s) / Φ τ (γ : P.E s))‖ = 1)
    (hprod_norm : ‖ιₚ (∏ τ : P.Φ s, Φ τ (γ : P.E s))‖ =
      ‖ιₚ (∏ τ : P.Φ s, Φ τ ((algebraMap (𝓞 P.F) (𝓞 (P.E s)) β : 𝓞 (P.E s)) : P.E s))‖)
    (hJ𝔟_mul : (starIdeal w.asIdeal * 𝔟_compl) * starIdeal (starIdeal w.asIdeal * 𝔟_compl) =
      Ideal.span {((w.q ^ 2 : ℕ) : 𝓞 (P.E s))})
    (hJint_mul :
      (starIdeal (levelTameIdeal P s β (if p = p₀ then p₁ else p₀)) * (starIdeal w.asIdeal * 𝔟_compl)) *
        starIdeal (starIdeal (levelTameIdeal P s β (if p = p₀ then p₁ else p₀)) *
          (starIdeal w.asIdeal * 𝔟_compl)) =
      Ideal.span {(((if p = p₀ then p₁ else p₀) * w.q ^ 2 : ℕ) : 𝓞 (P.E s))})
    (D : ℕ) (c_v : ℂ_[p]) (hc_v : ‖c_v‖ = 1)
    (h_L_int_surj :
      let q : ℕ := if p = p₀ then p₁ else p₀
      let J_int : Ideal (𝓞 (P.E s)) :=
        starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)
      let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) := cmRealIdealLattice (P.E s) J_int
      let H_int : ThetaTori.LatticeForm L_int := cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
      let χ_int : (P.Φ s × Unit → ℂ) → ℂ := cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
      ∀ α : JetModuleCriterion.JetIdx (P.Φ s) D,
        JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
          Submodule.span (valRingCp p)
            {v : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
              ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ s_upper x.1 * z x.1)) S_M ∧
                v = JetModuleCriterion.jetTrunc D (S_M.map ιₚ)})
    (α : JetModuleCriterion.JetIdx (P.Φ s) D) :
    let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
  intro D_β W₁
  let q : ℕ := if p = p₀ then p₁ else p₀
  let r : ℕ := w.q
  let 𝔟 : Ideal (𝓞 (P.E s)) := w.asIdeal
  let βE : 𝓞 (P.E s) := algebraMap (𝓞 P.F) (𝓞 (P.E s)) β
  let I_A : Ideal (𝓞 (P.E s)) := levelWildIdeal P s (p := p) β
  let I_q : Ideal (𝓞 (P.E s)) := levelTameIdeal P s β q
  let J_𝔟 : Ideal (𝓞 (P.E s)) := starIdeal 𝔟 * 𝔟_compl
  let J_int : Ideal (𝓞 (P.E s)) := starIdeal I_q * J_𝔟
  let L_𝔟_int : Submodule ℤ (P.Φ s × Unit → ℂ) := cmRealIdealLattice (P.E s) J_𝔟
  let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) := cmRealIdealLattice (P.E s) J_int
  let B_𝔟 : ThetaTori.LatticeForm L_𝔟_int := cmScaledFockForm (P.E s) (r ^ 2) L_𝔟_int
  let χ_𝔟 : (P.Φ s × Unit → ℂ) → ℂ := cmScaledFockMultiplier (P.E s) (r ^ 2)
  let H_int : ThetaTori.LatticeForm L_int := cmScaledFockForm (P.E s) (q * r ^ 2) L_int
  let χ_int : (P.Φ s × Unit → ℂ) → ℂ := cmScaledFockMultiplier (P.E s) (q * r ^ 2)
  have hfact := mixedRow_level_factorization P s (p := p) hp₀ hp₁ hne hp_lvl hspl₀ hspl₁
    hβ_norm hβ_cop
  have hq_facts : q.Prime ∧ p ≠ q ∧ SplitsCompletely (P.E s) p := by
    rcases hp_lvl with rfl | rfl
    · have hq_eq : q = p₁ := ite_eq_left rfl
      rw [hq_eq]; exact ⟨hp₁, hne, hspl₀⟩
    · have hq_eq : q = p₀ := ite_eq_right hne.symm
      rw [hq_eq]; exact ⟨hp₀, hne.symm, hspl₁⟩
  obtain ⟨hq_pr, hpq, hsplit_p⟩ := hq_facts
  have hhp6 := (splitsCompletely_coprime_six (E := P.E s) hsplit_p).1
  have hp2 : p ≠ 2 := fun h2 ↦ by
    have := hhp6.gcd_eq_one; rw [h2] at this; norm_num at this
  have hIA_ne : I_A ≠ ⊥ := fun h0 ↦
    hp.out.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (by rw [← h0]; exact hfact.2.2.2.2.2.2.2.2.1)))
  have hIq_ne : I_q ≠ ⊥ := fun h0 ↦
    hq_pr.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1
      (by rw [← h0]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  have h𝔟_ne : 𝔟 ≠ ⊥ := w.ne_bot
  have hIAIq_ne : I_A * I_q ≠ ⊥ := mul_ne_zero hIA_ne hIq_ne
  have hγ_E_ne : (γ : P.E s) ≠ 0 := fun h0 ↦ hγ_ne (RingOfIntegers.coe_injective (by simpa using h0))
  have : NeZero γ := ⟨hγ_ne⟩
  have h_r2_pos : 0 < r ^ 2 := pow_pos hr_pr.pos 2
  have h_qr2_pos : 0 < q * r ^ 2 := Nat.mul_pos hq_pr.pos h_r2_pos
  have h_r2_mem_J𝔟 : ((r ^ 2 : ℕ) : 𝓞 (P.E s)) ∈ J_𝔟 :=
    (Ideal.mul_le_left (I := J_𝔟) (J := starIdeal J_𝔟)) (hJ𝔟_mul ▸ Ideal.subset_span rfl)
  have h_qr2_mem_Jint : ((q * r ^ 2 : ℕ) : 𝓞 (P.E s)) ∈ J_int :=
    (Ideal.mul_le_left (I := J_int) (J := starIdeal J_int)) (hJint_mul ▸ Ideal.subset_span rfl)
  have : IsFullRankLattice L_𝔟_int := isFullRankLattice_cmRealIdealLattice h_r2_pos.ne' h_r2_mem_J𝔟
  have : IsFullRankLattice L_int := isFullRankLattice_cmRealIdealLattice h_qr2_pos.ne' h_qr2_mem_Jint
  -- Step 1: Build `𝔪_{Aq}` (`ideal = I_A * I_q`) and `𝔪_γ` (`ideal = span {γ}`), and CRT equivalences.
  have h_m_le_Aq : 𝔪.ideal ≤ I_A * I_q := by
    rw [h𝔪, ← hfact.1, mul_right_comm]
    exact Ideal.mul_le_left
  have h_γ_cop_star : Ideal.span ({γ} : Set (𝓞 (P.E s))) ⊔
      Ideal.span ({star γ} : Set (𝓞 (P.E s))) = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_span_singleton_iff γ (star γ)).2 hγ_cop)
  obtain ⟨𝔪_γ, h𝔪_γ⟩ : ∃ 𝔪₀ : Modulus (P.E s), 𝔪₀.ideal = Ideal.span ({γ} : Set (𝓞 (P.E s))) :=
    ⟨{ ideal := Ideal.span {γ}
       ne_bot := fun h0 ↦ hγ_ne (Ideal.span_singleton_eq_bot.1 h0)
       not_le_star := fun v hv hv_st ↦ by
         have h_st : Ideal.span ({star γ} : Set (𝓞 (P.E s))) ≤ v.asIdeal := by
           rw [Ideal.span_singleton_le_iff_mem]
           exact mem_star_place.1 (hv_st (Ideal.subset_span rfl))
         exact v.isMaximal.ne_top (eq_top_iff.2 (h_γ_cop_star ▸ sup_le hv h_st)) }, rfl⟩
  let 𝔪_Aq : Modulus (P.E s) :=
    { ideal := I_A * I_q
      ne_bot := hIAIq_ne
      not_le_star := fun v hv hv_st ↦
        𝔪.not_le_star v (h_m_le_Aq.trans hv) (h_m_le_Aq.trans hv_st) }
  have h_γ_le_Aq : 𝔪_γ.ideal ≤ 𝔪_Aq.ideal := by
    rw [h𝔪_γ]; change Ideal.span {γ} ≤ I_A * I_q
    rw [← hγ_span]
    exact Ideal.mul_le_left
  have h_Aq_cop_𝔟 : (I_A * I_q) ⊔ 𝔟 = ⊤ := by
    rw [← Ideal.isCoprime_iff_sup_eq]
    have h_p_le_IA : Ideal.span {(p : 𝓞 (P.E s))} ≤ I_A :=
      (Ideal.span_singleton_le_iff_mem _).2 hfact.2.2.2.2.2.2.2.2.1
    have h_q_le_Iq : Ideal.span {(q : 𝓞 (P.E s))} ≤ I_q :=
      (Ideal.span_singleton_le_iff_mem _).2 (Ideal.subset_span (Set.mem_insert_of_mem _ rfl))
    have hc1 : I_A ⊔ 𝔟 = ⊤ := eq_top_iff.2 (by
      rw [sup_comm]; exact h𝔟_cop_p ▸ sup_le_sup le_rfl h_p_le_IA)
    have hc2 : I_q ⊔ 𝔟 = ⊤ := eq_top_iff.2 (by
      rw [sup_comm]; exact h𝔟_cop_q ▸ sup_le_sup le_rfl h_q_le_Iq)
    exact (Ideal.isCoprime_iff_sup_eq.2 hc1).mul_left (Ideal.isCoprime_iff_sup_eq.2 hc2)
  have : Finite (𝓞 (P.E s) ⧸ I_q) := Ideal.finiteQuotientOfFreeOfNeBot _ hIq_ne
  have : Finite (𝓞 (P.E s) ⧸ 𝔟) := Ideal.finiteQuotientOfFreeOfNeBot _ h𝔟_ne
  let : Fintype (𝓞 (P.E s) ⧸ I_q) := Fintype.ofFinite _
  let : Fintype (𝓞 (P.E s) ⧸ 𝔟) := Fintype.ofFinite _
  let e_γ : 𝔪_γ.ResidueRing ≃+* 𝔪_Aq.ResidueRing × (𝓞 (P.E s) ⧸ 𝔟) :=
    (Ideal.quotientEquivAlgOfEq ℤ (show 𝔪_γ.ideal = ⨅ i : Bool, if i then I_A * I_q else 𝔟 by
      rw [h𝔪_γ, iInf_bool_eq, ← hγ_span,
        Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 h_Aq_cop_𝔟)]
      simp only [Bool.false_eq_true, ite_true, ite_false])).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient (fun i : Bool ↦ if i then I_A * I_q else 𝔟) (by
        intro i j hij
        cases i <;> cases j
        · exact absurd rfl hij
        · exact (Ideal.isCoprime_iff_sup_eq.2 h_Aq_cop_𝔟).symm
        · exact Ideal.isCoprime_iff_sup_eq.2 h_Aq_cop_𝔟
        · exact absurd rfl hij) |>.trans
        { toFun := fun f ↦ (f true, f false)
          invFun := fun p i ↦ match i with | true => p.1 | false => p.2
          left_inv := fun f ↦ funext fun i ↦ by cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl })
  let e_Aq : 𝔪_Aq.ResidueRing ≃+* (𝓞 (P.E s) ⧸ I_A) × (𝓞 (P.E s) ⧸ I_q) :=
    (Ideal.quotientEquivAlgOfEq ℤ (show 𝔪_Aq.ideal = ⨅ i : Bool, if i then I_A else I_q by
      change I_A * I_q = ⨅ i : Bool, if i then I_A else I_q
      rw [iInf_bool_eq, Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.2 hfact.2.2.1)]
      simp only [Bool.false_eq_true, ite_true, ite_false]; rfl)).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient (fun i : Bool ↦ if i then I_A else I_q) (by
        intro i j hij
        cases i <;> cases j
        · exact absurd rfl hij
        · exact (Ideal.isCoprime_iff_sup_eq.2 hfact.2.2.1).symm
        · exact Ideal.isCoprime_iff_sup_eq.2 hfact.2.2.1
        · exact absurd rfl hij) |>.trans
        { toFun := fun f ↦ (f true, f false)
          invFun := fun p i ↦ match i with | true => p.1 | false => p.2
          left_inv := fun f ↦ funext fun i ↦ by cases i <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl })
  have h_Aq_le_IA : 𝔪_Aq.ideal ≤ I_A := Ideal.mul_le_left
  have h_Aq_le_Iq : 𝔪_Aq.ideal ≤ I_q := Ideal.mul_le_right
  have h_γ_le_𝔟 : 𝔪_γ.ideal ≤ 𝔟 := by rw [h𝔪_γ, ← hγ_span]; exact Ideal.mul_le_right
  have he_γ_fst (x : 𝔪_γ.ResidueRing) : (e_γ x).1 = Ideal.Quotient.factor h_γ_le_Aq x := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have he_γ_snd (x : 𝔪_γ.ResidueRing) : (e_γ x).2 = Ideal.Quotient.factor h_γ_le_𝔟 x := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have he_Aq_fst (x : 𝔪_Aq.ResidueRing) : (e_Aq x).1 = Ideal.Quotient.factor h_Aq_le_IA x := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  have he_Aq_snd (x : 𝔪_Aq.ResidueRing) : (e_Aq x).2 = Ideal.Quotient.factor h_Aq_le_Iq x := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x; rfl
  -- Step 2: Apply `exists_jetSeriesPi_modDatum_eq_smul` to `γ` at scale `s' τ = (Φ τ βE / Φ τ γ) * s_upper τ`.
  let s' : P.Φ s → ℂ := fun τ ↦ (Φ τ (βE : P.E s) / Φ τ (γ : P.E s)) * s_upper τ
  have h_s'_β (τ : P.Φ s) : Φ τ (γ : P.E s) * s' τ = Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ := by
    have hΦγ_ne : Φ τ (γ : P.E s) ≠ 0 := (map_ne_zero (Φ τ)).2 hγ_E_ne
    dsimp only [s', βE]
    rw [← mul_assoc, mul_div_cancel₀ _ hΦγ_ne]
    rfl
  let u_res : P.Φ s → ℂ := fun τ ↦
    Φ τ ((star γ : 𝓞 (P.E s)) : P.E s) * (Φ τ (βE : P.E s) / Φ τ (γ : P.E s))
  have hu_res_unit (τ : P.Φ s) : ‖ιₚ (u_res τ)‖ = 1 := by
    dsimp only [u_res]
    rw [map_mul, norm_mul, hstarγ_unit τ, hratio_unit τ, one_mul]
  have h_s'_star (τ : P.Φ s) : Φ τ (star γ : P.E s) * s' τ = u_res τ * s_upper τ := by
    dsimp only [s', u_res]
    rw [← mul_assoc]
    rfl
  obtain ⟨μ_γ, hμ_γ, h_mod_γ⟩ :=
    Space.exists_jetSeriesPi_modDatum_eq_smul (E := P.E s) (n := Unit) (n' := Unit)
      hγ_ne_star hγ_cop (𝔪 := 𝔪_γ) h𝔪_γ s'
  let sc_γ : ℂ := μ_γ / (Fintype.card (Matrix Unit Unit 𝔪_γ.ResidueRing) : ℂ)
  have hsc_γ_norm : ‖ιₚ sc_γ‖ = ‖ιₚ D_β‖⁻¹ := by
    have h1 := norm_iota_modDatum_scalar_eq_inv_prod_of_ne_zero (n := Unit) (n' := Unit)
      (p := p) hγ_ne (𝔪 := 𝔪_γ) h𝔪_γ hμ_γ
    simp only [Fintype.card_unique, mul_one, pow_one] at h1
    rw [show ‖ιₚ sc_γ‖ = ‖ιₚ (μ_γ / (Fintype.card (Matrix Unit Unit 𝔪_γ.ResidueRing) : ℂ))‖ from rfl,
      h1, hprod_norm]
    congr 2
  -- Step 3: Pick canonical lifts `r_q y_q` and `r_𝔟 y_𝔟`, define `v_q`, `v_𝔟`, and `F_𝔟`.
  have h_lift_γ (z : 𝔪_γ.ResidueRing) : ∃ (r₀ : Unit × Unit → P.E s)
      (hr₀ : r₀ ∈ idealLattice (P.E s) (Unit × Unit)),
      ∀ i : Unit × Unit, 𝔪_γ.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀ i⟩ = z := by
    obtain ⟨r₀, hr₀_lat, hr₀_red, -, -⟩ := h_mod_γ (fun _ _ ↦ z)
    exact ⟨r₀, hr₀_lat, hr₀_red⟩
  choose r_q hr_q_lat hr_q_red using fun y_q : 𝓞 (P.E s) ⧸ I_q ↦
    h_lift_γ (e_γ.symm (e_Aq.symm (0, y_q), 0))
  choose r_𝔟 hr_𝔟_lat hr_𝔟_red using fun y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟 ↦
    h_lift_γ (e_γ.symm (0, y_𝔟))
  let v_q (y_q : 𝓞 (P.E s) ⧸ I_q) : Unit × Unit → P.E s :=
    (star γ : P.E s) • ((γ : P.E s)⁻¹ • r_q y_q)
  let v_𝔟 (y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟) : Unit × Unit → P.E s :=
    (star γ : P.E s) • ((γ : P.E s)⁻¹ • r_𝔟 y_𝔟)
  let F_𝔟 : 𝒮 W₁ := ∑ y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟, W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem
  have hF_𝔟_fin : F_𝔟 ∈ W₁.finitePart :=
    Submodule.sum_mem _ fun y_𝔟 _ ↦ finHeisenbergOp_mem_finitePart _ W₁.vacElem_mem_finitePart
  -- Key zero-phase helper: `finHeisenbergOp (-((star γ / γ) • r₁))` depends ONLY on `r₁ mod γ`!
  have h_op_mod_γ {r₁ r₂ : Unit × Unit → P.E s}
      (hr₁ : r₁ ∈ idealLattice (P.E s) (Unit × Unit))
      (hr₂ : r₂ ∈ idealLattice (P.E s) (Unit × Unit))
      (hred : ∀ i, 𝔪_γ.reduction ⟨finiteImage r₁ i, mem_idealLattice.1 hr₁ i⟩ =
        𝔪_γ.reduction ⟨finiteImage r₂ i, mem_idealLattice.1 hr₂ i⟩) :
      W₁.finHeisenbergOp (finiteImage (-((star γ : P.E s) • ((γ : P.E s)⁻¹ • r₁)))) W₁.vacElem =
        W₁.finHeisenbergOp (finiteImage (-((star γ : P.E s) • ((γ : P.E s)⁻¹ • r₂)))) W₁.vacElem := by
    have hdiff : r₁ - r₂ ∈ (γ : P.E s) • idealLattice (P.E s) (Unit × Unit) := by
      rw [← idealMulLattice_span_singleton]
      intro i
      have h0 : 𝔪_γ.reduction (⟨finiteImage r₁ i, mem_idealLattice.1 hr₁ i⟩ -
          ⟨finiteImage r₂ i, mem_idealLattice.1 hr₂ i⟩) = 0 := by
        rw [map_sub, hred i, sub_self]
      exact ⟨⟨finiteImage r₁ i, mem_idealLattice.1 hr₁ i⟩ -
          ⟨finiteImage r₂ i, mem_idealLattice.1 hr₂ i⟩,
        h𝔪_γ ▸ 𝔪_γ.reduction_eq_zero_iff.1 h0, by simp [map_sub]⟩
    obtain ⟨w₀, hw₀_lat, hw₀_eq⟩ := hdiff
    let v₁ : Unit × Unit → P.E s := (star γ : P.E s) • ((γ : P.E s)⁻¹ • r₁)
    let v₂ : Unit × Unit → P.E s := (star γ : P.E s) • ((γ : P.E s)⁻¹ • r₂)
    have hv_diff : v₁ - v₂ = (star γ : P.E s) • w₀ := by
      ext i
      have h1 : (γ : P.E s) * w₀ i = r₁ i - r₂ i := congrFun hw₀_eq i
      simp only [v₁, v₂, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [← mul_sub, ← mul_sub, ← h1, inv_mul_cancel_left₀ hγ_E_ne]
    have h_lam_std : finiteImage (v₂ - v₁) ∈ stdLattice (P.E s) (Unit × Unit) := by
      have : v₂ - v₁ = -((star γ : P.E s) • w₀) := by rw [← hv_diff]; abel
      rw [this]
      exact mem_idealLattice.1 (neg_mem (smul_mem_idealLattice (coe_mem_Ô (star γ)) hw₀_lat))
    have h_eq_add : finiteImage (-v₁) = finiteImage (-v₂) + finiteImage (v₂ - v₁) := by
      rw [← map_add]; congr 1; ext i; simp; abel
    have h_phase1 : selfDualAddChar (P.E s)
        (star traceOneAdele * star (finiteImage (v₂ - v₁)) ⬝ᵥ finiteImage (-v₂)) = 1 := by
      refine selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) (sum_mem fun i _ ↦ ?_))
      have h1 : finiteImage (v₂ - v₁) i =
          algebraMap (P.E s) (𝔸f (P.E s)) (-(star γ : P.E s)) * finiteImage w₀ i := by
        have hsub : v₂ - v₁ = (-(star γ : P.E s)) • w₀ := by
          rw [← neg_sub, hv_diff, neg_smul]
        rw [hsub, map_smul, Pi.smul_apply, Algebra.smul_def]
      have h2 : finiteImage (-v₂) i =
          algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) * finiteImage r₂ i := by
        have hv2 : -v₂ = (-((star γ : P.E s) * (γ : P.E s)⁻¹)) • r₂ := by
          ext j; simp only [v₂, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv2, map_smul, Pi.smul_apply, Algebra.smul_def]
      change star (finiteImage (v₂ - v₁) i) * finiteImage (-v₂) i ∈ Ô (P.E s)
      rw [h1, h2, star_mul', star_algebraMap_finAdele]
      have h_alg : star (-(star γ : P.E s)) * (-((star γ : P.E s) * (γ : P.E s)⁻¹)) =
          (star γ : P.E s) := by
        rw [star_neg, star_star]
        field_simp [hγ_E_ne]
      have h_rearr :
          (algebraMap (P.E s) (𝔸f (P.E s)) (star (-(star γ : P.E s))) * star (finiteImage w₀ i)) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) * finiteImage r₂ i) =
          algebraMap (P.E s) (𝔸f (P.E s)) (star γ : P.E s) *
            (star (finiteImage w₀ i) * finiteImage r₂ i) := by
        calc (algebraMap (P.E s) (𝔸f (P.E s)) (star (-(star γ : P.E s))) * star (finiteImage w₀ i)) *
              (algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) * finiteImage r₂ i)
            = (algebraMap (P.E s) (𝔸f (P.E s)) (star (-(star γ : P.E s))) *
                algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
              (star (finiteImage w₀ i) * finiteImage r₂ i) := by ring
          _ = algebraMap (P.E s) (𝔸f (P.E s)) (star γ : P.E s) *
              (star (finiteImage w₀ i) * finiteImage r₂ i) := by rw [← map_mul, h_alg]
      rw [h_rearr]
      exact mul_mem (coe_mem_Ô (star γ))
        (mul_mem (star_mem_Ô (mem_idealLattice.1 hw₀_lat i)) (mem_idealLattice.1 hr₂ i))
    have h_comp := W₁.finHeisenbergOp_finHeisenbergOp (finiteImage (-v₂)) (finiteImage (v₂ - v₁)) W₁.vacElem
    rw [finHeisenbergOp_vacElem h_lam_std, ← h_eq_add, h_phase1, one_smul] at h_comp
    exact h_comp.symm
  -- Zero-phase factorization `finHeisenbergOp (-(v_q + v_𝔟)) = finHeisenbergOp (-v_q) ∘ finHeisenbergOp (-v_𝔟)`.
  have h_op_split (y_q : 𝓞 (P.E s) ⧸ I_q) (y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟) :
      W₁.finHeisenbergOp (finiteImage (-(v_q y_q + v_𝔟 y_𝔟))) W₁.vacElem =
        W₁.finHeisenbergOp (finiteImage (-v_q y_q))
          (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) := by
    have h_add : finiteImage (-(v_q y_q + v_𝔟 y_𝔟)) =
        finiteImage (-v_q y_q) + finiteImage (-v_𝔟 y_𝔟) := by
      rw [← map_add]; congr 1; ext i; simp; abel
    have h_ph : selfDualAddChar (P.E s)
        (star traceOneAdele * star (finiteImage (-v_𝔟 y_𝔟)) ⬝ᵥ finiteImage (-v_q y_q)) = 1 := by
      refine selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem) (sum_mem fun i _ ↦ ?_))
      have h1 : finiteImage (-v_𝔟 y_𝔟) i =
          algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) *
            finiteImage (r_𝔟 y_𝔟) i := by
        have hv : -v_𝔟 y_𝔟 = (-((star γ : P.E s) * (γ : P.E s)⁻¹)) • r_𝔟 y_𝔟 := by
          ext j; simp only [v_𝔟, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv, map_smul, Pi.smul_apply, Algebra.smul_def]
      have h2 : finiteImage (-v_q y_q) i =
          algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) *
            finiteImage (r_q y_q) i := by
        have hv : -v_q y_q = (-((star γ : P.E s) * (γ : P.E s)⁻¹)) • r_q y_q := by
          ext j; simp only [v_q, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv, map_smul, Pi.smul_apply, Algebra.smul_def]
      change star (finiteImage (-v_𝔟 y_𝔟) i) * finiteImage (-v_q y_q) i ∈ Ô (P.E s)
      rw [h1, h2, star_mul', star_algebraMap_finAdele]
      have hstar_γ_ne : star (γ : P.E s) ≠ 0 := star_ne_zero.2 hγ_E_ne
      have h_alg : star (-((star γ : P.E s) * (γ : P.E s)⁻¹)) *
          (-((star γ : P.E s) * (γ : P.E s)⁻¹)) = 1 := by
        rw [star_neg, star_mul', star_inv₀, star_star]
        field_simp [hγ_E_ne, hstar_γ_ne]
      have hm : algebraMap (P.E s) (𝔸f (P.E s)) (star (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
          algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) = 1 := by
        rw [← map_mul, h_alg, map_one]
      have h_rearr :
          (algebraMap (P.E s) (𝔸f (P.E s)) (star (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
              star (finiteImage (r_𝔟 y_𝔟) i)) *
            (algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) *
              finiteImage (r_q y_q) i) =
          star (finiteImage (r_𝔟 y_𝔟) i) * finiteImage (r_q y_q) i := by
        calc (algebraMap (P.E s) (𝔸f (P.E s)) (star (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
                star (finiteImage (r_𝔟 y_𝔟) i)) *
              (algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹)) *
                finiteImage (r_q y_q) i)
            = (algebraMap (P.E s) (𝔸f (P.E s)) (star (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
                algebraMap (P.E s) (𝔸f (P.E s)) (-((star γ : P.E s) * (γ : P.E s)⁻¹))) *
              (star (finiteImage (r_𝔟 y_𝔟) i) * finiteImage (r_q y_q) i) := by ring
          _ = star (finiteImage (r_𝔟 y_𝔟) i) * finiteImage (r_q y_q) i := by rw [hm, one_mul]
      rw [h_rearr]
      exact mul_mem (star_mem_Ô (mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i))
        (mem_idealLattice.1 (hr_q_lat y_q) i)
    have h_comp := W₁.finHeisenbergOp_finHeisenbergOp (finiteImage (-v_q y_q))
      (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem
    rw [← h_add, h_ph, one_smul] at h_comp
    exact h_comp.symm
  -- Step 4: Exact partial-Fourier jet identity for EVERY `y_q : 𝓞 (P.E s) ⧸ I_q`!
  have h_partial_jet (y_q : 𝓞 (P.E s) ⧸ I_q) :
      W₁.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
          (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪_Aq
            (Pi.single (fun _ _ ↦ e_Aq.symm (0, y_q)) 1) Fock.vacVector) =
        sc_γ • W₁.jetSeriesPi (fun τ ↦ u_res τ * s_upper τ)
          (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟) := by
    let y_Aq : Matrix Unit Unit 𝔪_Aq.ResidueRing := fun _ _ ↦ e_Aq.symm (0, y_q)
    rw [modDatum_eq_sum_filter_factor (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) h_γ_le_Aq y_Aq]
    let fib : Finset (Matrix Unit Unit 𝔪_γ.ResidueRing) :=
      Finset.univ.filter (fun y₀ : Matrix Unit Unit 𝔪_γ.ResidueRing ↦
        y₀.map (Ideal.Quotient.factor h_γ_le_Aq) = y_Aq)
    let toFib : (𝓞 (P.E s) ⧸ 𝔟) ↪ Matrix Unit Unit 𝔪_γ.ResidueRing :=
      ⟨fun y_𝔟 _ _ ↦ e_γ.symm (e_Aq.symm (0, y_q), y_𝔟), fun y₁ y₂ h ↦ by
        have h1 := congrArg e_γ (congrFun (congrFun h ()) ())
        simpa using congrArg Prod.snd h1⟩
    have hfib_eq : fib = Finset.univ.map toFib := by
      ext M
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, toFib]
      constructor
      · intro hM
        refine ⟨(e_γ (M () ())).2, ?_⟩
        ext i j; cases i; cases j
        apply e_γ.injective
        change e_γ (e_γ.symm (e_Aq.symm (0, y_q), (e_γ (M () ())).2)) = e_γ (M () ())
        rw [RingEquiv.apply_symm_apply]
        apply Prod.ext
        · rw [he_γ_fst]
          exact (congrFun (congrFun hM ()) ()).symm
        · rfl
      · rintro ⟨y_𝔟, rfl⟩
        ext i j; cases i; cases j
        change Ideal.Quotient.factor h_γ_le_Aq (e_γ.symm (e_Aq.symm (0, y_q), y_𝔟)) = e_Aq.symm (0, y_q)
        rw [← he_γ_fst, RingEquiv.apply_symm_apply]
    change W₁.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
        (∑ y₀ ∈ fib, modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪_γ
          (Pi.single y₀ 1) Fock.vacVector) = _
    rw [hfib_eq, Finset.sum_map, map_sum]
    have h_sc_fun : (fun τ : P.Φ s ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ) =
        fun τ ↦ Φ τ (γ : P.E s) * s' τ := funext fun τ ↦ (h_s'_β τ).symm
    have h_u_fun : (fun τ : P.Φ s ↦ u_res τ * s_upper τ) =
        fun τ ↦ Φ τ (star γ : P.E s) * s' τ := funext fun τ ↦ (h_s'_star τ).symm
    rw [h_sc_fun, h_u_fun]
    have h_term (y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟) :
        W₁.jetSeriesPi (fun τ ↦ Φ τ (γ : P.E s) * s' τ)
            (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪_γ
              (Pi.single (toFib y_𝔟) 1) Fock.vacVector) =
          sc_γ • W₁.jetSeriesPi (fun τ ↦ Φ τ (star γ : P.E s) * s' τ)
            (W₁.finHeisenbergOp (finiteImage (-v_q y_q))
              (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem)) := by
      obtain ⟨r₀, hr₀_lat, hr₀_red, -, h_ser⟩ := h_mod_γ (toFib y_𝔟)
      rw [h_ser]
      have h_same_red : ∀ i : Unit × Unit,
          𝔪_γ.reduction ⟨finiteImage r₀ i, mem_idealLattice.1 hr₀_lat i⟩ =
            𝔪_γ.reduction ⟨finiteImage (r_q y_q + r_𝔟 y_𝔟) i,
              mem_idealLattice.1 (add_mem (hr_q_lat y_q) (hr_𝔟_lat y_𝔟)) i⟩ := by
        intro i
        have hadd_sub : (⟨finiteImage (r_q y_q + r_𝔟 y_𝔟) i,
              mem_idealLattice.1 (add_mem (hr_q_lat y_q) (hr_𝔟_lat y_𝔟)) i⟩ : Ô (P.E s)) =
            ⟨finiteImage (r_q y_q) i, mem_idealLattice.1 (hr_q_lat y_q) i⟩ +
            ⟨finiteImage (r_𝔟 y_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i⟩ :=
          Subtype.ext (by simp [map_add])
        rw [hr₀_red i, hadd_sub, map_add, hr_q_red y_q i, hr_𝔟_red y_𝔟 i, ← map_add]
        rcases i with ⟨⟨⟩, ⟨⟩⟩
        change e_γ.symm (e_Aq.symm (0, y_q), y_𝔟) = _
        congr 1; ext <;> simp
      have h_eq_op : W₁.finHeisenbergOp (finiteImage (-((star γ : P.E s) • ((γ : P.E s)⁻¹ • r₀)))) W₁.vacElem =
          W₁.finHeisenbergOp (finiteImage (-v_q y_q))
            (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) := by
        rw [h_op_mod_γ hr₀_lat (add_mem (hr_q_lat y_q) (hr_𝔟_lat y_𝔟)) h_same_red]
        have h_vadd : (star γ : P.E s) • ((γ : P.E s)⁻¹ • (r_q y_q + r_𝔟 y_𝔟)) = v_q y_q + v_𝔟 y_𝔟 := by
          simp [v_q, v_𝔟, smul_add]
        rw [h_vadd, h_op_split y_q y_𝔟]
      rw [h_eq_op]
    simp_rw [h_term]
    rw [← Finset.smul_sum, ← map_sum, ← map_sum]
  -- Step 5: `G_𝔟 z := a * entireTheta F_𝔟 (unitProdEquiv ((r : ℂ)⁻¹ • z))` lies in `B_𝔟.thetaSpace χ_𝔟`
  --         and has `B_𝔟.thetaNorm (padicPlaceValuation p) G_𝔟 = 1`!
  let G_vac : (P.Φ s × Unit → ℂ) → ℂ := fun z ↦ a * entireTheta W₁.vacElem (unitProdEquiv (P.E s) z)
  let G_𝔟 : (P.Φ s × Unit → ℂ) → ℂ :=
    fun z ↦ a * entireTheta F_𝔟 (unitProdEquiv (P.E s) ((r : ℂ)⁻¹ • z))
  -- Membership helpers for `r_𝔟`, `v_𝔟`, `r_q`, `v_q` in ideal lattices.
  have hr_𝔟_mem_IAIq (y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟) :
      r_𝔟 y_𝔟 ∈ idealMulLattice (P.E s) (Unit × Unit) (I_A * I_q) := by
    intro i
    have h0 : 𝔪_Aq.reduction ⟨finiteImage (r_𝔟 y_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i⟩ = 0 := by
      have h1 := Modulus.factor_reduction (𝔪 := 𝔪_Aq) (𝔫 := 𝔪_γ)
        ⟨finiteImage (r_𝔟 y_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i⟩ h_γ_le_Aq
      rw [← h1, ← he_γ_fst, hr_𝔟_red y_𝔟 i, RingEquiv.apply_symm_apply]
    exact ⟨⟨finiteImage (r_𝔟 y_𝔟) i, mem_idealLattice.1 (hr_𝔟_lat y_𝔟) i⟩,
      𝔪_Aq.reduction_eq_zero_iff.1 h0, rfl⟩
  have h_r_v𝔟_mem_J𝔟 (y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟) :
      (r : P.E s) • v_𝔟 y_𝔟 ∈ idealMulLattice (P.E s) (Unit × Unit) J_𝔟 := by
    have hstar_γ : Ideal.span ({star γ} : Set (𝓞 (P.E s))) =
        starIdeal I_A * starIdeal I_q * starIdeal 𝔟 := by
      have h1 : starIdeal (Ideal.span ({γ} : Set (𝓞 (P.E s)))) = Ideal.span {star γ} := by
        rw [starIdeal, Ideal.map_span, Set.image_singleton]; rfl
      rw [← h1, ← hγ_span]
      simp only [starIdeal, Ideal.map_mul]
      rfl
    have hle : Ideal.span ({(r : 𝓞 (P.E s)) * star γ} : Set (𝓞 (P.E s))) * (I_A * I_q) ≤
        Ideal.span ({γ} : Set (𝓞 (P.E s))) * J_𝔟 := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← h𝔟_mul, hstar_γ, ← hγ_span]
      have hre : 𝔟 * 𝔟_compl * (starIdeal I_A * starIdeal I_q * starIdeal 𝔟) * (I_A * I_q) =
          (I_A * I_q * 𝔟) * J_𝔟 * (starIdeal I_A * starIdeal I_q) := by
        dsimp only [J_𝔟]; ring
      rw [hre]; exact Ideal.mul_le_left
    have hdiv := mem_idealMulLattice_div (B := J_𝔟) (a := (r : 𝓞 (P.E s)) * star γ) (b := γ) hγ_ne hle
      (hr_𝔟_mem_IAIq y_𝔟)
    convert hdiv using 1
    ext i
    simp only [v_𝔟, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hG_𝔟_mem : G_𝔟 ∈ B_𝔟.thetaSpace χ_𝔟 :=
    mixedRow_G_b_mem_thetaSpace (E := P.E s) a I_A I_q 𝔟 𝔟_compl hr_pr h𝔟_ne h𝔟_mul hJ𝔟_mul
      hγ_ne hγ_cop hγ_span 𝔪_γ h𝔪_γ e_γ r_𝔟 hr_𝔟_lat hr_𝔟_red h_r_v𝔟_mem_J𝔟
  have hG_𝔟_norm : B_𝔟.thetaNorm (padicPlaceValuation p) G_𝔟 = 1 :=
    mixedRow_G_b_thetaNorm_eq_one (E := P.E s) a h_vac_norm I_A I_q 𝔟 𝔟_compl hr_pr hrp
      h𝔟_ne hr_abs h𝔟_mul hJ𝔟_mul hγ_ne hγ_cop 𝔪_γ h𝔪_γ e_γ r_𝔟 hr_𝔟_lat hr_𝔟_red h_r_v𝔟_mem_J𝔟
      hG_𝔟_mem
  have hr_c_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr_pr.ne_zero
  have h_herm_𝔟 := isHermitianAction_cmScaledFockForm (E := P.E s) h_r2_pos hJ𝔟_mul
  have h_semi_val (u : Unit × Unit → 𝔸f (P.E s)) : padicPlaceValuation p (stdLattice.semichar u) = 1 := by
    obtain ⟨m, hm, hpow⟩ := (stdLattice.isOfFinOrder_semichar u).exists_pow_eq_one
    exact ThetaTori.valuation_eq_one_of_pow_eq_one hm.ne' hpow
  have hLint_le_L𝔟 : L_int ≤ L_𝔟_int := by
    rintro _ ⟨γ₀, hγ₀, rfl⟩
    refine ⟨γ₀, fun i ↦ ?_, rfl⟩
    obtain ⟨u_i, hu_mem, hu_eq⟩ := hγ₀ i
    exact ⟨u_i, Ideal.map_mono Ideal.mul_le_right hu_mem, hu_eq⟩
  have hqH_eq_B𝔟 : (q • H_int : RealComplexForm (P.Φ s × Unit → ℂ)) =
      (B_𝔟 : RealComplexForm (P.Φ s × Unit → ℂ)) :=
    q_nsmul_cmScaledFockForm_eq hq_pr.ne_zero L_int
  have hχq_eq_χ𝔟 : χ_int ^ q = χ_𝔟 := cmScaledFockMultiplier_pow_q_eq hq_pr.ne_zero
  have h_G𝔟_mem_qH : G_𝔟 ∈ (q • H_int).thetaSpace (χ_int ^ q) := by
    refine ⟨hG_𝔟_mem.1, fun l hl z ↦ ?_⟩
    rw [hχq_eq_χ𝔟]
    simpa only [hqH_eq_B𝔟] using hG_𝔟_mem.2 l (hLint_le_L𝔟 hl) z
  have h_tor_eq : ThetaTori.torsionPoints L_int = ThetaTori.torsionPoints L_𝔟_int := by
    ext z
    constructor
    · rintro ⟨m, hm, hmz⟩; exact ⟨m, hm, hLint_le_L𝔟 hmz⟩
    · rintro ⟨m, hm, hmz⟩
      refine ⟨m * q, mul_ne_zero hm hq_pr.ne_zero, ?_⟩
      obtain ⟨γ₀, hγ₀, hγ₀_eq⟩ := hmz
      have hq_mem_starIq : (q : 𝓞 (P.E s)) ∈ starIdeal I_q :=
        (Ideal.mul_le_left (I := starIdeal I_q) (J := I_q))
          ((mul_comm I_q (starIdeal I_q) ▸ hfact.2.2.2.2.1) ▸ Ideal.subset_span rfl)
      have h_mul_eq : (m * q) • z = realImage ((q : P.E s) • γ₀) := by
        rw [mul_comm, mul_smul, ← hγ₀_eq]
        have hq_sm : (q : P.E s) • γ₀ = q • γ₀ := by ext u; simp [nsmul_eq_mul]
        rw [hq_sm]
        change q • realImageHom γ₀ = realImageHom (q • γ₀)
        rw [map_nsmul]
      rw [h_mul_eq]
      refine ⟨(q : P.E s) • γ₀, fun i ↦ ?_, rfl⟩
      obtain ⟨u_i, hu_mem, hu_eq⟩ := hγ₀ i
      refine ⟨algebraMap (𝓞 (P.E s)) (Ô (P.E s)) (q : 𝓞 (P.E s)) * u_i, ?_, ?_⟩
      · rw [show J_int = starIdeal I_q * J_𝔟 from rfl, Ideal.map_mul]
        exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hq_mem_starIq) hu_mem
      · rw [Subring.coe_mul, hu_eq, map_smul, Pi.smul_apply, Algebra.smul_def]; rfl
  have h_G𝔟_norm_qH : (q • H_int).thetaNorm (padicPlaceValuation p) G_𝔟 = 1 := by
    have h_iSup : (q • H_int).thetaNorm (padicPlaceValuation p) G_𝔟 =
        B_𝔟.thetaNorm (padicPlaceValuation p) G_𝔟 := by
      let e_t : ThetaTori.torsionPoints L_int ≃ ThetaTori.torsionPoints L_𝔟_int :=
        Equiv.subtypeEquivRight fun x ↦ by rw [h_tor_eq]
      change iSup ((q • H_int).sizeAt (padicPlaceValuation p) G_𝔟) =
        iSup (B_𝔟.sizeAt (padicPlaceValuation p) G_𝔟)
      rw [← e_t.iSup_comp]
      refine iSup_congr fun t ↦ ?_
      change padicPlaceValuation p ((q • H_int).thetaShift t.1 G_𝔟 0) =
        padicPlaceValuation p (B_𝔟.thetaShift t.1 G_𝔟 0)
      rw [show (q • H_int).thetaShift t.1 G_𝔟 0 = B_𝔟.thetaShift t.1 G_𝔟 0 from by
        simp [RealComplexForm.thetaShift_apply, hqH_eq_B𝔟]]
    rw [h_iSup, hG_𝔟_norm]
  have hIA_cop_𝔟 : I_A ⊔ 𝔟 = ⊤ := eq_top_iff.2 (by
    rw [sup_comm]
    exact h𝔟_cop_p ▸ sup_le_sup le_rfl
      ((Ideal.span_singleton_le_iff_mem _).2 hfact.2.2.2.2.2.2.2.2.1))
  have h_dual_coset (u : P.Φ s × Unit → ℂ) (hu : u ∈ (q • H_int).dualLattice) :
      ∃ (y_q : 𝓞 (P.E s) ⧸ I_q) (l : P.Φ s × Unit → ℂ),
        l ∈ L_𝔟_int ∧
        u = (r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l :=
    mixedRow_dualLattice_coset (E := P.E s) I_A I_q 𝔟 𝔟_compl hq_pr hr_pr hrq hIA_ne hIq_ne
      (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)) hfact.2.2.2.2.1 h𝔟_mul hIA_cop_𝔟
      hJint_mul hγ_ne hγ_cop hγ_span 𝔪_γ 𝔪_Aq h𝔪_γ rfl h_γ_le_Aq h_Aq_le_IA h_Aq_le_Iq h_γ_le_𝔟
      e_γ e_Aq he_γ_fst he_γ_snd he_Aq_fst he_Aq_snd r_q hr_q_lat hr_q_red u hu
  -- Apply `NormalGeneration.mem_of_mem_normBall` on `(L_int, q • H_int, χ_int ^ q)`!
  have h_G_int : ThetaTori.HasGoodReduction (q • H_int) (χ_int ^ q) (padicPlaceValuation p) 2 := by
    have h_one_L : ((1 : ℕ) : ℤ) • L_int = L_int := by ext x; simp
    have h := hasGoodReduction_nsmul_cmRealIdealLattice (E := P.E s) hsplit_p h_qr2_pos one_ne_zero
      (by simp [hp.out.ne_one]) hq_pr.ne_zero (fun h ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp.out hq_pr).1 h))
      one_lt_two (fun h2 ↦ hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h2)) hJint_mul
    rw [h_one_L] at h
    exact h
  let M_span : Submodule (padicPlaceValuation p).valuationSubring ((P.Φ s × Unit → ℂ) → ℂ) :=
    Submodule.span (padicPlaceValuation p).valuationSubring
      (Set.range fun y_q : 𝓞 (P.E s) ⧸ I_q ↦
        B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ()))) G_𝔟)
  have h_dual_in_M : ∀ u ∈ (q • H_int).dualLattice, (q • H_int).thetaShift u G_𝔟 ∈ M_span := by
    intro u hu
    obtain ⟨y_q, l, hl_mem, rfl⟩ := h_dual_coset u hu
    have h_sh_direct : ∃ ζ : ℂ, padicPlaceValuation p ζ = 1 ∧
        (q • H_int).thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l) G_𝔟 =
          ζ • B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ()))) G_𝔟 := by
      have h_b_tor : (r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) ∈
          ThetaTori.torsionPoints L_𝔟_int := by
        refine ⟨q, hq_pr.ne_zero, ?_⟩
        have hqu : q • ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l) ∈ L_𝔟_int := by
          apply hLint_le_L𝔟
          change q • ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l) ∈
            cmRealIdealLattice (P.E s) J_int
          rw [← dualLattice_cmScaledFockForm_eq_self h_qr2_pos hJint_mul]
          exact ThetaTori.mem_dualLattice_nsmul.mp hu
        have hql : q • l ∈ L_𝔟_int := L_𝔟_int.nsmul_mem hl_mem q
        have hsub := sub_mem hqu hql
        rwa [smul_add, add_sub_cancel_right] at hsub
      have hl_tor : l ∈ ThetaTori.torsionPoints L_𝔟_int := ⟨1, one_ne_zero, by simpa using hl_mem⟩
      let ζ₁ : ℂ := Complex.exp (Real.pi * Complex.I *
        B_𝔟.riemannForm l ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ()))))
      have hζ₁_val : padicPlaceValuation p ζ₁ = 1 :=
        h_herm_𝔟.isAppellHumbert.valuation_exp_riemannForm ⟨l, hl_tor⟩
          ⟨(r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())), h_b_tor⟩
      have hχl_val : padicPlaceValuation p (χ_𝔟 l) = 1 := by
        obtain ⟨m, hm, hpow⟩ := h_herm_𝔟.isAmpleType.finite_order
        exact ThetaTori.valuation_eq_one_of_pow_eq_one hm (hpow l hl_mem)
      refine ⟨ζ₁ * χ_𝔟 l, by rw [map_mul, hζ₁_val, hχl_val, one_mul], ?_⟩
      have h_eq_form : (q • H_int).thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l) G_𝔟 =
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())) + l) G_𝔟 := by
        ext z; simp [RealComplexForm.thetaShift_apply, hqH_eq_B𝔟]
      rw [h_eq_form]
      exact thetaShift_add_mem_lattice_eq h_herm_𝔟.isAppellHumbert hG_𝔟_mem hl_mem
    obtain ⟨ζ, hζ_val, hζ_eq⟩ := h_sh_direct
    rw [hζ_eq]
    exact M_span.smul_mem ⟨ζ, hζ_val.le⟩ (Submodule.subset_span ⟨y_q, rfl⟩)
  -- Express Taylor series of each generator `B_𝔟.thetaShift (r • v_q y_q) G_𝔟` in terms of `jetSeriesPi`!
  have h_gen_tay (y_q : 𝓞 (P.E s) ⧸ I_q) :
      New.IsLineTaylor
        (fun z : P.Φ s → ℂ ↦
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ()))) G_𝔟
            (fun x ↦ s_upper x.1 * z x.1))
        ((stdLattice.semichar (finiteImage (v_q y_q)))⁻¹ •
          (a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
              (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)))) := by
    have h_fn : (fun z : P.Φ s → ℂ ↦
          B_𝔟.thetaShift ((r : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ()))) G_𝔟
            (fun x ↦ s_upper x.1 * z x.1)) =
        (stdLattice.semichar (finiteImage (v_q y_q)))⁻¹ • (a • fun z : P.Φ s → ℂ ↦
          entireTheta (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)
            (fun x : P.Φ s × Unit × Unit ↦ ((r : ℂ)⁻¹ * s_upper x.1) * z x.1)) := by
      ext z
      let G_F : (P.Φ s × Unit → ℂ) → ℂ := fun w ↦ a * entireTheta F_𝔟 (unitProdEquiv (P.E s) w)
      change (cmScaledFockForm (P.E s) (w.q ^ 2) L_𝔟_int).thetaShift
          ((w.q : ℂ) • realImage (fun _ : Unit ↦ v_q y_q ((), ())))
          (fun w₁ ↦ G_F ((w.q : ℂ)⁻¹ • w₁)) (fun x ↦ s_upper x.1 * z x.1) = _
      rw [thetaShift_cmScaledFockForm_sq_rescale hr_pr.ne_zero L_𝔟_int]
      let f_et : (P.Φ s × Unit × Unit → ℂ) → ℂ := fun u ↦ a * entireTheta F_𝔟 u
      change (fockForm (P.Φ s × Unit)).thetaShift (realImage (fun _ : Unit ↦ v_q y_q ((), ())))
          (fun w ↦ f_et (unitProdEquiv (P.E s) w)) ((w.q : ℂ)⁻¹ • fun x ↦ s_upper x.1 * z x.1) = _
      rw [thetaShift_unitProdEquiv, realImage_unitProdEquiv]
      dsimp only [f_et]
      have h_et := congrFun (W₁.entireTheta_finHeisenbergOp (-v_q y_q) F_𝔟)
        (unitProdEquiv (P.E s) ((r : ℂ)⁻¹ • fun x : P.Φ s × Unit ↦ s_upper x.1 * z x.1))
      rw [neg_neg, signedShift_apply] at h_et
      have h_semi_ne : stdLattice.semichar (finiteImage (v_q y_q)) ≠ 0 := by
        rw [semichar_finiteImage_eq_exp]; exact Complex.exp_ne_zero _
      have h_arg : unitProdEquiv (P.E s) ((r : ℂ)⁻¹ • fun x : P.Φ s × Unit ↦ s_upper x.1 * z x.1) =
          fun x : P.Φ s × Unit × Unit ↦ ((r : ℂ)⁻¹ * s_upper x.1) * z x.1 := by
        ext ⟨τ, u₁, u₂⟩; cases u₁; cases u₂; simp [unitProdEquiv]; ring
      rw [h_arg] at h_et ⊢
      change (fockForm (P.Φ s × Unit × Unit)).thetaShift (realImage (v_q y_q))
          (fun w ↦ a * entireTheta F_𝔟 w) _ = _
      have h_a : (fockForm (P.Φ s × Unit × Unit)).thetaShift (realImage (v_q y_q))
            (fun w ↦ a * entireTheta F_𝔟 w) =
          a • (fockForm (P.Φ s × Unit × Unit)).thetaShift (realImage (v_q y_q)) (entireTheta F_𝔟) :=
        map_smul _ a (entireTheta F_𝔟)
      rw [h_a]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h_et]
      field_simp [h_semi_ne]
      simp only [Pi.smul_apply, smul_eq_mul, ratShift]
      ring
    rw [h_fn]
    have h_diff_base : Differentiable ℂ (fun z : P.Φ s → ℂ ↦
        entireTheta (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)
          (fun x : P.Φ s × Unit × Unit ↦ ((r : ℂ)⁻¹ * s_upper x.1) * z x.1)) := by
      have h1 := W₁.entireTheta_finHeisenbergOp (-v_q y_q) F_𝔟
      have h_dF : Differentiable ℂ (entireTheta (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)) := by
        rw [h1, neg_neg]
        have h_diff_F : Differentiable ℂ (entireTheta F_𝔟) := by
          change Differentiable ℂ (entireTheta (∑ y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟,
            W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem))
          rw [← W₁.entireThetaHom_apply, map_sum]
          have h_fn_sum : (∑ y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟, W₁.entireThetaHom (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem)) =
              fun z ↦ ∑ y_𝔟 : 𝓞 (P.E s) ⧸ 𝔟, entireTheta (W₁.finHeisenbergOp (finiteImage (-v_𝔟 y_𝔟)) W₁.vacElem) z :=
            funext fun z ↦ Finset.sum_apply z _ _
          rw [h_fn_sum]
          refine Differentiable.fun_sum (u := Finset.univ) fun y_𝔟 _ ↦ ?_
          rw [W₁.entireTheta_finHeisenbergOp, neg_neg]
          have h_fn : signedShift (v_𝔟 y_𝔟) (entireTheta W₁.vacElem) =
              fun z ↦ stdLattice.semichar (finiteImage (v_𝔟 y_𝔟)) *
                (Complex.exp (-(fockForm (P.Φ s × (Unit × Unit)) (realImage (v_𝔟 y_𝔟)) z +
                  fockForm (P.Φ s × (Unit × Unit)) (realImage (v_𝔟 y_𝔟)) (realImage (v_𝔟 y_𝔟)) / 2)) *
                  entireTheta W₁.vacElem (z + realImage (v_𝔟 y_𝔟))) :=
            funext fun z ↦ by
              rw [signedShift_apply, Pi.smul_apply, smul_eq_mul, ratShift, RealComplexForm.thetaShift_apply]
              congr 3; ring
          rw [h_fn]
          exact (((Complex.differentiable_exp.comp
            (((differentiable_fockForm_apply (realImage (v_𝔟 y_𝔟))).add (differentiable_const _)).neg)).mul
            (W₁.isThetaFunction_vacElem.1.comp (differentiable_id.add (differentiable_const _)))).const_mul _)
        rw [show (signedShift (v_q y_q) (entireTheta F_𝔟)) =
            fun z ↦ stdLattice.semichar (finiteImage (v_q y_q)) *
              (Complex.exp (-(fockForm (P.Φ s × (Unit × Unit)) (realImage (v_q y_q)) z +
                fockForm (P.Φ s × (Unit × Unit)) (realImage (v_q y_q)) (realImage (v_q y_q)) / 2)) *
                entireTheta F_𝔟 (z + realImage (v_q y_q))) from
            funext fun z ↦ by
              rw [signedShift_apply, Pi.smul_apply, smul_eq_mul, ratShift, RealComplexForm.thetaShift_apply]
              congr 3; ring]
        exact ((Complex.differentiable_exp.comp
          (((differentiable_fockForm_apply (realImage (v_q y_q))).add (differentiable_const _)).neg)).mul
          (h_diff_F.comp (differentiable_id.add (differentiable_const _)))).const_mul _
      exact h_dF.comp (differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _)
    exact isLineTaylor_smul_aux _ (h_diff_base.const_smul a)
      (isLineTaylor_smul_aux a h_diff_base
        (isLineTaylor_entireTheta_eq_rename_jetSeriesPi (E := P.E s) (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
          (finHeisenbergOp_mem_finitePart _ hF_𝔟_fin)))
  -- Every `M` in `h_L_int_surj` lies in `M_span`, hence its `D`-jet lies in the `valRingCp p`-span of the `y_q`-generators!
  have h_in_span_r : JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p)
        {v : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
          ∃ F ∈ Set.range (fun y_q : 𝓞 (P.E s) ⧸ I_q ↦
              a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
                  (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟))),
            v = JetModuleCriterion.jetTrunc D (F.map ιₚ)} := by
    refine Submodule.span_le.2 ?_ (h_L_int_surj α)
    rintro _ ⟨M, S_M, hM_mem, hM_norm, hM_tay, rfl⟩
    have hM_in : M ∈ M_span := by
      refine h_G_int.mem_of_mem_normBall h_G𝔟_mem_qH le_rfl h_G_int.isAppellHumbert h_G𝔟_mem_qH
        hM_mem h_dual_in_M ?_
      rw [h_G_int.mem_normBall, h_G𝔟_norm_qH]
      exact ⟨hM_mem, hM_norm⟩
    have h_lin_diff : Differentiable ℂ (fun z : P.Φ s → ℂ ↦ fun x : P.Φ s × Unit ↦ s_upper x.1 * z x.1) :=
      differentiable_pi.2 fun x ↦ (differentiable_apply x.1).const_mul _
    have h_span_tay : ∀ f ∈ M_span,
        Differentiable ℂ f ∧
        ∃ S_f : MvPowerSeries (P.Φ s) ℂ,
          New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ f (fun x ↦ s_upper x.1 * z x.1)) S_f ∧
          JetModuleCriterion.jetTrunc D (S_f.map ιₚ) ∈
            Submodule.span (valRingCp p)
              {v : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] |
                ∃ F ∈ Set.range (fun y_q : 𝓞 (P.E s) ⧸ I_q ↦
                    a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                      (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
                        (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟))),
                  v = JetModuleCriterion.jetTrunc D (F.map ιₚ)} := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨y_q, rfl⟩
        refine ⟨(h_herm_𝔟.isAppellHumbert.thetaShift_mem hG_𝔟_mem _).1, _, h_gen_tay y_q, ?_⟩
        have h_u_norm : (ιₚ (stdLattice.semichar (finiteImage (v_q y_q))))⁻¹ ∈ valRingCp p := by
          change ‖(ιₚ (stdLattice.semichar (finiteImage (v_q y_q))))⁻¹‖ ≤ 1
          rw [norm_inv, ← padicPlaceValuation_apply, h_semi_val, NNReal.coe_one, inv_one]
        let u_sc : valRingCp p := ⟨(ιₚ (stdLattice.semichar (finiteImage (v_q y_q))))⁻¹, h_u_norm⟩
        have h_eq_smul : JetModuleCriterion.jetTrunc D
            (((stdLattice.semichar (finiteImage (v_q y_q)))⁻¹ •
              (a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
                  (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)))).map ιₚ) =
            u_sc • JetModuleCriterion.jetTrunc D
              ((a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
                  (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟))).map ιₚ) := by
          ext β
          simp only [JetModuleCriterion.jetTrunc, LinearMap.pi_apply, Pi.smul_apply]
          change MvPowerSeries.coeff β.1 _ = u_sc.1 * MvPowerSeries.coeff β.1 _
          simp only [u_sc, MvPowerSeries.coeff_map, MvPowerSeries.coeff_smul, map_mul, map_inv₀]
        rw [h_eq_smul]
        exact Submodule.smul_mem _ u_sc (Submodule.subset_span ⟨_, ⟨y_q, rfl⟩, rfl⟩)
      · refine ⟨differentiable_const 0, 0, fun v ↦ by
          change taylorAtZero (fun _ : ℂ ↦ (0 : ℂ)) =
            MvPowerSeries.subst (fun i ↦ v i • PowerSeries.X) 0
          rw [taylorAtZero_const, map_zero]
          have hsub : MvPowerSeries.HasSubst (fun i : P.Φ s ↦ v i • (PowerSeries.X : PowerSeries ℂ)) :=
            MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X]
          simpa [MvPowerSeries.subst, hsub] using
            (map_zero (MvPowerSeries.substAlgHom (R := ℂ) hsub)).symm, ?_⟩
        simp only [map_zero, zero_mem]
      · intro f₁ f₂ _ _ ⟨hd₁, S₁, hS₁, hmem₁⟩ ⟨hd₂, S₂, hS₂, hmem₂⟩
        refine ⟨hd₁.add hd₂, S₁ + S₂, ?_, ?_⟩
        · intro v
          have h1 : AnalyticAt ℂ (fun t : ℂ ↦ f₁ (fun x ↦ s_upper x.1 * (t • v) x.1)) 0 :=
            ((hd₁.comp h_lin_diff).comp ((differentiable_id : Differentiable ℂ (fun t : ℂ ↦ t)).smul_const v)).analyticAt 0
          have h2 : AnalyticAt ℂ (fun t : ℂ ↦ f₂ (fun x ↦ s_upper x.1 * (t • v) x.1)) 0 :=
            ((hd₂.comp h_lin_diff).comp ((differentiable_id : Differentiable ℂ (fun t : ℂ ↦ t)).smul_const v)).analyticAt 0
          change taylorAtZero (fun t ↦ f₁ _ + f₂ _) = _
          rw [taylorAtZero_add h1 h2, hS₁ v, hS₂ v,
            MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ ↦ by simp [PowerSeries.X])]
        · rw [map_add, map_add]; exact add_mem hmem₁ hmem₂
      · intro c f₁ _ ⟨hd₁, S₁, hS₁, hmem₁⟩
        refine ⟨hd₁.const_smul (c : ℂ), (c : ℂ) • S₁,
          isLineTaylor_smul_aux (c : ℂ) (hd₁.comp h_lin_diff) hS₁, ?_⟩
        let c_p : valRingCp p := ⟨ιₚ (c : ℂ), (padicPlaceValuation_valRing_mem (p := p) c.1).1 c.2⟩
        have h_eq : JetModuleCriterion.jetTrunc D (((c : ℂ) • S₁).map ιₚ) =
            c_p • JetModuleCriterion.jetTrunc D (S₁.map ιₚ) := by
          ext β
          simp only [JetModuleCriterion.jetTrunc, LinearMap.pi_apply, Pi.smul_apply]
          change MvPowerSeries.coeff β.1 _ = c_p.1 * MvPowerSeries.coeff β.1 _
          simp only [c_p, MvPowerSeries.coeff_map, MvPowerSeries.coeff_smul, map_mul]
        rw [h_eq]
        exact Submodule.smul_mem _ c_p hmem₁
    obtain ⟨-, S_M', hS_M'_tay, hS_M'_mem⟩ := h_span_tay M hM_in
    have h_S_eq : S_M = S_M' := New.IsLineTaylor.unique hM_tay hS_M'_tay
    rwa [h_S_eq]
  -- Rescale by `u_sc τ := (r : ℂ) * u_res τ` (`‖ιₚ (u_sc τ)‖ = 1`), apply `h_partial_jet`, lift `𝔪_Aq → 𝔪`, and multiply by `c_v / (ιₚ D_β * ιₚ sc_γ)`!
  let u_sc : P.Φ s → ℂ := fun τ ↦ (r : ℂ) * u_res τ
  have hu_sc_unit (τ : P.Φ s) : ‖ιₚ (u_sc τ)‖ = 1 := by
    dsimp only [u_sc]
    rw [map_mul, norm_mul, hu_res_unit τ, mul_one, map_natCast]
    exact (hp.out.coprime_iff_not_dvd.2 fun h ↦
      hrp ((Nat.prime_dvd_prime_iff_eq hp.out hr_pr).1 h).symm).norm_natCast_eq_one ℂ_[p]
  have h_rescaled := jetTrunc_monomial_mem_span_unit_rescale_series D u_sc hu_sc_unit _ α h_in_span_r
  have h_sc_ne : ιₚ sc_γ ≠ 0 := norm_pos_iff.1 (by
    rw [hsc_γ_norm, inv_pos, norm_pos_iff]
    change ιₚ (∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun τ _ ↦ (map_ne_zero ιₚ).2 ((map_ne_zero (Φ τ)).2 (by
      intro h0
      have h1 := congrArg (algebraMap P.F (P.E s)) (congrArg (algebraMap (𝓞 P.F) P.F) hβ_norm)
      have h_b0 : algebraMap P.F (P.E s) (β : P.F) = 0 := h0
      have hmul : (algebraMap P.F (P.E s) (β : P.F)) * algebraMap P.F (P.E s) (star (β : P.F)) =
          ((p₀ * p₁ : ℕ) : P.E s) := by
        rw [← map_mul]
        simpa only [map_mul, New.coe_star_ringOfIntegers, map_natCast, Nat.cast_mul] using h1
      rw [h_b0, zero_mul] at hmul
      exact mul_ne_zero hp₀.ne_zero hp₁.ne_zero (Nat.cast_eq_zero.1 hmul.symm))))
  have h_unit_mul : ‖c_v / (ιₚ D_β * ιₚ sc_γ)‖ ≤ 1 := by
    rw [norm_div, norm_mul, hc_v, hsc_γ_norm, mul_inv_cancel₀ (norm_ne_zero_iff.2 (by
      intro h0
      rw [h0, norm_zero, inv_zero] at hsc_γ_norm
      exact h_sc_ne (norm_eq_zero.1 hsc_γ_norm))), div_one]
  let sc_unit : valRingCp p := ⟨c_v / (ιₚ D_β * ιₚ sc_γ), h_unit_mul⟩
  -- Map `h_rescaled` by `ιₚ sc_γ • ·` into the `𝔪`-span!
  let M_scale : JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] →ₗ[valRingCp p]
      JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] :=
    (LinearMap.lsmul ℂ_[p] _ (ιₚ sc_γ)).restrictScalars (valRingCp p)
  have h_scaled := Submodule.apply_mem_span_image_of_mem_span M_scale h_rescaled
  have h_img_in : M_scale (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) ∈
      Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi
                (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
                (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                  (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
    refine Submodule.span_le.2 ?_ h_scaled
    rintro _ ⟨_, ⟨_, ⟨y_q, rfl⟩, rfl⟩, rfl⟩
    -- Rewrite `M_scale` of the rescaled `y_q`-generator as the `𝔪_Aq`-generator via `h_partial_jet y_q`!
    have h_rescale_eq : MvPowerSeries.rescale u_sc
        (a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
          (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
            (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟))) =
        a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
          (W₁.jetSeriesPi (fun τ ↦ u_res τ * s_upper τ)
            (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)) := by
      have h_eq_s : (fun τ : P.Φ s ↦ u_res τ * s_upper τ) =
          fun τ ↦ u_sc τ * ((r : ℂ)⁻¹ * s_upper τ) := funext fun τ ↦ by
        dsimp only [u_sc]; field_simp [hr_c_ne]
      rw [h_eq_s, W₁.jetSeriesPi_mul_eq_rescale u_sc (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)]
      ext β
      let e : P.Φ s ≃ P.Φ s × Unit × Unit :=
        { toFun := fun τ ↦ (τ, (), ())
          invFun := fun x ↦ x.1
          left_inv := fun _ ↦ rfl
          right_inv := fun x ↦ Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
      have h_eq : β = Finsupp.embDomain e.symm.toEmbedding (β.mapDomain e) := by
        rw [Finsupp.embDomain_eq_mapDomain, ← Finsupp.mapDomain_comp,
          show (⇑e.symm.toEmbedding ∘ ⇑e) = id from funext fun _ ↦ e.symm_apply_apply _,
          Finsupp.mapDomain_id]
      rw [MvPowerSeries.coeff_rescale, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul]
      change (β.prod fun τ k ↦ u_sc τ ^ k) *
          (a * MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding _)) =
        a * MvPowerSeries.coeff β (MvPowerSeries.rename e.symm.toEmbedding _)
      conv_lhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
      conv_rhs => rw [h_eq, MvPowerSeries.coeff_embDomain_rename]
      rw [MvPowerSeries.coeff_rescale]
      have h_prod : (β.prod fun τ k ↦ u_sc τ ^ k) =
          ((β.mapDomain e).prod fun x k ↦ u_sc x.1 ^ k) := by
        rw [Finsupp.prod_mapDomain_index_inj e.injective]; rfl
      rw [← h_eq, h_prod]; ring
    have h_gen_eq : M_scale (JetModuleCriterion.jetTrunc D
          ((MvPowerSeries.rescale u_sc
            (a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
              (W₁.jetSeriesPi (fun τ ↦ (r : ℂ)⁻¹ * s_upper τ)
                (W₁.finHeisenbergOp (finiteImage (-v_q y_q)) F_𝔟)))).map ιₚ)) =
        JetModuleCriterion.jetTrunc D
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            ((a • W₁.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪_Aq
                (Pi.single (fun _ _ ↦ e_Aq.symm (0, y_q)) 1) Fock.vacVector)).map ιₚ)) := by
      rw [h_rescale_eq, h_partial_jet y_q]
      ext β
      change ιₚ sc_γ * MvPowerSeries.coeff β.1
          ((a • MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1) _).map ιₚ) =
        MvPowerSeries.coeff β.1
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
            (MvPowerSeries.map ιₚ (a • (sc_γ • _))))
      have h_map_ren (F : MvPowerSeries (P.Φ s × Unit × Unit) ℂ) :
          (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1) F).map ιₚ =
            MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1) (F.map ιₚ) := by
        ext γ; simp [MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename]
      rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_smul, map_mul,
        ← h_map_ren, MvPowerSeries.coeff_map, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
      simp only [MvPowerSeries.coeff_smul, ← Finset.mul_sum, map_mul]
      ring
    rw [h_gen_eq]
    -- Lift from `𝔪_Aq` to `𝔪` via `span_jetTrunc_modDatum_le_of_ideal_le`!
    let T_ren : JetModuleCriterion.JetSpace (P.Φ s × Unit × Unit) D ℂ_[p] →ₗ[valRingCp p]
        JetModuleCriterion.JetSpace (P.Φ s) D ℂ_[p] :=
      (renameUnitJetMapCM_aux (E := P.E s) (p := p) D).restrictScalars (valRingCp p)
    have h_mAq_mem : JetModuleCriterion.jetTrunc D
        ((a • W₁.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
          (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪_Aq
            (Pi.single (fun _ _ ↦ e_Aq.symm (0, y_q)) 1) Fock.vacVector)).map ιₚ) ∈
        Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
          JetModuleCriterion.jetTrunc D
            ((a • W₁.jetSeriesPi (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
              (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                (Pi.single y₁ 1) Fock.vacVector)).map ιₚ)) :=
      span_jetTrunc_modDatum_le_of_ideal_le (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit)
        h_m_le_Aq D a (fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * s_upper τ)
        (Submodule.subset_span ⟨fun _ _ ↦ e_Aq.symm (0, y_q), rfl⟩)
    have h_ren := Submodule.apply_mem_span_image_of_mem_span T_ren h_mAq_mem
    rw [show T_ren (JetModuleCriterion.jetTrunc D _) = _ from renameUnitJetMapCM_aux_jetTrunc D _] at h_ren
    refine Submodule.span_mono ?_ h_ren
    rintro _ ⟨_, ⟨y₁, rfl⟩, rfl⟩
    exact ⟨y₁, (renameUnitJetMapCM_aux_jetTrunc D _).symm⟩
  have h_final := Submodule.smul_mem _ sc_unit h_img_in
  have h_eq_goal : sc_unit • M_scale (JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p]))) =
      (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) := by
    ext β
    change (c_v / (ιₚ D_β * ιₚ sc_γ)) * (ιₚ sc_γ * _) = (c_v / ιₚ D_β) * _
    rw [← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ h_sc_ne]
  rwa [← h_eq_goal]

end MixedRowPartialFourier

/-! ## Section 5: Receiver Adaptation to `ERH.JointStageChartData` & `ERH.JointStageSplitLevelData` -/

section JointStageReceiverAdaptation

open CategoryTheory AlgebraicGeometry ERH.VacuumDescent ERH.VacuumDescent.CubicalFibreModel

/-- Identification of the rank-1 vacuum theta function on `(stdSpace E Unit).hom (stdSpace E Unit)`
(pulled back along `unitProdEquiv E`) with that on `stdSpace E Unit`. -/
lemma entireTheta_hom_vacElem_unitProdEquiv {E : Type} [Field E] [CMType E] [WeilData E]
    (z : InfinitePlace E × Unit → ℂ) :
    let W₁ := (stdSpace E Unit).hom (stdSpace E Unit)
    entireTheta W₁.vacElem (unitProdEquiv E z) =
      entireTheta (stdSpace E Unit).vacElem z := by
  intro W₁
  have h_vac : W₁.vacElem (realVec (unitProdEquiv E z)) =
      (stdSpace E Unit).vacElem (realVec z) := by
    have h1 := W₁.vacElem_apply_eq_prod_lineTheta (s := 1) (fun y ↦ by
      simp [W₁, Space.hom, stdSpace, signedSpace, homSigns, Space.vecAtPoint])
      (realVec (unitProdEquiv E z))
    have h2 := (stdSpace E Unit).vacElem_apply_eq_prod_lineTheta (s := 1)
      (fun _ ↦ rfl) (realVec z)
    refine h1.trans (Eq.trans ?_ h2.symm)
    simp only [Fintype.prod_prod_type, Fintype.prod_unique, Pi.one_apply]
    rfl
  have h_rv : Fock.realVac (unitProdEquiv E z) = Fock.realVac z := by
    simp only [Fock.realVac, dotProduct, Fintype.sum_prod_type, Fintype.sum_unique, unitProdEquiv,
      ContinuousLinearEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.star_apply]
  simp only [entireTheta, h_vac, h_rv]

/-- **Unconditional primitivity (`ha_prim` / `thetaNorm = 1`) for `C.principalScalar` on ANY
`C : ERH.JointStageChartData P s` and EVERY prime `p` (ZERO extra hypotheses):**
combines `PrincipalThetaModel.principalScalar_spec_and_torsion_readings` (`≤ 1`) with
`SignedCharts.exists_unit_ratShift_of_markedUniformisation` (`= 1`). -/
theorem jointStageChartData_principalScalar_thetaNorm_eq_one
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : Parameters k) (s p : ℕ) [hp : Fact p.Prime] [PadicPlace p]
    (C : ERH.JointStageChartData P s) :
    let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
    ThetaTori.LatticeForm.thetaNorm (L := realLattice (P.E s) Unit) (fockForm (P.Φ s × Unit))
      (padicPlaceValuation p)
      (fun z ↦ C.principalScalar * entireTheta W₁.vacElem (unitProdEquiv (P.E s) z)) = 1 := by
  intro W₁
  let G := C.stage
  let powers := ERH.canonicalCMStageOver_powers P s C.chartField C.le_chartField
  let par := G.principal.parallelogramLaw_of_markedThetaPowers P s G.uniformisation G.lattice powers
  let chart := signedChartsOfMarkedUniformisation (P := P) (n := s)
    (σ := C.chartField.val.toRingHom) (M := G.principal.model par)
    G.uniformisation G.lattice G.principal.isSection (powers.signedDivisor G.lattice par)
  have hspec := G.principal.principalScalar_spec_and_torsion_readings (P := P) par
    G.uniformisation chart rfl
  have hsec : chart.sectionFunction G.principal.section =
      C.principalScalar • entireTheta (stdSpace (P.E s) Unit).vacElem := hspec.2.1
  have hle_rat : ∀ γ : Unit → P.E s,
      ‖ιₚ (ratShift γ (C.principalScalar • entireTheta (stdSpace (P.E s) Unit).vacElem) 0)‖ ≤ 1 :=
    fun γ ↦ hspec.2.2.1 p γ
  have hH := Variety.isGroupBaseChange_counit (O := ℤ) (complexBase C.chartField.val.toRingHom)
    (A := G.principal.group)
  obtain ⟨γ₀, -, hγ₀_unit⟩ := chart.exists_unit_ratShift_of_markedUniformisation (p := p)
    G.principal.isSection par hH G.uniformisation rfl
    (G.principal.reduced_ne_zero C.chartField.val.toRingHom par p)
  rw [hsec] at hγ₀_unit
  let G_vac : (P.Φ s × Unit → ℂ) → ℂ :=
    fun z ↦ C.principalScalar * entireTheta W₁.vacElem (unitProdEquiv (P.E s) z)
  have hG_eq : G_vac = C.principalScalar • entireTheta (stdSpace (P.E s) Unit).vacElem := by
    ext z
    simp only [G_vac, Pi.smul_apply, smul_eq_mul]
    rw [entireTheta_hom_vacElem_unitProdEquiv (E := P.E s) z]
  let B_std : ThetaTori.LatticeForm (realLattice (P.E s) Unit) := fockForm (P.Φ s × Unit)
  have h_tor_rat (t : ThetaTori.torsionPoints (realLattice (P.E s) Unit)) :
      ∃ γ : Unit → P.E s, t.1 = realImage γ := by
    obtain ⟨m, hm, hmt⟩ := t.2
    obtain ⟨γ₁, -, hγ₁_eq⟩ := mem_realLattice.1 hmt
    refine ⟨((m : P.E s)⁻¹ • γ₁), ?_⟩
    have hm_c : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
    apply smul_right_injective (P.Φ s × Unit → ℂ) hm_c
    have h1 : (m : ℂ) • t.1 = realImage γ₁ := by
      rw [Nat.cast_smul_eq_nsmul ℂ m t.1]
      exact hγ₁_eq.symm
    dsimp only
    rw [h1]
    have h2 : (m : ℂ) • realImage ((m : P.E s)⁻¹ • γ₁) =
        realImage ((m : P.E s) • ((m : P.E s)⁻¹ • γ₁)) := by
      rw [Nat.cast_smul_eq_nsmul]
      change m • realImageHom ((m : P.E s)⁻¹ • γ₁) = realImageHom ((m : P.E s) • ((m : P.E s)⁻¹ • γ₁))
      rw [← map_nsmul]
      congr 1; ext u; simp [nsmul_eq_mul]
    rw [h2, smul_inv_smul₀ (Nat.cast_ne_zero.2 hm)]
  have h_le : B_std.thetaNorm (padicPlaceValuation p) G_vac ≤ 1 := by
    change iSup (B_std.sizeAt (padicPlaceValuation p) G_vac) ≤ 1
    refine ciSup_le fun t ↦ ?_
    obtain ⟨γ, hγ_eq⟩ := h_tor_rat t
    change padicPlaceValuation p (B_std.thetaShift t.1 G_vac 0) ≤ 1
    rw [hγ_eq, hG_eq]
    exact padicPlaceValuation_le_one_iff.2 (hle_rat γ)
  have hγ₀_tor : realImage γ₀ ∈ ThetaTori.torsionPoints (realLattice (P.E s) Unit) := by
    obtain ⟨N, hN, hN_mem⟩ := exists_forall_mul_mem_Ô (finiteImage γ₀)
    refine ⟨N, hN, mem_realLattice.2 ⟨(N : P.E s) • γ₀, ?_, ?_⟩⟩
    · rw [mem_idealLattice, map_smul, ← algebraMap_smul (𝔸f (P.E s))]
      intro i
      simpa [Pi.smul_apply, smul_eq_mul] using hN_mem i
    · funext x
      simp [realImage_apply, mul_div_assoc]
  have h_ge : (1 : ℝ≥0) ≤ B_std.thetaNorm (padicPlaceValuation p) G_vac := by
    have h_bdd : BddAbove (Set.range (B_std.sizeAt (padicPlaceValuation p) G_vac)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; obtain ⟨γ, hγ_eq⟩ := h_tor_rat t; change padicPlaceValuation p _ ≤ 1; rw [hγ_eq, hG_eq]; exact padicPlaceValuation_le_one_iff.2 (hle_rat γ)⟩
    have h_le_iSup := le_ciSup h_bdd ⟨realImage γ₀, hγ₀_tor⟩
    have h_eq1 : B_std.sizeAt (padicPlaceValuation p) G_vac ⟨realImage γ₀, hγ₀_tor⟩ = 1 := by
      change padicPlaceValuation p (B_std.thetaShift (realImage γ₀) G_vac 0) = 1
      rw [hG_eq]
      exact padicPlaceValuation_eq_one_iff.2 hγ₀_unit
    rwa [h_eq1] at h_le_iSup
  exact le_antisymm h_le h_ge

/-- **Receiver-adapted `ERH.JointStageSplitLevelData.oneCopy_level_lower` supplier on ANY
`C : ERH.JointStageChartData P s` (`EF-PLAN-002` `M-SPLIT-LEVEL`, receiver `carbon-24`):**
covers ALL `2 ^ [k : ℚ]` mixed and pure rows `β` simultaneously, with `ha_prim` (`thetaNorm = 1`
for `C.principalScalar`) **PROVED unconditionally** and the single remaining premise `h_L_int_surj`
(degree-`q` integral jet surjectivity on the prime-to-`p` principally polarized torus
`(L_int, H_int, χ_int)` attached to the Chebotarev principalizer `(w, 𝔟_compl, γ)`). -/
theorem jointStageChartData_oneCopy_level_lower_of_L_int_surj
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (h_L_int_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))),
          let q : ℕ := if p = p₀ then p₁ else p₀
          w.q.Prime → w.q ≠ p → w.q ≠ q → w.asIdeal.absNorm = w.q →
          w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))} →
          (starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)) *
            starIdeal (starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)) =
            Ideal.span {((q * w.q ^ 2 : ℕ) : 𝓞 (P.E s))} →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            let J_int : Ideal (𝓞 (P.E s)) :=
              starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)
            let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) := cmRealIdealLattice (P.E s) J_int
            let H_int : ThetaTori.LatticeForm L_int := cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
            let χ_int : (P.Φ s × Unit → ℂ) → ℂ := cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {v : JetModuleCriterion.JetSpace (P.Φ s) d ℂ_[p] |
                    ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                      M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                      (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                      New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ C.s_upper x.1 * z x.1)) S_M ∧
                      v = JetModuleCriterion.jetTrunc d (S_M.map ιₚ)}) :
    ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
      {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
      SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
      β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
      Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
      ∀ 𝔪 : Modulus (P.E s),
        𝔪.ideal = Ideal.span ({algebraMap (𝓞 P.F) (𝓞 (P.E s)) β} : Set (𝓞 (P.E s))) →
      ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
      ∀ c_v : ℂ_[p], ‖c_v‖ = 1 →
        let D_β : ℂ := ∏ τ : P.Φ s, Φ τ (algebraMap P.F (P.E s) (β : P.F))
        let marks : P.Φ s → ℂ :=
          fun τ ↦ Φ τ (algebraMap P.F (P.E s) (β : P.F)) * C.s_upper τ
        let W₁ := (stdSpace (P.E s) Unit).hom (stdSpace (P.E s) Unit)
        ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
          (c_v / ιₚ D_β) • JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
            Submodule.span (valRingCp p) (Set.range fun y₁ : Matrix Unit Unit 𝔪.ResidueRing ↦
              JetModuleCriterion.jetTrunc d (MvPowerSeries.rename (fun x : P.Φ s × Unit × Unit ↦ x.1)
                ((C.principalScalar • W₁.jetSeriesPi marks
                    (modDatum (stdSpace (P.E s) Unit) (stdSpace (P.E s) Unit) 𝔪
                      (Pi.single y₁ 1) Fock.vacVector)).map ιₚ))) := by
  intro p _ _ β p₀ p₁ hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 d hd c_v hc_v
    D_β marks W₁ α
  obtain ⟨w, 𝔟_compl, γ, hr_pr, _hr_odd, _hr_cop6, hrp, hrq, hr_abs, h𝔟_cop, h𝔟_cop_p, h𝔟_cop_q,
    h𝔟_mul, hγ_ne, hγ_ne_star, hγ_cop, hγ_span, hstarγ_unit, hratio_unit, hprod_norm,
    hJ𝔟_mul, hJint_mul⟩ :=
    mixedRow_chebotarev_factorization P s hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop
  exact oneCopy_level_lower_of_L_int_degreeQ_surj P s (a := C.principalScalar) C.s_upper
    (jointStageChartData_principalScalar_thetaNorm_eq_one P s p C)
    hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop 𝔪 h𝔪 w 𝔟_compl γ
    hr_pr hrp hrq hr_abs h𝔟_cop h𝔟_cop_p h𝔟_cop_q h𝔟_mul
    hγ_ne hγ_ne_star hγ_cop hγ_span hstarγ_unit hratio_unit hprod_norm
    hJ𝔟_mul hJint_mul d c_v hc_v
    (h_L_int_surj hp₀ hp₁ hne hp_lvl hspl₀ hspl₁ hβ_norm hβ_cop w 𝔟_compl
      hr_pr hrp hrq hr_abs h𝔟_mul hJint_mul d hd)
    α

/-- **Direct `ERH.JointStageSplitLevelData P s C` constructor (`EF-PLAN-002` `M-SPLIT-LEVEL`,
receiver `carbon-24`):** combines `split_unit` (supplied through `carbon-8`'s cleared-chart bridge)
with `jointStageChartData_oneCopy_level_lower_of_L_int_surj` (`ha_prim` PROVED unconditionally;
single remaining premise `h_L_int_surj`). -/
theorem jointStageSplitLevelData_of_splitUnit_and_L_int_surj
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    {P : Parameters k} {s : ℕ} (C : ERH.JointStageChartData P s)
    (h_split_unit :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p],
        SplitsCompletely (P.E s) p →
        ERH.SplitUnitAt (ιₚ.comp C.chartField.val.toRingHom) C.U₀ C.X₀)
    (h_L_int_surj :
      ∀ {p : ℕ} [Fact p.Prime] [PadicPlace p]
        {β : 𝓞 P.F} {p₀ p₁ : ℕ}, p₀.Prime → p₁.Prime → p₀ ≠ p₁ → (p = p₀ ∨ p = p₁) →
        SplitsCompletely (P.E s) p₀ → SplitsCompletely (P.E s) p₁ →
        β * star β = ((p₀ * p₁ : ℕ) : 𝓞 P.F) →
        Ideal.span ({β} : Set (𝓞 P.F)) ⊔ Ideal.span ({star β} : Set (𝓞 P.F)) = ⊤ →
        ∀ (w : FinPlace (P.E s)) (𝔟_compl : Ideal (𝓞 (P.E s))),
          let q : ℕ := if p = p₀ then p₁ else p₀
          w.q.Prime → w.q ≠ p → w.q ≠ q → w.asIdeal.absNorm = w.q →
          w.asIdeal * 𝔟_compl = Ideal.span {(w.q : 𝓞 (P.E s))} →
          (starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)) *
            starIdeal (starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)) =
            Ideal.span {((q * w.q ^ 2 : ℕ) : 𝓞 (P.E s))} →
          ∀ d : ℕ, 3 * d + 2 ≤ min p₀ p₁ →
            let J_int : Ideal (𝓞 (P.E s)) :=
              starIdeal (levelTameIdeal P s β q) * (starIdeal w.asIdeal * 𝔟_compl)
            let L_int : Submodule ℤ (P.Φ s × Unit → ℂ) := cmRealIdealLattice (P.E s) J_int
            let H_int : ThetaTori.LatticeForm L_int := cmScaledFockForm (P.E s) (q * w.q ^ 2) L_int
            let χ_int : (P.Φ s × Unit → ℂ) → ℂ := cmScaledFockMultiplier (P.E s) (q * w.q ^ 2)
            ∀ α : JetModuleCriterion.JetIdx (P.Φ s) d,
              JetModuleCriterion.jetTrunc d (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
                Submodule.span (valRingCp p)
                  {v : JetModuleCriterion.JetSpace (P.Φ s) d ℂ_[p] |
                    ∃ (M : (P.Φ s × Unit → ℂ) → ℂ) (S_M : MvPowerSeries (P.Φ s) ℂ),
                      M ∈ (q • H_int).thetaSpace (χ_int ^ q) ∧
                      (q • H_int).thetaNorm (padicPlaceValuation p) M ≤ 1 ∧
                      New.IsLineTaylor (fun z : P.Φ s → ℂ ↦ M (fun x ↦ C.s_upper x.1 * z x.1)) S_M ∧
                      v = JetModuleCriterion.jetTrunc d (S_M.map ιₚ)}) :
    ERH.JointStageSplitLevelData P s C where
  split_unit := h_split_unit
  oneCopy_level_lower := jointStageChartData_oneCopy_level_lower_of_L_int_surj C h_L_int_surj

end JointStageReceiverAdaptation

end New.MixedRowLevelSurj

end
