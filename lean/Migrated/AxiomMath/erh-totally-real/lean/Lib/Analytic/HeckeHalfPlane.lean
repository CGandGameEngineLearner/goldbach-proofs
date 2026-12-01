module

public import DedekindZetaZeroFree.Arithmetic.RayClasses.Character
public import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterOperations
import DedekindZetaZeroFree.HeckeCorollary
import DedekindZetaZeroFree.LFunctions.Hecke.PartialRayZetaRegularization
import DedekindZetaZeroFree.Arithmetic.RayClasses.Conductors.PrimitiveCharacterDescent
import DedekindZetaZeroFree.Arithmetic.RayClasses.Characters.CharacterDescent

/-!
# Narrow ray-class Hecke L-functions and Cureton–Thorner half-plane nonvanishing

This `module` states entire Hecke `L`-functions directly on `DedekindZetaZeroFree.RayClassCharacter`
and its Dirichlet series `∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)`, exposing
`DedekindZetaZeroFree.heckeL_ne_zero` (Cureton–Thorner, `Re s > 31 / 32`, including `s = 1` via
`partialRayZetaRegularization` and `NumberField.dedekindZeta_residue_ne_zero`) without any in-proof
character conversion.

* `New.normRayClassChar`: the canonical `DedekindZetaZeroFree.RayClassCharacter k (q 𝓞 k)` induced
  by pulling back a Dirichlet character `χ : DirichletCharacter ℂ q` along `Ideal.absNorm`.
* `New.IsEntireRayHeckeL` & `New.entireRayHeckeL`: the unique entire completion of `L_k(s, χ)`
  (multiplied by `s - 1` when `χ.IsPrincipal`).
* `New.exists_entire_rayHeckeL_ne_zero_of_re_gt` & `New.entireRayHeckeL_ne_zero_of_re_gt`: entire
  continuation and nonvanishing on `31 / 32 < s.re` for every `χ : RayClassCharacter k m` (`m ≠ ⊥`).
-/

open scoped NumberField Classical

namespace New

private lemma prime_dvd_multiset_prod {p : ℕ} (hp : p.Prime) {s : Multiset ℕ} (h : p ∣ s.prod) :
    ∃ n ∈ s, p ∣ n := by
  induction s using Multiset.induction_on with
  | empty => exact absurd (Nat.eq_one_of_dvd_one (by simpa using h)) hp.ne_one
  | cons a s ih =>
    rw [Multiset.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hs
    · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
    · obtain ⟨n, hn, hpn⟩ := ih hs
      exact ⟨n, Multiset.mem_cons_of_mem hn, hpn⟩

/-- A nonzero ideal `I` of `𝓞 k` is coprime to `(q : 𝓞 k)` iff `q.Coprime I.absNorm`. -/
public lemma sup_span_natCast_eq_top_iff_coprime {k : Type} [Field k] [NumberField k]
    {q : ℕ} {I : Ideal (𝓞 k)} (hI : I ≠ ⊥) :
    I ⊔ Ideal.span {(q : 𝓞 k)} = ⊤ ↔ q.Coprime I.absNorm := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [Ideal.absNorm_eq_one_iff]
  have : NeZero q := ⟨hq⟩
  set m : Ideal (𝓞 k) := Ideal.span {(q : 𝓞 k)}
  constructor
  · intro hsup
    by_contra hncop
    have hgcd_ne : q.gcd I.absNorm ≠ 1 := hncop
    set p : ℕ := (q.gcd I.absNorm).minFac
    have hp : p.Prime := Nat.minFac_prime hgcd_ne
    have hp_q : p ∣ q := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)
    have hp_I : p ∣ I.absNorm := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _)
    have h_prod : I.absNorm =
        ((UniqueFactorizationMonoid.normalizedFactors I).map Ideal.absNorm).prod := by
      have h_eq : (UniqueFactorizationMonoid.normalizedFactors I).prod = I :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)
      conv_lhs => rw [← h_eq]
      rw [map_multiset_prod]
    rw [h_prod] at hp_I
    obtain ⟨n, hn_mem, hp_n⟩ := prime_dvd_multiset_prod hp hp_I
    obtain ⟨P, hP_mem, rfl⟩ := Multiset.mem_map.mp hn_mem
    have hP_prime : P.IsPrime := (Ideal.mem_normalizedFactors_iff hI).mp hP_mem |>.1
    have hI_le_P : I ≤ P := (Ideal.mem_normalizedFactors_iff hI).mp hP_mem |>.2
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.mp (hbot ▸ hI_le_P))
    have : P.IsPrime := hP_prime
    have : NeZero P := ⟨hP_ne_bot⟩
    have hP_under_prime : (P.under ℤ).absNorm.Prime := Nat.absNorm_under_prime P
    have hP_pow : (P.under ℤ).absNorm ^ P.inertiaDeg ℤ = P.absNorm :=
      (P.under ℤ).absNorm_pow_inertiaDeg P
    have hp_dvd_under : p ∣ (P.under ℤ).absNorm :=
      hp.dvd_of_dvd_pow (hP_pow.symm ▸ hp_n)
    have hp_eq_under : (P.under ℤ).absNorm = p :=
      ((Nat.prime_dvd_prime_iff_eq hp hP_under_prime).mp hp_dvd_under).symm
    have hp_mem_under : (p : ℤ) ∈ P.under ℤ := by
      obtain ⟨a, ha⟩ := IsPrincipalIdealRing.principal (P.under ℤ)
      have ha_abs : a.natAbs = p := by
        have h := congrArg Ideal.absNorm ha
        rw [hp_eq_under, Ideal.absNorm_span_singleton, Algebra.norm_self] at h
        simpa using h.symm
      rw [ha, Ideal.mem_span_singleton, ← Int.natAbs_dvd_natAbs, ha_abs, Int.natAbs_natCast]
    have hp_mem_P : (p : 𝓞 k) ∈ P := by
      simpa [Ideal.mem_under] using hp_mem_under
    have hq_mem_P : (q : 𝓞 k) ∈ P := by
      obtain ⟨r, hr⟩ := hp_q
      rw [hr, Nat.cast_mul]
      exact P.mul_mem_right (r : 𝓞 k) hp_mem_P
    have hm_le_P : m ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hq_mem_P
    exact hP_prime.ne_top (top_unique (hsup ▸ sup_le hI_le_P hm_le_P))
  · intro hcop
    by_contra hne
    obtain ⟨P, hP_max, hle⟩ := Ideal.exists_le_maximal (I ⊔ m) hne
    have hI_le_P : I ≤ P := le_sup_left.trans hle
    have hm_le_P : m ≤ P := le_sup_right.trans hle
    have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ hI (le_bot_iff.mp (hbot ▸ hI_le_P))
    have : P.IsPrime := hP_max.isPrime
    have : P.IsMaximal := hP_max
    have : NeZero P := ⟨hP_ne_bot⟩
    have hP_under_prime : (P.under ℤ).absNorm.Prime := Nat.absNorm_under_prime P
    set p : ℕ := (P.under ℤ).absNorm
    have hq_mem_under : (q : ℤ) ∈ P.under ℤ := by
      have hqP : (q : 𝓞 k) ∈ P := (Ideal.span_singleton_le_iff_mem P).mp hm_le_P
      simpa [Ideal.mem_under] using hqP
    have hp_dvd_q : p ∣ q := by
      have h_le_span : Ideal.span {(q : ℤ)} ≤ P.under ℤ :=
        (Ideal.span_singleton_le_iff_mem (P.under ℤ)).mpr hq_mem_under
      have h_dvd := Ideal.absNorm_dvd_absNorm_of_le h_le_span
      simpa [Ideal.absNorm_span_singleton, Algebra.norm_self] using h_dvd
    have hp_dvd_I : p ∣ I.absNorm := by
      have h1 : p ∣ p ^ P.inertiaDeg ℤ := dvd_pow_self p (P.inertiaDeg_pos ℤ).ne'
      rw [(P.under ℤ).absNorm_pow_inertiaDeg P] at h1
      exact h1.trans (Ideal.absNorm_dvd_absNorm_of_le hI_le_P)
    exact hP_under_prime.ne_one (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd hp_dvd_q hp_dvd_I))

private lemma algebra_norm_pos_of_forall_real_pos {k : Type} [Field k] [NumberField k]
    {α : 𝓞 k} (hα : α ≠ 0) (hpos : ∀ φ : k →+* ℝ, 0 < φ (α : k)) :
    0 < Algebra.norm ℤ α := by
  have hα_k : (α : k) ≠ 0 := by
    intro h0
    exact hα (Subtype.ext h0)
  suffices hC : 0 < (Algebra.norm ℚ (α : k) : ℝ) by
    have h_coe : (Algebra.norm ℤ α : ℚ) = Algebra.norm ℚ (α : k) :=
      Algebra.coe_norm_int α
    exact_mod_cast (by rwa [← h_coe] at hC : (0 : ℝ) < (Algebra.norm ℤ α : ℤ))
  have h_prod : ((Algebra.norm ℚ (α : k) : ℝ) : ℂ) = ∏ σ : k →ₐ[ℚ] ℂ, σ (α : k) := by
    simpa [Complex.ofReal_ratCast] using Algebra.norm_eq_prod_embeddings ℚ ℂ (α : k)
  let c : (k →ₐ[ℚ] ℂ) → (k →ₐ[ℚ] ℂ) := fun σ ↦
    { toRingHom := (starRingEnd ℂ).comp σ.toRingHom
      commutes' := fun r ↦ by simp }
  have hc_inv : ∀ σ, c (c σ) = σ := fun σ ↦ by
    ext x
    simp [c]
  have h_pos_re : ∀ σ : k →ₐ[ℚ] ℂ,
      (c σ = σ → ∃ r : ℝ, 0 < r ∧ σ (α : k) = (r : ℂ)) ∧
      (c σ ≠ σ → ∃ r : ℝ, 0 < r ∧ σ (α : k) * c σ (α : k) = (r : ℂ)) := by
    intro σ
    constructor
    · intro hfix
      have him : ∀ x : k, (σ x).im = 0 := fun x ↦ by
        have hx := AlgHom.congr_fun hfix x
        exact Complex.conj_eq_iff_im.mp hx
      let φ : k →+* ℝ :=
        { toFun := fun x ↦ (σ x).re
          map_one' := by simp
          map_mul' := fun x y ↦ by simp [him x, him y]
          map_zero' := by simp
          map_add' := fun x y ↦ by simp }
      refine ⟨φ (α : k), hpos φ, Complex.ext rfl (by simp [him])⟩
    · intro _
      refine ⟨Complex.normSq (σ (α : k)),
        Complex.normSq_pos.mpr ((map_ne_zero_iff _ σ.injective).mpr hα_k), ?_⟩
      simp [c, Complex.mul_conj]
  have h_exists_pos : ∀ T : Finset (k →ₐ[ℚ] ℂ), (∀ σ ∈ T, c σ ∈ T) →
      ∃ r : ℝ, 0 < r ∧ ∏ σ ∈ T, σ (α : k) = (r : ℂ) := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases hEmpty : T = ∅
      · subst hEmpty
        exact ⟨1, one_pos, by simp⟩
      · obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        by_cases hfix : c σ = σ
        · let T' := T.erase σ
          have hT'_sub : T' ⊂ T := Finset.erase_ssubset hσ
          have hT'_inv : ∀ τ ∈ T', c τ ∈ T' := by
            intro τ hτ
            rw [Finset.mem_erase] at hτ ⊢
            refine ⟨fun hEq ↦ hτ.1 ?_, hT τ hτ.2⟩
            have := congrArg c hEq
            rwa [hc_inv, hfix] at this
          obtain ⟨r₁, hr₁, hprod₁⟩ := ih T' hT'_sub hT'_inv
          obtain ⟨r₂, hr₂, hσ_eq⟩ := (h_pos_re σ).1 hfix
          refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, ?_⟩
          rw [← Finset.mul_prod_erase T _ hσ, hσ_eq, hprod₁, Complex.ofReal_mul]
        · let T' := (T.erase σ).erase (c σ)
          have hcσ_mem : c σ ∈ T.erase σ := Finset.mem_erase.mpr ⟨hfix, hT σ hσ⟩
          have hT'_sub : T' ⊂ T :=
            (Finset.erase_ssubset hcσ_mem).trans (Finset.erase_ssubset hσ)
          have hT'_inv : ∀ τ ∈ T', c τ ∈ T' := by
            intro τ hτ
            simp only [T', Finset.mem_erase] at hτ ⊢
            refine ⟨fun h1 ↦ hτ.2.1 ?_, fun h2 ↦ hτ.1 ?_, hT τ hτ.2.2⟩
            · have := congrArg c h1
              rwa [hc_inv, hc_inv] at this
            · have := congrArg c h2
              rwa [hc_inv] at this
          obtain ⟨r₁, hr₁, hprod₁⟩ := ih T' hT'_sub hT'_inv
          obtain ⟨r₂, hr₂, hpair⟩ := (h_pos_re σ).2 hfix
          refine ⟨r₂ * r₁, mul_pos hr₂ hr₁, ?_⟩
          rw [← Finset.mul_prod_erase T _ hσ, ← Finset.mul_prod_erase (T.erase σ) _ hcσ_mem,
            ← mul_assoc, hpair, hprod₁, Complex.ofReal_mul]
  obtain ⟨r, hr, h_eq⟩ := h_exists_pos Finset.univ (fun _ _ ↦ Finset.mem_univ _)
  have h_eq' : ((Algebra.norm ℚ (α : k) : ℝ) : ℂ) = (r : ℂ) := h_prod.trans h_eq
  exact Complex.ofReal_injective h_eq' ▸ hr

private lemma algebra_norm_cast_zmod_eq_one {k : Type} [Field k] [NumberField k]
    {q : ℕ} {α : 𝓞 k} (hmod : α - 1 ∈ Ideal.span {(q : 𝓞 k)}) :
    ((Algebra.norm ℤ α : ℤ) : ZMod q) = 1 := by
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton.mp hmod
  have hα : α = 1 + (q : ℤ) • β := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact eq_add_of_sub_eq' (by simpa [mul_comm] using hβ)
  let b := Module.Free.chooseBasis ℤ (𝓞 k)
  let M : Matrix _ _ ℤ := LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) α)
  have hdet : Algebra.norm ℤ α = M.det := by
    rw [Algebra.norm_apply, LinearMap.det_toMatrix b]
  rw [hdet]
  change (Int.castRingHom (ZMod q)) M.det = 1
  rw [RingHom.map_det]
  have hM_eq : M = 1 + (q : ℤ) • LinearMap.toMatrix b b (Algebra.lmul ℤ (𝓞 k) β) := by
    simp only [M, hα, map_add, map_one, map_zsmul, LinearMap.toMatrix_one]
  suffices hM : (Int.castRingHom (ZMod q)).mapMatrix M = 1 by rw [hM, Matrix.det_one]
  rw [hM_eq, map_add, map_one, map_zsmul]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, zsmul_eq_mul]
  simp

/-- The narrow ray-class character `χ ∘ Nm_{k/ℚ}` of modulus `q 𝓞 k` induced by a Dirichlet
character `χ : DirichletCharacter ℂ q`. -/
@[expose] public noncomputable def normRayClassChar (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    DedekindZetaZeroFree.RayClassCharacter k (Ideal.span {(q : 𝓞 k)}) where
  toFun I := if I = ⊥ then 0 else χ I.absNorm
  map_mul' I J := by
    by_cases hI : I = ⊥
    · simp [hI]
    · by_cases hJ : J = ⊥
      · simp [hJ]
      · have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
        simp [hI, hJ, hIJ, map_mul]
  map_top' := by simp
  eq_zero_iff' I := by
    by_cases hI : I = ⊥
    · simp [hI]
    · simp only [hI, ite_false, false_or, ne_eq, sup_span_natCast_eq_top_iff_coprime hI]
      constructor
      · intro h0 hcop
        have hu : IsUnit ((I.absNorm : ℕ) : ZMod q) := by
          rcases eq_or_ne q 0 with rfl | hq
          · have h1 : I.absNorm = 1 := by simpa using hcop
            simp [h1]
          · have : NeZero q := ⟨hq⟩
            exact (ZMod.isUnit_iff_coprime I.absNorm q).2 (Nat.Coprime.symm hcop)
        exact (hu.map χ).ne_zero h0
      · intro hncop
        have hnu : ¬IsUnit ((I.absNorm : ℕ) : ZMod q) := by
          intro hu
          apply hncop
          rcases eq_or_ne q 0 with rfl | hq
          · have h1 : I.absNorm = 1 := by
              have : IsUnit (I.absNorm : ℤ) := hu
              rw [Int.isUnit_iff] at this
              omega
            simp [h1]
          · have : NeZero q := ⟨hq⟩
            exact Nat.Coprime.symm ((ZMod.isUnit_iff_coprime I.absNorm q).1 hu)
        exact χ.map_nonunit hnu
  map_span' α hα hmod hpos := by
    have hne : Ideal.span {α} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hα
    rw [ite_eq_right hne, Ideal.absNorm_span_singleton]
    have hnorm_pos : 0 < Algebra.norm ℤ α := algebra_norm_pos_of_forall_real_pos hα hpos
    have hcast : (((Algebra.norm ℤ α).natAbs : ℕ) : ZMod q) = 1 := by
      have h1 : (((Algebra.norm ℤ α).natAbs : ℤ) : ZMod q) = 1 := by
        rw [Int.natAbs_of_nonneg hnorm_pos.le]
        exact algebra_norm_cast_zmod_eq_one hmod
      simpa using h1
    rw [hcast, map_one]

@[simp]
public lemma normRayClassChar_apply (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) (I : Ideal (𝓞 k)) :
    normRayClassChar k χ I = if I = ⊥ then 0 else χ I.absNorm := rfl

public lemma normRayClassChar_isPrincipal_iff (k : Type) [Field k] [NumberField k]
    {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (normRayClassChar k χ).IsPrincipal ↔
      ∀ I : Ideal (𝓞 k), I ≠ ⊥ → q.Coprime I.absNorm → χ I.absNorm = 1 := by
  constructor
  · intro h I hI hcop
    simpa [normRayClassChar, hI] using h I hI ((sup_span_natCast_eq_top_iff_coprime hI).2 hcop)
  · intro h I hI hsup
    simpa [normRayClassChar, hI] using h I hI ((sup_span_natCast_eq_top_iff_coprime hI).1 hsup)

public lemma tsum_rayClassChar_eq_tsum_ne_bot {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    (∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)) =
      ∑' I : {I : Ideal (𝓞 k) // I ≠ ⊥}, χ I.1 * (I.1.absNorm : ℂ) ^ (-s) := by
  symm
  refine tsum_subtype_eq_of_support_subset (s := {I : Ideal (𝓞 k) | I ≠ ⊥})
    (f := fun I : Ideal (𝓞 k) ↦ χ I * (I.absNorm : ℂ) ^ (-s)) fun I hI ↦ ?_
  simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hI ⊢
  intro hbot
  subst hbot
  have h0 : χ ⊥ = 0 := (χ.eq_zero_iff' ⊥).mpr (Or.inl rfl)
  simp [h0] at hI

/-- `L : ℂ → ℂ` is the entire completion of the Hecke `L`-function of a narrow ray-class character
`χ : DedekindZetaZeroFree.RayClassCharacter k m`: entire on `ℂ`, and on `Re s > 1` equal to
`(if χ.IsPrincipal then s - 1 else 1) * ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)`. -/
@[expose] public def IsEntireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧
  ∀ s : ℂ, 1 < s.re →
    L s = (if χ.IsPrincipal then s - 1 else 1) *
      ∑' I : Ideal (𝓞 k), χ I * (I.absNorm : ℂ) ^ (-s)

/-- The unique entire completion of the Hecke `L`-function of
`χ : DedekindZetaZeroFree.RayClassCharacter k m` (and `0` if none exists). -/
@[expose] public noncomputable def entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) : ℂ → ℂ :=
  if h : ∃ L : ℂ → ℂ, IsEntireRayHeckeL k χ L then h.choose else 0

public lemma IsEntireRayHeckeL.unique {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m} {L₁ L₂ : ℂ → ℂ}
    (h₁ : IsEntireRayHeckeL k χ L₁) (h₂ : IsEntireRayHeckeL k χ L₂) : L₁ = L₂ := by
  have h_eqOn : Set.EqOn L₁ L₂ Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ ↦ h₁.1.analyticAt z) (fun z _ ↦ h₂.1.analyticAt z) isPreconnected_univ
      (Set.mem_univ (2 : ℂ)) ?_
    have h_open : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [h_open] with s hs
    rw [h₁.2 s hs, h₂.2 s hs]
  exact funext fun z ↦ h_eqOn (Set.mem_univ z)

public lemma entireRayHeckeL_eq_of_isEntireRayHeckeL {k : Type} [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} {χ : DedekindZetaZeroFree.RayClassCharacter k m} {L : ℂ → ℂ}
    (hL : IsEntireRayHeckeL k χ L) : entireRayHeckeL k χ = L := by
  have hex : ∃ L' : ℂ → ℂ, IsEntireRayHeckeL k χ L' := ⟨L, hL⟩
  rw [entireRayHeckeL, dite_eq_left hex]
  exact hex.choose_spec.unique hL

public lemma differentiable_entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) :
    Differentiable ℂ (entireRayHeckeL k χ) := by
  rw [entireRayHeckeL]
  split_ifs with h
  · exact h.choose_spec.1
  · exact differentiable_const 0

@[fun_prop]
public lemma analyticAt_entireRayHeckeL (k : Type) [Field k] [NumberField k]
    {m : Ideal (𝓞 k)} (χ : DedekindZetaZeroFree.RayClassCharacter k m) (s : ℂ) :
    AnalyticAt ℂ (entireRayHeckeL k χ) s :=
  (differentiable_entireRayHeckeL k χ).analyticAt s

/-- **Analytic continuation and half-plane nonvanishing (`Re s > 31 / 32`, including at `s = 1`) for
every narrow ray-class Hecke `L`-function over an arbitrary number field `k`**, directly from
`DedekindZetaZeroFree.heckeL_ne_zero`, `partialRayZetaRegularization`, and
`NumberField.dedekindZeta_residue_ne_zero`. -/
public theorem exists_entire_rayHeckeL_ne_zero_of_re_gt
    (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) :
    ∃ L : ℂ → ℂ, IsEntireRayHeckeL k χ L ∧ ∀ s : ℂ, 31 / 32 < s.re → L s ≠ 0 := by
  obtain ⟨f, hf_diffOn, hf_entire, hf_sum, hf_nz⟩ :=
    DedekindZetaZeroFree.heckeL_ne_zero k m hm χ
  by_cases hprin : χ.IsPrincipal
  · obtain ⟨ρ, F, hF_diff, hF_sum⟩ :=
      DedekindZetaZeroFree.AbelianQuotient.partialRayZetaRegularization k m hm
    have : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm) :=
      Fintype.ofFinite _
    let L : ℂ → ℂ := fun s ↦
      (s - 1) * (∑ c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm, F c s) +
        (Fintype.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm) : ℂ) * ρ
    have hL_diff : Differentiable ℂ L :=
      ((differentiable_id.sub_const 1).mul
        (Differentiable.fun_sum fun c _ ↦ hF_diff c)).add_const _
    have hL_eq_right (s : ℂ) (hs : 1 < s.re) : L s = (s - 1) * f s := by
      have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hs; norm_num at hs)
      have h_sum_classes :
          HasSum (fun I : Ideal (𝓞 k) ↦
            ∑ c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm,
              if DedekindZetaZeroFree.AbelianQuotient.rayIdealClass k m hm I = some c then
                (I.absNorm : ℂ) ^ (-s) else 0)
            (∑ c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm,
              (F c s + ρ / (s - 1))) :=
        hasSum_sum fun c _ ↦ hF_sum c s hs
      have h_pointwise (I : Ideal (𝓞 k)) :
          (∑ c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm,
            if DedekindZetaZeroFree.AbelianQuotient.rayIdealClass k m hm I = some c then
              (I.absNorm : ℂ) ^ (-s) else 0) =
            χ I * (I.absNorm : ℂ) ^ (-s) := by
        cases hrc : DedekindZetaZeroFree.AbelianQuotient.rayIdealClass k m hm I with
        | none =>
          have hzero : χ I = 0 :=
            (χ.eq_zero_iff' I).mpr
              ((DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_eq_none_iff k m hm I).mp hrc)
          simp [hzero]
        | some c₀ =>
          have hnot : ¬(I = ⊥ ∨ I ⊔ m ≠ ⊤) := by
            intro hbad
            have := (DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_eq_none_iff k m hm I).mpr hbad
            rw [hrc] at this
            cases this
          push Not at hnot
          have hone : χ I = 1 := hprin I hnot.1 hnot.2
          simp [hone]
      have hf_eq_sum :
          f s = ∑ c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm,
            (F c s + ρ / (s - 1)) :=
        (hf_sum s hs).unique (h_sum_classes.congr_fun fun I ↦ (h_pointwise I).symm)
      rw [hf_eq_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_add]
      dsimp only [L]
      field_simp [hs1]
    have hL_eq_compl (s : ℂ) (hs1 : s ≠ 1) : L s = (s - 1) * f s := by
      have h_eqOn : Set.EqOn L (fun z ↦ (z - 1) * f z) ({1}ᶜ : Set ℂ) := by
        refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
          (hL_diff.differentiableOn.analyticOnNhd isOpen_compl_singleton)
          (((differentiable_id.sub_const 1).differentiableOn.mul hf_diffOn).analyticOnNhd
            isOpen_compl_singleton)
          (isConnected_compl_singleton_of_one_lt_rank
            (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
          (z₀ := 2) (by norm_num) ?_
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
          (by norm_num : 1 < (2 : ℂ).re)] with z hz
        exact hL_eq_right z hz
      exact h_eqOn (by simpa using hs1)
    have hL_one_ne : L 1 ≠ 0 := by
      let S := (DedekindZetaZeroFree.AbelianQuotient.narrowIdealModulus k m hm).finitePart.support
      let χ₀ := DedekindZetaZeroFree.AbelianQuotient.trivialRayCharacter k
      have hzero : ∀ p ∈ S, χ p.asIdeal = 0 :=
        DedekindZetaZeroFree.HeckeCorollary.rayCharacter_eq_zero_of_mem_modulus_support k m hm χ
      have hagree : ∀ p ∉ S, χ p.asIdeal = χ₀ p.asIdeal := by
        intro p hp
        have hcoprime : p.asIdeal ⊔ m = ⊤ := by
          by_contra hne
          have hnone := DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_eq_none k m hm
            p.asIdeal (Or.inr hne)
          rw [DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_of_finitePrime k m hm p hp] at hnone
          contradiction
        rw [hprin p.asIdeal p.ne_bot hcoprime]
        simp [χ₀, DedekindZetaZeroFree.AbelianQuotient.trivialRayCharacter_apply, p.ne_bot]
      have htrivial (s : ℂ) (hs : 1 < s.re) :
          (∑' I : Ideal (𝓞 k), χ₀ I * (I.absNorm : ℂ) ^ (-s)) = NumberField.dedekindZeta k s := by
        apply HasSum.tsum_eq
        refine (DedekindZetaZeroFree.Odlyzko.hasSum_idealInverseNormPower k hs).congr_fun fun I ↦ ?_
        by_cases hI : I = ⊥
        · simp [χ₀, DedekindZetaZeroFree.AbelianQuotient.trivialRayCharacter_apply, hI,
            DedekindZetaZeroFree.Odlyzko.idealInverseNormPower]
        · simp [χ₀, DedekindZetaZeroFree.AbelianQuotient.trivialRayCharacter_apply, hI,
            DedekindZetaZeroFree.Odlyzko.idealInverseNormPower_of_ne_zero k s hI]
      have hL_eq_zeta (s : ℂ) (hs : 1 < s.re) :
          L s = (s - 1) * NumberField.dedekindZeta k s *
            DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S s := by
        have heq := DedekindZetaZeroFree.HeckeCorollary.rayCharacter_eulerCorrection k m ⊤ hm
          top_ne_bot χ χ₀ S hzero hagree s hs
        rw [htrivial s hs, (hf_sum s hs).tsum_eq] at heq
        rw [hL_eq_right s hs, heq, mul_assoc]
      have hlimL : Filter.Tendsto (fun x : ℝ ↦ L (x : ℂ)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (L 1)) := by
        have h := ((hL_diff.continuous.comp Complex.continuous_ofReal).continuousAt (x := (1 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
        simpa only [Function.comp_def, Complex.ofReal_one] using h
      have hecont : Continuous (DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S) :=
        (DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection_differentiable k χ₀ S).continuous
      have hlimR : Filter.Tendsto
          (fun x : ℝ ↦ ((x : ℂ) - 1) * NumberField.dedekindZeta k x *
            DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S x)
          (nhdsWithin 1 (Set.Ioi 1))
          (nhds ((NumberField.dedekindZeta_residue k : ℂ) *
            DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S 1)) := by
        simpa only [Function.comp_def, Complex.ofReal_one] using
          (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT k).mul
            ((hecont.comp Complex.continuous_ofReal).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds)
      have hL1 : L 1 = (NumberField.dedekindZeta_residue k : ℂ) *
          DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S 1 := by
        refine tendsto_nhds_unique hlimL (hlimR.congr' ?_)
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hL_eq_zeta (x : ℂ) (by simpa using hx)).symm
      rw [hL1]
      exact mul_ne_zero
        (Complex.ofReal_ne_zero.mpr (NumberField.dedekindZeta_residue_ne_zero k))
        (DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection_ne_zero k χ₀
          (DedekindZetaZeroFree.AbelianQuotient.rayCharacter_norm_le_one k ⊤ top_ne_bot χ₀) S 1
          (by norm_num))
    refine ⟨L, ⟨hL_diff, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
    · rw [ite_eq_left hprin, hL_eq_right s hs, ← (hf_sum s hs).tsum_eq]
    · by_cases hs1 : s = 1
      · exact hs1 ▸ hL_one_ne
      · rw [hL_eq_compl s hs1]
        exact mul_ne_zero (sub_ne_zero.mpr hs1) (hf_nz s hs (Or.inl hs1))
  · refine ⟨f, ⟨hf_entire hprin, fun s hs ↦ ?_⟩, fun s hs ↦ hf_nz s hs (Or.inr hprin)⟩
    rw [ite_eq_right hprin, one_mul, ← (hf_sum s hs).tsum_eq]

/-- **Half-plane nonvanishing (`Re s > 31 / 32`, including at `s = 1`)** of `New.entireRayHeckeL k χ`
for every narrow ray-class character `χ : DedekindZetaZeroFree.RayClassCharacter k m` (`m ≠ ⊥`). -/
public theorem entireRayHeckeL_ne_zero_of_re_gt
    (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) {s : ℂ} (hs : 31 / 32 < s.re) :
    entireRayHeckeL k χ s ≠ 0 := by
  obtain ⟨L, hL_ent, hL_nz⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm χ
  rw [entireRayHeckeL_eq_of_isEntireRayHeckeL hL_ent]
  exact hL_nz s hs

/-- **Primitive character descent:** every narrow ray-class character `χ` of modulus `m ≠ ⊥`
over any number field `k` is induced by a primitive character `χ₀` of some modulus `f ∣ m` (`f ≠ ⊥`),
with `χ.IsPrincipal ↔ χ₀.IsPrincipal`. -/
public theorem exists_primitive_rayClassChar
    (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) :
    ∃ (f : Ideal (𝓞 k)), f ≠ ⊥ ∧ f ∣ m ∧
      ∃ χ₀ : DedekindZetaZeroFree.RayClassCharacter k f,
        χ₀.IsPrimitive ∧
        (∀ I : Ideal (𝓞 k), χ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else χ₀ I) ∧
        (χ.IsPrincipal ↔ χ₀.IsPrincipal) :=
  DedekindZetaZeroFree.LargeSieve.initial_ray_primitive_descent k m hm χ

/-- For every nonzero ideal `m` of a number field `k`, there are only finitely many narrow
ray-class characters modulo `m`. -/
public theorem finite_rayClassCharacter
    (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥) :
    Finite (DedekindZetaZeroFree.RayClassCharacter k m) := by
  have _ : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm) :=
    DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_finite k m hm
  let _ : Fintype (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm) := Fintype.ofFinite _
  let N : ℕ := Fintype.card (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm)
  have hN_pos : 0 < N := Fintype.card_pos
  have hfin_roots : Finite {z : ℂ // z ^ N = 1} := by
    have hsub : {z : ℂ | z ^ N = 1} ⊆ (Polynomial.X ^ N - Polynomial.C (1 : ℂ)).roots.toFinset := by
      intro z hz
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
      · simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact hz
      · intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
    exact Set.Finite.to_subtype ((Finset.finite_toSet _).subset hsub)
  have _ : Finite (DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm → {z : ℂ // z ^ N = 1}) :=
    inferInstance
  choose desc hdesc _ using fun χ : DedekindZetaZeroFree.RayClassCharacter k m ↦
    DedekindZetaZeroFree.AbelianQuotient.rayCharacterDescent k m hm χ
  let Φ (χ : DedekindZetaZeroFree.RayClassCharacter k m)
      (c : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass k m hm) : {z : ℂ // z ^ N = 1} :=
    ⟨desc χ c, by
      rw [← map_pow]
      have hpow : c ^ N = 1 := pow_card_eq_one
      rw [hpow, map_one]⟩
  refine Finite.of_injective Φ fun χ₁ χ₂ hEq ↦ ?_
  have hfun : (χ₁ : Ideal (𝓞 k) → ℂ) = χ₂ := by
    ext I
    rw [hdesc χ₁ I, hdesc χ₂ I]
    cases h : DedekindZetaZeroFree.AbelianQuotient.rayIdealClass k m hm I with
    | none => rfl
    | some c =>
      have := congrArg (fun g ↦ (g c).1) hEq
      exact this
  cases χ₁; cases χ₂
  simp only [DedekindZetaZeroFree.RayClassCharacter.mk.injEq]
  exact hfun

/-- If `χ : RayClassCharacter k m` is non-principal and induced by `χ₀ : RayClassCharacter k f`
(`m ≠ ⊥`, `f ≠ ⊥`) whose entire `L`-function is `L`, then every zero of `entireRayHeckeL k χ` in
`Re s > 0` is a zero of `L` (because the finite Euler correction has no zeros in `Re s > 0`). -/
public theorem entireRayHeckeL_eq_zero_imp_of_induced
    (k : Type) [Field k] [NumberField k] {m f : Ideal (𝓞 k)} (hm : m ≠ ⊥) (hf : f ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m)
    (χ₀ : DedekindZetaZeroFree.RayClassCharacter k f)
    (hχ_np : ¬χ.IsPrincipal)
    (hind : ∀ I : Ideal (𝓞 k), χ I = if I = ⊥ ∨ I ⊔ m ≠ ⊤ then 0 else χ₀ I)
    {L : ℂ → ℂ} (hL_diff : Differentiable ℂ L)
    (hL_eq : ∀ s : ℂ, 1 < s.re → L s = ∑' I : Ideal (𝓞 k), χ₀ I * (I.absNorm : ℂ) ^ (-s))
    {s : ℂ} (hs : 0 < s.re) (hzero : entireRayHeckeL k χ s = 0) :
    L s = 0 := by
  let S := (DedekindZetaZeroFree.AbelianQuotient.narrowIdealModulus k m hm).finitePart.support
  have hzeroS : ∀ P ∈ S, χ P.asIdeal = 0 :=
    DedekindZetaZeroFree.HeckeCorollary.rayCharacter_eq_zero_of_mem_modulus_support k m hm χ
  have hagree : ∀ P ∉ S, χ P.asIdeal = χ₀ P.asIdeal := by
    intro P hP
    have hcop : P.asIdeal ⊔ m = ⊤ := by
      by_contra hne
      have hnone := DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_eq_none k m hm
        P.asIdeal (Or.inr hne)
      rw [DedekindZetaZeroFree.AbelianQuotient.rayIdealClass_of_finitePrime k m hm P hP] at hnone
      contradiction
    rw [hind P.asIdeal]
    simp [P.ne_bot, hcop]
  obtain ⟨L_full, hL_full_ent, -⟩ := exists_entire_rayHeckeL_ne_zero_of_re_gt k hm χ
  have h_eq_full : entireRayHeckeL k χ = L_full := entireRayHeckeL_eq_of_isEntireRayHeckeL hL_full_ent
  have h_eq_right (z : ℂ) (hz : 1 < z.re) :
      L_full z = L z * DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S z := by
    have h1 := hL_full_ent.2 z hz
    rw [ite_eq_right hχ_np, one_mul] at h1
    rw [h1, hL_eq z hz]
    exact DedekindZetaZeroFree.HeckeCorollary.rayCharacter_eulerCorrection k m f hm hf χ χ₀ S
      hzeroS hagree z hz
  have h_all : ∀ z : ℂ, L_full z = L z * DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S z := by
    have h_ev : L_full =ᶠ[nhds (2 : ℂ)]
        fun z ↦ L z * DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S z := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)]
        with z hz
      exact h_eq_right z hz
    have h_eqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hL_full_ent.1.differentiableOn.analyticOnNhd isOpen_univ)
      ((hL_diff.mul (DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection_differentiable k χ₀ S)).differentiableOn.analyticOnNhd
        isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) h_ev
    exact fun z ↦ h_eqOn (Set.mem_univ z)
  have hmul0 : L s * DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S s = 0 := by
    rw [← h_all s, ← h_eq_full]
    exact hzero
  have hcorr_ne : DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection k χ₀ S s ≠ 0 :=
    DedekindZetaZeroFree.HeckeCorollary.finiteEulerCorrection_ne_zero k χ₀
      (DedekindZetaZeroFree.AbelianQuotient.rayCharacter_norm_le_one k f hf χ₀) S s hs
  exact (mul_eq_zero.1 hmul0).resolve_right hcorr_ne

/-- Every narrow ray-class character `χ` of modulus `m ≠ ⊥` has `‖χ I‖ ≤ 1` for all ideals `I`. -/
public theorem norm_rayClassChar_le_one
    (k : Type) [Field k] [NumberField k] {m : Ideal (𝓞 k)} (hm : m ≠ ⊥)
    (χ : DedekindZetaZeroFree.RayClassCharacter k m) (I : Ideal (𝓞 k)) :
    ‖χ I‖ ≤ 1 :=
  DedekindZetaZeroFree.AbelianQuotient.rayCharacter_norm_le_one k m hm χ I

end New
