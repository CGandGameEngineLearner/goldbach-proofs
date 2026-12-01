import New.BrumerStark.HilbertOrdinaryCusp
import New.BrumerStark.HilbertCuspUnimodular
import New.BrumerStark.HilbertOrdinaryGeneralized
import New.BrumerStark.HilbertHeckeLevelNumberField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# The ordinary-cusp theorem for a totally real number field

`cuspConst_eq_zero` (Dasgupta–Kakde, *On constant terms of Eisenstein series*, Theorem 5.1,
Proof 2) asks for a totally positive generator `π` of a power `pʳ` with `(π - 1) pᵛ ⊆ n`. For the
ring of integers of a totally real field it exists:

* `exists_totallyPositive_generator_pow`: for a nonzero prime `p` and a nonzero ideal `n` there are
  `r > 0`, `v` and `π` totally positive with `(π) = pʳ` and `(π - 1) pᵛ ⊆ n`. (Write `n = pᵛ n'`
  with `n'` prime to `p`; `pʰ = (π₁)` for the class number `h`; `π₁` is a unit modulo `n'`, of
  finite order dividing `m`; take `π = π₁^(2m)`.)
* `prod_realEmb_eq_absNorm_pow`: the product of the real embeddings of a totally positive
  generator of `pʳ` is `N(p)ʳ`.
* `IsLevelForm.heckeU_eigen_cusp`: for a form of level `n`, the equation `U_q Φ = lam Φ` on the
  standard charts `(𝔠 z ⊕ O, 1)` gives it at every cusp of level `n` (`HilbertCuspUnimodular`).
* `IsLevelForm.cuspConst_eq_zero_numberField`: the theorem below for a form of level `n` with
  the `U_p`-equation on the standard charts only.
* `cuspConst_eq_zero_of_iterate_numberField`: the theorem for the functions killed by a power of
  `U_p - lam` on the standard charts (generalized eigenvectors; no reduction to eigenforms).
* `pow_ne_of_norm_eq_one`: the condition on `lam` holds for a `p`-adic unit when `k > 1`.
* `cuspConst_eq_zero_of_ordinary_numberField`: the assembly over a set `P` of primes dividing the
  level: vanishing at the cusps above `∞` at all the primes of `P` gives vanishing at all cusps.
* `cuspConst_eq_zero_numberField`: a `U_p`-eigenfunction (normalised with `ν = N(p)⁻¹`) with the
  laws (A0), (A1) and constant terms at the cusps of level `n`, vanishing at the cusps above `∞` at
  `p`, has
  constant term `0` at every cusp not above `∞` at `p`, provided the eigenvalue `lam` satisfies
  `lamʳ ≠ N(p)^((k-1) r)` for all `r > 0`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal NumberField NumberField.InfinitePlace

namespace New.BrumerStark

section Charts

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ) [Fintype ι] [Nonempty ι]

/-- For a form of level `n ≠ 0`, the equation `U_q Φ = lam Φ` on the standard charts
`(𝔠 z ⊕ O, 1)` gives it at every cusp of level `n`: both sides are slashes, by the same matrix of
determinant `1`, of their components on the standard chart `𝔞 𝔟 z ⊕ O`. -/
theorem IsLevelForm.heckeU_eigen_cusp {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀) (hn : n ≠ ⊥)
    (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥) (hnq : n ≤ q) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {lam : ℂ}
    (heig : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≠ 0 → ∀ z ∈ hilbertTube ι,
      New.BrumerStark.heckeU emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ (chartLattice emb 𝔠 1 z)
          (oneVec emb) = lam * Φ (chartLattice emb 𝔠 1 z) (oneVec emb))
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    New.BrumerStark.heckeU emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ (chartLattice emb 𝔞 𝔟 z)
        (chartVec emb z a₀ b₀) = lam * Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) := by
  have hU := h.heckeU emb q hq hnq hD hdual
  obtain ⟨a₁, b₁, x, y, hdet, H⟩ := apply_primitiveCusp_eq_slash emb hn h𝔞 h𝔟 ha₀ hb₀ hprim
  rw [H _ k hU.congr hU.homog z hz, H Φ k h.congr h.homog z hz,
    heig _ (mul_ne_zero h𝔞 h𝔟) _ (cuspMoebius_mem_tube emb hz hdet)]
  ring

end Charts

variable (F : Type*) [Field F] [NumberField F] [IsTotallyReal F]

omit [IsTotallyReal F] in
/-- A power of a nonzero prime `p` has a totally positive generator congruent to `1` modulo the
part of `n` prime to `p`. -/
theorem exists_totallyPositive_generator_pow (p n : Ideal (𝓞 F)) [hpm : p.IsMaximal] (hp : p ≠ ⊥)
    (hn : n ≠ ⊥) :
    ∃ (r : ℕ) (π₀ : 𝓞 F) (v : ℕ), 0 < r ∧ (∀ i, 0 < realEmb F i (algebraMap (𝓞 F) F π₀)) ∧
      Ideal.span {π₀} = p ^ r ∧ ∀ w ∈ p ^ v, (π₀ - 1) * w ∈ n := by
  -- `n = pᵛ n'` with `n'` prime to `p`
  have hfm : FiniteMultiplicity p n :=
    FiniteMultiplicity.of_not_isUnit (fun h ↦ hpm.ne_top (Ideal.isUnit_iff.1 h)) hn
  obtain ⟨n', hn', hndvd⟩ := hfm.exists_eq_pow_mul_and_not_dvd
  set v := multiplicity p n
  have hn'0 : n' ≠ ⊥ := by
    rintro rfl
    exact hn (by rw [hn', Ideal.mul_bot])
  have hsup : p ⊔ n' = ⊤ := by
    by_contra hcon
    have h1 : p = p ⊔ n' := hpm.eq_of_le hcon le_sup_left
    exact hndvd (Ideal.dvd_iff_le.2 (h1 ▸ le_sup_right))
  -- `pʰ` is principal
  set h := Fintype.card (ClassGroup (𝓞 F)) with hh
  have hh0 : 0 < h := Fintype.card_pos
  have hp0 : p ∈ (Ideal (𝓞 F))⁰ := mem_nonZeroDivisors_of_ne_zero hp
  have hcl : ClassGroup.mk0 ⟨p ^ h, pow_mem hp0 h⟩ = 1 := by
    have e : (⟨p ^ h, pow_mem hp0 h⟩ : (Ideal (𝓞 F))⁰) = ⟨p, hp0⟩ ^ h := Subtype.ext rfl
    rw [e, map_pow, hh, pow_card_eq_one]
  obtain ⟨⟨π₁, hπ₁⟩⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem hp0 h)).1 hcl
  have hπ₁' : p ^ h = Ideal.span {π₁} := hπ₁
  have hπ₁0 : π₁ ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hπ₁'
    exact hp (pow_eq_zero_iff hh0.ne' |>.1 hπ₁')
  -- `π₁` is a unit modulo `n'`
  have hsup' : p ^ h ⊔ n' = ⊤ := Ideal.pow_sup_eq_top hsup
  have h1 : (1 : 𝓞 F) ∈ p ^ h ⊔ n' := by rw [hsup']; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  rw [hπ₁'] at ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  have hfin : Finite (𝓞 F ⧸ n') := Ideal.finiteQuotientOfFreeOfNeBot n' hn'0
  have hmk : Ideal.Quotient.mk n' π₁ * Ideal.Quotient.mk n' c = 1 := by
    rw [← map_mul, ← map_one (Ideal.Quotient.mk n'), Ideal.Quotient.eq]
    have e : π₁ * c - 1 = -b := by rw [← hab]; ring
    rw [e]
    exact n'.neg_mem hb
  have hu : IsUnit (Ideal.Quotient.mk n' π₁) := IsUnit.of_mul_eq_one _ hmk
  set m := Nat.card (𝓞 F ⧸ n')ˣ with hm
  have hm0 : 0 < m := Nat.card_pos
  have hpow : hu.unit ^ m = 1 := pow_card_eq_one'
  have hmem : π₁ ^ m - 1 ∈ n' := by
    have h2 := congrArg Units.val hpow
    rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one, ← map_pow,
      ← map_one (Ideal.Quotient.mk n'), Ideal.Quotient.eq] at h2
    exact h2
  -- `π = π₁^(2m)`
  refine ⟨h * (2 * m), π₁ ^ (2 * m), v, Nat.mul_pos hh0 (Nat.mul_pos two_pos hm0), fun i ↦ ?_,
    ?_, fun w hw ↦ ?_⟩
  · have e : algebraMap (𝓞 F) F (π₁ ^ (2 * m)) =
        algebraMap (𝓞 F) F (π₁ ^ m) * algebraMap (𝓞 F) F (π₁ ^ m) := by
      rw [← map_mul, ← pow_add, two_mul]
    rw [e, map_mul]
    refine mul_self_pos.2 ((map_ne_zero (realEmb F i)).2 ?_)
    exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 (pow_ne_zero m hπ₁0)
  · rw [← Ideal.span_singleton_pow, ← hπ₁', ← pow_mul]
  · have e : π₁ ^ (2 * m) - 1 = (π₁ ^ m - 1) * (π₁ ^ m + 1) := by ring
    have h3 : π₁ ^ (2 * m) - 1 ∈ n' := by
      rw [e]
      exact n'.mul_mem_right _ hmem
    rw [hn', mul_comm (π₁ ^ (2 * m) - 1) w]
    exact Ideal.mul_mem_mul hw h3

/-- The product of the real embeddings of a totally positive element is the absolute value of its
norm. -/
theorem prod_realEmb_eq_abs_norm {x : F} (hx : ∀ i, 0 < realEmb F i x) :
    ∏ i, realEmb F i x = ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
  rw [← prod_eq_abs_norm]
  refine Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun v ↦ IsTotallyReal.isReal v) _ _ fun i ↦ ?_
  show realEmb F i x = i.1 x ^ mult i.1
  rw [mult_isReal i, pow_one, ← norm_embedding_of_isReal i.2]
  exact (Real.norm_of_nonneg (hx i).le).symm

/-- The product of the real embeddings of a totally positive generator of `pʳ` is `N(p)ʳ`. -/
theorem prod_realEmb_eq_absNorm_pow {p : Ideal (𝓞 F)} {r : ℕ} {π₀ : 𝓞 F}
    (hpos : ∀ i, 0 < realEmb F i (algebraMap (𝓞 F) F π₀)) (hπ : Ideal.span {π₀} = p ^ r) :
    ∏ i, (realEmb F i (algebraMap (𝓞 F) F π₀) : ℂ) = ((Ideal.absNorm p : ℕ) : ℂ) ^ r := by
  have h1 := prod_realEmb_eq_abs_norm F hpos
  have h2 : |Algebra.norm ℚ (algebraMap (𝓞 F) F π₀)| = ((Ideal.absNorm p ^ r : ℕ) : ℚ) := by
    rw [← map_pow, ← hπ, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
    congr 1
    exact (Algebra.coe_norm_int π₀).symm
  rw [h2] at h1
  rw [← Complex.ofReal_prod, h1]
  push_cast
  rfl

/-- The condition on the eigenvalue in terms of the absolute norm: for a totally positive
generator `π` of `pʳ`, `r > 0`, and `ν = N(p)⁻¹`, the hypothesis `lamʳ ≠ νʳ N(π)^k` of
`cuspConst_eq_zero` follows from `lamʳ ≠ (N(p)^(k-1))ʳ`. -/
theorem pow_ne_inv_pow_mul_prod {p : Ideal (𝓞 F)} (hp : p ≠ ⊥) {r : ℕ} (hr : 0 < r) {π₀ : 𝓞 F}
    (hpos : ∀ i, 0 < realEmb F i (algebraMap (𝓞 F) F π₀)) (hπ : Ideal.span {π₀} = p ^ r)
    {k : ℤ} {lam : ℂ}
    (hne : ∀ r : ℕ, 0 < r → lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r) :
    lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ)⁻¹) ^ r *
      (∏ i, (realEmb F i (algebraMap (𝓞 F) F π₀) : ℂ)) ^ k := by
  have hN0 : ((Ideal.absNorm p : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun h0 ↦ hp (Ideal.absNorm_eq_zero_iff.1 h0)
  rw [prod_realEmb_eq_absNorm_pow F hpos hπ]
  have e : (((Ideal.absNorm p : ℕ) : ℂ)⁻¹) ^ r * (((Ideal.absNorm p : ℕ) : ℂ) ^ r) ^ k =
      (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r := by
    rw [zpow_sub_one₀ hN0, mul_pow, mul_comm, ← zpow_natCast (((Ideal.absNorm p : ℕ) : ℂ) ^ k) r,
      ← zpow_mul, mul_comm k (r : ℤ), zpow_mul, zpow_natCast]
  rw [e]
  exact hne r hr

omit [NumberField F] [IsTotallyReal F] in
/-- The condition on the eigenvalue for a `p`-adic unit: if `lam = ι u` with `‖u‖ = 1` in a normed
field in which `‖N‖ < 1`, and `k > 1`, then `lamʳ ≠ (N^(k-1))ʳ` for all `r > 0`. -/
theorem pow_ne_of_norm_eq_one {E : Type*} [NormedField E] (ι : E →+* ℂ) {u : E} (hu : ‖u‖ = 1)
    {N : ℕ} (hN : ‖(N : E)‖ < 1) {k : ℤ} (hk : 1 < k) {r : ℕ} (hr : 0 < r) :
    ι u ^ r ≠ ((N : ℂ) ^ (k - 1)) ^ r := by
  intro h
  have hk' : k - 1 = (((k - 1).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hk', zpow_natCast, ← pow_mul] at h
  have h2 : ι (u ^ r) = ι ((N : E) ^ ((k - 1).toNat * r)) := by
    rw [map_pow, map_pow, map_natCast]
    exact h
  have h3 := congrArg norm (ι.injective h2)
  rw [norm_pow, norm_pow, hu, one_pow] at h3
  have hpos : (k - 1).toNat * r ≠ 0 := (Nat.mul_pos (by omega) hr).ne'
  have h4 : ‖(N : E)‖ ^ ((k - 1).toNat * r) < 1 := pow_lt_one₀ (norm_nonneg _) hN hpos
  rw [← h3] at h4
  exact lt_irrefl _ h4

variable {F} {T : Finset (Ideal (𝓞 F))}

/-- Dasgupta–Kakde, *On constant terms of Eisenstein series*, Theorem 5.1 (eigenform case) for a
totally real field: a `U_p`-eigenfunction with the laws (A0), (A1) of level `n ≠ 0` whose constant
terms vanish at the cusps above `∞` at `p` has constant term `0` at every cusp not above `∞` at
`p`, when no power `lamʳ`, `r > 0`, of the eigenvalue equals `N(p)^((k-1) r)`. -/
theorem cuspConst_eq_zero_numberField
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {κ : FractionalIdeal (𝓞 F)⁰ F → FractionalIdeal (𝓞 F)⁰ F → F → F → ℂ}
    {n : Ideal (𝓞 F)} (h : HasCuspConstants (realEmb F) n T Φ κ) (p : Ideal (𝓞 F)) [p.IsMaximal]
    (hp : p ≠ ⊥) (hn : n ≠ ⊥) {k : ℤ}
    (hcongr : ∀ (L : Submodule (𝓞 F) (EmbSpace (realEmb F))) (e e' : EmbSpace (realEmb F)),
      e - e' ∈ n • L → Φ L e = Φ L e')
    (hhom : ∀ α : {v : InfinitePlace F // v.IsReal} → ℂ, (∀ i, α i ≠ 0) →
      ∀ (L : Submodule (𝓞 F) (EmbSpace (realEmb F))) (e : EmbSpace (realEmb F)),
        Φ (L.map (scaleMap (realEmb F) α)) (scaleMap (O := 𝓞 F) (realEmb F) α e) =
          (∏ i, α i) ^ (-k) * Φ L e)
    {lam : ℂ}
    (heig : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsLevelCusp n T 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        heckeU (realEmb F) ((Ideal.absNorm p : ℕ) : ℂ)⁻¹ p Φ
            (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀) =
          lam * Φ (chartLattice (realEmb F) 𝔞 𝔟 z) (chartVec (realEmb F) z a₀ b₀))
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (hne : ∀ r : ℕ, 0 < r → lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r)
    {𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : F} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ 𝔞 𝔟 a₀ b₀ = 0 := by
  have hfin : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hp
  obtain ⟨r, π₀, v, hr, hpos, hspan, hπn⟩ := exists_totallyPositive_generator_pow F p n hp hn
  have hπ : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F π₀) =
      (p : FractionalIdeal (𝓞 F)⁰ F) ^ r := by
    rw [← coeIdeal_span_singleton, hspan, coeIdeal_pow]
  exact cuspConst_eq_zero p hp (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ) h hcongr hhom heig hvan h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim
    hpos hπ hπn (pow_ne_inv_pow_mul_prod F hp hr hpos hspan hne)

/-- The generalized eigenvectors of `U_p`, for a totally real field: a function with the laws
(A0), (A1) of level `n ≠ 0`, `p ∣ n`, killed on the standard charts `(𝔠 z ⊕ O, 1)` by a power of
`U_p - lam`, with constant terms at the cusps of level `n` vanishing above `∞` at `p`, has
constant term `0` at every cusp not above `∞` at `p`, when no power `lamʳ`, `r > 0`, equals
`N(p)^((k-1) r)` (`pow_ne_of_norm_eq_one`: true for a `p`-adic unit `lam` and `k > 1`). This is
Theorem 5.1 of *On constant terms of Eisenstein series* on the generalized eigenspaces of `U_p`,
without the reduction to eigenforms. -/
theorem cuspConst_eq_zero_of_iterate_numberField {n : Ideal (𝓞 F)} (hn : n ≠ ⊥) {k : ℤ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {κ : FractionalIdeal (𝓞 F)⁰ F → FractionalIdeal (𝓞 F)⁰ F → F → F → ℂ}
    (hΦ : IsLevelFunction (realEmb F) n k Φ) (hκ : HasCuspConstants (realEmb F) n T Φ κ)
    (p : Ideal (𝓞 F)) [p.IsMaximal] (hp : p ≠ ⊥) (hnp : n ≤ p) {lam : ℂ}
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (m : ℕ)
    (hgen : ∀ 𝔠 : FractionalIdeal (𝓞 F)⁰ F, 𝔠 ≠ 0 →
      ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        ((heckeUSub (realEmb F) ((Ideal.absNorm p : ℕ) : ℂ)⁻¹ lam p)^[m] Φ)
          (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F)) = 0)
    (hne : ∀ r : ℕ, 0 < r → lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r)
    {𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : F} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ 𝔞 𝔟 a₀ b₀ = 0 := by
  have hfin : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hp
  obtain ⟨r, π₀, v, hr, hpos, hspan, hπn⟩ := exists_totallyPositive_generator_pow F p n hp hn
  have hπ : spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F π₀) =
      (p : FractionalIdeal (𝓞 F)⁰ F) ^ r := by
    rw [← coeIdeal_span_singleton, hspan, coeIdeal_pow]
  exact cuspConst_eq_zero_of_iterate_charts p hp (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)
    (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ) hn hnp hΦ hκ hvan m hgen hpos hπ hπn
    (pow_ne_inv_pow_mul_prod F hp hr hpos hspan hne) h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim

/-- The same for a form of level `n`, with the `U_p`-equation asked on the standard charts
`(𝔠 z ⊕ O, 1)` only (as in the definition of a stabilised point): a form of level `n ≠ 0`,
`p ∣ n`, with `U_p Φ = lam Φ` on the standard charts and constant terms at the cusps of level `n`
vanishing above `∞` at `p`, has constant term `0` at every cusp not above `∞` at `p`, when no
power `lamʳ`, `r > 0`, equals `N(p)^((k-1) r)`. -/
theorem IsLevelForm.cuspConst_eq_zero_numberField {n : Ideal (𝓞 F)} {k : ℤ}
    {χ : Ideal (𝓞 F) → ℂ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}
    (h : IsLevelForm (realEmb F) n (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) k χ
      Φ c c₀) (hn : n ≠ ⊥)
    {κ : FractionalIdeal (𝓞 F)⁰ F → FractionalIdeal (𝓞 F)⁰ F → F → F → ℂ}
    (hκ : HasCuspConstants (realEmb F) n T Φ κ) (p : Ideal (𝓞 F)) [p.IsMaximal] (hp : p ≠ ⊥)
    (hnp : n ≤ p) {lam : ℂ}
    (heig : ∀ 𝔠 : FractionalIdeal (𝓞 F)⁰ F, 𝔠 ≠ 0 →
      ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        New.BrumerStark.heckeU (realEmb F) ((Ideal.absNorm p : ℕ) : ℂ)⁻¹ p Φ (chartLattice (realEmb F) 𝔠 1 z)
            (oneVec (realEmb F)) =
          lam * Φ (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F)))
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    (hne : ∀ r : ℕ, 0 < r → lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r)
    {𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : F} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ 𝔞 𝔟 a₀ b₀ = 0 := by
  have hfin : Finite (𝓞 F ⧸ p) := Ideal.finiteQuotientOfFreeOfNeBot p hp
  have hN : Ideal.absNorm p = Nat.card (𝓞 F ⧸ p) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have heig' : ∀ 𝔠 : FractionalIdeal (𝓞 F)⁰ F, 𝔠 ≠ 0 →
      ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
        New.BrumerStark.heckeU (realEmb F) ((Nat.card (𝓞 F ⧸ p) : ℕ) : ℂ)⁻¹ p Φ (chartLattice (realEmb F) 𝔠 1 z)
            (oneVec (realEmb F)) =
          lam * Φ (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F)) := by
    rw [← hN]
    exact heig
  refine New.BrumerStark.cuspConst_eq_zero_numberField hκ p hp hn h.congr h.homog
    (fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz ↦ ?_) hvan hne h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim
  rw [hN]
  exact h.heckeU_eigen_cusp (realEmb F) hn p hp hnp
    (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero) (fun 𝔟 h𝔟 ξ ↦ mem_dual_mul_inv_iff F h𝔟 ξ)
    heig' h𝔞 h𝔟 ha₀ hb₀ hprim.prim hz

/-- Theorem 5.1 of Dasgupta–Kakde, *On constant terms of Eisenstein series*, for the functions
killed by a power of some `U_p - lam(p)` at each prime `p` of a set `P` of primes dividing the
level: if
the constant terms vanish at the cusps above `∞` at all the primes of `P` (the set
`C_∞(P, n)`), they vanish at all the cusps of level `n`, when for each `p ∈ P` no power
`lam(p)ʳ`, `r > 0`, equals `N(p)^((k-1) r)`. The primes of `P` are removed one at a time: at
each stage the theorem for one prime is applied to the cusps above `∞` at the remaining ones. -/
theorem cuspConst_eq_zero_of_ordinary_numberField {n : Ideal (𝓞 F)} (hn : n ≠ ⊥) {k : ℤ}
    {Φ : Submodule (𝓞 F) (EmbSpace (realEmb F)) → EmbSpace (realEmb F) → ℂ}
    {κ : FractionalIdeal (𝓞 F)⁰ F → FractionalIdeal (𝓞 F)⁰ F → F → F → ℂ}
    (hΦ : IsLevelFunction (realEmb F) n k Φ) (hκ : HasCuspConstants (realEmb F) n ∅ Φ κ)
    (P : Finset (Ideal (𝓞 F))) (hP : ∀ p ∈ P, p.IsMaximal ∧ p ≠ ⊥ ∧ n ≤ p)
    (hgen : ∀ p ∈ P, ∃ (lam : ℂ) (m : ℕ),
      (∀ 𝔠 : FractionalIdeal (𝓞 F)⁰ F, 𝔠 ≠ 0 →
        ∀ z ∈ hilbertTube {v : InfinitePlace F // v.IsReal},
          ((heckeUSub (realEmb F) ((Ideal.absNorm p : ℕ) : ℂ)⁻¹ lam p)^[m] Φ)
            (chartLattice (realEmb F) 𝔠 1 z) (oneVec (realEmb F)) = 0) ∧
      ∀ r : ℕ, 0 < r → lam ^ r ≠ (((Ideal.absNorm p : ℕ) : ℂ) ^ (k - 1)) ^ r)
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsLevelCusp n P 𝔞 𝔟 a₀ b₀ → κ 𝔞 𝔟 a₀ b₀ = 0) :
    ∀ 𝔞 𝔟 : FractionalIdeal (𝓞 F)⁰ F, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀ → κ 𝔞 𝔟 a₀ b₀ = 0 := by
  induction P using Finset.induction_on with
  | empty =>
    exact fun 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim ↦
      hvan 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ (IsLevelCusp.of_prim hprim)
  | insert p P hpP ih =>
    refine ih (fun q hq ↦ hP q (Finset.mem_insert_of_mem hq))
      (fun q hq ↦ hgen q (Finset.mem_insert_of_mem hq)) ?_
    intro 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hc
    obtain ⟨hpmax, hp0, hnp⟩ := hP p (Finset.mem_insert_self p P)
    have habove : ∀ {𝔞' : FractionalIdeal (𝓞 F)⁰ F} {a' : F}, IsAbove P 𝔞' a' →
        a' ∈ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞' → IsAbove (insert p P) 𝔞' a' := by
      intro 𝔞' a' h1 h2 q hq
      rcases Finset.mem_insert.1 hq with h3 | h3
      · rw [h3]
        exact h2
      · exact h1 q h3
    by_cases hap : a₀ ∈ (p : FractionalIdeal (𝓞 F)⁰ F) * 𝔞
    · exact hvan 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ ⟨hc.prim, habove hc.above hap⟩
    · have := hpmax
      obtain ⟨lam, m, hg, hne⟩ := hgen p (Finset.mem_insert_self p P)
      exact cuspConst_eq_zero_of_iterate_numberField hn hΦ hκ.of_empty p hp0 hnp
        (fun 𝔞' 𝔟' h𝔞' h𝔟' a' ha' b' hb' hc' ↦
          hvan 𝔞' 𝔟' h𝔞' h𝔟' a' (coeIdeal_mul_le_self p 𝔞' ha') b' hb'
            ⟨hc'.prim, habove hc'.above ha'⟩)
        m hg hne h𝔞 h𝔟 ha₀ hap hb₀ hc

end New.BrumerStark
