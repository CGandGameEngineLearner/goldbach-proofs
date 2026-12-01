import New.Derivatives.Vacuum.MarkedCMTypeLattice
import New.Derivatives.Vacuum.YuanZhangStageIndex

/-!
# Exact Eigenline Characterization, Geometric `New.Arakelov.lieLattice` Stability, & Local-Cyclicity Index / Arakelov Degree Formulas

Owned by `carbon-21` (`EF-PLAN-002 · C-HEIGHT-SCALE`, receiver `carbon-5`). Combines
`MarkedCMTypeLattice` (Dedekind `detIdeal`, duality index equality, universal block-alternant
divisibility, & local determinant norm) with `YuanZhangStageIndex` (`(L2)` `stageDiscrCorrection`)
for **EVERY** totally real number field `k`, **EVERY** `P : New.Parameters k`, **EVERY** stage
`s : ℕ`, and **EVERY** `L : IntermediateField ℚ ℂ` containing `Φ τ (P.E s)`:

1. **`detIdeal_sq_embOrderLattice_eq_prod_diffIdeal` & `relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal`:**
   exact Dedekind ideal identity `(detIdeal (embOrderLattice emb)) ^ 2 = ∏ i ≠ j, diffIdeal (emb i) (emb j)`
   and index square `[𝓞_L^ι : embOrderLattice emb] ^ 2 = Ideal.absNorm (∏ i ≠ j, diffIdeal (emb i) (emb j))`
   (zero monogenicity, all primes including `p = 2` and ramified primes).
2. **`single_mem_embOrderLattice_iff`:** exact eigenline characterization
   `Pi.single i (y : L) ∈ embOrderLattice emb ↔ y ∈ ∏ j ≠ i, diffIdeal (emb i) (emb j)`.
3. **`lieLattice_mulVec_mem_of_isLieChart` & `lieLattice_mul_mem_of_diagonal_isLieChart`:**
   `O`-action stability of `New.Arakelov.lieLattice A z` (hence an `embOrderLattice emb`-submodule
   for any diagonal eigen-chart).
4. **`relIndex_eq_of_locallyCyclic_and_exactEigenlines`, `h_idx_of_locallyCyclic_and_exactEigenlines`,
   `h_idx_of_dual_locally_diag_unit`, & `detHeight_of_eigenChart_realLattice_genericFibre_and_locallyCyclic`:**
   discharges `h_int` and `h_idx` (`(M3)`) into `hμ_det` on `erh-14`'s ONE geometric Faltings height
   `M.height P.vacuumBottomCMType = New.Arakelov.faltingsHeight (M.A P.vacuumBottomCMType)` under
   `LocallyCyclicOver` + `HasExactIntegralEigenlines`.
5. **§5 (`HasExactIntegralEigenlines`-FREE & `stdBasisLattice`-FREE local-cyclicity Arakelov degree
   & Faltings-height determinant theory):**
   - `detIdeal_mul_detIdeal_clearDenom_eq_prod_scaledEigenlineIdeal`: exact global ideal identity
     `detIdeal (embOrderLattice emb) hR * detIdeal (d • L_lie) hdL_le = ∏ i, scaledEigenlineIdeal L_lie d i`;
   - `relIndex_scale_stdBasis_mul_prod_absNorm_eigenlineFractionalIdeal_eq` &
     `relIndex_mul_prod_absNorm_eigenlineFractionalIdeal_eq_of_locallyCyclic`;
   - `deg_ofPeriods_eq_of_locallyCyclic`, `two_mul_deg_euclidean_eq_stageDiscrCorrection_sub_sum_log_eigenlineFractionalIdeal_of_locallyCyclic`,
     `faltingsHeight_eq_of_locallyCyclic`, `sum_avg_log_normSq_add_eigenlineFractionalIdeal_eq_of_locallyCyclic`,
     & `detHeight_add_eigenlineFractionalIdeal_of_eigenChart_realLattice_genericFibre_and_locallyCyclic`
     (ZERO `HasExactIntegralEigenlines`, ZERO `stdBasisLattice L ι ≤ L_lie`, ZERO `HasProjEmbedding`!).
-/

noncomputable section

namespace ERH.MarkedCMTypeLattice

/-! ## §4. Exact `embOrderLattice` Ideal Identity, Eigenlines, & Geometric `New.Arakelov.lieLattice` `h_idx` / `hμ_det` Discharge -/

section EmbOrderLattice

open CategoryTheory AlgebraicGeometry CommRingCat New NumberField InfinitePlace RingOfIntegers
  Ideal Finset Fintype Complex Real Matrix Submodule
open scoped Classical

/-- For any family of ring embeddings `emb : ι → (E →+* L)` between number fields, the canonical
`𝓞 L`-order lattice `embOrderLattice emb := span_{𝓞 L} { (emb i a)_{i : ι} | a ∈ 𝓞 E } ≤ (ι → L)`. -/
def embOrderLattice {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* L)) : Submodule (𝓞 L) (ι → L) :=
  Submodule.span (𝓞 L) (Set.range fun a : 𝓞 E ↦ fun i : ι ↦ emb i (a : E))

lemma embOrderLattice_le_stdBasisLattice {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* L)) :
    embOrderLattice emb ≤ stdBasisLattice L ι := by
  rw [embOrderLattice, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  change (fun i : ι ↦ emb i (a : E)) ∈ stdBasisLattice L ι
  rw [mem_stdBasisLattice_iff]
  intro i
  exact a.2.map (emb i).toIntAlgHom

lemma one_mem_embOrderLattice {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* L)) :
    (1 : ι → L) ∈ embOrderLattice emb := by
  have h1 : (1 : ι → L) = fun i : ι ↦ emb i ((1 : 𝓞 E) : E) := by
    funext i; simp
  rw [h1]
  exact Submodule.subset_span ⟨1, rfl⟩

lemma mul_mem_embOrderLattice {E L : Type} [Field E] [NumberField E]
    [Field L] [NumberField L] {ι : Type} [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* L))
    {x y : ι → L} (hx : x ∈ embOrderLattice emb) (hy : y ∈ embOrderLattice emb) :
    x * y ∈ embOrderLattice emb := by
  refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ embOrderLattice emb) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨a, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ (fun i : ι ↦ emb i (a : E)) * v ∈ embOrderLattice emb) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨b, rfl⟩
      have hm : (fun i : ι ↦ emb i (a : E)) * (fun i : ι ↦ emb i (b : E)) =
          fun i : ι ↦ emb i ((a * b : 𝓞 E) : E) := by
        funext i; simp [map_mul]
      rw [hm]
      exact Submodule.subset_span ⟨a * b, rfl⟩
    · simp
    · intro u₁ u₂ _ _ h₁ h₂
      rw [mul_add]; exact add_mem h₁ h₂
    · intro r u _ hu
      rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    rw [add_mul]; exact add_mem h₁ h₂
  · intro r u _ hu
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hu

/-- The eigenline ideal `eigenProd emb i = ∏_{j ≠ i} diffIdeal (emb i) (emb j) : Ideal (𝓞 L)`. -/
def eigenProd {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (emb : ι → (E →+* L)) (i : ι) : Ideal (𝓞 L) :=
  ∏ j ∈ Finset.univ.erase i, ERH.MarkedCotangent.diffIdeal (emb i) (emb j)

lemma eigenProd_ne_bot {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    (i : ι) : eigenProd emb i ≠ ⊥ := by
  rw [eigenProd, Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
  rintro ⟨j, hj, h0⟩
  have hne : emb i ≠ emb j := fun h ↦ (Finset.mem_erase.1 hj).1 (hinj h.symm)
  exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne hne h0

/-- Exact `idealDist` power identity: for any nonzero ideal `I : Ideal (𝓞 L)` and any `γ : L →ₐ[ℚ] ℂ`
with `q = primeOfAlgHom L p γ`, `(idealDist L p I γ) ^ e_q = (p⁻¹) ^ multiplicity q I`. -/
lemma idealDist_pow_ramificationIdx_eq {L : Type} [Field L] [NumberField L]
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] (γ : L →ₐ[ℚ] ℂ)
    {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    (ERH.MarkedCotangent.idealDist L p I γ) ^
        ((primeOfAlgHom L p γ).asIdeal.ramificationIdx ℤ) =
      ((p : ℝ)⁻¹) ^ multiplicity (primeOfAlgHom L p γ).asIdeal I := by
  let q : FinPlace L := primeOfAlgHom L p γ
  have hq : q ∈ finPlacesAbove L p := primeOfAlgHom_mem_finPlacesAbove γ
  have hid_prod (s : Finset (Ideal (𝓞 L))) (f : Ideal (𝓞 L) → Ideal (𝓞 L)) :
      ERH.MarkedCotangent.idealDist L p (∏ P ∈ s, f P) γ =
        ∏ P ∈ s, ERH.MarkedCotangent.idealDist L p (f P) γ := by
    induction s using Finset.induction_on with
    | empty => simp [ERH.MarkedCotangent.idealDist_top]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ERH.MarkedCotangent.idealDist_mul, ih]
  have hid_pow (J : Ideal (𝓞 L)) (n : ℕ) :
      ERH.MarkedCotangent.idealDist L p (J ^ n) γ =
        (ERH.MarkedCotangent.idealDist L p J γ) ^ n := by
    induction n with
    | zero => simp [ERH.MarkedCotangent.idealDist_top]
    | succ m ih => rw [pow_succ, pow_succ, ERH.MarkedCotangent.idealDist_mul, ih]
  have hfac := Ideal.prod_normalizedFactors_eq_self hI
  have hcount : Multiset.count q.asIdeal (UniqueFactorizationMonoid.normalizedFactors I) =
      multiplicity q.asIdeal I := by
    have hfin := FiniteMultiplicity.of_prime_left q.prime hI
    have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      q.prime.irreducible hI
    rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
    exact (Nat.cast_injective hem).symm
  have h_id : ERH.MarkedCotangent.idealDist L p I γ =
      (ERH.MarkedCotangent.idealDist L p q.asIdeal γ) ^ multiplicity q.asIdeal I := by
    conv_lhs => rw [← hfac, Finset.prod_multiset_count]
    rw [hid_prod]
    by_cases hmem : q.asIdeal ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset
    · rw [Finset.prod_eq_single q.asIdeal]
      · rw [hid_pow, hcount]
      · intro P hP hne
        have hP' := (Ideal.mem_normalizedFactors_iff hI).1 (Multiset.mem_toFinset.1 hP)
        have hP_ne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hP'.2))
        let qP : FinPlace L := ⟨P, hP'.1, hP_ne⟩
        have hqP_ne : ERH.YuanZhangDisc.primeOfEmb L γ p ≠ qP := fun h ↦
          hne (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h.symm)
        rw [hid_pow, ERH.MarkedCotangent.idealDist_prime_of_ne hqP_ne, one_pow]
      · intro hnot; exact absurd hmem hnot
    · have hm0 : multiplicity q.asIdeal I = 0 := by
        rw [← hcount]
        exact Multiset.count_eq_zero.2 fun h ↦ hmem (Multiset.mem_toFinset.2 h)
      rw [hm0, pow_zero]
      refine Finset.prod_eq_one fun P hP ↦ ?_
      have hne : P ≠ q.asIdeal := fun h ↦ hmem (h ▸ hP)
      have hP' := (Ideal.mem_normalizedFactors_iff hI).1 (Multiset.mem_toFinset.1 hP)
      have hP_ne : P ≠ ⊥ := fun h0 ↦ hI (le_bot_iff.1 (h0 ▸ hP'.2))
      let qP : FinPlace L := ⟨P, hP'.1, hP_ne⟩
      have hqP_ne : ERH.YuanZhangDisc.primeOfEmb L γ p ≠ qP := fun h ↦
        hne (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h.symm)
      rw [hid_pow, ERH.MarkedCotangent.idealDist_prime_of_ne hqP_ne, one_pow]
  rw [h_id, ← pow_mul, mul_comm, pow_mul]
  have hprime_pow := ERH.MarkedCotangent.idealDist_prime_pow_ramificationIdx (L := L) (p := p)
    (q := q) hq (ρ := γ) rfl
  rw [hprime_pow]

/-- Every finite place `q : FinPlace L` lies above some rational prime `p` and is realized as
`primeOfAlgHom L p γ` for some `γ : L →ₐ[ℚ] ℂ` (for any choice of `PadicPlace p`). -/
lemma exists_prime_and_algHom_of_finPlace {L : Type} [Field L] [NumberField L] (q : FinPlace L) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      q ∈ finPlacesAbove L p ∧
      ∀ [New.PadicPlace p], ∃ γ : L →ₐ[ℚ] ℂ, primeOfAlgHom L p γ = q := by
  have h_under_ne : q.asIdeal.under ℤ ≠ ⊥ := by
    intro h0
    have h1 : (q.asIdeal.absNorm : ℤ) ∈ q.asIdeal.under ℤ := by
      change ((q.asIdeal.absNorm : ℤ) : 𝓞 L) ∈ q.asIdeal
      simpa using Ideal.absNorm_mem q.asIdeal
    rw [h0, Ideal.mem_bot] at h1
    exact (Ideal.absNorm_eq_zero_iff.not.2 q.ne_bot) (by exact_mod_cast h1)
  obtain ⟨z, hz⟩ := IsPrincipalIdealRing.principal (q.asIdeal.under ℤ)
  have hz_ne : z ≠ 0 := fun h0 ↦ h_under_ne (by rw [hz, h0, Ideal.span_singleton_eq_bot])
  have hz_prime : Prime z := by
    rw [← Ideal.span_singleton_prime hz_ne]
    have h1 : q.asIdeal.under ℤ = Ideal.span {z} := hz
    rw [← h1]
    exact q.isPrime.comap _
  let p : ℕ := z.natAbs
  have hp : p.Prime := Int.prime_iff_natAbs_prime.1 hz_prime
  have hp_mem : (p : 𝓞 L) ∈ q.asIdeal := by
    have h_ass : Associated z (p : ℤ) := Int.associated_natAbs z
    have h1 : (p : ℤ) ∈ q.asIdeal.under ℤ := by
      rw [hz, Ideal.mem_span_singleton]
      exact h_ass.dvd
    simpa using h1
  have hq_mem : q ∈ finPlacesAbove L p := (mem_finPlacesAbove_iff hp).2 hp_mem
  refine ⟨p, ⟨hp⟩, hq_mem, ?_⟩
  intro _
  let : Fact p.Prime := ⟨hp⟩
  have hcard_pos : 0 < (algEmbFiber L p q).card := by
    rw [card_algEmbFiber_eq_localDeg L p hq_mem]
    have he_pos : 0 < q.asIdeal.ramificationIdx ℤ := ramificationIdx_pos_of_mem_finPlacesAbove hq_mem
    have hf_pos : 0 < q.asIdeal.inertiaDeg ℤ := by
      by_contra h0
      have hf0 : q.asIdeal.inertiaDeg ℤ = 0 := by omega
      have h_under : q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
        rw [hz, Ideal.span_singleton_eq_span_singleton]
        exact Int.associated_natAbs z
      have : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under.symm⟩
      have hnorm := Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) q.asIdeal
      have hp_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
        rw [Ideal.absNorm_span_singleton, Algebra.norm_self]; simp
      rw [hp_norm, hf0, pow_zero] at hnorm
      have htop := Ideal.absNorm_eq_one_iff.1 hnorm.symm
      exact q.isPrime.ne_top htop
    exact Nat.mul_pos he_pos hf_pos
  obtain ⟨γ, hγ⟩ := Finset.card_pos.1 hcard_pos
  exact ⟨γ, (Finset.mem_filter.1 hγ).2⟩

/-- **Testing ideal containment via `idealDist`:** if `J ≠ ⊥` and for every prime `p`, every
`[New.PadicPlace p]`, and every `γ : L →ₐ[ℚ] ℂ`, `idealDist L p I γ ≤ idealDist L p J γ`,
then `I ≤ J`. -/
lemma ideal_le_of_forall_idealDist_le {L : Type} [Field L] [NumberField L]
    {I J : Ideal (𝓞 L)} (hJ : J ≠ ⊥)
    (h : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (γ : L →ₐ[ℚ] ℂ),
      ERH.MarkedCotangent.idealDist L p I γ ≤ ERH.MarkedCotangent.idealDist L p J γ) :
    I ≤ J := by
  by_cases hI : I = ⊥
  · rw [hI]; exact bot_le
  rw [← Ideal.dvd_iff_le,
    UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hJ hI,
    Multiset.le_iff_count]
  intro P
  by_cases hP : P.IsPrime ∧ P ≠ ⊥
  · let q : FinPlace L := ⟨P, hP.1, hP.2⟩
    have hcnt (K : Ideal (𝓞 L)) (hK : K ≠ ⊥) :
        Multiset.count P (UniqueFactorizationMonoid.normalizedFactors K) =
          multiplicity q.asIdeal K := by
      have hfin := FiniteMultiplicity.of_prime_left q.prime hK
      have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
        q.prime.irreducible hK
      rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
      exact (Nat.cast_injective hem).symm
    rw [hcnt J hJ, hcnt I hI]
    obtain ⟨p, hp, hq_mem, hγ_ex⟩ := exists_prime_and_algHom_of_finPlace q
    let : Fact p.Prime := hp
    let : New.PadicPlace p := ⟨New.complexToCp (New.exists_ringEquiv_extend
      New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
      (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective).choose⟩
    obtain ⟨γ, hγ⟩ := hγ_ex
    have hle := h p γ
    have hpow : (ERH.MarkedCotangent.idealDist L p I γ) ^ (q.asIdeal.ramificationIdx ℤ) ≤
        (ERH.MarkedCotangent.idealDist L p J γ) ^ (q.asIdeal.ramificationIdx ℤ) :=
      pow_le_pow_left₀ (ERH.MarkedCotangent.idealDist_nonneg I γ) hle _
    rw [← hγ, idealDist_pow_ramificationIdx_eq p γ hI, idealDist_pow_ramificationIdx_eq p γ hJ, hγ] at hpow
    have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)
    have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.out.pos)
    by_contra hgt
    push Not at hgt
    have hstrict : ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal J < ((p : ℝ)⁻¹) ^ multiplicity q.asIdeal I :=
      pow_right_strictAnti₀ hpinv_pos hpinv_lt hgt
    linarith
  · have hzero : Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
      refine Multiset.count_eq_zero.2 fun hmem ↦ hP ?_
      have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
      exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
    rw [hzero]
    exact Nat.zero_le _

/-- **Testing ideal equality via `idealDist`:** two nonzero ideals with equal `idealDist` at every
`(p, ιₚ, γ)` are equal. -/
lemma ideal_eq_of_forall_idealDist_eq {L : Type} [Field L] [NumberField L]
    {I J : Ideal (𝓞 L)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (γ : L →ₐ[ℚ] ℂ),
      ERH.MarkedCotangent.idealDist L p I γ = ERH.MarkedCotangent.idealDist L p J γ) :
    I = J :=
  le_antisymm
    (ideal_le_of_forall_idealDist_le hJ fun p _ _ γ ↦ (h p γ).le)
    (ideal_le_of_forall_idealDist_le hI fun p _ _ γ ↦ (h p γ).ge)

/-- **`idealDist` of `detIdeal (embOrderLattice emb)` squared equals the exact `pairDist` product
over all ordered distinct pairs `(i, j)` in `ι`!** -/
theorem idealDist_detIdeal_embOrderLattice_sq_eq
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] (γ : L →ₐ[ℚ] ℂ) :
    let hsub := embOrderLattice_le_stdBasisLattice emb
    detIdeal (embOrderLattice emb) hsub ≠ ⊥ ∧
    (ERH.MarkedCotangent.idealDist L p (detIdeal (embOrderLattice emb) hsub) γ) ^ 2 =
      ∏ i : ι, ∏ j ∈ Finset.univ.erase i,
        ERH.MarkedCotangent.pairDist E p
          (γ.comp (emb i).toRatAlgHom) (γ.comp (emb j).toRatAlgHom) := by
  intro hsub
  -- Map `ι` onto `S := Finset.univ.image (fun i ↦ L.val.comp (emb i).toRatAlgHom)` and reuse
  -- `norm_detIdeal_subsetOrderLattice_eq`!
  let embC (i : ι) : E →ₐ[ℚ] ℂ := L.val.comp (emb i).toRatAlgHom
  have hembC_inj : Function.Injective embC := fun i₁ i₂ h ↦ hinj (RingHom.ext fun x ↦ by
    have hx := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) h
    exact Subtype.ext hx)
  let S : Finset (E →ₐ[ℚ] ℂ) := Finset.univ.image embC
  have hL_S : ∀ ψ ∈ S, ∀ x : E, ψ x ∈ L := by
    intro ψ hψ x
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
    exact (emb i x).2
  let eS : ι ≃ S :=
    Equiv.ofBijective (fun i : ι ↦ ⟨embC i, Finset.mem_image_of_mem embC (Finset.mem_univ i)⟩)
      ⟨fun i₁ i₂ h ↦ hembC_inj (congrArg Subtype.val h),
       fun ⟨ψ, hψ⟩ ↦ by
         obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hψ
         exact ⟨i, rfl⟩⟩
  -- `detIdeal (embOrderLattice emb) = detIdeal (subsetOrderLattice E S L hL_S)`.
  have hdet_eq :
      detIdeal (embOrderLattice emb) hsub =
        detIdeal (subsetOrderLattice E S L hL_S) (subsetOrderLattice_le_stdBasisLattice E S L hL_S) := by
    -- Identify `embOrderLattice emb` with `subsetOrderLattice E S L hL_S` via `LinearEquiv.funCongrLeft`.
    let φ : (S → L) ≃ₗ[𝓞 L] (ι → L) :=
      (LinearEquiv.funCongrLeft L L eS).restrictScalars (𝓞 L)
    have hlat_eq : (subsetOrderLattice E S L hL_S).map φ.toLinearMap = embOrderLattice emb := by
      rw [subsetOrderLattice, embOrderLattice, Submodule.map_span]
      congr 1
      ext y
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨a, funext fun i ↦ Subtype.ext rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨fun ψ : S ↦ ⟨ψ.1 (a : E), hL_S ψ.1 ψ.2 a⟩, ⟨a, rfl⟩, funext fun i ↦ Subtype.ext rfl⟩
    apply le_antisymm
    · rw [detIdeal, Ideal.span_le]
      rintro _ ⟨v, rfl⟩
      have hv_in (r : ι) : φ.symm (v r).1 ∈ subsetOrderLattice E S L hL_S := by
        have hmem : (v r).1 ∈ (subsetOrderLattice E S L hL_S).map φ.toLinearMap := hlat_eq.symm ▸ (v r).2
        obtain ⟨u, hu, huv⟩ := hmem
        have : φ.symm (v r).1 = u := by rw [← huv]; exact φ.symm_apply_apply u
        rwa [this]
      let v' : S → subsetOrderLattice E S L hL_S := fun s ↦ ⟨φ.symm (v (eS.symm s)).1, hv_in (eS.symm s)⟩
      have hmat :
          (Matrix.of fun r c : ι ↦
            (⟨(v r).1 c, (mem_stdBasisLattice_iff _).1 (hsub (v r).2) c⟩ : 𝓞 L)).det =
          (Matrix.of fun r c : S ↦
            (⟨(v' r).1 c, (mem_stdBasisLattice_iff _).1
              (subsetOrderLattice_le_stdBasisLattice E S L hL_S (v' r).2) c⟩ : 𝓞 L)).det := by
        rw [← Matrix.det_submatrix_equiv_self eS]
        congr 1; funext r c
        apply RingOfIntegers.ext
        change (v r).1 c = (φ.symm (v (eS.symm (eS r))).1) (eS c)
        rw [Equiv.symm_apply_apply]
        have h1 := congrFun (φ.apply_symm_apply (v r).1) c
        exact h1.symm
      change (Matrix.of fun r c : ι ↦
        (⟨(v r).1 c, (mem_stdBasisLattice_iff _).1 (hsub (v r).2) c⟩ : 𝓞 L)).det ∈
        detIdeal (subsetOrderLattice E S L hL_S) (subsetOrderLattice_le_stdBasisLattice E S L hL_S)
      rw [hmat]
      exact Submodule.subset_span ⟨v', rfl⟩
    · rw [detIdeal, Ideal.span_le]
      rintro _ ⟨v', rfl⟩
      have hv_in (s : S) : φ (v' s).1 ∈ embOrderLattice emb := by
        rw [← hlat_eq]; exact ⟨(v' s).1, (v' s).2, rfl⟩
      let v : ι → embOrderLattice emb := fun r ↦ ⟨φ (v' (eS r)).1, hv_in (eS r)⟩
      have hmat :
          (Matrix.of fun r c : S ↦
            (⟨(v' r).1 c, (mem_stdBasisLattice_iff _).1
              (subsetOrderLattice_le_stdBasisLattice E S L hL_S (v' r).2) c⟩ : 𝓞 L)).det =
          (Matrix.of fun r c : ι ↦
            (⟨(v r).1 c, (mem_stdBasisLattice_iff _).1 (hsub (v r).2) c⟩ : 𝓞 L)).det := by
        rw [← Matrix.det_submatrix_equiv_self eS]
        rfl
      change (Matrix.of fun r c : S ↦
        (⟨(v' r).1 c, (mem_stdBasisLattice_iff _).1
          (subsetOrderLattice_le_stdBasisLattice E S L hL_S (v' r).2) c⟩ : 𝓞 L)).det ∈
        detIdeal (embOrderLattice emb) hsub
      rw [hmat]
      exact Submodule.subset_span ⟨v, rfl⟩
  -- Pick local monogenic generators `α` at `p` via `YuanZhangDisc.exists_local_monogenic_gen`.
  have hα_ex (q : FinPlace E) (hq : q ∈ finPlacesAbove E p) :
      ∃ α : 𝓞 E, ∀ (N : ℕ) (x : 𝓞 E), ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ) ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
    obtain ⟨α, -, hspan⟩ := ERH.YuanZhangDisc.exists_local_monogenic_gen (k := E) (p := p) hq
    exact ⟨α, hspan⟩
  let α : FinPlace E → 𝓞 E := fun q ↦ if hq : q ∈ finPlacesAbove E p then (hα_ex q hq).choose else 0
  have hα_span : ∀ q ∈ finPlacesAbove E p, ∀ (N : ℕ) (x : 𝓞 E),
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := fun q hq ↦ by
    simp only [α, dite_eq_left hq]
    exact (hα_ex q hq).choose_spec
  obtain ⟨hS_ne, hS_norm⟩ := norm_detIdeal_subsetOrderLattice_eq E S L hL_S γ p α hα_span
  have hdet_ne : detIdeal (embOrderLattice emb) hsub ≠ ⊥ := hdet_eq ▸ hS_ne
  refine ⟨hdet_ne, ?_⟩
  -- Express `(idealDist L p (detIdeal ...) γ) ^ 2` via `idealDist_pow_ramificationIdx_eq` and `hS_norm`!
  let qL : FinPlace L := primeOfAlgHom L p γ
  have hqL : qL ∈ finPlacesAbove L p := primeOfAlgHom_mem_finPlacesAbove γ
  have he_pos : 0 < qL.asIdeal.ramificationIdx ℤ := ramificationIdx_pos_of_mem_finPlacesAbove hqL
  have he_ne : (qL.asIdeal.ramificationIdx ℤ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he_pos.ne'
  have hdist_sq :
      (ERH.MarkedCotangent.idealDist L p (detIdeal (embOrderLattice emb) hsub) γ) ^ 2 =
        ((p : ℝ)⁻¹) ^ ((2 * multiplicity qL.asIdeal (detIdeal (embOrderLattice emb) hsub) : ℝ) /
          (qL.asIdeal.ramificationIdx ℤ : ℝ)) := by
    have hpow := idealDist_pow_ramificationIdx_eq p γ hdet_ne
    have hnn1 : 0 ≤ (ERH.MarkedCotangent.idealDist L p (detIdeal (embOrderLattice emb) hsub) γ) ^ 2 :=
      sq_nonneg _
    have hnn2 : 0 ≤ ((p : ℝ)⁻¹) ^ ((2 * multiplicity qL.asIdeal (detIdeal (embOrderLattice emb) hsub) : ℝ) /
        (qL.asIdeal.ramificationIdx ℤ : ℝ)) := Real.rpow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) _
    refine (pow_left_inj₀ hnn1 hnn2 he_pos.ne').1 ?_
    rw [← pow_mul, mul_comm 2, pow_mul, hpow, ← pow_mul, mul_comm _ 2]
    symm
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 (Nat.cast_nonneg p)),
      div_mul_cancel₀ _ he_ne, ← Real.rpow_natCast]
    simp [qL]
  rw [hdist_sq, hdet_eq, hS_norm]
  -- Match the RHS with `∏ i, ∏ j ∈ univ.erase i, pairDist E p (γ.comp (emb i).toRatAlgHom) ...`!
  let embγ (i : ι) : E →ₐ[ℚ] ℂ := γ.comp (emb i).toRatAlgHom
  have hembγ_eq (i : ι) : twistEmb L γ (eS i).1 (hL_S (eS i).1 (eS i).2) = embγ i := by
    ext x; rfl
  have hembγ_inj : Function.Injective embγ := fun i₁ i₂ h ↦ hembC_inj (by
    ext x
    have hx := congrArg (fun f : E →ₐ[ℚ] ℂ ↦ f x) h
    exact congrArg Subtype.val (γ.injective hx))
  let S_γ : Finset (E →ₐ[ℚ] ℂ) := S.attach.image fun ψ ↦ twistEmb L γ ψ.1 (hL_S ψ.1 ψ.2)
  have hS_γ_eq : S_γ = Finset.univ.image embγ := by
    ext ψ
    simp only [S_γ, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_univ]
    constructor
    · rintro ⟨ψ₀, rfl⟩
      refine ⟨eS.symm ψ₀, ?_⟩
      have h1 := hembγ_eq (eS.symm ψ₀)
      simpa using h1.symm
    · rintro ⟨i, rfl⟩
      exact ⟨eS i, hembγ_eq i⟩
  -- Rewrite the `finPlacesAbove E p` product as a full product over `ψ₁ ≠ ψ₂ ∈ S_γ` of `pairDist`!
  have hprod_pairDist :
      (∏ q ∈ finPlacesAbove E p,
        ∏ ψ₁ ∈ S_γ ∩ algEmbFiber E p q,
          ∏ ψ₂ ∈ (S_γ ∩ algEmbFiber E p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : E) - ψ₂ (α q : E)) : ℂ_[p])‖) =
      ∏ ψ₁ ∈ S_γ, ∏ ψ₂ ∈ S_γ.erase ψ₁, ERH.MarkedCotangent.pairDist E p ψ₁ ψ₂ := by
    have hpart : S_γ = (finPlacesAbove E p).biUnion fun q ↦ S_γ ∩ algEmbFiber E p q := by
      ext ψ
      simp only [Finset.mem_biUnion, Finset.mem_inter, algEmbFiber, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hψ ↦ ⟨primeOfAlgHom E p ψ, primeOfAlgHom_mem_finPlacesAbove ψ, hψ, rfl⟩,
        fun ⟨_, _, hψ, _⟩ ↦ hψ⟩
    have hdisj : Set.PairwiseDisjoint (finPlacesAbove E p : Set (FinPlace E))
        (fun q ↦ S_γ ∩ algEmbFiber E p q) := by
      intro q₁ _ q₂ _ hne
      exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
        hne ((Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2.symm.trans
          (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2)
    have houter :=
      Finset.prod_biUnion (f := fun ψ₁ ↦ ∏ ψ₂ ∈ S_γ.erase ψ₁, ERH.MarkedCotangent.pairDist E p ψ₁ ψ₂) hdisj
    rw [← hpart] at houter
    rw [houter]
    refine Finset.prod_congr rfl fun q hq ↦ Finset.prod_congr rfl fun ψ₁ hψ₁ ↦ ?_
    have hq₁ : ERH.YuanZhangDisc.primeOfEmb E ψ₁ p = q := (Finset.mem_filter.1 (Finset.mem_inter.1 hψ₁).2).2
    symm
    rw [← Finset.prod_subset (Finset.erase_subset_erase ψ₁ (Finset.inter_subset_left (s₁ := S_γ) (s₂ := algEmbFiber E p q)))]
    · refine Finset.prod_congr rfl fun ψ₂ hψ₂ ↦ ?_
      have hq₂ : ERH.YuanZhangDisc.primeOfEmb E ψ₂ p = q :=
        (Finset.mem_filter.1 (Finset.mem_inter.1 (Finset.mem_erase.1 hψ₂).2).2).2
      exact ERH.MarkedCotangent.pairDist_eq_norm_sub_of_local_span hq hq₁ hq₂
        (Ne.symm (Finset.mem_erase.1 hψ₂).1) (hα_span q hq)
    · intro ψ₂ hψ₂ hnot
      have hne_q : ERH.YuanZhangDisc.primeOfEmb E ψ₁ p ≠ ERH.YuanZhangDisc.primeOfEmb E ψ₂ p := by
        rw [hq₁]
        intro heq
        apply hnot
        refine Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hψ₂).1,
          Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hψ₂).2, Finset.mem_filter.2 ⟨Finset.mem_univ _, heq.symm⟩⟩⟩
      exact ERH.MarkedCotangent.pairDist_eq_one_of_primeOfEmb_ne hne_q
  rw [hprod_pairDist, hS_γ_eq]
  rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hembγ_inj h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have herase : (Finset.univ.image embγ).erase (embγ i) = (Finset.univ.erase i).image embγ := by
    ext ψ
    simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, j, rfl⟩
      exact ⟨j, ⟨fun hji ↦ hne (congrArg embγ hji), trivial⟩, rfl⟩
    · rintro ⟨j, ⟨hji, -⟩, rfl⟩
      exact ⟨fun h ↦ hji (hembγ_inj h), j, rfl⟩
  rw [herase, Finset.prod_image (fun j₁ _ j₂ _ h ↦ hembγ_inj h)]

/-- **Exact `detIdeal` Ideal Identity for EVERY injective embedding family `emb : ι → (E →+* L)`:**
`(detIdeal (embOrderLattice emb)) ^ 2 = ∏ i : ι, ∏ j ∈ univ.erase i, diffIdeal (emb i) (emb j)`. -/
theorem detIdeal_sq_embOrderLattice_eq_prod_diffIdeal
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb) :
    (detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb)) ^ 2 =
      ∏ i : ι, ∏ j ∈ Finset.univ.erase i, ERH.MarkedCotangent.diffIdeal (emb i) (emb j) := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hdet_ne : detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  have hprod_ne : (∏ i : ι, ∏ j ∈ Finset.univ.erase i, ERH.MarkedCotangent.diffIdeal (emb i) (emb j)) ≠ ⊥ := by
    rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨i, -, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    obtain ⟨j, hj, h0⟩ := hi
    exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne (fun h ↦ (Finset.mem_erase.1 hj).1 (hinj h.symm)) h0
  refine ideal_eq_of_forall_idealDist_eq (pow_ne_zero 2 hdet_ne) hprod_ne fun p _ _ γ ↦ ?_
  rw [sq, ERH.MarkedCotangent.idealDist_mul, ← sq,
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj p γ).2]
  have hid_prod {α : Type} (s : Finset α) (f : α → Ideal (𝓞 L)) :
      ERH.MarkedCotangent.idealDist L p (∏ a ∈ s, f a) γ =
        ∏ a ∈ s, ERH.MarkedCotangent.idealDist L p (f a) γ := by
    induction s using Finset.induction_on with
    | empty => simp [ERH.MarkedCotangent.idealDist_top]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ERH.MarkedCotangent.idealDist_mul, ih]
  rw [hid_prod Finset.univ (fun i ↦ ∏ j ∈ Finset.univ.erase i, ERH.MarkedCotangent.diffIdeal (emb i) (emb j))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hid_prod (Finset.univ.erase i) (fun j ↦ ERH.MarkedCotangent.diffIdeal (emb i) (emb j))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (ERH.MarkedCotangent.idealDist_diffIdeal_eq_pairDist (emb i) (emb j) γ).symm

/-- **Exact `(L1)` Index Identity for `embOrderLattice emb`:**
`[stdBasisLattice L ι : embOrderLattice emb] ^ 2 = Ideal.absNorm (∏ i ≠ j, diffIdeal (emb i) (emb j))`. -/
theorem relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb) :
    ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup) ^ 2 =
      Ideal.absNorm
        (∏ i : ι, ∏ j ∈ Finset.univ.erase i, ERH.MarkedCotangent.diffIdeal (emb i) (emb j)) := by
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hdet_ne : detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  rw [← absNorm_detIdeal_eq_relIndex (embOrderLattice_le_stdBasisLattice emb) hdet_ne,
    ← map_pow Ideal.absNorm, detIdeal_sq_embOrderLattice_eq_prod_diffIdeal hinj]

/-- **Exact Eigenline Characterization of `embOrderLattice emb` (ZERO monogenicity, ALL primes):**
`Pi.single i (y : L) ∈ embOrderLattice emb ↔ y ∈ eigenProd emb i`. -/
theorem single_mem_embOrderLattice_iff
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    (i : ι) (y : 𝓞 L) :
    (Pi.single i (y : L) : ι → L) ∈ embOrderLattice emb ↔ y ∈ eigenProd emb i := by
  constructor
  · -- `⇒`: determinant expansion along row `i` + `detIdeal_sq_embOrderLattice_eq_prod_diffIdeal`!
    intro hy_mem
    by_cases hy0 : y = 0
    · rw [hy0]; exact zero_mem _
    let ι' := {j : ι // j ≠ i}
    let emb' : ι' → (E →+* L) := fun j ↦ emb j.1
    have hinj' : Function.Injective emb' := fun j₁ j₂ h ↦ Subtype.ext (hinj h)
    -- Show `Ideal.span {y} * detIdeal (embOrderLattice emb') ≤ detIdeal (embOrderLattice emb)`.
    have hmul_le :
        Ideal.span {y} * detIdeal (embOrderLattice emb') (embOrderLattice_le_stdBasisLattice emb') ≤
          detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 ha
      suffices h1 : y * b ∈ detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) by
        rw [mul_comm y r, mul_assoc]; exact Ideal.mul_mem_left _ r h1
      rw [detIdeal] at hb
      refine Submodule.span_induction ?_ (by simp)
        (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
        (fun s x _ hx ↦ by
          change y * (s * x) ∈ _; rw [mul_left_comm]; exact Ideal.mul_mem_left _ s hx) hb
      rintro _ ⟨v', rfl⟩
      -- Lift each `v' j ∈ embOrderLattice emb'` to a vector `w j ∈ embOrderLattice emb` with same `ι'`-coords.
      have hlift (u : ι' → L) (hu : u ∈ embOrderLattice emb') :
          ∃ w : ι → L, w ∈ embOrderLattice emb ∧ ∀ j : ι', w j.1 = u j := by
        refine Submodule.span_induction ?_ ⟨0, zero_mem _, fun _ ↦ rfl⟩
          (fun u₁ u₂ _ _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦ ⟨w₁ + w₂, add_mem hw₁ hw₂, fun j ↦ by simp [h1, h2]⟩)
          (fun c u₁ _ ⟨w₁, hw₁, h1⟩ ↦ ⟨c • w₁, Submodule.smul_mem _ c hw₁, fun j ↦ by simp [h1]⟩) hu
        rintro _ ⟨a, rfl⟩
        exact ⟨fun k ↦ emb k (a : E), Submodule.subset_span ⟨a, rfl⟩, fun _ ↦ rfl⟩
      choose w hw_mem hw_eq using fun j : ι' ↦ hlift (v' j).1 (v' j).2
      -- Build the `ι × ι` tuple: row `i` is `Pi.single i y`, row `j ≠ i` is `w ⟨j, hj⟩`.
      let v : ι → embOrderLattice emb := fun r ↦
        if h : r = i then ⟨Pi.single i (y : L), hy_mem⟩ else ⟨w ⟨r, h⟩, hw_mem ⟨r, h⟩⟩
      let A : Matrix ι ι (𝓞 L) :=
        Matrix.of fun r c ↦ ⟨(v r).1 c, (mem_stdBasisLattice_iff _).1 (embOrderLattice_le_stdBasisLattice emb (v r).2) c⟩
      let A' : Matrix ι' ι' (𝓞 L) :=
        Matrix.of fun r c ↦ ⟨(v' r).1 c, (mem_stdBasisLattice_iff _).1 (embOrderLattice_le_stdBasisLattice emb' (v' r).2) c⟩
      have hA_mem : A.det ∈ detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) :=
        Submodule.subset_span ⟨v, rfl⟩
      -- Compute `A.det = ± y * A'.det` by reindexing `ι ≃ Option ι'` (putting `i` at `none`)!
      let eOpt : Option ι' ≃ ι :=
        { toFun := fun o ↦ Option.elim o i Subtype.val
          invFun := fun k ↦ if h : k = i then none else some ⟨k, h⟩
          left_inv := fun o ↦ by cases o with | none => simp | some j => simp [j.2]
          right_inv := fun k ↦ by by_cases h : k = i <;> simp [h] }
      let eFin : Fin (Fintype.card ι' + 1) ≃ Option ι' :=
        { toFun := fun k ↦ Fin.cases none (fun k' ↦ some ((Fintype.equivFin ι').symm k')) k
          invFun := fun o ↦ Option.elim o 0 (fun j ↦ (Fintype.equivFin ι' j).succ)
          left_inv := fun k ↦ Fin.cases (by simp) (fun k' ↦ by simp) k
          right_inv := fun o ↦ by cases o with | none => simp | some j => simp }
      let eAll : Fin (Fintype.card ι' + 1) ≃ ι := eFin.trans eOpt
      let B : Matrix (Fin (Fintype.card ι' + 1)) (Fin (Fintype.card ι' + 1)) (𝓞 L) := A.submatrix eAll eAll
      have hB_det : B.det = A.det := Matrix.det_submatrix_equiv_self eAll A
      have hB_row0 (c : Fin (Fintype.card ι' + 1)) : B 0 c = if c = 0 then y else 0 := by
        apply RingOfIntegers.ext
        change (v (eAll 0)).1 (eAll c) = algebraMap (𝓞 L) L (if c = 0 then y else 0)
        have he0 : eAll 0 = i := rfl
        rw [he0]
        simp only [v, ↓reduceDIte]
        by_cases hc : c = 0
        · subst hc; rw [he0]; simp
        · have hne : eAll c ≠ i := fun h ↦ hc (eAll.injective (h.trans he0.symm))
          simp [Pi.single_eq_of_ne hne, hc]
      have hB_exp : B.det = y * (B.submatrix Fin.succ Fin.succ).det := by
        rw [Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single 0]
        · simp [hB_row0 0]
        · intro c _ hc
          simp [hB_row0 c, hc]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have hB_sub : (B.submatrix Fin.succ Fin.succ).det = A'.det := by
        have hsub_eq : B.submatrix Fin.succ Fin.succ =
            A'.submatrix (Fintype.equivFin ι').symm (Fintype.equivFin ι').symm := by
          funext r c
          apply RingOfIntegers.ext
          have hr_ne : ((Fintype.equivFin ι').symm r).1 ≠ i := ((Fintype.equivFin ι').symm r).2
          change (v ((Fintype.equivFin ι').symm r).1).1 ((Fintype.equivFin ι').symm c).1 =
            (v' ((Fintype.equivFin ι').symm r)).1 ((Fintype.equivFin ι').symm c)
          simp only [v, dite_eq_right hr_ne]
          exact hw_eq ((Fintype.equivFin ι').symm r) ((Fintype.equivFin ι').symm c)
        rw [hsub_eq, Matrix.det_submatrix_equiv_self]
      rw [← hB_det, hB_exp, hB_sub] at hA_mem
      exact hA_mem
    -- Square `hmul_le` and cancel `(detIdeal emb') ^ 2` via `detIdeal_sq_embOrderLattice_eq_prod_diffIdeal`!
    have hsq_le : Ideal.span {y} ^ 2 * (detIdeal (embOrderLattice emb') (embOrderLattice_le_stdBasisLattice emb')) ^ 2 ≤
        (detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb)) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left' hmul_le 2
    rw [detIdeal_sq_embOrderLattice_eq_prod_diffIdeal hinj,
      detIdeal_sq_embOrderLattice_eq_prod_diffIdeal hinj'] at hsq_le
    -- Factor `∏ k, ∏ l ∈ univ.erase k, diffIdeal (emb k) (emb l) = (eigenProd emb i) ^ 2 * ∏ k' : ι', ∏ l' ≠ k', ...`!
    have hfac_prod :
        (∏ k : ι, ∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb k) (emb l)) =
          (eigenProd emb i) ^ 2 *
            ∏ k : ι', ∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb' k) (emb' l) := by
      have hcomm (k l : ι) :
          ERH.MarkedCotangent.diffIdeal (emb k) (emb l) = ERH.MarkedCotangent.diffIdeal (emb l) (emb k) := by
        apply le_antisymm
        · rw [ERH.MarkedCotangent.diffIdeal, Ideal.span_le]
          rintro _ ⟨a, rfl⟩
          have h1 : New.Arakelov.ringOfIntegersMap (emb l) a - New.Arakelov.ringOfIntegersMap (emb k) a ∈
              ERH.MarkedCotangent.diffIdeal (emb l) (emb k) := Ideal.subset_span ⟨a, rfl⟩
          simpa [neg_sub] using Submodule.neg_mem _ h1
        · rw [ERH.MarkedCotangent.diffIdeal, Ideal.span_le]
          rintro _ ⟨a, rfl⟩
          have h1 : New.Arakelov.ringOfIntegersMap (emb k) a - New.Arakelov.ringOfIntegersMap (emb l) a ∈
              ERH.MarkedCotangent.diffIdeal (emb k) (emb l) := Ideal.subset_span ⟨a, rfl⟩
          simpa [neg_sub] using Submodule.neg_mem _ h1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest :
          (∏ k ∈ Finset.univ.erase i, ∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb k) (emb l)) =
            (eigenProd emb i) *
              ∏ k : ι', ∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb' k) (emb' l) := by
        have hstep (k : ι) (hk : k ∈ Finset.univ.erase i) :
            (∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb k) (emb l)) =
              ERH.MarkedCotangent.diffIdeal (emb i) (emb k) *
                ∏ l ∈ (Finset.univ.erase k).erase i, ERH.MarkedCotangent.diffIdeal (emb k) (emb l) := by
          have hi_in : i ∈ Finset.univ.erase k :=
            Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hk).1.symm, Finset.mem_univ i⟩
          rw [← Finset.mul_prod_erase _ _ hi_in, hcomm k i]
        rw [Finset.prod_congr rfl hstep, Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.1 hk).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun k _ ↦ ⟨k.1, Finset.mem_erase.2 ⟨k.2, Finset.mem_univ _⟩, rfl⟩)
          (fun k hk ↦ ?_)
        refine Finset.prod_bij (fun l hl ↦ ⟨l, (Finset.mem_erase.1 hl).1⟩)
          (fun l hl ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 (Finset.mem_erase.1 hl).2).1 (congrArg Subtype.val h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun l hl ↦ ⟨l.1, Finset.mem_erase.2 ⟨l.2, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hl).1 (Subtype.ext h), Finset.mem_univ _⟩⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hrest, sq, mul_assoc]; rfl
    rw [hfac_prod] at hsq_le
    have hprod'_ne : (∏ k : ι', ∏ l ∈ Finset.univ.erase k, ERH.MarkedCotangent.diffIdeal (emb' k) (emb' l)) ≠ ⊥ := by
      rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
      rintro ⟨k, -, hk⟩
      rw [Finset.prod_eq_zero_iff] at hk
      obtain ⟨l, hl, h0⟩ := hk
      exact ERH.MarkedCotangent.diffIdeal_ne_bot_of_ne (fun h ↦ (Finset.mem_erase.1 hl).1 (hinj' h.symm)) h0
    have hdvd_sq : (eigenProd emb i) ^ 2 ∣ Ideal.span {y} ^ 2 := by
      have hd := Ideal.dvd_iff_le.2 hsq_le
      exact (mul_dvd_mul_iff_right hprod'_ne).1 hd
    have hdvd : eigenProd emb i ∣ Ideal.span {y} := by
      -- Compare multiplicities at every nonzero prime ideal!
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (eigenProd_ne_bot hinj i) (Ideal.span_singleton_eq_bot.not.2 hy0), Multiset.le_iff_count]
      intro P
      have h2 := Multiset.le_iff_count.1
        ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
          (pow_ne_zero 2 (eigenProd_ne_bot hinj i))
          (pow_ne_zero 2 (Ideal.span_singleton_eq_bot.not.2 hy0))).1 hdvd_sq) P
      rw [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_pow,
        Multiset.count_nsmul, Multiset.count_nsmul] at h2
      omega
    exact (Ideal.span_singleton_le_iff_mem _).1 (Ideal.le_of_dvd hdvd)
  · -- `⇐`: induction on `s ⊆ Finset.univ.erase i`, multiplying by `(emb · a - emb j a • 1) ∈ embOrderLattice emb`!
    intro hy
    suffices hgen : ∀ (s : Finset ι), i ∉ s →
        ∀ z ∈ ∏ j ∈ s, ERH.MarkedCotangent.diffIdeal (emb i) (emb j),
          ∃ w ∈ embOrderLattice emb, w i = (z : L) ∧ ∀ j ∈ s, w j = 0 by
      obtain ⟨w, hw_mem, hwi, hw0⟩ := hgen (Finset.univ.erase i) (Finset.notMem_erase i Finset.univ) y hy
      have hw_eq : w = Pi.single i (y : L) := by
        funext k
        by_cases hk : k = i
        · subst hk; simpa using hwi
        · rw [Pi.single_eq_of_ne hk]
          exact hw0 k (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩)
      exact hw_eq ▸ hw_mem
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _ z _
      refine ⟨z • (1 : ι → L), Submodule.smul_mem _ z (one_mem_embOrderLattice emb), ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      simp [Algebra.smul_def]
    | insert j s hj ih =>
      intro hi_not z hz
      rw [Finset.prod_insert hj] at hz
      have hi_not_s : i ∉ s := fun h ↦ hi_not (Finset.mem_insert_of_mem h)
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro u hu v hv
        obtain ⟨w_s, hw_s, hws_i, hws_0⟩ := ih hi_not_s v hv
        -- Induct on `u ∈ diffIdeal (emb i) (emb j)`.
        have h_u : ∀ x ∈ ERH.MarkedCotangent.diffIdeal (emb i) (emb j),
            ∃ w ∈ embOrderLattice emb, w i = (x : L) ∧ w j = 0 := by
          intro x hx
          rw [ERH.MarkedCotangent.diffIdeal] at hx
          refine Submodule.span_induction ?_ ⟨0, zero_mem _, by simp, by simp⟩
            (fun x₁ x₂ _ _ ⟨w₁, hw₁, hi₁, hj₁⟩ ⟨w₂, hw₂, hi₂, hj₂⟩ ↦
              ⟨w₁ + w₂, add_mem hw₁ hw₂, by simp [hi₁, hi₂], by simp [hj₁, hj₂]⟩)
            (fun r x₁ _ ⟨w₁, hw₁, hi₁, hj₁⟩ ↦
              ⟨r • w₁, Submodule.smul_mem _ r hw₁, by simp [Algebra.smul_def, hi₁], by simp [Algebra.smul_def, hj₁]⟩) hx
          rintro _ ⟨a, rfl⟩
          let w_a : ι → L := (fun k ↦ emb k (a : E)) - New.Arakelov.ringOfIntegersMap (emb j) a • (1 : ι → L)
          refine ⟨w_a, sub_mem (Submodule.subset_span ⟨a, rfl⟩) (Submodule.smul_mem _ _ (one_mem_embOrderLattice emb)), ?_, ?_⟩
          · change emb i (a : E) - emb j (a : E) * 1 = emb i (a : E) - emb j (a : E); ring
          · change emb j (a : E) - emb j (a : E) * 1 = 0; ring
        obtain ⟨w_j, hw_j, hwj_i, hwj_0⟩ := h_u u hu
        refine ⟨w_j * w_s, mul_mem_embOrderLattice emb hw_j hw_s, ?_, fun k hk ↦ ?_⟩
        · simp [hwj_i, hws_i]
        · rcases Finset.mem_insert.1 hk with rfl | hks
          · simp [hwj_0]
          · simp [hws_0 k hks]
      · rintro z₁ z₂ ⟨w₁, hw₁, hi₁, hs₁⟩ ⟨w₂, hw₂, hi₂, hs₂⟩
        exact ⟨w₁ + w₂, add_mem hw₁ hw₂, by simp [hi₁, hi₂], fun k hk ↦ by simp [hs₁ k hk, hs₂ k hk]⟩

/-! ### Geometric `New.Arakelov.lieLattice` Action & Local Cyclicity Bridge -/

private lemma snd_mulVec_map_inlHom {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    (M : Matrix ι ι (of R)) (w : ι → of (TrivSqZeroExt R R))
    (hw : ∀ j, (w j : TrivSqZeroExt R R) = TrivSqZeroExt.inr (w j : TrivSqZeroExt R R).snd) (i : ι) :
    ((M.map (ofHom (TrivSqZeroExt.inlHom R R)) *ᵥ w) i : TrivSqZeroExt R R).snd =
      ∑ j : ι, (M i j : R) * (w j : TrivSqZeroExt R R).snd := by
  change (∑ j : ι, (ofHom (TrivSqZeroExt.inlHom R R)) (M i j) * w j : TrivSqZeroExt R R).snd = _
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hw j]
  change (TrivSqZeroExt.inl (M i j : R) * TrivSqZeroExt.inr (w j : TrivSqZeroExt R R).snd).snd = _
  rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inr,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero, add_zero]

lemma lieCoords_smul_of_isLieChart
    {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of L)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase L) V z m)
    (a : O) {y : Over.mk (New.Arakelov.intDualBase L) ⟶ A}
    (hy : New.Arakelov.IsIntegralTangent A y) :
    New.Arakelov.lieCoords A z (a • y) =
      fun i : ι ↦ ∑ j : ι, (m a i j : L) * New.Arakelov.lieCoords A z y j := by
  have hgen : New.Arakelov.genericTangent A (a • y) = a • New.Arakelov.genericTangent A y :=
    New.ModuleObj.comp_smul _ _ _
  have hsm := hz.tangentCoords_smul (New.Arakelov.inlHom_comp_genericBase L)
    hy.isInfinitesimal_genericTangent a
  funext i
  change (New.tangentCoords z (New.Arakelov.genericTangent A (a • y)) i).snd = _
  rw [hgen, hsm]
  have ht_id : Spec.map (𝟙 (of L) ≫ ofHom (TrivSqZeroExt.inlHom L L)) ≫ New.Arakelov.genericBase L =
      New.Arakelov.genDualBase L := by
    rw [Category.id_comp]
    exact New.Arakelov.inlHom_comp_genericBase L
  exact snd_mulVec_map_inlHom (m a) (New.tangentCoords z (New.Arakelov.genericTangent A y))
    (fun j ↦ New.Arakelov.tangentCoords_eq_inr_snd hz ht_id hy.isInfinitesimal_genericTangent j) i

/-- **Unconditional `O`-action stability of `New.Arakelov.lieLattice A z`:**
for ANY group scheme `A / Spec (𝓞 L)` with `[ModuleObj O A]` and ANY `New.IsLieChart A (genericBase L) V z m`,
`New.Arakelov.lieLattice A z` is closed under `v ↦ (m a).mulVec v` for every `a : O`! -/
theorem lieLattice_mulVec_mem_of_isLieChart
    {L : Type} [Field L] [NumberField L] {A : Over (Spec (of (𝓞 L)))} [AddObj A]
    {O : Type} [Ring O] [ModuleObj O A] {ι : Type} [Fintype ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : O → Matrix ι ι (of L)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase L) V z m)
    (a : O) {v : ι → L} (hv : v ∈ New.Arakelov.lieLattice A z) :
    (fun i : ι ↦ ∑ j : ι, (m a i j : L) * v j) ∈ New.Arakelov.lieLattice A z := by
  rw [New.Arakelov.mem_lieLattice_iff A z hz] at hv ⊢
  obtain ⟨y, hy, rfl⟩ := hv
  exact ⟨a • y, hy.smul a, lieCoords_smul_of_isLieChart hz a hy⟩

/-- **Corollary:** when `m a = Matrix.diagonal (fun i ↦ emb i (a : E))`, `New.Arakelov.lieLattice A z`
is closed under coordinatewise multiplication by every `r ∈ embOrderLattice emb`! -/
theorem lieLattice_mul_mem_of_diagonal_isLieChart
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [AddObj A] [ModuleObj (𝓞 E) A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : 𝓞 E → Matrix ι ι (of L)}
    {emb : ι → (E →+* L)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase L) V z m)
    (hdiag : ∀ a : 𝓞 E, m a = Matrix.diagonal (fun i ↦ emb i (a : E)))
    {r v : ι → L} (hr : r ∈ embOrderLattice emb) (hv : v ∈ New.Arakelov.lieLattice A z) :
    r * v ∈ New.Arakelov.lieLattice A z := by
  refine Submodule.span_induction (p := fun u _ ↦ u * v ∈ New.Arakelov.lieLattice A z) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨a, rfl⟩
    have h1 := lieLattice_mulVec_mem_of_isLieChart hz a hv
    have h2 : (fun i : ι ↦ ∑ j : ι, (m a i j : L) * v j) = (fun i : ι ↦ emb i (a : E)) * v := by
      funext i
      rw [hdiag a]
      simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Pi.mul_apply]
    exact h2 ▸ h1
  · simp
  · intro u₁ u₂ _ _ h₁ h₂
    rw [add_mul]; exact add_mem h₁ h₂
  · intro c u _ hu
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- **Local cyclicity of a Lie lattice `L_lie` over `R := embOrderLattice emb`:**
at every finite place `q : FinPlace L`, there exist a local unit clearing scalar `c ∉ q.asIdeal`
and a nowhere-vanishing generator `v : ι → L` (`∀ i, v i ≠ 0`) such that
`c • L_lie ≤ R · v` and `c • (R · v) ≤ L_lie`. -/
def LocallyCyclicOver {L : Type} [Field L] [NumberField L] {ι : Type} [Fintype ι]
    (R L_lie : Submodule (𝓞 L) (ι → L)) : Prop :=
  ∀ q : FinPlace L,
    ∃ (c : 𝓞 L) (v : ι → L), c ∉ q.asIdeal ∧ (∀ i : ι, v i ≠ 0) ∧
      (∀ x ∈ L_lie, ∃ r ∈ R, ∀ i : ι, (c : L) * x i = r i * v i) ∧
      (∀ r ∈ R, (fun i : ι ↦ (c : L) * (r i * v i)) ∈ L_lie)

/-- **Exact integral eigenlines (`h_int` + primitivity):**
each coordinate direction `e_i = Pi.single i 1` generates `L_lie ∩ (L · e_i)` over `𝓞 L`. -/
def HasExactIntegralEigenlines {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] (L_lie : Submodule (𝓞 L) (ι → L)) : Prop :=
  ∀ (i : ι) (x : L), (Pi.single i x : ι → L) ∈ L_lie ↔ x ∈ integralClosure ℤ L

lemma stdBasisLattice_le_of_hasExactIntegralEigenlines {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {L_lie : Submodule (𝓞 L) (ι → L)}
    (heig : HasExactIntegralEigenlines L_lie) :
    stdBasisLattice L ι ≤ L_lie := by
  rw [stdBasisLattice, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact (heig i 1).2 (one_mem _)

private lemma exists_clear_denom_of_fg {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι] {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG) :
    ∃ d : 𝓞 L, d ≠ 0 ∧ L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι := by
  obtain ⟨S_gen, hS_gen⟩ := hfg
  have hclear_one (v : ι → L) : ∃ d : 𝓞 L, d ≠ 0 ∧ d • v ∈ stdBasisLattice L ι := by
    have hcoord (i : ι) : ∃ a : 𝓞 L, a ≠ 0 ∧ (a : L) * v i ∈ integralClosure ℤ L := by
      obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (v i)
      refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.1 hd, ?_⟩
      have hdL : (d : L) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (mem_nonZeroDivisors_iff_ne_zero.1 hd)
      have h1 : (d : L) * v i = (n : L) := by rw [← hnd]; exact mul_div_cancel₀ _ hdL
      rw [h1]; exact n.2
    choose a ha_ne ha_int using hcoord
    refine ⟨∏ i : ι, a i, Finset.prod_ne_zero_iff.2 fun i _ ↦ ha_ne i,
      (mem_stdBasisLattice_iff _).2 fun i ↦ ?_⟩
    have hsplit : (∏ j : ι, a j : 𝓞 L) = (∏ j ∈ Finset.univ.erase i, a j) * a i :=
      (Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)).symm
    change algebraMap (𝓞 L) L (∏ j : ι, a j) * v i ∈ integralClosure ℤ L
    rw [hsplit, map_mul, mul_assoc]
    exact mul_mem (∏ j ∈ Finset.univ.erase i, a j).2 (ha_int i)
  choose d_gen hd_ne hd_mem using fun v : S_gen ↦ hclear_one v.1
  let d : 𝓞 L := ∏ v ∈ S_gen.attach, d_gen v
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ hd_ne v
  refine ⟨d, hd, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [← hS_gen] at hv
  refine Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by change d • (x + y) ∈ _; rw [smul_add]; exact add_mem hx hy)
    (fun r x _ hx ↦ by change d • (r • x) ∈ _; rw [smul_comm]; exact Submodule.smul_mem _ r hx) hv
  intro v hvS
  have hsplit : d = (∏ w ∈ S_gen.attach.erase ⟨v, hvS⟩, d_gen w) * d_gen ⟨v, hvS⟩ :=
    (Finset.prod_erase_mul S_gen.attach d_gen (Finset.mem_attach S_gen ⟨v, hvS⟩)).symm
  change d • v ∈ stdBasisLattice L ι
  rw [hsplit, mul_smul]
  exact Submodule.smul_mem _ _ (hd_mem ⟨v, hvS⟩)

private lemma multiplicity_detIdeal_add_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)}
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    (heig : HasExactIntegralEigenlines L_lie)
    {d : 𝓞 L} (hd : d ≠ 0)
    (hdL_le : L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι)
    (hR_ne : detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) ≠ ⊥)
    (hdL_det_ne : detIdeal (L_lie.map (d • LinearMap.id)) hdL_le ≠ ⊥)
    (q : FinPlace L) :
    multiplicity q.asIdeal (detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb)) +
        multiplicity q.asIdeal (detIdeal (L_lie.map (d • LinearMap.id)) hdL_le) =
      multiplicity q.asIdeal (Ideal.span {d ^ Fintype.card ι}) := by
  let R : Submodule (𝓞 L) (ι → L) := embOrderLattice emb
  have hR : R ≤ stdBasisLattice L ι := embOrderLattice_le_stdBasisLattice emb
  let dL : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  obtain ⟨c, v, hc_not, hv_ne, hLR, hRL⟩ := hcyc q
  have hc_ne : c ≠ 0 := fun h ↦ hc_not (h ▸ zero_mem _)
  have hcL_ne : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
  -- For each `i : ι`, extract `r_i ∈ eigenProd emb i` with `(c : L) = (r_i : L) * v i` and exact `q`-valuation!
  have h_ri (i : ι) : ∃ r_i : 𝓞 L, r_i ≠ 0 ∧ r_i ∈ eigenProd emb i ∧
      (c : L) = (r_i : L) * v i ∧
      multiplicity q.asIdeal (Ideal.span {r_i}) = multiplicity q.asIdeal (eigenProd emb i) := by
    have h1_mem : (Pi.single i (1 : L) : ι → L) ∈ L_lie := (heig i 1).2 (one_mem _)
    obtain ⟨w, hwR, hcw⟩ := hLR _ h1_mem
    have hw_zero (j : ι) (hji : j ≠ i) : w j = 0 := by
      have hj := hcw j
      rw [Pi.single_eq_of_ne hji, mul_zero] at hj
      exact (mul_eq_zero.1 hj.symm).resolve_right (hv_ne j)
    let r_i : 𝓞 L := ⟨w i, (mem_stdBasisLattice_iff w).1 (hR hwR) i⟩
    have hw_single : w = Pi.single i (r_i : L) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [r_i]
      · rw [Pi.single_eq_of_ne hj, hw_zero j hj]
    have hr_mem : r_i ∈ eigenProd emb i :=
      (single_mem_embOrderLattice_iff hinj i r_i).1 (hw_single ▸ hwR)
    have hcrv : (c : L) = (r_i : L) * v i := by
      have hi := hcw i
      simpa [r_i] using hi
    have hr_ne : r_i ≠ 0 := fun h0 ↦ hcL_ne (by rw [hcrv, h0]; simp)
    have hc2_le : Ideal.span {c ^ 2} * eigenProd emb i ≤ Ideal.span {r_i} := by
      rw [Ideal.mul_le]
      intro a ha b hb
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ha
      suffices hcb : c ^ 2 * b ∈ Ideal.span {r_i} by
        rw [mul_comm (c ^ 2) t, mul_assoc]; exact Ideal.mul_mem_left _ t hcb
      have hbR : (Pi.single i (b : L) : ι → L) ∈ R := (single_mem_embOrderLattice_iff hinj i b).2 hb
      have hmem_L := hRL _ hbR
      have hsingle_eq : (fun j : ι ↦ (c : L) * ((Pi.single i (b : L) : ι → L) j * v j)) =
          Pi.single i ((c : L) * ((b : L) * v i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [hsingle_eq] at hmem_L
      have hint : (c : L) * ((b : L) * v i) ∈ integralClosure ℤ L := (heig i _).1 hmem_L
      let z : 𝓞 L := ⟨(c : L) * ((b : L) * v i), hint⟩
      refine Ideal.mem_span_singleton.2 ⟨z, ?_⟩
      apply RingOfIntegers.ext
      change ((c ^ 2 * b : 𝓞 L) : L) = (r_i : L) * ((c : L) * ((b : L) * v i))
      push_cast
      linear_combination (c : L) * (b : L) * hcrv
    have hfin_r := FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hr_ne)
    have hfin_e := FiniteMultiplicity.of_prime_left q.prime (eigenProd_ne_bot hinj i)
    have hfin_c2e := FiniteMultiplicity.of_prime_left q.prime
      (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero 2 hc_ne)) (eigenProd_ne_bot hinj i))
    have hle1 : multiplicity q.asIdeal (eigenProd emb i) ≤ multiplicity q.asIdeal (Ideal.span {r_i}) := by
      have hdvd : eigenProd emb i ∣ Ideal.span {r_i} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hr_mem)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfin_e.emultiplicity_eq_multiplicity, hfin_r.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have hle2 : multiplicity q.asIdeal (Ideal.span {r_i}) ≤ multiplicity q.asIdeal (eigenProd emb i) := by
      have hdvd : Ideal.span {r_i} ∣ Ideal.span {c ^ 2} * eigenProd emb i := Ideal.dvd_iff_le.2 hc2_le
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfin_r.emultiplicity_eq_multiplicity, hfin_c2e.emultiplicity_eq_multiplicity,
        multiplicity_mul q.prime hfin_c2e] at hem
      have hnot_c2 : ¬q.asIdeal ∣ Ideal.span {c ^ 2} := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact fun hmem ↦ hc_not (q.isPrime.mem_of_pow_mem 2 hmem)
      rw [multiplicity_eq_zero_of_not_dvd hnot_c2, zero_add] at hem
      exact Nat.cast_le.1 hem
    exact ⟨r_i, hr_ne, hr_mem, hcrv, le_antisymm hle2 hle1⟩
  choose r_i hr_ne hr_mem hcrv hr_mult using h_ri
  let prod_r : 𝓞 L := ∏ i : ι, r_i i
  have hprod_r_ne : prod_r ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hr_ne i
  have hinc1 : Ideal.span {prod_r} * detIdeal dL hdL_le ≤
      Ideal.span {d ^ Fintype.card ι} * detIdeal R hR := by
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ha
    suffices h1 : prod_r * b ∈ Ideal.span {d ^ Fintype.card ι} * detIdeal R hR by
      rw [mul_comm prod_r t, mul_assoc]; exact Ideal.mul_mem_left _ t h1
    rw [detIdeal] at hb
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun s x _ hx ↦ by
        change prod_r * (s * x) ∈ _; rw [mul_left_comm]; exact Ideal.mul_mem_left _ s hx) hb
    rintro _ ⟨u, rfl⟩
    choose x hx_mem hux using fun k : ι ↦ (u k).2
    choose w hw_mem hxw using fun k : ι ↦ hLR (x k) (hx_mem k)
    let Au : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(u k).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (u k).2) j⟩
    let Aw : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨w k j, (mem_stdBasisLattice_iff _).1 (hR (hw_mem k)) j⟩
    have hmat : Au * Matrix.diagonal r_i = d • Aw := by
      funext k j
      apply RingOfIntegers.ext
      change algebraMap (𝓞 L) L ((Au * Matrix.diagonal r_i) k j) = algebraMap (𝓞 L) L (d * Aw k j)
      rw [Matrix.mul_diagonal, map_mul, map_mul]
      change (u k).1 j * (r_i j : L) = (d : L) * w k j
      rw [← hux k]
      change ((d : L) * x k j) * (r_i j : L) = (d : L) * w k j
      apply mul_left_cancel₀ hcL_ne
      have h1 := hxw k j
      have h2 := hcrv j
      linear_combination (d : L) * (r_i j : L) * h1 - (d : L) * w k j * h2
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul] at hdet
    change prod_r * Au.det ∈ Ideal.span {d ^ Fintype.card ι} * detIdeal R hR
    rw [mul_comm prod_r Au.det, hdet]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Submodule.subset_span ⟨fun k ↦ ⟨w k, hw_mem k⟩, rfl⟩)
  have hinc2 : Ideal.span {c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι} * detIdeal R hR ≤
      Ideal.span {prod_r} * detIdeal dL hdL_le := by
    rw [Ideal.mul_le]
    intro a ha b hb
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 ha
    suffices h1 : (c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι) * b ∈
        Ideal.span {prod_r} * detIdeal dL hdL_le by
      rw [mul_comm (c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι) t, mul_assoc]
      exact Ideal.mul_mem_left _ t h1
    rw [detIdeal] at hb
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun s x _ hx ↦ by
        change (c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι) * (s * x) ∈ _
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ s hx) hb
    rintro _ ⟨w, rfl⟩
    let x (k : ι) : ι → L := fun j ↦ (c : L) * ((w k).1 j * v j)
    have hx_mem (k : ι) : x k ∈ L_lie := hRL (w k).1 (w k).2
    let u : ι → dL := fun k ↦ ⟨d • x k, ⟨x k, hx_mem k, rfl⟩⟩
    let Au : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(u k).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (u k).2) j⟩
    let Aw : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(w k).1 j, (mem_stdBasisLattice_iff _).1 (hR (w k).2) j⟩
    have hmat : Au * Matrix.diagonal r_i = (c ^ 2 * d) • Aw := by
      funext k j
      apply RingOfIntegers.ext
      change algebraMap (𝓞 L) L ((Au * Matrix.diagonal r_i) k j) = algebraMap (𝓞 L) L ((c ^ 2 * d) * Aw k j)
      rw [Matrix.mul_diagonal, map_mul, map_mul, map_mul, map_pow]
      change ((d : L) * ((c : L) * ((w k).1 j * v j))) * (r_i j : L) = ((c : L) ^ 2 * (d : L)) * (w k).1 j
      have h2 := hcrv j
      linear_combination -(d : L) * (c : L) * (w k).1 j * h2
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul, mul_pow, ← pow_mul] at hdet
    change (c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι) * Aw.det ∈
      Ideal.span {prod_r} * detIdeal dL hdL_le
    have hdet' : (c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι) * Aw.det = prod_r * Au.det := by
      rw [mul_comm prod_r Au.det, hdet]
    rw [hdet']
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Submodule.subset_span ⟨u, rfl⟩)
  have hmult_prod_r : multiplicity q.asIdeal (Ideal.span {prod_r}) =
      2 * multiplicity q.asIdeal (detIdeal R hR) := by
    have hsp_finset (s : Finset ι) :
        Ideal.span {∏ i ∈ s, r_i i} = ∏ i ∈ s, Ideal.span {r_i i} := by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]
    have hsp : Ideal.span {prod_r} = ∏ i : ι, Ideal.span {r_i i} := hsp_finset Finset.univ
    have hmult_finset {α : Type} (s : Finset α) (f : α → Ideal (𝓞 L)) (hf : ∀ a ∈ s, f a ≠ ⊥) :
        multiplicity q.asIdeal (∏ a ∈ s, f a) = ∑ a ∈ s, multiplicity q.asIdeal (f a) := by
      induction s using Finset.induction with
      | empty =>
        rw [Finset.prod_empty, Finset.sum_empty]
        exact multiplicity_eq_zero_of_not_dvd (fun hdvd ↦
          q.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd (by rwa [Ideal.one_eq_top] at hdvd))))
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hfa : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
        have hfs : ∏ b ∈ s, f b ≠ ⊥ := by
          rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
          rintro ⟨b, hb, h0⟩
          exact hf b (Finset.mem_insert_of_mem hb) h0
        rw [multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hfa hfs)),
          ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]
    rw [hsp, hmult_finset Finset.univ (fun i : ι ↦ Ideal.span {r_i i})
        (fun i _ ↦ Ideal.span_singleton_eq_bot.not.2 (hr_ne i)),
      Finset.sum_congr rfl fun i _ ↦ hr_mult i,
      ← hmult_finset Finset.univ (eigenProd emb) (fun i _ ↦ eigenProd_ne_bot hinj i)]
    have hsq_eq : (detIdeal R hR) ^ 2 = ∏ i : ι, eigenProd emb i :=
      detIdeal_sq_embOrderLattice_eq_prod_diffIdeal hinj
    rw [← hsq_eq, sq, multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hR_ne hR_ne)),
      two_mul]
  have hd_pow_ne : Ideal.span {d ^ Fintype.card ι} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero _ hd)
  have hc_pow_ne : Ideal.span {c ^ (2 * Fintype.card ι)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero _ hc_ne)
  have hprod_sp_ne : Ideal.span {prod_r} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hprod_r_ne
  have hnot_c : ¬q.asIdeal ∣ Ideal.span {c ^ (2 * Fintype.card ι)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact fun hmem ↦ hc_not (q.isPrime.mem_of_pow_mem _ hmem)
  have hle1 : multiplicity q.asIdeal (Ideal.span {d ^ Fintype.card ι}) + multiplicity q.asIdeal (detIdeal R hR) ≤
      multiplicity q.asIdeal (Ideal.span {prod_r}) + multiplicity q.asIdeal (detIdeal dL hdL_le) := by
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hd_pow_ne hR_ne)
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_sp_ne hdL_det_ne)
    have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) (Ideal.dvd_iff_le.2 hinc1)
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
      multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2] at hem
    exact Nat.cast_le.1 hem
  have hle2 : multiplicity q.asIdeal (Ideal.span {prod_r}) + multiplicity q.asIdeal (detIdeal dL hdL_le) ≤
      multiplicity q.asIdeal (Ideal.span {d ^ Fintype.card ι}) + multiplicity q.asIdeal (detIdeal R hR) := by
    have hsp_split : Ideal.span {c ^ (2 * Fintype.card ι) * d ^ Fintype.card ι} =
        Ideal.span {c ^ (2 * Fintype.card ι)} * Ideal.span {d ^ Fintype.card ι} :=
      (Ideal.span_singleton_mul_span_singleton _ _).symm
    rw [hsp_split, mul_assoc] at hinc2
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_sp_ne hdL_det_ne)
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hc_pow_ne (mul_ne_zero hd_pow_ne hR_ne))
    have hfin3 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hd_pow_ne hR_ne)
    have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) (Ideal.dvd_iff_le.2 hinc2)
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
      multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2,
      multiplicity_eq_zero_of_not_dvd hnot_c, zero_add, multiplicity_mul q.prime hfin3] at hem
    exact Nat.cast_le.1 hem
  rw [hmult_prod_r] at hle1 hle2
  change multiplicity q.asIdeal (detIdeal R hR) + multiplicity q.asIdeal (detIdeal dL hdL_le) =
    multiplicity q.asIdeal (Ideal.span {d ^ Fintype.card ι})
  omega

/-- **Master Local-Cyclicity Index Theorem (unconditional for EVERY number field `E`, EVERY
`L : IntermediateField ℚ ℂ`, EVERY injective `emb : ι → (E →+* L)`, and EVERY finitely generated
`L_lie` locally cyclic over `embOrderLattice emb` with exact integral eigenlines):**
`[L_lie : stdBasisLattice L ι] = [stdBasisLattice L ι : embOrderLattice emb]`! -/
theorem relIndex_eq_of_locallyCyclic_and_exactEigenlines
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    (heig : HasExactIntegralEigenlines L_lie) :
    (stdBasisLattice L ι).toAddSubgroup.relIndex L_lie.toAddSubgroup =
      (embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup := by
  let R : Submodule (𝓞 L) (ι → L) := embOrderLattice emb
  have hR : R ≤ stdBasisLattice L ι := embOrderLattice_le_stdBasisLattice emb
  have hstd : stdBasisLattice L ι ≤ L_lie := stdBasisLattice_le_of_hasExactIntegralEigenlines heig
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hR_ne : detIdeal R hR ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  obtain ⟨d, hd, hdL_le⟩ := exists_clear_denom_of_fg hfg
  have hdL : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
  let dL : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  have hdL_det_ne : detIdeal dL hdL_le ≠ ⊥ := by
    intro hbot
    let v : ι → dL := fun r ↦ ⟨d • Pi.single r 1, ⟨Pi.single r 1, hstd (Submodule.subset_span ⟨r, rfl⟩), rfl⟩⟩
    let A_diag : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (v r).2) j⟩
    have hmem : A_diag.det ∈ detIdeal dL hdL_le := Submodule.subset_span ⟨v, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have hmat : A_diag = Matrix.diagonal (fun _ : ι ↦ d) := by
      funext r j
      apply RingOfIntegers.ext
      by_cases h : r = j
      · subst h
        change (algebraMap (𝓞 L) L) d * (Pi.single r (1 : L) : ι → L) r =
          (algebraMap (𝓞 L) L) (Matrix.diagonal (fun _ : ι ↦ d) r r)
        rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h]
        change (algebraMap (𝓞 L) L) d * (Pi.single r (1 : L) : ι → L) j = (algebraMap (𝓞 L) L) 0
        rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, map_zero]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hmem
    exact pow_ne_zero _ hd hmem
  have hmult_eq (q : FinPlace L) :=
    multiplicity_detIdeal_add_of_locallyCyclic hinj hcyc heig hd hdL_le hR_ne hdL_det_ne q
  have hideal_eq : detIdeal R hR * detIdeal dL hdL_le = Ideal.span {d ^ Fintype.card ι} := by
    have hd_pow_ne : Ideal.span {d ^ Fintype.card ι} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero _ hd)
    have hLHS_ne : detIdeal R hR * detIdeal dL hdL_le ≠ ⊥ := mul_ne_zero hR_ne hdL_det_ne
    have hfac_eq :
        UniqueFactorizationMonoid.normalizedFactors (detIdeal R hR * detIdeal dL hdL_le) =
          UniqueFactorizationMonoid.normalizedFactors (Ideal.span {d ^ Fintype.card ι}) := by
      ext P
      by_cases hP : P.IsPrime ∧ P ≠ ⊥
      · let q : FinPlace L := ⟨P, hP.1, hP.2⟩
        have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
          have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
          have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
          rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
          exact (Nat.cast_injective hem).symm
        rw [hcnt _ hLHS_ne, hcnt _ hd_pow_ne,
          multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime hLHS_ne), hmult_eq q]
      · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
            Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
          refine Multiset.count_eq_zero.2 fun hmem ↦ hP ?_
          have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
          exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
        rw [hzero _ hLHS_ne, hzero _ hd_pow_ne]
    rw [← Ideal.prod_normalizedFactors_eq_self hLHS_ne, ← Ideal.prod_normalizedFactors_eq_self hd_pow_ne,
      hfac_eq]
  have habs_eq := congrArg Ideal.absNorm hideal_eq
  rw [map_mul, absNorm_detIdeal_eq_relIndex hR hR_ne, absNorm_detIdeal_eq_relIndex hdL_le hdL_det_ne] at habs_eq
  let dStd : Submodule (𝓞 L) (ι → L) := (stdBasisLattice L ι).map (d • LinearMap.id)
  have hdStd_eq : dStd = Submodule.span (𝓞 L)
      (Set.range fun r : ι ↦ fun c : ι ↦ ((Matrix.diagonal (fun _ : ι ↦ d) r c : 𝓞 L) : L)) := by
    rw [show dStd = (stdBasisLattice L ι).map (d • LinearMap.id) from rfl, stdBasisLattice, Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
      refine ⟨r, funext fun c ↦ ?_⟩
      change algebraMap (𝓞 L) L (Matrix.diagonal (fun _ : ι ↦ d) r c) = (d : L) * (Pi.single r (1 : L) : ι → L) c
      by_cases h : r = c
      · subst h; rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne (Ne.symm h), mul_zero, map_zero]
    · rintro ⟨r, rfl⟩
      refine ⟨Pi.single r 1, ⟨r, rfl⟩, funext fun c ↦ ?_⟩
      change (d : L) * (Pi.single r (1 : L) : ι → L) c = algebraMap (𝓞 L) L (Matrix.diagonal (fun _ : ι ↦ d) r c)
      by_cases h : r = c
      · subst h; rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne (Ne.symm h), mul_zero, map_zero]
  have hdStd_idx : dStd.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup =
      (Ideal.span {d ^ Fintype.card ι}).absNorm := by
    have hdiag_ne : (Matrix.diagonal (fun _ : ι ↦ d)).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
      exact pow_ne_zero _ hd
    rw [hdStd_eq, relIndex_span_matrix_rows_eq_absNorm_det _ hdiag_ne,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
  have hdStd_le_dL : dStd ≤ dL := Submodule.map_mono hstd
  have hmul_idx := AddSubgroup.relIndex_mul_relIndex dStd.toAddSubgroup dL.toAddSubgroup
    (stdBasisLattice L ι).toAddSubgroup hdStd_le_dL hdL_le
  let f_scale : (ι → L) →+ (ι → L) :=
    { toFun := fun u i ↦ (d : L) * u i
      map_zero' := by funext i; simp
      map_add' := fun u v ↦ by funext i; simp [mul_add] }
  have hscale_inj : Function.Injective f_scale := fun u v h ↦ by
    funext i
    exact mul_left_cancel₀ hdL (congrFun h i)
  have hmap_add (M : Submodule (𝓞 L) (ι → L)) :
      (M.map (d • LinearMap.id)).toAddSubgroup = M.toAddSubgroup.map f_scale := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, rfl⟩
  have hrel_scale : dStd.toAddSubgroup.relIndex dL.toAddSubgroup =
      (stdBasisLattice L ι).toAddSubgroup.relIndex L_lie.toAddSubgroup := by
    rw [hmap_add (stdBasisLattice L ι), hmap_add L_lie]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hscale_inj
  rw [hdStd_idx, hrel_scale] at hmul_idx
  have hdL_idx_pos : 0 < dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup := by
    rw [← absNorm_detIdeal_eq_relIndex hdL_le hdL_det_ne]
    exact Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hdL_det_ne)
  exact Nat.eq_of_mul_eq_mul_right hdL_idx_pos (hmul_idx.trans habs_eq.symm)

/-- **UNCONDITIONAL GENERAL-`k` `h_idx` DISCHARGE FROM LOCAL CYCLICITY + EXACT INTEGRAL EIGENLINES
(`erh-31` Check Record 74, combining our `(L1)` with `carbon-4`'s `(L2)` `YuanZhangStageIndex`):**
for EVERY totally real `k`, EVERY `P : New.Parameters k`, EVERY stage `s : ℕ`, EVERY
`L : IntermediateField ℚ ℂ` `[NumberField L]` containing `Φ τ (P.E s)`, and EVERY finitely generated
`L_lie : Submodule (𝓞 L) (P.Φ s → L)` locally cyclic over `embOrderLattice emb` with exact integral
eigenlines:
`2 * Real.log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ] = ERH.MarkedCotangent.stageDiscrCorrection P s`! -/
theorem h_idx_of_locallyCyclic_and_exactEigenlines
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {L_lie : Submodule (𝓞 L) (P.Φ s → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    (heig : HasExactIntegralEigenlines L_lie) :
    2 * Real.log ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  refine ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb _ ?_
  rw [relIndex_eq_of_locallyCyclic_and_exactEigenlines hinj hfg hcyc heig]
  exact relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj

/-- **UNCONDITIONAL GENERAL-`k` `h_idx` DISCHARGE FROM COTANGENT DUAL LOCAL DIAGONAL-UNIT EQUIVALENCE:**
same `h_idx` conclusion when `dualLattice L_lie` (`Ω^1`) is `LocallyDiagUnitEquiv` to
`embOrderLattice emb`! -/
theorem h_idx_of_dual_locally_diag_unit
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {L_lie : Submodule (𝓞 L) (P.Φ s → L)}
    (hstd : stdBasisLattice L (P.Φ s) ≤ L_lie) (hfg : L_lie.FG)
    (hdual : LocallyDiagUnitEquiv (embOrderLattice emb) (dualLattice L_lie)) :
    2 * Real.log ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := by
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hR_ne : detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  refine ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb _ ?_
  rw [relIndex_eq_of_dual_locally_diag_unit (embOrderLattice_le_stdBasisLattice emb) hR_ne hstd hfg hdual,
    relIndex_stdBasis_dualLattice_eq (embOrderLattice_le_stdBasisLattice emb) hR_ne]
  exact relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj

/-- **END-TO-END `hμ_det` ON `erh-14`'S ONE GEOMETRIC FALTINGS HEIGHT WITH BOTH `h_int` AND `h_idx`
DISCHARGED DIRECTLY FROM LOCAL CYCLICITY + EXACT INTEGRAL EIGENLINES ON `New.Arakelov.lieLattice A_s z`:**
ZERO `κ = 1`, ZERO `IsPeriodDatum`, ZERO `Matrix.diagonal`, ZERO `SerreTensorHeight`, ZERO free `t`,
ZERO integral product isomorphism, ZERO `h_int`, ZERO `h_idx`, and ZERO `(L1)`/`(L2)` manual index! -/
theorem detHeight_of_eigenChart_realLattice_genericFibre_and_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    (hembA : New.Variety.HasProjEmbedding A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (embL : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' embL.toRingHom
      μ_emb embL τ = Real.log (‖(fderiv ℂ
        (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (hcyc : LocallyCyclicOver (embOrderLattice (fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1))
      (New.Arakelov.lieLattice A_s z))
    (heig : HasExactIntegralEigenlines (New.Arakelov.lieLattice A_s z)) :
    ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let embProd : InfinitePlace (P.E s) × Unit → (P.E s →+* L) := fun i ↦ emb i.1
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hinjProd : Function.Injective embProd := fun ⟨τ₁, u₁⟩ ⟨τ₂, u₂⟩ h ↦
    Prod.ext (hinj h) (Subsingleton.elim u₁ u₂)
  have hfg : (New.Arakelov.lieLattice A_s z).FG :=
    letI : New.ModuleObj ℤ A_s := New.instModuleObjInt
    New.Arakelov.lieLattice_fg hsm (hz.restrictInt hMod)
  have h_int : ∀ i : InfinitePlace (P.E s) × Unit,
      (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L) ∈ New.Arakelov.lieLattice A_s z :=
    fun i ↦ (heig i 1).2 (one_mem _)
  have hL1 : ((Submodule.span (𝓞 L) (Set.range fun i : InfinitePlace (P.E s) × Unit ↦
        (Pi.single i 1 : InfinitePlace (P.E s) × Unit → L))).toAddSubgroup.relIndex
          (New.Arakelov.lieLattice A_s z).toAddSubgroup) ^ 2 =
      Ideal.absNorm
        (∏ τ₁ : P.Φ s, ∏ τ₂ ∈ Finset.univ.erase τ₁, ERH.MarkedCotangent.diffIdeal (emb τ₁) (emb τ₂)) := by
    change ((stdBasisLattice L (InfinitePlace (P.E s) × Unit)).toAddSubgroup.relIndex
      (New.Arakelov.lieLattice A_s z).toAddSubgroup) ^ 2 = _
    rw [relIndex_eq_of_locallyCyclic_and_exactEigenlines hinjProd hfg hcyc heig,
      relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinjProd]
    congr 1
    let eU : P.Φ s ≃ (InfinitePlace (P.E s) × Unit) :=
      (Equiv.prodUnique (InfinitePlace (P.E s)) Unit).symm
    refine Finset.prod_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Prod.ext h (Subsingleton.elim _ _))
      (fun τ _ ↦ ⟨(τ, ()), Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (Prod.ext h (Subsingleton.elim _ _)),
        Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Prod.ext h (Subsingleton.elim _ _))
      (fun τ hτ ↦ ⟨(τ, ()), Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ).1 (congrArg Prod.fst h),
        Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  exact ERH.MarkedCotangent.detHeight_of_eigenChart_realLattice_genericFibre_and_cyclicIndex
    P s M emb hemb hsm hembA φ_s φ_bot h_bc_s h_bc_bot hm_pow hg_s hg_bot hMod hz
    A' hMod' p hp u hlat χ hm hR hχ μ_emb hμ h_int hL1

end EmbOrderLattice

/-! ## §5. `HasExactIntegralEigenlines`-Free Local-Cyclicity Index Formula (`eigenlineFractionalIdeal`)

Generalizes §4 from `HasExactIntegralEigenlines L_lie` to **arbitrary** finitely generated lattices
`L_lie : Submodule (𝓞 L) (ι → L)` satisfying `LocallyCyclicOver (embOrderLattice emb) L_lie` (with
ZERO `HasExactIntegralEigenlines` and, for the determinant ideal identity, ZERO
`stdBasisLattice L ι ≤ L_lie`!):

1. **`detIdeal_mul_detIdeal_clearDenom_eq_prod_scaledEigenlineIdeal`:** exact global ideal equality
   `detIdeal (embOrderLattice emb) hR * detIdeal (d • L_lie) hdL_le = ∏ i, scaledEigenlineIdeal L_lie d i`
   for EVERY nonzero denominator-clearing `d : 𝓞 L` (all primes including `p = 2` and ramified primes).
2. **`relIndex_mul_prod_absNorm_eigenlineFractionalIdeal_eq_of_locallyCyclic`:** under
   `stdBasisLattice L ι ≤ L_lie`, exact index-defect identity
   `[L_lie : 𝓞_L^ι] * ∏ i, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) = [𝓞_L^ι : embOrderLattice emb]`.
3. **`h_idx_eq_stageDiscrCorrection_sub_sum_log_eigenlineFractionalIdeal_of_locallyCyclic` &
   `h_idx_ge_stageDiscrCorrection_and_eq_iff_hasExactIntegralEigenlines_of_locallyCyclic`:**
   exact `h_eig`-free formula
   `2 * log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ] = stageDiscrCorrection P s - (2 / [L : ℚ]) * ∑ τ, log absNorm(eigenlineFractionalIdeal L_lie hfg τ)`,
   proving `2 * log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ] ≥ stageDiscrCorrection P s` with equality
   **if and only if** `HasExactIntegralEigenlines L_lie`! -/

section LocallyCyclicAnyAxes

open CategoryTheory AlgebraicGeometry CommRingCat New NumberField InfinitePlace RingOfIntegers
  Ideal Finset Fintype Complex Real Matrix Submodule
open scoped Classical nonZeroDivisors

/-- For any lattice `L_lie : Submodule (𝓞 L) (ι → L)` and scalar `d : 𝓞 L`, the integral ideal of
elements `a : 𝓞 L` whose `i`-th coordinate vector lies in `d • L_lie`. -/
def scaledEigenlineIdeal {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (L_lie : Submodule (𝓞 L) (ι → L)) (d : 𝓞 L) (i : ι) : Ideal (𝓞 L) where
  carrier := { a : 𝓞 L | Pi.single i (algebraMap (𝓞 L) L a) ∈ L_lie.map (d • LinearMap.id) }
  add_mem' {a b} ha hb := by
    change Pi.single i (algebraMap (𝓞 L) L (a + b)) ∈ L_lie.map (d • LinearMap.id)
    rw [map_add, Pi.single_add]
    exact Submodule.add_mem _ ha hb
  zero_mem' := by
    change Pi.single i (algebraMap (𝓞 L) L 0) ∈ L_lie.map (d • LinearMap.id)
    rw [map_zero, Pi.single_zero]
    exact Submodule.zero_mem _
  smul_mem' r {a} ha := by
    change Pi.single i (algebraMap (𝓞 L) L (r * a)) ∈ L_lie.map (d • LinearMap.id)
    have hsm : Pi.single (M := fun _ : ι ↦ L) i (algebraMap (𝓞 L) L (r * a)) =
        r • Pi.single i (algebraMap (𝓞 L) L a) := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [Algebra.smul_def, map_mul]
      · simp [hj]
    rw [hsm]
    exact Submodule.smul_mem _ r ha

/-- Intrinsic `i`-th eigenline fractional ideal `{ x : L | Pi.single i x ∈ L_lie }` of any finitely
generated `𝓞 L`-lattice `L_lie : Submodule (𝓞 L) (ι → L)`. -/
def eigenlineFractionalIdeal {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (L_lie : Submodule (𝓞 L) (ι → L)) (hfg : L_lie.FG) (i : ι) :
    FractionalIdeal (𝓞 L)⁰ L where
  val :=
    { carrier := { x : L | Pi.single i x ∈ L_lie }
      add_mem' := fun {a b} ha hb ↦ by
        change Pi.single i (a + b) ∈ L_lie
        rw [Pi.single_add]
        exact Submodule.add_mem _ ha hb
      zero_mem' := by
        change Pi.single i (0 : L) ∈ L_lie
        rw [Pi.single_zero]
        exact Submodule.zero_mem _
      smul_mem' := fun r {a} ha ↦ by
        change Pi.single i (r • a) ∈ L_lie
        have hsm : Pi.single (M := fun _ : ι ↦ L) i (r • a) = r • Pi.single i a := by
          ext j; by_cases hj : j = i <;> simp [hj]
        rw [hsm]
        exact Submodule.smul_mem _ r ha }
  property := by
    obtain ⟨d, hd, hdL_le⟩ := exists_clear_denom_of_fg hfg
    refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.2 hd, fun x hx ↦ ?_⟩
    have hdx : d • Pi.single i x ∈ L_lie.map (d • LinearMap.id) := ⟨Pi.single i x, hx, rfl⟩
    have hint := (mem_stdBasisLattice_iff _).1 (hdL_le hdx) i
    refine ⟨⟨(d : L) * x, by simpa [Pi.smul_apply, Algebra.smul_def] using hint⟩, ?_⟩
    simp [Algebra.smul_def]

@[simp]
lemma mem_eigenlineFractionalIdeal_iff {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (L_lie : Submodule (𝓞 L) (ι → L)) (hfg : L_lie.FG) (i : ι) (x : L) :
    x ∈ eigenlineFractionalIdeal L_lie hfg i ↔ Pi.single i x ∈ L_lie :=
  Iff.rfl

private lemma exists_finPlace_ringOfIntegers (L : Type) [Field L] [NumberField L] :
    Nonempty (FinPlace L) := by
  have h2_ne_top : Ideal.span {(2 : 𝓞 L)} ≠ ⊤ := by
    intro htop
    have hunit : IsUnit (2 : 𝓞 L) := Ideal.span_singleton_eq_top.1 htop
    have hnm : IsUnit (Algebra.norm ℤ (2 : 𝓞 L)) := hunit.map (Algebra.norm ℤ)
    have hnm2 : Algebra.norm ℤ (2 : 𝓞 L) = 2 ^ Module.finrank ℤ (𝓞 L) := by
      rw [show (2 : 𝓞 L) = algebraMap ℤ (𝓞 L) 2 by simp, Algebra.norm_algebraMap]
    rw [hnm2, Int.isUnit_iff] at hnm
    have hpos : 1 ≤ Module.finrank ℤ (𝓞 L) := by
      have : 0 < Module.finrank ℤ (𝓞 L) := Module.finrank_pos
      omega
    have hge : (2 : ℤ) ≤ 2 ^ Module.finrank ℤ (𝓞 L) := by
      calc (2 : ℤ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ Module.finrank ℤ (𝓞 L) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) hpos
    omega
  obtain ⟨Q, hQmax, h2Q⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 L)}) h2_ne_top
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    have h2mem : (2 : 𝓞 L) ∈ Q := h2Q (Ideal.subset_span rfl)
    rw [hbot, Ideal.mem_bot] at h2mem
    exact two_ne_zero h2mem
  exact ⟨⟨Q, hQmax.isPrime, hQ_ne⟩⟩

lemma scaledEigenlineIdeal_ne_bot
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)}
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    {d : 𝓞 L} (hd : d ≠ 0)
    (hdL_le : L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι)
    (i : ι) :
    scaledEigenlineIdeal L_lie d i ≠ ⊥ := by
  obtain ⟨q⟩ := exists_finPlace_ringOfIntegers L
  obtain ⟨c, v, hc_not, hv_ne, _, hRL⟩ := hcyc q
  have hc_ne : c ≠ 0 := fun h ↦ hc_not (h ▸ zero_mem _)
  have hne_eig : eigenProd emb i ≠ ⊥ := eigenProd_ne_bot hinj i
  obtain ⟨b, hb_mem, hb_ne⟩ : ∃ b ∈ eigenProd emb i, b ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_eig (eq_bot_iff.2 fun x hx ↦ Ideal.mem_bot.2 (hall x hx))
  have hbR : (Pi.single i (b : L) : ι → L) ∈ embOrderLattice emb :=
    (single_mem_embOrderLattice_iff hinj i b).2 hb_mem
  have hmem_L : Pi.single i ((c : L) * ((b : L) * v i)) ∈ L_lie := by
    have h1 := hRL _ hbR
    have hsingle : (fun j : ι ↦ (c : L) * ((Pi.single i (b : L) : ι → L) j * v j)) =
        Pi.single i ((c : L) * ((b : L) * v i)) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    rwa [hsingle] at h1
  have hmem_dL : Pi.single i ((d : L) * ((c : L) * ((b : L) * v i))) ∈ L_lie.map (d • LinearMap.id) := by
    refine ⟨Pi.single i ((c : L) * ((b : L) * v i)), hmem_L, ?_⟩
    ext j; by_cases hj : j = i
    · subst hj; simp [Algebra.smul_def]
    · simp [hj]
  have hint : (d : L) * ((c : L) * ((b : L) * v i)) ∈ integralClosure ℤ L := by
    simpa using (mem_stdBasisLattice_iff _).1 (hdL_le hmem_dL) i
  let z : 𝓞 L := ⟨(d : L) * ((c : L) * ((b : L) * v i)), hint⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    have hzL : (z : L) = 0 := congrArg (algebraMap (𝓞 L) L) h0
    have hdL : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
    have hcL : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
    have hbL : (b : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hb_ne
    exact mul_ne_zero hdL (mul_ne_zero hcL (mul_ne_zero hbL (hv_ne i))) hzL
  intro hbot
  have hz_mem : z ∈ scaledEigenlineIdeal L_lie d i := hmem_dL
  rw [hbot, Ideal.mem_bot] at hz_mem
  exact hz_ne hz_mem

private lemma exists_mem_multiplicity_eq {L : Type} [Field L] [NumberField L]
    (q : FinPlace L) {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    ∃ a ∈ I, a ≠ 0 ∧ multiplicity q.asIdeal (Ideal.span {a}) = multiplicity q.asIdeal I := by
  let k := multiplicity q.asIdeal I
  have hfin := FiniteMultiplicity.of_prime_left q.prime hI
  have hnot_dvd : ¬ q.asIdeal ^ (k + 1) ∣ I := by
    intro hdvd
    have hle : ((k + 1 : ℕ) : ENat) ≤ emultiplicity q.asIdeal I :=
      le_emultiplicity_of_pow_dvd hdvd
    rw [hfin.emultiplicity_eq_multiplicity] at hle
    exact Nat.not_succ_le_self k (Nat.cast_le.1 hle)
  have hnot_le : ¬ I ≤ q.asIdeal ^ (k + 1) := fun hle ↦ hnot_dvd (Ideal.dvd_iff_le.2 hle)
  obtain ⟨a, haI, ha_not⟩ : ∃ a ∈ I, a ∉ q.asIdeal ^ (k + 1) := by
    by_contra hall; push Not at hall
    exact hnot_le fun x hx ↦ hall x hx
  have ha_ne : a ≠ 0 := fun h0 ↦ ha_not (h0 ▸ zero_mem _)
  have hfin_a := FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 ha_ne)
  have hge : k ≤ multiplicity q.asIdeal (Ideal.span {a}) := by
    have hdvd : I ∣ Ideal.span {a} := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 haI)
    have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
    rw [hfin.emultiplicity_eq_multiplicity, hfin_a.emultiplicity_eq_multiplicity] at hem
    exact Nat.cast_le.1 hem
  have hle : multiplicity q.asIdeal (Ideal.span {a}) ≤ k := by
    by_contra hgt; push Not at hgt
    have hdvd : q.asIdeal ^ (k + 1) ∣ Ideal.span {a} :=
      pow_dvd_of_le_emultiplicity (by
        rw [hfin_a.emultiplicity_eq_multiplicity]
        exact Nat.cast_le.2 hgt)
    exact ha_not (Ideal.le_of_dvd hdvd (Ideal.subset_span rfl))
  exact ⟨a, haI, ha_ne, le_antisymm hle hge⟩

private lemma multiplicity_detIdeal_add_eq_sum_scaledEigenlineIdeal
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)}
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    {d : 𝓞 L} (hd : d ≠ 0)
    (hdL_le : L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι)
    (hR_ne : detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) ≠ ⊥)
    (hdL_det_ne : detIdeal (L_lie.map (d • LinearMap.id)) hdL_le ≠ ⊥)
    (q : FinPlace L) :
    multiplicity q.asIdeal (detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb)) +
        multiplicity q.asIdeal (detIdeal (L_lie.map (d • LinearMap.id)) hdL_le) =
      ∑ i : ι, multiplicity q.asIdeal (scaledEigenlineIdeal L_lie d i) := by
  let R : Submodule (𝓞 L) (ι → L) := embOrderLattice emb
  have hR : R ≤ stdBasisLattice L ι := embOrderLattice_le_stdBasisLattice emb
  let dL : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  obtain ⟨c, v, hc_not, hv_ne, hLR, hRL⟩ := hcyc q
  have hc_ne : c ≠ 0 := fun h ↦ hc_not (h ▸ zero_mem _)
  have hcL_ne : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
  have hdL_ne : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
  have hI_ne (i : ι) : scaledEigenlineIdeal L_lie d i ≠ ⊥ :=
    scaledEigenlineIdeal_ne_bot hinj hcyc hd hdL_le i
  choose a_i ha_mem ha_ne ha_mult using fun i : ι ↦ exists_mem_multiplicity_eq q (hI_ne i)
  -- For each `i : ι`, extract `r_i ∈ eigenProd emb i` with `(c : L) * (a_i i : L) = (d : L) * (r_i : L) * v i`.
  have h_ri (i : ι) : ∃ r_i : 𝓞 L, r_i ≠ 0 ∧ r_i ∈ eigenProd emb i ∧
      (c : L) * (a_i i : L) = (d : L) * ((r_i : L) * v i) ∧
      multiplicity q.asIdeal (Ideal.span {r_i}) = multiplicity q.asIdeal (eigenProd emb i) := by
    obtain ⟨x_a, hx_a, hdx_a⟩ := ha_mem i
    obtain ⟨w, hwR, hcw⟩ := hLR x_a hx_a
    have hx_val (j : ι) : (d : L) * x_a j = (Pi.single i (a_i i : L) : ι → L) j := by
      have h1 := congrFun hdx_a j
      simpa [Algebra.smul_def] using h1
    have hw_zero (j : ι) (hji : j ≠ i) : w j = 0 := by
      have hj := hcw j
      have hxj : x_a j = 0 := by
        apply mul_left_cancel₀ hdL_ne
        rw [hx_val j, Pi.single_eq_of_ne hji, mul_zero]
      rw [hxj, mul_zero] at hj
      exact (mul_eq_zero.1 hj.symm).resolve_right (hv_ne j)
    let r_i : 𝓞 L := ⟨w i, (mem_stdBasisLattice_iff w).1 (hR hwR) i⟩
    have hw_single : w = Pi.single i (r_i : L) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [r_i]
      · rw [Pi.single_eq_of_ne hj, hw_zero j hj]
    have hr_mem : r_i ∈ eigenProd emb i :=
      (single_mem_embOrderLattice_iff hinj i r_i).1 (hw_single ▸ hwR)
    have hcrv : (c : L) * (a_i i : L) = (d : L) * ((r_i : L) * v i) := by
      have hi := hcw i
      have hxi : (d : L) * x_a i = (a_i i : L) := by simpa using hx_val i
      change (c : L) * (a_i i : L) = (d : L) * (w i * v i)
      linear_combination -(c : L) * hxi + (d : L) * hi
    have haL_ne : (a_i i : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 (ha_ne i)
    have hr_ne : r_i ≠ 0 := fun h0 ↦ mul_ne_zero hcL_ne haL_ne (by rw [hcrv, h0]; simp)
    have hc2_le : Ideal.span {c ^ 2 * a_i i} * eigenProd emb i ≤
        Ideal.span {r_i} * scaledEigenlineIdeal L_lie d i := by
      rw [Ideal.mul_le]
      intro u hu b hb
      obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hu
      suffices hcb : (c ^ 2 * a_i i) * b ∈ Ideal.span {r_i} * scaledEigenlineIdeal L_lie d i by
        rw [mul_comm (c ^ 2 * a_i i) t, mul_assoc]; exact Ideal.mul_mem_left _ t hcb
      have hbR : (Pi.single i (b : L) : ι → L) ∈ R := (single_mem_embOrderLattice_iff hinj i b).2 hb
      have hmem_L := hRL _ hbR
      have hsingle_eq : (fun j : ι ↦ (c : L) * ((Pi.single i (b : L) : ι → L) j * v j)) =
          Pi.single i ((c : L) * ((b : L) * v i)) := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      rw [hsingle_eq] at hmem_L
      have hmem_dL : Pi.single i ((d : L) * ((c : L) * ((b : L) * v i))) ∈ dL := by
        refine ⟨Pi.single i ((c : L) * ((b : L) * v i)), hmem_L, ?_⟩
        ext j; by_cases hj : j = i
        · subst hj; simp [Algebra.smul_def]
        · simp [hj]
      have hint : (d : L) * ((c : L) * ((b : L) * v i)) ∈ integralClosure ℤ L := by
        simpa using (mem_stdBasisLattice_iff _).1 (hdL_le hmem_dL) i
      let z : 𝓞 L := ⟨(d : L) * ((c : L) * ((b : L) * v i)), hint⟩
      have hz_mem : z ∈ scaledEigenlineIdeal L_lie d i := hmem_dL
      have heq : (c ^ 2 * a_i i) * b = r_i * z := by
        apply RingOfIntegers.ext
        change (((c ^ 2 * a_i i) * b : 𝓞 L) : L) = (r_i : L) * ((d : L) * ((c : L) * ((b : L) * v i)))
        push_cast
        linear_combination (c : L) * (b : L) * hcrv
      rw [heq]
      exact Ideal.mul_mem_mul (Ideal.subset_span rfl) hz_mem
    have hfin_r := FiniteMultiplicity.of_prime_left q.prime (Ideal.span_singleton_eq_bot.not.2 hr_ne)
    have hfin_e := FiniteMultiplicity.of_prime_left q.prime (eigenProd_ne_bot hinj i)
    have hfin_rI := FiniteMultiplicity.of_prime_left q.prime
      (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 hr_ne) (hI_ne i))
    have hc2a_ne : Ideal.span {c ^ 2 * a_i i} ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.2 (mul_ne_zero (pow_ne_zero 2 hc_ne) (ha_ne i))
    have hfin_c2ae := FiniteMultiplicity.of_prime_left q.prime
      (mul_ne_zero hc2a_ne (eigenProd_ne_bot hinj i))
    have hle1 : multiplicity q.asIdeal (eigenProd emb i) ≤ multiplicity q.asIdeal (Ideal.span {r_i}) := by
      have hdvd : eigenProd emb i ∣ Ideal.span {r_i} :=
        Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hr_mem)
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfin_e.emultiplicity_eq_multiplicity, hfin_r.emultiplicity_eq_multiplicity] at hem
      exact Nat.cast_le.1 hem
    have hle2 : multiplicity q.asIdeal (Ideal.span {r_i}) ≤ multiplicity q.asIdeal (eigenProd emb i) := by
      have hdvd : Ideal.span {r_i} * scaledEigenlineIdeal L_lie d i ∣
          Ideal.span {c ^ 2 * a_i i} * eigenProd emb i := Ideal.dvd_iff_le.2 hc2_le
      have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) hdvd
      rw [hfin_rI.emultiplicity_eq_multiplicity, hfin_c2ae.emultiplicity_eq_multiplicity,
        multiplicity_mul q.prime hfin_rI, multiplicity_mul q.prime hfin_c2ae] at hem
      have hsp_split : Ideal.span {c ^ 2 * a_i i} = Ideal.span {c ^ 2} * Ideal.span {a_i i} :=
        (Ideal.span_singleton_mul_span_singleton _ _).symm
      have hnot_c2 : ¬q.asIdeal ∣ Ideal.span {c ^ 2} := by
        rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
        exact fun hmem ↦ hc_not (q.isPrime.mem_of_pow_mem 2 hmem)
      rw [hsp_split, multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime
          (mul_ne_zero (Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero 2 hc_ne))
            (Ideal.span_singleton_eq_bot.not.2 (ha_ne i)))),
        multiplicity_eq_zero_of_not_dvd hnot_c2, zero_add, ha_mult i] at hem
      have hnat := Nat.cast_le.1 hem
      omega
    exact ⟨r_i, hr_ne, hr_mem, hcrv, le_antisymm hle2 hle1⟩
  choose r_i hr_ne hr_mem hcrv hr_mult using h_ri
  let prod_r : 𝓞 L := ∏ i : ι, r_i i
  let prod_a : 𝓞 L := ∏ i : ι, a_i i
  have hprod_r_ne : prod_r ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hr_ne i
  have hprod_a_ne : prod_a ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ha_ne i
  have hinc1 : Ideal.span {prod_r} * detIdeal dL hdL_le ≤ Ideal.span {prod_a} * detIdeal R hR := by
    rw [Ideal.mul_le]
    intro u hu b hb
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hu
    suffices h1 : prod_r * b ∈ Ideal.span {prod_a} * detIdeal R hR by
      rw [mul_comm prod_r t, mul_assoc]; exact Ideal.mul_mem_left _ t h1
    rw [detIdeal] at hb
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun s x _ hx ↦ by
        change prod_r * (s * x) ∈ _; rw [mul_left_comm]; exact Ideal.mul_mem_left _ s hx) hb
    rintro _ ⟨u, rfl⟩
    choose x hx_mem hux using fun k : ι ↦ (u k).2
    choose w hw_mem hxw using fun k : ι ↦ hLR (x k) (hx_mem k)
    let Au : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(u k).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (u k).2) j⟩
    let Aw : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨w k j, (mem_stdBasisLattice_iff _).1 (hR (hw_mem k)) j⟩
    have hmat : Au * Matrix.diagonal r_i = Aw * Matrix.diagonal a_i := by
      funext k j
      apply RingOfIntegers.ext
      change algebraMap (𝓞 L) L ((Au * Matrix.diagonal r_i) k j) =
        algebraMap (𝓞 L) L ((Aw * Matrix.diagonal a_i) k j)
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul, map_mul]
      change (u k).1 j * (r_i j : L) = w k j * (a_i j : L)
      rw [← hux k]
      change ((d : L) * x k j) * (r_i j : L) = w k j * (a_i j : L)
      apply mul_left_cancel₀ hcL_ne
      have h1 := hxw k j
      have h2 := hcrv j
      linear_combination (d : L) * (r_i j : L) * h1 - w k j * h2
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet
    change prod_r * Au.det ∈ Ideal.span {prod_a} * detIdeal R hR
    rw [mul_comm prod_r Au.det, hdet, mul_comm Aw.det prod_a]
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Submodule.subset_span ⟨fun k ↦ ⟨w k, hw_mem k⟩, rfl⟩)
  have hinc2 : Ideal.span {c ^ (2 * Fintype.card ι) * prod_a} * detIdeal R hR ≤
      Ideal.span {prod_r} * detIdeal dL hdL_le := by
    rw [Ideal.mul_le]
    intro u hu b hb
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.1 hu
    suffices h1 : (c ^ (2 * Fintype.card ι) * prod_a) * b ∈
        Ideal.span {prod_r} * detIdeal dL hdL_le by
      rw [mul_comm (c ^ (2 * Fintype.card ι) * prod_a) t, mul_assoc]
      exact Ideal.mul_mem_left _ t h1
    rw [detIdeal] at hb
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ h₁ h₂ ↦ by rw [mul_add]; exact Ideal.add_mem _ h₁ h₂)
      (fun s x _ hx ↦ by
        change (c ^ (2 * Fintype.card ι) * prod_a) * (s * x) ∈ _
        rw [mul_left_comm]; exact Ideal.mul_mem_left _ s hx) hb
    rintro _ ⟨w, rfl⟩
    let x (k : ι) : ι → L := fun j ↦ (c : L) * ((w k).1 j * v j)
    have hx_mem (k : ι) : x k ∈ L_lie := hRL (w k).1 (w k).2
    let u : ι → dL := fun k ↦ ⟨d • x k, ⟨x k, hx_mem k, rfl⟩⟩
    let Au : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(u k).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (u k).2) j⟩
    let Aw : Matrix ι ι (𝓞 L) :=
      Matrix.of fun k j ↦ ⟨(w k).1 j, (mem_stdBasisLattice_iff _).1 (hR (w k).2) j⟩
    have hmat : Au * Matrix.diagonal r_i = (c ^ 2) • (Aw * Matrix.diagonal a_i) := by
      funext k j
      apply RingOfIntegers.ext
      change algebraMap (𝓞 L) L ((Au * Matrix.diagonal r_i) k j) =
        algebraMap (𝓞 L) L (c ^ 2 * (Aw * Matrix.diagonal a_i) k j)
      rw [Matrix.mul_diagonal, Matrix.mul_diagonal, map_mul, map_mul, map_mul, map_pow]
      change ((d : L) * ((c : L) * ((w k).1 j * v j))) * (r_i j : L) =
        (c : L) ^ 2 * ((w k).1 j * (a_i j : L))
      have h2 := hcrv j
      linear_combination -(c : L) * (w k).1 j * h2
    have hdet := congrArg Matrix.det hmat
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      ← pow_mul] at hdet
    change (c ^ (2 * Fintype.card ι) * prod_a) * Aw.det ∈ Ideal.span {prod_r} * detIdeal dL hdL_le
    have hdet' : (c ^ (2 * Fintype.card ι) * prod_a) * Aw.det = prod_r * Au.det := by
      calc (c ^ (2 * Fintype.card ι) * prod_a) * Aw.det
          = c ^ (2 * Fintype.card ι) * (Aw.det * prod_a) := by ring
        _ = Au.det * prod_r := hdet.symm
        _ = prod_r * Au.det := mul_comm _ _
    rw [hdet']
    exact Ideal.mul_mem_mul (Ideal.subset_span rfl) (Submodule.subset_span ⟨u, rfl⟩)
  have hsp_finset (f : ι → 𝓞 L) (s : Finset ι) :
      Ideal.span {∏ i ∈ s, f i} = ∏ i ∈ s, Ideal.span {f i} := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, Ideal.span_singleton_mul_span_singleton]
  have hmult_finset {α : Type} (s : Finset α) (f : α → Ideal (𝓞 L)) (hf : ∀ a ∈ s, f a ≠ ⊥) :
      multiplicity q.asIdeal (∏ a ∈ s, f a) = ∑ a ∈ s, multiplicity q.asIdeal (f a) := by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty]
      exact multiplicity_eq_zero_of_not_dvd (fun hdvd ↦
        q.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd (by rwa [Ideal.one_eq_top] at hdvd))))
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hfa : f a ≠ ⊥ := hf a (Finset.mem_insert_self a s)
      have hfs : ∏ b ∈ s, f b ≠ ⊥ := by
        rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
        rintro ⟨b, hb, h0⟩
        exact hf b (Finset.mem_insert_of_mem hb) h0
      rw [multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hfa hfs)),
        ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]
  have hmult_prod_r : multiplicity q.asIdeal (Ideal.span {prod_r}) =
      2 * multiplicity q.asIdeal (detIdeal R hR) := by
    rw [show prod_r = ∏ i ∈ Finset.univ, r_i i from rfl, hsp_finset r_i Finset.univ,
      hmult_finset Finset.univ (fun i : ι ↦ Ideal.span {r_i i})
        (fun i _ ↦ Ideal.span_singleton_eq_bot.not.2 (hr_ne i)),
      Finset.sum_congr rfl fun i _ ↦ hr_mult i,
      ← hmult_finset Finset.univ (eigenProd emb) (fun i _ ↦ eigenProd_ne_bot hinj i)]
    have hsq_eq : (detIdeal R hR) ^ 2 = ∏ i : ι, eigenProd emb i :=
      detIdeal_sq_embOrderLattice_eq_prod_diffIdeal hinj
    rw [← hsq_eq, sq, multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hR_ne hR_ne)),
      two_mul]
  have hmult_prod_a : multiplicity q.asIdeal (Ideal.span {prod_a}) =
      ∑ i : ι, multiplicity q.asIdeal (scaledEigenlineIdeal L_lie d i) := by
    rw [show prod_a = ∏ i ∈ Finset.univ, a_i i from rfl, hsp_finset a_i Finset.univ,
      hmult_finset Finset.univ (fun i : ι ↦ Ideal.span {a_i i})
        (fun i _ ↦ Ideal.span_singleton_eq_bot.not.2 (ha_ne i))]
    exact Finset.sum_congr rfl fun i _ ↦ ha_mult i
  have hprod_a_sp_ne : Ideal.span {prod_a} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hprod_a_ne
  have hprod_r_sp_ne : Ideal.span {prod_r} ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hprod_r_ne
  have hc_pow_ne : Ideal.span {c ^ (2 * Fintype.card ι)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.2 (pow_ne_zero _ hc_ne)
  have hnot_c : ¬q.asIdeal ∣ Ideal.span {c ^ (2 * Fintype.card ι)} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact fun hmem ↦ hc_not (q.isPrime.mem_of_pow_mem _ hmem)
  have hle1 : multiplicity q.asIdeal (Ideal.span {prod_a}) + multiplicity q.asIdeal (detIdeal R hR) ≤
      multiplicity q.asIdeal (Ideal.span {prod_r}) + multiplicity q.asIdeal (detIdeal dL hdL_le) := by
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_a_sp_ne hR_ne)
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_r_sp_ne hdL_det_ne)
    have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) (Ideal.dvd_iff_le.2 hinc1)
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
      multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2] at hem
    exact Nat.cast_le.1 hem
  have hle2 : multiplicity q.asIdeal (Ideal.span {prod_r}) + multiplicity q.asIdeal (detIdeal dL hdL_le) ≤
      multiplicity q.asIdeal (Ideal.span {prod_a}) + multiplicity q.asIdeal (detIdeal R hR) := by
    have hsp_split : Ideal.span {c ^ (2 * Fintype.card ι) * prod_a} =
        Ideal.span {c ^ (2 * Fintype.card ι)} * Ideal.span {prod_a} :=
      (Ideal.span_singleton_mul_span_singleton _ _).symm
    rw [hsp_split, mul_assoc] at hinc2
    have hfin1 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_r_sp_ne hdL_det_ne)
    have hfin2 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hc_pow_ne (mul_ne_zero hprod_a_sp_ne hR_ne))
    have hfin3 := FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero hprod_a_sp_ne hR_ne)
    have hem := emultiplicity_le_emultiplicity_of_dvd_right (a := q.asIdeal) (Ideal.dvd_iff_le.2 hinc2)
    rw [hfin1.emultiplicity_eq_multiplicity, hfin2.emultiplicity_eq_multiplicity,
      multiplicity_mul q.prime hfin1, multiplicity_mul q.prime hfin2,
      multiplicity_eq_zero_of_not_dvd hnot_c, zero_add, multiplicity_mul q.prime hfin3] at hem
    exact Nat.cast_le.1 hem
  rw [hmult_prod_r, hmult_prod_a] at hle1 hle2
  change multiplicity q.asIdeal (detIdeal R hR) + multiplicity q.asIdeal (detIdeal dL hdL_le) =
    ∑ i : ι, multiplicity q.asIdeal (scaledEigenlineIdeal L_lie d i)
  omega

/-- **EXACT GLOBAL DETERMINANT-IDEAL PRODUCT FORMULA FOR ANY LOCALLY CYCLIC CM LATTICE
(ZERO `HasExactIntegralEigenlines`, ZERO `stdBasisLattice L ι ≤ L_lie`, ALL PRIMES INCL. `p = 2`):**
for EVERY injective `emb : ι → (E →+* L)`, EVERY `LocallyCyclicOver (embOrderLattice emb) L_lie`,
and EVERY nonzero denominator-clearing `d : 𝓞 L` (`d • L_lie ≤ 𝓞_L^ι`):
```
detIdeal (embOrderLattice emb) hR * detIdeal (d • L_lie) hdL_le = ∏ i : ι, scaledEigenlineIdeal L_lie d i.
```
-/
theorem detIdeal_mul_detIdeal_clearDenom_eq_prod_scaledEigenlineIdeal
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)}
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    {d : 𝓞 L} (hd : d ≠ 0)
    (hdL_le : L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι) :
    detIdeal (embOrderLattice emb) (embOrderLattice_le_stdBasisLattice emb) *
        detIdeal (L_lie.map (d • LinearMap.id)) hdL_le =
      ∏ i : ι, scaledEigenlineIdeal L_lie d i := by
  let R : Submodule (𝓞 L) (ι → L) := embOrderLattice emb
  have hR : R ≤ stdBasisLattice L ι := embOrderLattice_le_stdBasisLattice emb
  let dL : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hR_ne : detIdeal R hR ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  have hI_ne (i : ι) : scaledEigenlineIdeal L_lie d i ≠ ⊥ :=
    scaledEigenlineIdeal_ne_bot hinj hcyc hd hdL_le i
  have hdL_det_ne : detIdeal dL hdL_le ≠ ⊥ := by
    intro hbot
    have hex (i : ι) : ∃ a ∈ scaledEigenlineIdeal L_lie d i, a ≠ 0 := by
      by_contra hall; push Not at hall
      exact hI_ne i (eq_bot_iff.2 fun x hx ↦ Ideal.mem_bot.2 (hall x hx))
    choose a ha_mem ha_ne using hex
    let v : ι → dL := fun r ↦ ⟨Pi.single r (a r : L), ha_mem r⟩
    let A_diag : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (v r).2) j⟩
    have hmem : A_diag.det ∈ detIdeal dL hdL_le := Submodule.subset_span ⟨v, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have hmat : A_diag = Matrix.diagonal a := by
      funext r j
      apply RingOfIntegers.ext
      by_cases h : r = j
      · subst h
        change (Pi.single r (a r : L) : ι → L) r = algebraMap (𝓞 L) L (Matrix.diagonal a r r)
        rw [Pi.single_eq_same, Matrix.diagonal_apply_eq]
      · rw [Matrix.diagonal_apply_ne _ h]
        change (Pi.single r (a r : L) : ι → L) j = algebraMap (𝓞 L) L 0
        rw [Pi.single_eq_of_ne (Ne.symm h), map_zero]
    rw [hmat, Matrix.det_diagonal] at hmem
    exact Finset.prod_ne_zero_iff.2 (fun i _ ↦ ha_ne i) hmem
  have hRHS_ne : ∏ i : ι, scaledEigenlineIdeal L_lie d i ≠ ⊥ := by
    rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
    rintro ⟨i, -, h0⟩
    exact hI_ne i h0
  have hLHS_ne : detIdeal R hR * detIdeal dL hdL_le ≠ ⊥ := mul_ne_zero hR_ne hdL_det_ne
  have hfac_eq :
      UniqueFactorizationMonoid.normalizedFactors (detIdeal R hR * detIdeal dL hdL_le) =
        UniqueFactorizationMonoid.normalizedFactors (∏ i : ι, scaledEigenlineIdeal L_lie d i) := by
    ext P
    by_cases hP : P.IsPrime ∧ P ≠ ⊥
    · let q : FinPlace L := ⟨P, hP.1, hP.2⟩
      have hcnt (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = multiplicity q.asIdeal J := by
        have hfin := FiniteMultiplicity.of_prime_left q.prime hJ
        have hem := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors q.prime.irreducible hJ
        rw [hfin.emultiplicity_eq_multiplicity, normalize_eq] at hem
        exact (Nat.cast_injective hem).symm
      have hmult_prod : ∀ (s : Finset ι),
          multiplicity q.asIdeal (∏ i ∈ s, scaledEigenlineIdeal L_lie d i) =
            ∑ i ∈ s, multiplicity q.asIdeal (scaledEigenlineIdeal L_lie d i) := by
        intro s
        induction s using Finset.induction with
        | empty =>
          rw [Finset.prod_empty, Finset.sum_empty]
          exact multiplicity_eq_zero_of_not_dvd (fun hdvd ↦
            q.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd (by rwa [Ideal.one_eq_top] at hdvd))))
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have hfs : ∏ b ∈ s, scaledEigenlineIdeal L_lie d b ≠ ⊥ := by
            rw [Ne, ← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff]
            rintro ⟨b, -, h0⟩; exact hI_ne b h0
          rw [multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime (mul_ne_zero (hI_ne a) hfs)), ih]
      rw [hcnt _ hLHS_ne, hcnt _ hRHS_ne,
        multiplicity_mul q.prime (FiniteMultiplicity.of_prime_left q.prime hLHS_ne),
        hmult_prod Finset.univ]
      exact multiplicity_detIdeal_add_eq_sum_scaledEigenlineIdeal hinj hcyc hd hdL_le hR_ne hdL_det_ne q
    · have hzero (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
          Multiset.count P (UniqueFactorizationMonoid.normalizedFactors J) = 0 := by
        refine Multiset.count_eq_zero.2 fun hmem ↦ hP ?_
        have h1 := (Ideal.mem_normalizedFactors_iff hJ).1 hmem
        exact ⟨h1.1, fun h0 ↦ hJ (le_bot_iff.1 (h0 ▸ h1.2))⟩
      rw [hzero _ hLHS_ne, hzero _ hRHS_ne]
  rw [← Ideal.prod_normalizedFactors_eq_self hLHS_ne, ← Ideal.prod_normalizedFactors_eq_self hRHS_ne,
    hfac_eq]

lemma eigenlineFractionalIdeal_mul_spanSingleton_eq_scaled
    {L : Type} [Field L] [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (L_lie : Submodule (𝓞 L) (ι → L)) (hfg : L_lie.FG)
    {d : 𝓞 L} (hd : d ≠ 0) (hdL_le : L_lie.map (d • LinearMap.id) ≤ stdBasisLattice L ι)
    (i : ι) :
    eigenlineFractionalIdeal L_lie hfg i * FractionalIdeal.spanSingleton (𝓞 L)⁰ (d : L) =
      (scaledEigenlineIdeal L_lie d i : FractionalIdeal (𝓞 L)⁰ L) := by
  have hdL : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
  apply le_antisymm
  · rw [FractionalIdeal.mul_le]
    intro x hx y hy
    rw [FractionalIdeal.mem_spanSingleton] at hy
    obtain ⟨r, rfl⟩ := hy
    have hrx : r • x ∈ eigenlineFractionalIdeal L_lie hfg i :=
      (eigenlineFractionalIdeal L_lie hfg i).coeToSubmodule.smul_mem r hx
    have hdx : Pi.single i ((d : L) * (r • x)) ∈ L_lie.map (d • LinearMap.id) := by
      refine ⟨Pi.single i (r • x), hrx, ?_⟩
      ext j; by_cases hj : j = i
      · subst hj; simp [Algebra.smul_def]
      · simp [hj]
    have hint : (d : L) * (r • x) ∈ integralClosure ℤ L := by
      simpa using (mem_stdBasisLattice_iff _).1 (hdL_le hdx) i
    let a : 𝓞 L := ⟨(d : L) * (r • x), hint⟩
    refine (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).2 ⟨a, hdx, ?_⟩
    change (d : L) * (r • x) = x * (r • (d : L))
    rw [Algebra.smul_def, Algebra.smul_def]; ring
  · intro y hy
    obtain ⟨a, ha_mem, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).1 hy
    obtain ⟨x_a, hx_a, hdx_a⟩ := ha_mem
    have hx_single : x_a = Pi.single i ((a : L) / (d : L)) := by
      ext j
      apply mul_left_cancel₀ hdL
      have hj := congrFun hdx_a j
      change (d : L) * x_a j = (Pi.single i (a : L) : ι → L) j at hj
      by_cases hji : j = i
      · subst hji
        simpa [mul_div_cancel₀ _ hdL] using hj
      · simpa [Pi.single_eq_of_ne hji] using hj
    have hmem_eig : (a : L) / (d : L) ∈ eigenlineFractionalIdeal L_lie hfg i := by
      rw [mem_eigenlineFractionalIdeal_iff, ← hx_single]
      exact hx_a
    have hprod : ((a : L) / (d : L)) * (d : L) = (a : L) := div_mul_cancel₀ _ hdL
    change (a : L) ∈ _
    rw [← hprod]
    exact FractionalIdeal.mul_mem_mul hmem_eig (FractionalIdeal.mem_spanSingleton_self (𝓞 L)⁰ (d : L))

lemma eigenlineFractionalIdeal_ne_zero
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) (i : ι) :
    eigenlineFractionalIdeal L_lie hfg i ≠ 0 := by
  obtain ⟨d, hd, hdL_le⟩ := exists_clear_denom_of_fg hfg
  intro h0
  have hmul := eigenlineFractionalIdeal_mul_spanSingleton_eq_scaled L_lie hfg hd hdL_le i
  rw [h0, zero_mul] at hmul
  exact scaledEigenlineIdeal_ne_bot hinj hcyc hd hdL_le i
    (FractionalIdeal.coeIdeal_eq_zero.1 hmul.symm)

/-- For any finitely generated `L_lie` locally cyclic over `embOrderLattice emb` (with ZERO
`stdBasisLattice L ι ≤ L_lie` hypothesis), there exists a nonzero scalar `c : 𝓞 L` such that
`(stdBasisLattice L ι).map (c • LinearMap.id) ≤ L_lie`. -/
lemma exists_clear_stdBasis_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) :
    ∃ c : 𝓞 L, c ≠ 0 ∧ (stdBasisLattice L ι).map (c • LinearMap.id) ≤ L_lie := by
  obtain ⟨d, hd, hdL_le⟩ := exists_clear_denom_of_fg hfg
  have hex (i : ι) : ∃ a : 𝓞 L, a ≠ 0 ∧ a ∈ scaledEigenlineIdeal L_lie d i := by
    by_contra hall
    push Not at hall
    exact scaledEigenlineIdeal_ne_bot hinj hcyc hd hdL_le i
      (eq_bot_iff.2 fun x hx ↦ Ideal.mem_bot.2 (by_contra fun hne ↦ hall x hne hx))
  choose a ha_ne ha_mem using hex
  let c : 𝓞 L := ∏ i : ι, a i
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ ha_ne i
  refine ⟨c, hc_ne, ?_⟩
  rw [stdBasisLattice, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  obtain ⟨v, hv_mem, hdv⟩ := ha_mem i
  have hai_mem : Pi.single i (algebraMap (𝓞 L) L (a i)) ∈ L_lie := by
    have hdv' : d • v = Pi.single i (algebraMap (𝓞 L) L (a i)) := hdv
    rw [← hdv']
    exact Submodule.smul_mem _ d hv_mem
  have hc_eq : c = (∏ j ∈ Finset.univ.erase i, a j) * a i := by
    simpa [c, mul_comm] using (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
  have hsingle : c • (Pi.single i (1 : L) : ι → L) =
      (∏ j ∈ Finset.univ.erase i, a j) • Pi.single i (algebraMap (𝓞 L) L (a i)) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one, hc_eq, map_mul]
    · simp [Pi.single_eq_of_ne hj]
  change c • (Pi.single i (1 : L) : ι → L) ∈ L_lie
  rw [hsingle]
  exact Submodule.smul_mem _ _ hai_mem

/-- **`HasExactIntegralEigenlines`-FREE & `stdBasisLattice`-FREE SCALED INDEX-DEFECT IDENTITY
FOR ANY LOCALLY CYCLIC CM LATTICE:**
for ANY nonzero `c : 𝓞 L` with `c • stdBasisLattice L ι ≤ L_lie`:
`[L_lie : c • 𝓞_L^ι] * ∏ i, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) = (Ideal.span {c}).absNorm ^ |ι| * [𝓞_L^ι : embOrderLattice emb]`! -/
theorem relIndex_scale_stdBasis_mul_prod_absNorm_eigenlineFractionalIdeal_eq
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    {c : 𝓞 L} (hc : c ≠ 0)
    (hc_le : (stdBasisLattice L ι).map (c • LinearMap.id) ≤ L_lie) :
    (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℚ) *
        (∏ i : ι, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i)) =
      ((Ideal.span {c}).absNorm : ℚ) ^ Fintype.card ι *
        ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ) := by
  let R : Submodule (𝓞 L) (ι → L) := embOrderLattice emb
  have hR : R ≤ stdBasisLattice L ι := embOrderLattice_le_stdBasisLattice emb
  have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  let : New.PadicPlace 2 := ⟨New.complexToCp (New.exists_ringEquiv_extend
    New.mk_complex_eq_mk_padicAlgCl (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl 2))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl 2)).injective).choose⟩
  have hR_ne : detIdeal R hR ≠ ⊥ :=
    (idealDist_detIdeal_embOrderLattice_sq_eq hinj 2 (IsAlgClosed.lift : L →ₐ[ℚ] ℂ)).1
  obtain ⟨d, hd, hdL_le⟩ := exists_clear_denom_of_fg hfg
  have hdL : (d : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hd
  let dL : Submodule (𝓞 L) (ι → L) := L_lie.map (d • LinearMap.id)
  have hdL_det_ne : detIdeal dL hdL_le ≠ ⊥ := by
    intro hbot
    let v : ι → dL := fun r ↦
      ⟨d • (c • (Pi.single r (1 : L) : ι → L)),
        ⟨c • (Pi.single r (1 : L) : ι → L),
          hc_le ⟨(Pi.single r (1 : L) : ι → L), Submodule.subset_span ⟨r, rfl⟩, rfl⟩, rfl⟩⟩
    let A_diag : Matrix ι ι (𝓞 L) :=
      Matrix.of fun r j ↦ ⟨(v r).1 j, (mem_stdBasisLattice_iff _).1 (hdL_le (v r).2) j⟩
    have hmem : A_diag.det ∈ detIdeal dL hdL_le := Submodule.subset_span ⟨v, rfl⟩
    rw [hbot, Ideal.mem_bot] at hmem
    have hmat : A_diag = Matrix.diagonal (fun _ : ι ↦ d * c) := by
      funext r j
      apply RingOfIntegers.ext
      by_cases h : r = j
      · subst h
        change (algebraMap (𝓞 L) L) d * ((algebraMap (𝓞 L) L) c * (Pi.single r (1 : L) : ι → L) r) =
          (algebraMap (𝓞 L) L) (Matrix.diagonal (fun _ : ι ↦ d * c) r r)
        rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq, map_mul]
      · rw [Matrix.diagonal_apply_ne _ h]
        change (algebraMap (𝓞 L) L) d * ((algebraMap (𝓞 L) L) c * (Pi.single r (1 : L) : ι → L) j) =
          (algebraMap (𝓞 L) L) 0
        rw [Pi.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero, map_zero]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ] at hmem
    exact pow_ne_zero _ (mul_ne_zero hd hc) hmem
  have hideal := detIdeal_mul_detIdeal_clearDenom_eq_prod_scaledEigenlineIdeal hinj hcyc hd hdL_le
  have habs_nat := congrArg Ideal.absNorm hideal
  rw [map_mul, map_prod, absNorm_detIdeal_eq_relIndex hR hR_ne,
    absNorm_detIdeal_eq_relIndex hdL_le hdL_det_ne] at habs_nat
  have habs_q : ((R.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) *
      ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) =
      ∏ i : ι, ((scaledEigenlineIdeal L_lie d i).absNorm : ℚ) := by
    exact_mod_cast habs_nat
  have hscaled_norm (i : ι) :
      ((scaledEigenlineIdeal L_lie d i).absNorm : ℚ) =
        FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) *
          ((Ideal.span {d}).absNorm : ℚ) := by
    have hmul := eigenlineFractionalIdeal_mul_spanSingleton_eq_scaled L_lie hfg hd hdL_le i
    have hsp : FractionalIdeal.spanSingleton (𝓞 L)⁰ (d : L) =
        ((Ideal.span {d} : Ideal (𝓞 L)) : FractionalIdeal (𝓞 L)⁰ L) := by
      rw [FractionalIdeal.coeIdeal_span_singleton]
    rw [hsp] at hmul
    have hn := congrArg FractionalIdeal.absNorm hmul
    rw [map_mul, FractionalIdeal.coeIdeal_absNorm, FractionalIdeal.coeIdeal_absNorm] at hn
    exact hn.symm
  simp_rw [hscaled_norm] at habs_q
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at habs_q
  let cStd : Submodule (𝓞 L) (ι → L) := (stdBasisLattice L ι).map (c • LinearMap.id)
  let dcStd : Submodule (𝓞 L) (ι → L) := cStd.map (d • LinearMap.id)
  have hdcStd_eq : dcStd = Submodule.span (𝓞 L)
      (Set.range fun r : ι ↦ fun j : ι ↦ ((Matrix.diagonal (fun _ : ι ↦ d * c) r j : 𝓞 L) : L)) := by
    rw [show dcStd = ((stdBasisLattice L ι).map (c • LinearMap.id)).map (d • LinearMap.id) from rfl,
      stdBasisLattice, Submodule.map_span, Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, rfl⟩
      refine ⟨r, funext fun j ↦ ?_⟩
      change algebraMap (𝓞 L) L (Matrix.diagonal (fun _ : ι ↦ d * c) r j) =
        (d : L) * ((c : L) * (Pi.single r (1 : L) : ι → L) j)
      by_cases h : r = j
      · subst h; rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq, map_mul]
      · rw [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero, map_zero]
    · rintro ⟨r, rfl⟩
      refine ⟨c • Pi.single r 1, ⟨Pi.single r 1, ⟨r, rfl⟩, rfl⟩, funext fun j ↦ ?_⟩
      change (d : L) * ((c : L) * (Pi.single r (1 : L) : ι → L) j) =
        algebraMap (𝓞 L) L (Matrix.diagonal (fun _ : ι ↦ d * c) r j)
      by_cases h : r = j
      · subst h; rw [Pi.single_eq_same, mul_one, Matrix.diagonal_apply_eq, map_mul]
      · rw [Matrix.diagonal_apply_ne _ h, Pi.single_eq_of_ne (Ne.symm h), mul_zero, mul_zero, map_zero]
  have hdcStd_idx : dcStd.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup =
      (Ideal.span {d}).absNorm ^ Fintype.card ι * (Ideal.span {c}).absNorm ^ Fintype.card ι := by
    have hdiag_ne : (Matrix.diagonal (fun _ : ι ↦ d * c)).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
      exact pow_ne_zero _ (mul_ne_zero hd hc)
    rw [hdcStd_eq, relIndex_span_matrix_rows_eq_absNorm_det _ hdiag_ne,
      Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      ← Ideal.span_singleton_pow, map_pow, ← Ideal.span_singleton_mul_span_singleton,
      map_mul, mul_pow]
  have hmul_idx := AddSubgroup.relIndex_mul_relIndex dcStd.toAddSubgroup dL.toAddSubgroup
    (stdBasisLattice L ι).toAddSubgroup (Submodule.map_mono hc_le) hdL_le
  let f_scale : (ι → L) →+ (ι → L) :=
    { toFun := fun u i ↦ (d : L) * u i
      map_zero' := by funext i; simp
      map_add' := fun u v ↦ by funext i; simp [mul_add] }
  have hscale_inj : Function.Injective f_scale := fun u v h ↦ by
    funext i; exact mul_left_cancel₀ hdL (congrFun h i)
  have hmap_add (M : Submodule (𝓞 L) (ι → L)) :
      (M.map (d • LinearMap.id)).toAddSubgroup = M.toAddSubgroup.map f_scale := by
    ext x; exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h⟩, fun ⟨u, hu, h⟩ ↦ ⟨u, hu, h⟩⟩
  have hrel_scale : dcStd.toAddSubgroup.relIndex dL.toAddSubgroup =
      cStd.toAddSubgroup.relIndex L_lie.toAddSubgroup := by
    rw [hmap_add cStd, hmap_add L_lie]
    exact AddSubgroup.relIndex_map_map_of_injective _ _ hscale_inj
  rw [hdcStd_idx, hrel_scale] at hmul_idx
  have hmul_q : (cStd.toAddSubgroup.relIndex L_lie.toAddSubgroup : ℚ) *
      ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) =
      ((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι *
        ((Ideal.span {c}).absNorm : ℚ) ^ Fintype.card ι := by
    exact_mod_cast hmul_idx
  have hdL_idx_ne : ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) ≠ 0 := by
    rw [← absNorm_detIdeal_eq_relIndex hdL_le hdL_det_ne]
    exact Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 hdL_det_ne)
  have hd_norm_ne : ((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hd)))
  apply mul_right_cancel₀ hdL_idx_ne
  apply mul_right_cancel₀ hd_norm_ne
  calc (cStd.toAddSubgroup.relIndex L_lie.toAddSubgroup : ℚ) *
          (∏ i : ι, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i)) *
          ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) *
          ((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι
      = ((cStd.toAddSubgroup.relIndex L_lie.toAddSubgroup : ℚ) *
          ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ))) *
        ((∏ i : ι, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i)) *
          ((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι) := by ring
    _ = (((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι *
          ((Ideal.span {c}).absNorm : ℚ) ^ Fintype.card ι) *
        (((R.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) *
          ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ))) := by
        rw [hmul_q, ← habs_q]
    _ = ((Ideal.span {c}).absNorm : ℚ) ^ Fintype.card ι *
          ((R.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) *
          ((dL.toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ)) *
          ((Ideal.span {d}).absNorm : ℚ) ^ Fintype.card ι := by ring

/-- **`HasExactIntegralEigenlines`-FREE INDEX-DEFECT IDENTITY FOR ANY LOCALLY CYCLIC CM LATTICE
CONTAINING `stdBasisLattice L ι`:**
`[L_lie : 𝓞_L^ι] * ∏ i, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) = [𝓞_L^ι : embOrderLattice emb]`! -/
theorem relIndex_mul_prod_absNorm_eigenlineFractionalIdeal_eq_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)}
    (hstd : stdBasisLattice L ι ≤ L_lie) (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) :
    ((stdBasisLattice L ι).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℚ) *
        (∏ i : ι, FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i)) =
      ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℚ) := by
  have h1 : (stdBasisLattice L ι).map ((1 : 𝓞 L) • LinearMap.id) = stdBasisLattice L ι := by
    rw [one_smul, Submodule.map_id]
  have h := relIndex_scale_stdBasis_mul_prod_absNorm_eigenlineFractionalIdeal_eq hinj hfg hcyc
    (one_ne_zero (α := 𝓞 L)) (h1.symm ▸ hstd)
  rw [h1, Ideal.span_singleton_one, Ideal.absNorm_top, Nat.cast_one, one_pow, one_mul] at h
  exact h

/-- **`HasExactIntegralEigenlines`-FREE GENERAL-`k` `h_idx` FORMULA FOR ANY LOCALLY CYCLIC CM
LIE LATTICE CONTAINING `stdBasisLattice L (P.Φ s)`:**
```
2 * Real.log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ]
  = ERH.MarkedCotangent.stageDiscrCorrection P s
    - (2 / [L : ℚ]) * ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ).
```
-/
theorem h_idx_eq_stageDiscrCorrection_sub_sum_log_eigenlineFractionalIdeal_of_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {L_lie : Submodule (𝓞 L) (P.Φ s → L)}
    (hstd : stdBasisLattice L (P.Φ s) ≤ L_lie) (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) :
    2 * Real.log ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ L : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) := by
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hrel_q := relIndex_mul_prod_absNorm_eigenlineFractionalIdeal_eq_of_locallyCyclic hinj hstd hfg hcyc
  have hrel_r : ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) *
      (∏ τ : P.Φ s, (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ)) =
      ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L (P.Φ s)).toAddSubgroup : ℝ) := by
    have h1 := congrArg (fun x : ℚ ↦ (x : ℝ)) hrel_q
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_natCast] using h1
  have hR_pos : (0 : ℝ) <
      ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L (P.Φ s)).toAddSubgroup : ℝ) := by
    have hsq := relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj
    have hne : ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L (P.Φ s)).toAddSubgroup) ^ 2 ≠ 0 := by
      rw [hsq]
      refine Ideal.absNorm_eq_zero_iff.not.2 fun h0 ↦ ?_
      rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff] at h0
      obtain ⟨τ₁, -, h0⟩ := h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨τ₂, hτ₂, hdiff0⟩ := h0
      exact eigenProd_ne_bot hinj τ₁ (by
        rw [eigenProd, ← Ideal.zero_eq_bot]
        exact Finset.prod_eq_zero hτ₂ hdiff0)
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ hne (by rw [h0, zero_pow two_ne_zero]))
  have heig_pos (τ : P.Φ s) :
      (0 : ℝ) < (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) := by
    have hne := eigenlineFractionalIdeal_ne_zero hinj hfg hcyc τ
    have hq_pos : (0 : ℚ) < FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) :=
      lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm fun h ↦ hne (FractionalIdeal.absNorm_eq_zero_iff.1 h))
    exact Rat.cast_pos.2 hq_pos
  have hprod_pos : (0 : ℝ) <
      ∏ τ : P.Φ s, (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) :=
    Finset.prod_pos fun τ _ ↦ heig_pos τ
  have hidx_pos : (0 : ℝ) <
      ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) := by
    have hne : ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hrel_r; linarith
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  have hlog := congrArg Real.log hrel_r
  rw [Real.log_mul hidx_pos.ne' hprod_pos.ne', Real.log_prod fun τ _ ↦ (heig_pos τ).ne'] at hlog
  have hstage := ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb
    ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L (P.Φ s)).toAddSubgroup)
    (relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj)
  have hR_log : 2 * Real.log ((embOrderLattice emb).toAddSubgroup.relIndex
      (stdBasisLattice L (P.Φ s)).toAddSubgroup : ℝ) / (Module.finrank ℚ L : ℝ) =
      ERH.MarkedCotangent.stageDiscrCorrection P s := hstage
  rw [← hR_log, ← hlog]
  ring

/-- **SHARP LOWER BOUND & EXACT `↔` CHARACTERIZATION OF `HasExactIntegralEigenlines` FROM `h_idx`:**
for any finitely generated `L_lie` containing `stdBasisLattice L (P.Φ s)` and locally cyclic over
`embOrderLattice emb`:
1. `ERH.MarkedCotangent.stageDiscrCorrection P s ≤ 2 * Real.log [L_lie : 𝓞_L^{P.Φ s}] / [L : ℚ]`, AND
2. equality holds **if and only if** `HasExactIntegralEigenlines L_lie`! -/
theorem h_idx_ge_stageDiscrCorrection_and_eq_iff_hasExactIntegralEigenlines_of_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {L_lie : Submodule (𝓞 L) (P.Φ s → L)}
    (hstd : stdBasisLattice L (P.Φ s) ≤ L_lie) (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) :
    (ERH.MarkedCotangent.stageDiscrCorrection P s ≤
      2 * Real.log ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) /
        (Module.finrank ℚ L : ℝ)) ∧
    ((2 * Real.log ((stdBasisLattice L (P.Φ s)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) /
          (Module.finrank ℚ L : ℝ) =
        ERH.MarkedCotangent.stageDiscrCorrection P s) ↔
      HasExactIntegralEigenlines L_lie) := by
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hformula := h_idx_eq_stageDiscrCorrection_sub_sum_log_eigenlineFractionalIdeal_of_locallyCyclic
    P s emb hemb hstd hfg hcyc
  have hone_le (τ : P.Φ s) : (1 : FractionalIdeal (𝓞 L)⁰ L) ≤ eigenlineFractionalIdeal L_lie hfg τ := by
    intro x hx
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).1 hx
    change Pi.single τ (algebraMap (𝓞 L) L r) ∈ L_lie
    have hsm : Pi.single (M := fun _ : P.Φ s ↦ L) τ (algebraMap (𝓞 L) L r) = r • Pi.single τ 1 := by
      ext j; by_cases hj : j = τ
      · subst hj; simp [Algebra.smul_def]
      · simp [hj]
    rw [hsm]
    exact Submodule.smul_mem _ r (hstd (Submodule.subset_span ⟨τ, rfl⟩))
  have hinv_le (τ : P.Φ s) : (eigenlineFractionalIdeal L_lie hfg τ)⁻¹ ≤ 1 := by
    have hne := eigenlineFractionalIdeal_ne_zero hinj hfg hcyc τ
    have hmul := mul_le_mul_right (hone_le τ) (eigenlineFractionalIdeal L_lie hfg τ)⁻¹
    rwa [mul_one, inv_mul_cancel₀ hne] at hmul
  have hnorm_le (τ : P.Φ s) :
      (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) ≤ 1 := by
    have hne := eigenlineFractionalIdeal_ne_zero hinj hfg hcyc τ
    obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 L), (I : FractionalIdeal (𝓞 L)⁰ L) =
        (eigenlineFractionalIdeal L_lie hfg τ)⁻¹ := by
      refine ⟨Submodule.comap (Algebra.linearMap (𝓞 L) L) (eigenlineFractionalIdeal L_lie hfg τ)⁻¹.coeToSubmodule, ?_⟩
      ext x
      rw [FractionalIdeal.mem_coeIdeal]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx
        obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).1 (hinv_le τ hx)
        exact ⟨a, hx, rfl⟩
    have hI_ne : I ≠ ⊥ := fun h0 ↦
      inv_ne_zero hne (by rw [← hI, h0, FractionalIdeal.coeIdeal_bot])
    have hI_ge1 : (1 : ℝ) ≤ (I.absNorm : ℝ) :=
      Nat.one_le_cast.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hI_ne))
    have hinv_norm : (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ)⁻¹ = (I.absNorm : ℝ) := by
      have h1 := congrArg FractionalIdeal.absNorm hI
      rw [FractionalIdeal.coeIdeal_absNorm, map_inv₀] at h1
      have h2 := congrArg (fun q : ℚ ↦ (q : ℝ)) h1.symm
      simpa [Rat.cast_inv, Rat.cast_natCast] using h2
    have hpos : (0 : ℝ) < (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) :=
      Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
        (Ne.symm fun h ↦ hne (FractionalIdeal.absNorm_eq_zero_iff.1 h)))
    have hmul1 : (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) * (I.absNorm : ℝ) = 1 := by
      rw [← hinv_norm, mul_inv_cancel₀ hpos.ne']
    nlinarith
  have hpos (τ : P.Φ s) :
      (0 : ℝ) < (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) :=
    Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm fun h ↦ eigenlineFractionalIdeal_ne_zero hinj hfg hcyc τ
        (FractionalIdeal.absNorm_eq_zero_iff.1 h)))
  have hlog_nonpos (τ : P.Φ s) :
      Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) ≤ 0 :=
    Real.log_nonpos (hpos τ).le (hnorm_le τ)
  have hsum_nonpos :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) ≤ 0 :=
    Finset.sum_nonpos fun τ _ ↦ hlog_nonpos τ
  have hdeg_pos : (0 : ℝ) < 2 / (Module.finrank ℚ L : ℝ) :=
    div_pos two_pos (Nat.cast_pos.2 Module.finrank_pos)
  refine ⟨?_, ?_⟩
  · rw [hformula]
    nlinarith
  · rw [hformula]
    constructor
    · intro heq
      have hsum0 : ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) = 0 := by
        have hmul0 : (2 / (Module.finrank ℚ L : ℝ)) *
            ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) = 0 := by
          linarith
        exact (mul_eq_zero.1 hmul0).resolve_left hdeg_pos.ne'
      intro τ x
      have hlog0 : Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) = 0 := by
        have hle_all : ∀ σ ∈ (Finset.univ : Finset (P.Φ s)),
            0 ≤ -Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg σ) : ℝ) :=
          fun σ _ ↦ neg_nonneg.2 (hlog_nonpos σ)
        have hneg0 : ∑ σ ∈ (Finset.univ : Finset (P.Φ s)),
            -Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg σ) : ℝ) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        exact neg_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg hle_all).1 hneg0 τ (Finset.mem_univ τ))
      have hnorm1 : (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) = 1 :=
        Real.log_injOn_pos (Set.mem_Ioi.2 (hpos τ)) (Set.mem_Ioi.2 zero_lt_one) (hlog0.trans Real.log_one.symm)
      have hne := eigenlineFractionalIdeal_ne_zero hinj hfg hcyc τ
      obtain ⟨I, hI⟩ : ∃ I : Ideal (𝓞 L), (I : FractionalIdeal (𝓞 L)⁰ L) =
          (eigenlineFractionalIdeal L_lie hfg τ)⁻¹ := by
        refine ⟨Submodule.comap (Algebra.linearMap (𝓞 L) L) (eigenlineFractionalIdeal L_lie hfg τ)⁻¹.coeToSubmodule, ?_⟩
        ext y
        rw [FractionalIdeal.mem_coeIdeal]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ha
        · intro hy
          obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 L)⁰).1 (hinv_le τ hy)
          exact ⟨a, hy, rfl⟩
      have hI_abs1 : I.absNorm = 1 := by
        have h1 := congrArg FractionalIdeal.absNorm hI
        rw [FractionalIdeal.coeIdeal_absNorm, map_inv₀] at h1
        have h2 := congrArg (fun q : ℚ ↦ (q : ℝ)) h1
        simp only [Rat.cast_natCast, Rat.cast_inv, hnorm1, inv_one] at h2
        exact_mod_cast h2
      have hI_top : I = ⊤ := Ideal.absNorm_eq_one_iff.1 hI_abs1
      have hinv1 : (eigenlineFractionalIdeal L_lie hfg τ)⁻¹ = 1 := by
        rw [← hI, hI_top, FractionalIdeal.coeIdeal_top]
      have heig1 : eigenlineFractionalIdeal L_lie hfg τ = 1 := by
        rw [← inv_inv (eigenlineFractionalIdeal L_lie hfg τ), hinv1, inv_one]
      change x ∈ eigenlineFractionalIdeal L_lie hfg τ ↔ x ∈ integralClosure ℤ L
      rw [heig1, FractionalIdeal.mem_one_iff]
      exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
    · intro heig
      have heig1 (τ : P.Φ s) : eigenlineFractionalIdeal L_lie hfg τ = 1 := by
        ext x
        rw [mem_eigenlineFractionalIdeal_iff, heig τ x, FractionalIdeal.mem_one_iff]
        exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
      have hsum0 : ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) = 0 :=
        Finset.sum_eq_zero fun τ _ ↦ by rw [heig1 τ, FractionalIdeal.absNorm_one, Rat.cast_one, Real.log_one]
      rw [hsum0, mul_zero, sub_zero]

/-- **COMPLETELY `stdBasisLattice`-FREE & `HasExactIntegralEigenlines`-FREE ARAKELOV DEGREE
FORMULA FOR ANY LOCALLY CYCLIC CM LATTICE AND ANY PERIOD FAMILY `(P, κ)`:**
for EVERY injective `emb : ι → (E →+* L)`, EVERY finitely generated `L_lie : Submodule (𝓞 L) (ι → L)`
satisfying `LocallyCyclicOver (embOrderLattice emb) L_lie` (ZERO `stdBasisLattice L ι ≤ L_lie`,
ZERO `HasExactIntegralEigenlines`!), and EVERY period family `(P, hP, κ, hκ)`:
```
New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods P hP κ hκ) L_lie
  = (Real.log [𝓞_L^ι : embOrderLattice emb]
     - ∑ i, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ)
     - (1 / 2) * ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det))
    / (Module.finrank ℚ L : ℝ).
```
-/
theorem deg_ofPeriods_eq_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {L_lie : Submodule (𝓞 L) (ι → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie)
    (P : (L →+* ℂ) → Matrix ι ι ℂ) (hP : ∀ σ, (P σ).det ≠ 0)
    (κ : (L →+* ℂ) → ℝ) (hκ : ∀ σ, 0 < κ σ) :
    New.Arakelov.deg (New.Arakelov.HermFam.ofPeriods P hP κ hκ) L_lie =
      (Real.log ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) -
        (∑ i : ι, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ)) -
        (1 / 2 : ℝ) * ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det)) /
        (Module.finrank ℚ L : ℝ) := by
  obtain ⟨c, hc_ne, hc_le⟩ := exists_clear_stdBasis_of_locallyCyclic hinj hfg hcyc
  have hcL_ne : (c : L) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hc_ne
  let v : Fin (Fintype.card ι) → ι → L := fun j ↦ c • New.Arakelov.standardFrame L ι j
  have hv_frame : New.Arakelov.IsFrame L L_lie v := by
    refine ⟨fun j ↦ hc_le ⟨New.Arakelov.standardFrame L ι j,
        Submodule.subset_span ⟨(Fintype.equivFin ι).symm j, rfl⟩, rfl⟩, ?_, ?_⟩
    · have hli := New.Arakelov.linearIndependent_standardFrame (K := L) (ι := ι)
      have hv_eq : v = fun j ↦ (c : L) • New.Arakelov.standardFrame L ι j := by
        funext j; ext i; simp [v, Algebra.smul_def]
      rw [hv_eq]
      exact hli.units_smul (fun _ ↦ Units.mk0 (c : L) hcL_ne)
    · intro x _
      have htop : Submodule.span L (Set.range (New.Arakelov.standardFrame L ι)) = ⊤ := by
        rw [New.Arakelov.range_standardFrame]
        have hfun : (fun i : ι ↦ (Pi.single i 1 : ι → L)) = ⇑(Pi.basisFun L ι) := by
          funext i; simp
        rw [hfun]; exact (Pi.basisFun L ι).span_eq
      have hmem : ((c : L)⁻¹ • x) ∈ Submodule.span L (Set.range (New.Arakelov.standardFrame L ι)) := by
        rw [htop]; exact Submodule.mem_top
      have hsm : (c : L) • ((c : L)⁻¹ • x) = x := smul_inv_smul₀ hcL_ne x
      rw [← hsm]
      refine Submodule.span_induction
        (p := fun y _ ↦ (c : L) • y ∈ Submodule.span L (Set.range v)) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨j, by ext i; simp [v, Algebra.smul_def]⟩
      · rw [smul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [smul_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        rw [smul_comm]; exact Submodule.smul_mem _ r ha
  have hspan_v : Submodule.span (𝓞 L) (Set.range v) = (stdBasisLattice L ι).map (c • LinearMap.id) := by
    rw [stdBasisLattice, Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨New.Arakelov.standardFrame L ι j, ⟨(Fintype.equivFin ι).symm j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨Fintype.equivFin ι i, by simp [v, New.Arakelov.standardFrame]⟩
  have hgram_re (σ : L →+* ℂ) :
      ((New.Arakelov.HermFam.ofPeriods P hP κ hκ).gram σ v).det.re =
        Complex.normSq (σ (c : L)) ^ Fintype.card ι *
          (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) := by
    rw [New.Arakelov.gram_det_ofPeriods P hP κ hκ σ v (Fintype.equivFin ι).symm]
    have hmat : (New.Arakelov.embMatrix σ v).submatrix id ((Fintype.equivFin ι).symm).symm =
        Matrix.diagonal (fun _ : ι ↦ σ (c : L)) := by
      ext k i
      simp only [New.Arakelov.embMatrix, Matrix.submatrix_apply, id_eq, Equiv.symm_symm, v,
        New.Arakelov.standardFrame, Pi.smul_apply, Algebra.smul_def, map_mul,
        Matrix.diagonal_apply, Pi.single_apply]
      by_cases h : k = i
      · subst h; simp
      · simp [h]
    rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ]
    have hsq (z : ℂ) : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hpow : star (σ (c : L) ^ Fintype.card ι) * (σ (c : L) ^ Fintype.card ι) =
        ((Complex.normSq (σ (c : L)) ^ Fintype.card ι : ℝ) : ℂ) := by
      rw [star_pow, ← mul_pow, hsq, Complex.ofReal_pow]
    rw [hsq, hpow, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    ring
  have hsum_c :
      ∑ σ : L →+* ℂ, Real.log (Complex.normSq (σ (c : L)) ^ Fintype.card ι) =
        2 * (Fintype.card ι : ℝ) * Real.log ((Ideal.span {c}).absNorm : ℝ) := by
    have hterm (σ : L →+* ℂ) :
        Real.log (Complex.normSq (σ (c : L)) ^ Fintype.card ι) =
          (Fintype.card ι : ℝ) * Real.log (‖σ (c : L)‖ ^ 2) := by
      rw [Real.log_pow, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    have havg := ERH.MarkedCotangent.avgOverComplexEmbs_log_sq_norm_eq (F := L) hcL_ne
    have hsum_alg : ∑ σ : L →+* ℂ, Real.log (‖σ (c : L)‖ ^ 2) =
        ∑ embL : L →ₐ[ℚ] ℂ, Real.log (‖embL (c : L)‖ ^ 2) :=
      (Equiv.sum_comp (RingHom.equivRatAlgHom (R := L) (S := ℂ)).symm
        (fun σ : L →+* ℂ ↦ Real.log (‖σ (c : L)‖ ^ 2))).symm
    have hdeg_pos : (0 : ℝ) < (Module.finrank ℚ L : ℝ) := Nat.cast_pos.2 Module.finrank_pos
    have hsum_norm : ∑ embL : L →ₐ[ℚ] ℂ, Real.log (‖embL (c : L)‖ ^ 2) =
        2 * Real.log |(Algebra.norm ℚ (c : L) : ℝ)| := by
      unfold New.avgOverComplexEmbs at havg
      field_simp [hdeg_pos.ne'] at havg
      linarith
    have habs_eq : |(Algebra.norm ℚ (c : L) : ℝ)| = ((Ideal.span {c}).absNorm : ℝ) := by
      rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
      have hcast : ((Algebra.norm ℤ c : ℚ) : ℝ) = (Algebra.norm ℤ c : ℝ) := by norm_cast
      rw [hcast, ← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
    rw [hsum_alg, hsum_norm, habs_eq]
    ring
  have hsum_gram :
      ∑ σ : L →+* ℂ, Real.log ((New.Arakelov.HermFam.ofPeriods P hP κ hκ).gram σ v).det.re =
        2 * (Fintype.card ι : ℝ) * Real.log ((Ideal.span {c}).absNorm : ℝ) +
          ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) := by
    have hlog (σ : L →+* ℂ) :
        Real.log ((New.Arakelov.HermFam.ofPeriods P hP κ hκ).gram σ v).det.re =
          Real.log (Complex.normSq (σ (c : L)) ^ Fintype.card ι) +
            Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) := by
      rw [hgram_re σ, Real.log_mul
        (pow_ne_zero _ (Complex.normSq_pos.2 ((map_ne_zero σ).2 hcL_ne)).ne')
        (mul_pos (pow_pos (hκ σ) _) (Complex.normSq_pos.2 (hP σ))).ne']
    simp_rw [hlog, Finset.sum_add_distrib, hsum_c]
  have hrel_q := relIndex_scale_stdBasis_mul_prod_absNorm_eigenlineFractionalIdeal_eq
    hinj hfg hcyc hc_ne hc_le
  have hrel_r :
      (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) *
        (∏ i : ι, (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ)) =
      ((Ideal.span {c}).absNorm : ℝ) ^ Fintype.card ι *
        ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) := by
    have h1 := congrArg (fun q : ℚ ↦ (q : ℝ)) hrel_q
    simpa [Rat.cast_mul, Rat.cast_pow, Rat.cast_prod, Rat.cast_natCast] using h1
  have hR_pos : (0 : ℝ) <
      ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) := by
    have hsq := relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj
    have hne : ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup) ^ 2 ≠ 0 := by
      rw [hsq]
      refine Ideal.absNorm_eq_zero_iff.not.2 fun h0 ↦ ?_
      rw [← Ideal.zero_eq_bot, Finset.prod_eq_zero_iff] at h0
      obtain ⟨i, -, h0⟩ := h0
      rw [Finset.prod_eq_zero_iff] at h0
      obtain ⟨j, hj, hdiff0⟩ := h0
      exact eigenProd_ne_bot hinj i (by
        rw [eigenProd, ← Ideal.zero_eq_bot]; exact Finset.prod_eq_zero hj hdiff0)
    exact Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 ↦ hne (by rw [h0, zero_pow two_ne_zero]))
  have hc_abs_pos : (0 : ℝ) < ((Ideal.span {c}).absNorm : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 (Ideal.span_singleton_eq_bot.not.2 hc_ne)))
  have heig_pos (i : ι) :
      (0 : ℝ) < (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ) :=
    Rat.cast_pos.2 (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm fun h ↦ eigenlineFractionalIdeal_ne_zero hinj hfg hcyc i
        (FractionalIdeal.absNorm_eq_zero_iff.1 h)))
  have hprod_pos : (0 : ℝ) <
      ∏ i : ι, (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ) :=
    Finset.prod_pos fun i _ ↦ heig_pos i
  have hcStd_idx_pos : (0 : ℝ) <
      (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) := by
    have hne : (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hrel_r
      have : (0 : ℝ) < ((Ideal.span {c}).absNorm : ℝ) ^ Fintype.card ι *
          ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) :=
        mul_pos (pow_pos hc_abs_pos _) hR_pos
      linarith
    exact lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  have hlog_rel := congrArg Real.log hrel_r
  rw [Real.log_mul hcStd_idx_pos.ne' hprod_pos.ne',
    Real.log_prod fun i _ ↦ (heig_pos i).ne',
    Real.log_mul (pow_pos hc_abs_pos _).ne' hR_pos.ne', Real.log_pow] at hlog_rel
  rw [New.Arakelov.arakelovDegree_eq_degreeOfFamily _ hfg hv_frame]
  unfold New.Arakelov.degreeOfFamily
  rw [hspan_v, hsum_gram]
  have hnum :
      Real.log (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) -
          (2 * (Fintype.card ι : ℝ) * Real.log ((Ideal.span {c}).absNorm : ℝ) +
            ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det)) / 2 =
        Real.log ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) -
          (∑ i : ι, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ)) -
          (1 / 2 : ℝ) * ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) := by
    linarith [hlog_rel]
  rw [show (Real.log (((stdBasisLattice L ι).map (c • LinearMap.id)).toAddSubgroup.relIndex L_lie.toAddSubgroup : ℝ) -
        (1 / 2 : ℝ) * (2 * (Fintype.card ι : ℝ) * Real.log ((Ideal.span {c}).absNorm : ℝ) +
          ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det))) =
      Real.log ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) -
        (∑ i : ι, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg i) : ℝ)) -
        (1 / 2 : ℝ) * ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) by linarith [hnum]]

/-- **COMPLETELY `stdBasisLattice`-FREE & `HasExactIntegralEigenlines`-FREE EUCLIDEAN LATTICE
DEGREE FORMULA FOR STAGE `P.E s`:**
matches `2 * ERH.MarkedCotangent.coordinateLatticeDegree` with ZERO `stdBasisLattice L (P.Φ s) ≤ L_lie`
and ZERO `HasExactIntegralEigenlines`:
```
2 * deg (HermFam.ofPeriods 1 1) L_lie
  = stageDiscrCorrection P s - (2 / [L : ℚ]) * ∑ τ, log (absNorm (eigenlineFractionalIdeal L_lie hfg τ)).
```
-/
theorem two_mul_deg_euclidean_eq_stageDiscrCorrection_sub_sum_log_eigenlineFractionalIdeal_of_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {L_lie : Submodule (𝓞 L) (P.Φ s → L)} (hfg : L_lie.FG)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) L_lie) :
    2 * New.Arakelov.deg
          (New.Arakelov.HermFam.ofPeriods (fun _ : L →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ))
            (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos))
          L_lie =
      ERH.MarkedCotangent.stageDiscrCorrection P s -
        (2 / (Module.finrank ℚ L : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm (eigenlineFractionalIdeal L_lie hfg τ) : ℝ) := by
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hdeg := deg_ofPeriods_eq_of_locallyCyclic hinj hfg hcyc
    (fun _ : L →+* ℂ ↦ (1 : Matrix (P.Φ s) (P.Φ s) ℂ)) (by simp) (fun _ ↦ 1) (fun _ ↦ one_pos)
  simp only [one_pow, Matrix.det_one, map_one, mul_one, Real.log_one, Finset.sum_const_zero,
    mul_zero, sub_zero] at hdeg
  have hstage := ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb
    ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L (P.Φ s)).toAddSubgroup)
    (relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinj)
  rw [hdeg, ← hstage]
  ring

/-- **`stdBasisLattice`-FREE & `HasExactIntegralEigenlines`-FREE FALTINGS HEIGHT FORMULA FOR ANY
SMOOTH GROUP SCHEME `A / Spec (𝓞 L)` WITH LOCALLY CYCLIC CM LIE LATTICE (ANY CM FIELD `E`):**
generalizes `New.Arakelov.faltingsHeight_eq_of_single_mem` by dropping `∀ i, Pi.single i 1 ∈ lieLattice A z`
and explicitly evaluating the finite index term via `[𝓞_L^ι : embOrderLattice emb]` and
`eigenlineFractionalIdeal`! -/
theorem faltingsHeight_eq_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [New.AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of L)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase L) V z m)
    {P : (L →+* ℂ) → Matrix ι ι ℂ} (hP : ∀ σ, (P σ).det ≠ 0)
    {κ : (L →+* ℂ) → ℝ} (hκ : ∀ σ, 0 < κ σ)
    (h_per : ∀ σ, New.Arakelov.IsPeriodDatum A z σ (P σ) (κ σ))
    (hcyc : LocallyCyclicOver (embOrderLattice emb) (New.Arakelov.lieLattice A z)) :
    New.Arakelov.faltingsHeight A =
      ((1 / 2 : ℝ) * ∑ σ : L →+* ℂ, Real.log (κ σ ^ Fintype.card ι * Complex.normSq (P σ).det) -
        Real.log ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) +
        ∑ i : ι, Real.log (FractionalIdeal.absNorm
          (eigenlineFractionalIdeal (New.Arakelov.lieLattice A z)
            (New.Arakelov.lieLattice_fg hsm hz) i) : ℝ)) /
        (Module.finrank ℚ L : ℝ) := by
  rw [New.Arakelov.faltingsHeight_eq_of_fintype hsm hz ⟨P, hP, κ, hκ, h_per, rfl⟩]
  unfold New.Arakelov.faltingsHeightInChart
  rw [deg_ofPeriods_eq_of_locallyCyclic hinj (New.Arakelov.lieLattice_fg hsm hz) hcyc P hP κ hκ]
  ring

/-- **`stdBasisLattice`-FREE & `HasExactIntegralEigenlines`-FREE DIAGONAL MARKED-SCALE SUM FORMULA
FOR ANY SMOOTH GROUP SCHEME `A / Spec (𝓞 L)` WITH LOCALLY CYCLIC CM LIE LATTICE:** -/
theorem sum_avg_log_normSq_add_eigenlineFractionalIdeal_eq_of_locallyCyclic
    {E : Type} [Field E] [NumberField E]
    {L : IntermediateField ℚ ℂ} [NumberField L]
    {A : Over (Spec (of (𝓞 L)))} [New.AddObj A]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {emb : ι → (E →+* L)} (hinj : Function.Injective emb)
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A.hom)
    {V : A.left.Opens} {z : ι → Γ(A.left, V)} {m : ℤ → Matrix ι ι (of L)}
    (hz : New.IsLieChart A (New.Arakelov.genericBase L) V z m)
    {t : (L →+* ℂ) → ι → ℂ} (ht : ∀ σ i, t σ i ≠ 0)
    (h_per : ∀ σ, New.Arakelov.IsPeriodDatum A z σ (Matrix.diagonal (t σ)) 1)
    (hcyc : LocallyCyclicOver (embOrderLattice emb) (New.Arakelov.lieLattice A z)) :
    (∑ i : ι, New.avgOverComplexEmbs L (fun embL ↦ Real.log (Complex.normSq (t embL.toRingHom i)))) +
        (2 / (Module.finrank ℚ L : ℝ)) *
          ∑ i : ι, Real.log (FractionalIdeal.absNorm
            (eigenlineFractionalIdeal (New.Arakelov.lieLattice A z)
              (New.Arakelov.lieLattice_fg hsm hz) i) : ℝ) =
      2 * New.Arakelov.faltingsHeight A +
        2 * Real.log ((embOrderLattice emb).toAddSubgroup.relIndex (stdBasisLattice L ι).toAddSubgroup : ℝ) /
          (Module.finrank ℚ L : ℝ) := by
  have hdet (σ : L →+* ℂ) : (Matrix.diagonal (t σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht σ i
  have hfh := faltingsHeight_eq_of_locallyCyclic hinj hsm hz hdet (fun _ ↦ one_pos) h_per hcyc
  have hlog_det (σ : L →+* ℂ) :
      Real.log ((1 : ℝ) ^ Fintype.card ι * Complex.normSq (Matrix.diagonal (t σ)).det) =
        ∑ i : ι, Real.log (Complex.normSq (t σ i)) := by
    rw [one_pow, one_mul, Matrix.det_diagonal, map_prod]
    exact Real.log_prod fun i _ ↦ (Complex.normSq_pos.2 (ht σ i)).ne'
  simp_rw [hlog_det] at hfh
  have hsum_comm :
      ∑ i : ι, New.avgOverComplexEmbs L (fun embL ↦ Real.log (Complex.normSq (t embL.toRingHom i))) =
        (∑ σ : L →+* ℂ, ∑ i : ι, Real.log (Complex.normSq (t σ i))) / (Module.finrank ℚ L : ℝ) := by
    simp only [New.avgOverComplexEmbs]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    exact (Equiv.sum_comp (RingHom.equivRatAlgHom (R := L) (S := ℂ)).symm
      (fun σ : L →+* ℂ ↦ ∑ i : ι, Real.log (Complex.normSq (t σ i))))
  have hdeg_ne : (Module.finrank ℚ L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum_comm, hfh]
  field_simp [hdeg_ne]
  ring

/-- **END-TO-END `HasExactIntegralEigenlines`-FREE, `h_int`-FREE, & `HasProjEmbedding`-FREE
GEOMETRIC DETERMINANT-HEIGHT IDENTITY ON `erh-14`'S ONE GEOMETRIC FALTINGS HEIGHT:**
strictly generalizes `detHeight_of_eigenChart_realLattice_genericFibre_and_locallyCyclic` by
dropping **ALL THREE** of `HasExactIntegralEigenlines`, `stdBasisLattice ≤ lieLattice`, AND
`Variety.HasProjEmbedding A_s.hom`! -/
theorem detHeight_add_eigenlineFractionalIdeal_of_eigenChart_realLattice_genericFibre_and_locallyCyclic
    {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (P : New.Parameters k) (s : ℕ) (M : ERH.BottomCMModelFamily P)
    {L : IntermediateField ℚ ℂ} [NumberField L]
    (emb : P.Φ s → (P.E s →+* L))
    (hemb : ∀ (τ : P.Φ s) (x : P.E s), (emb τ x : ℂ) = Φ τ x)
    {A_s : Over (Spec (of (𝓞 L)))} [New.AddObj A_s] [UniversallyClosed A_s.hom]
    {d : ℕ} (hsm : SmoothOfRelativeDimension d A_s.hom)
    {L' : Type} [Field L'] [NumberField L']
    (φ_s : L →+* L') (φ_bot : M.K P.vacuumBottomCMType →+* L')
    {A_s' A_bot' : Over (Spec (of (𝓞 L')))} [New.AddObj A_s'] [New.AddObj A_bot']
    {p_s : (Over.map (New.Arakelov.intBaseOfRingHom φ_s)).obj A_s' ⟶ A_s}
    (h_bc_s : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_s) (R := ℤ) p_s)
    {p_bot : (Over.map (New.Arakelov.intBaseOfRingHom φ_bot)).obj A_bot' ⟶ M.A P.vacuumBottomCMType}
    (h_bc_bot : New.IsGroupBaseChange (New.Arakelov.intBaseOfRingHom φ_bot) (R := ℤ) p_bot)
    {m_pow : ℕ} (hm_pow : 0 < m_pow)
    {X : Over (Spec (of L'))} [New.AddObj X]
    {g_s : (Over.map (New.Arakelov.genericBase L')).obj X ⟶ New.Arakelov.iterProd A_s' (m_pow - 1)}
    {g_bot : (Over.map (New.Arakelov.genericBase L')).obj X ⟶
      New.Arakelov.iterProd A_bot' (Module.finrank P.F (P.E s) * m_pow - 1)}
    (hg_s : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_s)
    (hg_bot : New.IsGroupBaseChange (New.Arakelov.genericBase L') (R := ℤ) g_bot)
    (hMod : New.ModuleObj (𝓞 (P.E s)) A_s)
    {V : A_s.left.Opens} {z : InfinitePlace (P.E s) × Unit → Γ(A_s.left, V)}
    {m : 𝓞 (P.E s) → Matrix (InfinitePlace (P.E s) × Unit) (InfinitePlace (P.E s) × Unit) (of L)}
    (hz : letI := hMod; New.IsLieChart A_s (New.Arakelov.genericBase L) V z m)
    (A' : (L →+* ℂ) → Over (Spec (of ℂ)))
    [∀ σ, New.AddObj (A' σ)] (hMod' : ∀ σ, New.ModuleObj (𝓞 (P.E s)) (A' σ))
    (p : ∀ σ : L →+* ℂ, (Over.map (New.Arakelov.complexBase σ)).obj (A' σ) ⟶ A_s)
    (hp : ∀ σ : L →+* ℂ, letI := hMod; letI := hMod' σ
      New.IsGroupBaseChange (New.Arakelov.complexBase σ) (R := 𝓞 (P.E s)) (p σ))
    (u : ∀ σ : L →+* ℂ, New.Uniformisation (A' σ) (InfinitePlace (P.E s) × Unit → ℂ))
    (hlat : ∀ σ : L →+* ℂ, (u σ).lattice = New.realLattice (P.E s) Unit)
    (χ : (L →+* ℂ) → 𝓞 (P.E s) → InfinitePlace (P.E s) × Unit → ℂ)
    (hm : ∀ (σ : L →+* ℂ) a, (m a).map σ = Matrix.diagonal (χ σ a))
    (hR : ∀ (σ : L →+* ℂ) a v, letI := hMod' σ
      (u σ).expMap ((Matrix.diagonal (χ σ a)).mulVec v) = a • (u σ).expMap v)
    (hχ : ∀ (σ : L →+* ℂ) (i j : InfinitePlace (P.E s) × Unit), i ≠ j →
      ∃ a : 𝓞 (P.E s), χ σ a i ≠ χ σ a j)
    (μ_emb : (L →ₐ[ℚ] ℂ) → P.Φ s → ℝ)
    (hμ : ∀ (embL : L →ₐ[ℚ] ℂ) (τ : P.Φ s), letI := hMod; letI := hMod' embL.toRingHom
      μ_emb embL τ = Real.log (‖(fderiv ℂ
        (fun v ↦ New.PointFn.ofSection (z (τ, ())) (of ℂ)
          ((New.Arakelov.fibrePointEquiv (hp embL.toRingHom)
            ((u embL.toRingHom).expMap v)).left))
        0 (Pi.single (τ, ()) 1))⁻¹‖ ^ 2))
    (hcyc : LocallyCyclicOver (embOrderLattice (fun i : InfinitePlace (P.E s) × Unit ↦ emb i.1))
      (New.Arakelov.lieLattice A_s z)) :
    (∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ)) +
        (2 / (Module.finrank ℚ L : ℝ)) *
          ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm
            (eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z)
              (letI : New.ModuleObj ℤ A_s := New.instModuleObjInt;
                New.Arakelov.lieLattice_fg hsm (hz.restrictInt hMod))
              (τ, ())) : ℝ) =
      2 * (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType +
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
  let embProd : InfinitePlace (P.E s) × Unit → (P.E s →+* L) := fun i ↦ emb i.1
  have hinj : Function.Injective emb := fun τ₁ τ₂ h ↦ by
    have hΦ : Φ τ₁ = Φ τ₂ := RingHom.ext fun x ↦ by
      rw [← hemb τ₁ x, ← hemb τ₂ x, h]
    rw [← New.mk_Φ τ₁, ← New.mk_Φ τ₂, hΦ]
  have hinjProd : Function.Injective embProd := fun ⟨τ₁, u₁⟩ ⟨τ₂, u₂⟩ h ↦
    Prod.ext (hinj h) (Subsingleton.elim u₁ u₂)
  have hdiag (σ : L →+* ℂ) := by
    letI := hMod
    letI := hMod' σ
    exact New.Arakelov.isPeriodDatum_diagonal_one_of_realLattice hz (hp σ) (u σ) (hlat σ)
      (χ σ) (hm σ) (hR σ) (hχ σ)
  let t : (L →+* ℂ) → InfinitePlace (P.E s) × Unit → ℂ := fun σ i ↦
    letI := hMod; letI := hMod' σ
    (fderiv ℂ (fun v ↦ New.PointFn.ofSection (z i) (of ℂ)
      ((New.Arakelov.fibrePointEquiv (hp σ) ((u σ).expMap v)).left)) 0 (Pi.single i 1))⁻¹
  have ht : ∀ σ i, t σ i ≠ 0 := fun σ i ↦ (hdiag σ).1 i
  have h_per : ∀ σ, New.Arakelov.IsPeriodDatum A_s z σ (Matrix.diagonal (t σ)) 1 :=
    fun σ ↦ (hdiag σ).2
  have hdet (σ : L →+* ℂ) : (Matrix.diagonal (t σ)).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ ht σ i
  let : New.ModuleObj ℤ A_s := New.instModuleObjInt
  have hz_int := hz.restrictInt hMod
  have hAs_height : New.Arakelov.HasHeight A_s :=
    New.Arakelov.hasHeight_of_isPeriodDatum hsm hz_int hdet (fun _ ↦ one_pos) h_per
  have h_serre : New.Arakelov.faltingsHeight A_s =
      (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
    M.faltingsHeight_eq_finrank_mul_of_genericFibre_stableProductIso s φ_s φ_bot hAs_height
      h_bc_s h_bc_bot hm_pow hg_s hg_bot
  have hsum_all := sum_avg_log_normSq_add_eigenlineFractionalIdeal_eq_of_locallyCyclic
    hinjProd hsm hz_int ht h_per hcyc
  have hstage :
      2 * Real.log ((embOrderLattice embProd).toAddSubgroup.relIndex
          (stdBasisLattice L (InfinitePlace (P.E s) × Unit)).toAddSubgroup : ℝ) /
          (Module.finrank ℚ L : ℝ) =
        ERH.MarkedCotangent.stageDiscrCorrection P s := by
    refine ERH.MarkedCotangent.h_idx_of_relIndex_sq_eq_absNorm_prod_diffIdeal P s emb hemb _ ?_
    rw [relIndex_sq_embOrderLattice_eq_absNorm_prod_diffIdeal hinjProd]
    congr 1
    refine Finset.prod_bij (fun i _ ↦ i.1) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Prod.ext h (Subsingleton.elim _ _))
      (fun τ _ ↦ ⟨(τ, ()), Finset.mem_univ _, rfl⟩) (fun i _ ↦ ?_)
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (Prod.ext h (Subsingleton.elim _ _)),
        Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Prod.ext h (Subsingleton.elim _ _))
      (fun τ hτ ↦ ⟨(τ, ()), Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hτ).1 (congrArg Prod.fst h),
        Finset.mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hsum_μ :
      ∑ τ : P.Φ s, New.avgOverComplexEmbs L (fun embL ↦ μ_emb embL τ) =
        ∑ i : InfinitePlace (P.E s) × Unit,
          New.avgOverComplexEmbs L (fun embL ↦ Real.log (Complex.normSq (t embL.toRingHom i))) := by
    refine Finset.sum_bij (fun τ _ ↦ (τ, ())) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ congrArg Prod.fst h)
      (fun i _ ↦ ⟨i.1, Finset.mem_univ _, Prod.ext rfl (Subsingleton.elim _ _)⟩)
      (fun τ _ ↦ ?_)
    congr 1; funext embL
    rw [hμ embL τ, Complex.normSq_eq_norm_sq]
  have hsum_eig :
      ∑ τ : P.Φ s, Real.log (FractionalIdeal.absNorm
          (eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z)
            (New.Arakelov.lieLattice_fg hsm hz_int) (τ, ())) : ℝ) =
        ∑ i : InfinitePlace (P.E s) × Unit, Real.log (FractionalIdeal.absNorm
          (eigenlineFractionalIdeal (New.Arakelov.lieLattice A_s z)
            (New.Arakelov.lieLattice_fg hsm hz_int) i) : ℝ) :=
    Finset.sum_bij (fun τ _ ↦ (τ, ())) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ congrArg Prod.fst h)
      (fun i _ ↦ ⟨i.1, Finset.mem_univ _, Prod.ext rfl (Subsingleton.elim _ _)⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_μ, hsum_eig, hsum_all, h_serre, hstage]
  ring

end LocallyCyclicAnyAxes

end ERH.MarkedCMTypeLattice

end
