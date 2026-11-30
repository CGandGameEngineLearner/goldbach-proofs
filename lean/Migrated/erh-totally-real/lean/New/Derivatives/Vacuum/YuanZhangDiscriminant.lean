import New.Derivatives.Vacuum.YuanZhangHeights

/-!
# Unconditional General-`k` Local Discriminant Weights for Yuan–Zhang Corollary 2.6

Removes the monogenicity hypothesis `pb : PowerBasis ℤ (𝓞 k)` from `YuanZhangHeights.lean` §3b,
proving Yuan–Zhang Corollary 2.6 (`(1 / 2^[k : ℚ]) ∑_Φ cmTypeLocalDiscContribution = (1/4) log |discr k|`)
UNCONDITIONALLY for **EVERY** totally real number field `k` (monogenic or non-monogenic, arbitrary
degree and arbitrary ramification including `p = 2`):

1. `exists_local_monogenic_gen`: at every finite place `q ∈ finPlacesAbove k p`, constructs an
   explicit integer `α_q : 𝓞 k` generating the residue field `𝓞 k ⧸ q.asIdeal` over `𝔽_p` whose
   residue minimal polynomial evaluates to a uniformizer of `q`, so `{α_q ^ j | j < q.localDeg}`
   spans `𝓞 k ⧸ q.asIdeal ^ (N * e_q)` over `ℤ` for every `N ≥ 1`.
2. `exists_local_disc_generators`: lifts `g_q * α_q ^ j` via CRT to a `ℤ_(p)`-basis of `𝓞 k`,
   compares its embedding matrix `E_v` with the block-diagonal Vandermonde matrix `E_block` modulo
   `p ^ (v_p(|discr k|) + 1)`, and deduces by ultrametric determinant perturbation that
   `‖(NumberField.discr k : ℂ_[p])‖ = ∏ q ∈ finPlacesAbove k p, ∏ ψ₁ ∈ S_q, ∏ ψ₂ ∈ S_q.erase ψ₁,
   ‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖`.
3. `ERH.localDiscWeight` and `ERH.avg_cmTypeLocalDiscContribution_general_eq_quarter_log_discr`:
   completely concrete, zero-abstract-weight, zero-monogenicity proof of Yuan–Zhang Corollary 2.6
   for every totally real `k`.

**Next consumer:** Team E T4 (`#1859`, averaged Colmez §2 / `erh-14` node A4) and Team CONJUGATE
DATUM's aggregator (`ConjugateAll.lean`).
-/

noncomputable section

open New NumberField InfinitePlace Finset Polynomial
open scoped Classical

namespace ERH.YuanZhangDisc

/-! ## §1. Ultrametric Determinant Perturbation and Block-Diagonal Matrix Helpers -/

/-- If two `n × n` matrices over `ℂ_[p]` have entries in the unit ball and agree within `r ≥ 0`,
then `‖A.det - B.det‖ ≤ r`. -/
lemma norm_det_sub_det_le {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ_[p]} {r : ℝ} (hr : 0 ≤ r)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (hdiff : ∀ i j, ‖A i j - B i j‖ ≤ r) :
    ‖A.det - B.det‖ ≤ r := by
  have hprod_sub : ∀ (s : Finset ι) (f g : ι → ℂ_[p]),
      (∀ i ∈ s, ‖f i‖ ≤ 1) → (∀ i ∈ s, ‖g i‖ ≤ 1) → (∀ i ∈ s, ‖f i - g i‖ ≤ r) →
      ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ r := by
    intro s f g hf hg hfg
    induction s using Finset.induction with
    | empty => simp [hr]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have h_id : f a * ∏ x ∈ s, f x - g a * ∏ x ∈ s, g x =
          (f a - g a) * ∏ x ∈ s, f x + g a * (∏ x ∈ s, f x - ∏ x ∈ s, g x) := by ring
      rw [h_id]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]
        have hp1 : ‖∏ x ∈ s, f x‖ ≤ 1 := by
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
            (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        exact (mul_le_of_le_one_right (norm_nonneg _) hp1).trans
          (hfg a (Finset.mem_insert_self a s))
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hg a (Finset.mem_insert_self a s))).trans
          (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have h_sum_le : ∀ (s : Finset (Equiv.Perm ι)) (u : Equiv.Perm ι → ℂ_[p]),
      (∀ σ ∈ s, ‖u σ‖ ≤ r) → ‖∑ σ ∈ s, u σ‖ ≤ r := by
    intro s u hu
    induction s using Finset.induction with
    | empty => simp [hr]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hu a (Finset.mem_insert_self a s))
          (ih fun σ hσ ↦ hu σ (Finset.mem_insert_of_mem hσ)))
  refine h_sum_le Finset.univ _ fun σ _ ↦ ?_
  rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
  have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ_[p])‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]
  exact hprod_sub Finset.univ _ _ (fun i _ ↦ hA (σ i) i) (fun i _ ↦ hB (σ i) i)
    (fun i _ ↦ hdiff (σ i) i)

/-- Determinant of a block-diagonal matrix indexed by `Σ a : s, β a.1` equals `∏ a ∈ s, (M a).det`. -/
lemma det_sigmaBlockDiagonal_finset {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (M : ∀ a : α, Matrix (β a) (β a) R) (s : Finset α) :
    (Matrix.of fun (x y : Σ a : s, β a.1) ↦
      if h : x.1 = y.1 then M x.1.1 x.2 (h ▸ y.2) else 0).det =
      ∏ a ∈ s, (M a).det := by
  induction s using Finset.induction with
  | empty =>
    have : IsEmpty (Σ a : (∅ : Finset α), β a.1) := ⟨fun ⟨⟨_, ha⟩, _⟩ ↦ by simp at ha⟩
    simp [Matrix.det_isEmpty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← ih]
    let e : (β a ⊕ Σ x : s, β x.1) ≃ Σ x : (insert a s : Finset α), β x.1 :=
      { toFun := fun z ↦ match z with
          | Sum.inl b => ⟨⟨a, Finset.mem_insert_self a s⟩, b⟩
          | Sum.inr ⟨⟨x, hx⟩, b⟩ => ⟨⟨x, Finset.mem_insert_of_mem hx⟩, b⟩
        invFun := fun ⟨⟨x, hx⟩, b⟩ ↦
          if h : x = a then Sum.inl (h ▸ b)
          else Sum.inr ⟨⟨x, (Finset.mem_insert.1 hx).resolve_left h⟩, b⟩
        left_inv := fun z ↦ by
          rcases z with b | ⟨⟨x, hx⟩, b⟩
          · simp
          · have hne : x ≠ a := fun h ↦ ha (h ▸ hx)
            simp [hne]
        right_inv := fun ⟨⟨x, hx⟩, b⟩ ↦ by
          by_cases h : x = a
          · subst h; simp
          · simp [h] }
    rw [← Matrix.det_submatrix_equiv_self e]
    have h_eq :
        (Matrix.of fun (x y : Σ u : (insert a s : Finset α), β u.1) ↦
          if h : x.1 = y.1 then M x.1.1 x.2 (h ▸ y.2) else 0).submatrix e e =
          Matrix.fromBlocks (M a) 0 0
            (Matrix.of fun (x y : Σ u : s, β u.1) ↦
              if h : x.1 = y.1 then M x.1.1 x.2 (h ▸ y.2) else 0) := by
      ext x y
      rcases x with b₁ | ⟨⟨x₁, hx₁⟩, b₁⟩ <;> rcases y with b₂ | ⟨⟨x₂, hx₂⟩, b₂⟩
      · simp [e]
      · have hne : a ≠ x₂ := fun h ↦ ha (h ▸ hx₂)
        simp [e, hne]
      · have hne : x₁ ≠ a := fun h ↦ ha (h ▸ hx₁)
        simp [e, hne]
      · by_cases h : x₁ = x₂
        · subst h; simp [e]
        · simp [e, h]
    rw [h_eq, Matrix.det_fromBlocks_zero₂₁]

/-- Determinant of a block-diagonal matrix over `Σ a : α, β a`. -/
lemma det_sigmaBlockDiagonal {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} [∀ a, Fintype (β a)] [∀ a, DecidableEq (β a)]
    (M : ∀ a : α, Matrix (β a) (β a) R) :
    (Matrix.of fun (x y : Σ a : α, β a) ↦
      if h : x.1 = y.1 then M x.1 x.2 (h ▸ y.2) else 0).det =
      ∏ a : α, (M a).det := by
  let e : (Σ a : (Finset.univ : Finset α), β a.1) ≃ Σ a : α, β a :=
    { toFun := fun ⟨⟨a, _⟩, b⟩ ↦ ⟨a, b⟩
      invFun := fun ⟨a, b⟩ ↦ ⟨⟨a, Finset.mem_univ a⟩, b⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Matrix.det_submatrix_equiv_self e]
  convert det_sigmaBlockDiagonal_finset M Finset.univ using 2
  ext ⟨⟨a₁, _⟩, b₁⟩ ⟨⟨a₂, _⟩, b₂⟩
  by_cases h : a₁ = a₂
  · subst h; simp [e]
  · simp [e, h]

/-! ## §2. Local Monogenic Generator `α_q : 𝓞 k` at Every Prime `q ∣ p` -/

/-- First-order Taylor expansion of `f ∈ ℤ[X]` modulo `I ^ 2` for any ideal `I` of a commutative ring. -/
private lemma aeval_add_sub_taylor_mem_sq {R : Type*} [CommRing R] (I : Ideal R)
    (f : ℤ[X]) (a π : R) (hπ : π ∈ I) :
    Polynomial.aeval (a + π) f - (Polynomial.aeval a f + Polynomial.aeval a f.derivative * π) ∈ I ^ 2 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have h_eq :
        Polynomial.aeval (a + π) (p + q) -
            (Polynomial.aeval a (p + q) + Polynomial.aeval a (p + q).derivative * π) =
          (Polynomial.aeval (a + π) p - (Polynomial.aeval a p + Polynomial.aeval a p.derivative * π)) +
          (Polynomial.aeval (a + π) q - (Polynomial.aeval a q + Polynomial.aeval a q.derivative * π)) := by
      simp only [map_add, add_mul]; ring
    rw [h_eq]
    exact (I ^ 2).add_mem ihp ihq
  | monomial n c =>
    have h_pow : ∀ m : ℕ, (a + π) ^ m - (a ^ m + (m : R) * a ^ (m - 1) * π) ∈ I ^ 2 := by
      intro m
      induction m with
      | zero => simp
      | succ r ihr =>
        cases r with
        | zero => simp
        | succ r' =>
          have h_id :
              (a + π) ^ (r' + 1 + 1) - (a ^ (r' + 1 + 1) + ((r' + 1 + 1 : ℕ) : R) * a ^ (r' + 1 + 1 - 1) * π) =
            (a + π) * ((a + π) ^ (r' + 1) - (a ^ (r' + 1) + ((r' + 1 : ℕ) : R) * a ^ (r' + 1 - 1) * π)) +
            ((r' + 1 : ℕ) : R) * a ^ r' * (π * π) := by
            simp only [Nat.add_sub_cancel]
            push_cast; ring
          rw [h_id]
          refine (I ^ 2).add_mem ((I ^ 2).mul_mem_left _ ihr) ?_
          rw [sq]
          exact (I * I).mul_mem_left _ (Ideal.mul_mem_mul hπ hπ)
    have h_eq :
        Polynomial.aeval (a + π) (Polynomial.monomial n c) -
            (Polynomial.aeval a (Polynomial.monomial n c) +
              Polynomial.aeval a (Polynomial.monomial n c).derivative * π) =
          (c : R) * ((a + π) ^ n - (a ^ n + (n : R) * a ^ (n - 1) * π)) := by
      simp only [Polynomial.aeval_monomial, Polynomial.derivative_monomial, eq_intCast,
        Int.cast_mul, Int.cast_natCast]
      ring
    rw [h_eq]
    exact (I ^ 2).mul_mem_left _ (h_pow n)

/-- Ideal supremum identity in a Dedekind domain: if `q` is a maximal ideal and `π ∈ q \ q^2`,
then `Ideal.span {π ^ m} ⊔ q ^ (m + 1) = q ^ m`. -/
private lemma span_pow_sup_pow_succ_eq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {q : Ideal R} (hq_max : q.IsMaximal) (hq_ne : q ≠ ⊥) {π : R}
    (hπ_mem : π ∈ q) (hπ_not : π ∉ q ^ 2) (m : ℕ) :
    Ideal.span {π ^ m} ⊔ q ^ (m + 1) = q ^ m := by
  have hle : Ideal.span {π ^ m} ⊔ q ^ (m + 1) ≤ q ^ m := by
    refine sup_le ?_ (Ideal.pow_le_pow_right (Nat.le_succ m))
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.pow_mem_pow hπ_mem m
  -- Since `q` is maximal, `q ^ m` is the unique ideal between `q ^ (m + 1)` and `q ^ m` properly above `q ^ (m + 1)`.
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.2 hle
  have hJ_le : q ^ (m + 1) ≤ q ^ m * J := hJ ▸ le_sup_right
  have hJ_dvd : J ∣ q := by
    rw [pow_succ] at hJ_le
    have hdvd : q ^ m * J ∣ q ^ m * q := Ideal.dvd_iff_le.2 hJ_le
    exact (mul_dvd_mul_iff_left (pow_ne_zero m hq_ne)).1 hdvd
  -- Since `q` is maximal, `J = ⊤` or `J = q`.
  have hJ_eq : J = ⊤ ∨ J = q := by
    have hq_le_J : q ≤ J := Ideal.dvd_iff_le.1 hJ_dvd
    by_cases htop : J = ⊤
    · exact Or.inl htop
    · exact Or.inr (hq_max.eq_of_le htop hq_le_J).symm
  rcases hJ_eq with rfl | hJq
  · rw [Ideal.mul_top] at hJ; exact hJ
  · exfalso
    rw [hJq, ← pow_succ] at hJ
    have hπm_mem : π ^ m ∈ q ^ (m + 1) := by
      have h1 : Ideal.span {π ^ m} ≤ q ^ (m + 1) := hJ ▸ le_sup_left
      exact h1 (Ideal.subset_span rfl)
    have h_dvd : q ^ (m + 1) ∣ Ideal.span {π} ^ m := by
      rw [Ideal.span_singleton_pow, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact hπm_mem
    have hq_prime : Prime q := Ideal.prime_of_isPrime hq_ne hq_max.isPrime
    obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem q).2 hπ_mem)
    have hq_not_K : ¬(q ∣ K) := by
      intro ⟨L, hL⟩
      apply hπ_not
      rw [← Ideal.span_singleton_le_iff_mem, hK, hL, ← mul_assoc, ← sq]
      exact Ideal.mul_le_left
    rw [hK, mul_pow, pow_succ] at h_dvd
    have hq_dvd_Km : q ∣ K ^ m := (mul_dvd_mul_iff_left (pow_ne_zero m hq_ne)).1 h_dvd
    exact hq_not_K (hq_prime.dvd_of_dvd_pow hq_dvd_Km)

/-- Exact `q`-primary ideal factorization of `(p : 𝓞 k)` in a number field `k`:
`Ideal.span {(p : 𝓞 k)} = ∏ q ∈ finPlacesAbove k p, q.asIdeal ^ q.asIdeal.ramificationIdx ℤ`. -/
lemma span_natCast_eq_prod_finPlacesAbove {k : Type} [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] :
    Ideal.span {(p : 𝓞 k)} =
      ∏ q ∈ finPlacesAbove k p, q.asIdeal ^ (q.asIdeal.ramificationIdx ℤ) := by
  have hp0 : (p : 𝓞 k) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have hI_ne : Ideal.span {(p : 𝓞 k)} ≠ ⊥ := by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have h_fac : (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})).prod =
      Ideal.span {(p : 𝓞 k)} :=
    Ideal.prod_normalizedFactors_eq_self hI_ne
  have h_supp (I : Ideal (𝓞 k)) :
      I ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})).toFinset ↔
        ∃ q ∈ finPlacesAbove k p, q.asIdeal = I := by
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hI_ne]
    constructor
    · rintro ⟨hP, hle⟩
      have hne : I ≠ ⊥ := by
        intro hbot; rw [hbot] at hle; exact hI_ne (le_bot_iff.1 hle)
      have hmem : (p : 𝓞 k) ∈ I := (Ideal.span_singleton_le_iff_mem I).1 hle
      exact ⟨⟨I, hP, hne⟩, (mem_finPlacesAbove_iff hp.out).2 hmem, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hmem : (p : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq
      exact ⟨q.isPrime, (Ideal.span_singleton_le_iff_mem _).2 hmem⟩
  have h_mult (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
      Multiset.count q.asIdeal
        (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})) =
          q.asIdeal.ramificationIdx ℤ := by
    have hmem : (p : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq
    have hq_irr : Irreducible q.asIdeal := (Ideal.prime_of_isPrime q.ne_bot q.isPrime).irreducible
    have h_emult := UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hq_irr hI_ne
    have h_ram := New.ramificationIdx_eq_multiplicity_natCast hmem
    have h_fin : FiniteMultiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) :=
      finiteMultiplicity_iff_emultiplicity_ne_top.2 (by rw [h_emult]; exact WithTop.coe_ne_top)
    rw [h_ram]
    have h_cast : ((multiplicity q.asIdeal (Ideal.span {(p : 𝓞 k)}) : ℕ) : ℕ∞) =
        ((Multiset.count q.asIdeal
          (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})) : ℕ) : ℕ∞) := by
      rw [← h_fin.emultiplicity_eq_multiplicity, h_emult, normalize_eq]
    exact (Nat.cast_injective h_cast).symm
  rw [← h_fac]
  calc (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})).prod
      = ∏ I ∈ (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})).toFinset,
          I ^ Multiset.count I (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)})) := by
        simpa using Finset.prod_multiset_count (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {(p : 𝓞 k)}))
    _ = ∏ q ∈ finPlacesAbove k p, q.asIdeal ^ (q.asIdeal.ramificationIdx ℤ) := by
        refine Finset.prod_bij (fun I hI ↦ ((h_supp I).1 hI).choose)
          (fun I hI ↦ ((h_supp I).1 hI).choose_spec.1)
          (fun I₁ hI₁ I₂ hI₂ h ↦ by
            rw [← ((h_supp I₁).1 hI₁).choose_spec.2, ← ((h_supp I₂).1 hI₂).choose_spec.2, h])
          (fun q hq ↦ ⟨q.asIdeal, (h_supp q.asIdeal).2 ⟨q, hq, rfl⟩,
            IsDedekindDomain.HeightOneSpectrum.ext
              (((h_supp q.asIdeal).1 ((h_supp q.asIdeal).2 ⟨q, hq, rfl⟩)).choose_spec.2)⟩)
          (fun I hI ↦ ?_)
        set q := ((h_supp I).1 hI).choose
        have hq_mem : q ∈ finPlacesAbove k p := ((h_supp I).1 hI).choose_spec.1
        have hq_eq : q.asIdeal = I := ((h_supp I).1 hI).choose_spec.2
        rw [← hq_eq, h_mult q hq_mem]

/-- For `q ∈ finPlacesAbove k p` and `r ≤ N`,
`Ideal.span {((p ^ r : ℕ) : 𝓞 k)} ⊔ q.asIdeal ^ (N * e_q) = q.asIdeal ^ (r * e_q)`. -/
private lemma span_prime_pow_sup_pow_eq {k : Type} [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] {q : FinPlace k} (hq : q ∈ finPlacesAbove k p)
    {r N : ℕ} (hrN : r ≤ N) :
    Ideal.span {((p ^ r : ℕ) : 𝓞 k)} ⊔ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) =
      q.asIdeal ^ (r * q.asIdeal.ramificationIdx ℤ) := by
  let e := q.asIdeal.ramificationIdx ℤ
  have hfac : Ideal.span {((p ^ r : ℕ) : 𝓞 k)} =
      q.asIdeal ^ (r * e) * ∏ q' ∈ (finPlacesAbove k p).erase q,
        q'.asIdeal ^ (r * q'.asIdeal.ramificationIdx ℤ) := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, span_natCast_eq_prod_finPlacesAbove,
      ← Finset.mul_prod_erase _ _ hq, mul_pow, ← pow_mul, mul_comm e r, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun q' _ ↦ ?_
    rw [← pow_mul, mul_comm]
  let J : Ideal (𝓞 k) := ∏ q' ∈ (finPlacesAbove k p).erase q,
    q'.asIdeal ^ (r * q'.asIdeal.ramificationIdx ℤ)
  have hcop : IsCoprime J (q.asIdeal ^ ((N - r) * e)) := by
    refine IsCoprime.prod_left fun q' hq' ↦ ?_
    have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
    have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
    have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
    have h_ne_id : q'.asIdeal ≠ q.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h)
    have hcop1 : IsCoprime q'.asIdeal q.asIdeal :=
      Ideal.isCoprime_iff_sup_eq.2 (hq'_max.coprime_of_ne hq_max h_ne_id)
    exact (hcop1.pow_left).pow_right
  have h_sup_J : J ⊔ q.asIdeal ^ ((N - r) * e) = ⊤ := Ideal.isCoprime_iff_sup_eq.1 hcop
  have h_pow_split : N * e = r * e + (N - r) * e := by
    rw [← Nat.add_mul, Nat.add_sub_of_le hrN]
  rw [hfac, h_pow_split, pow_add, ← Ideal.mul_sup, h_sup_J, Ideal.mul_top]

/-- **Local monogenic generator at every finite place `q ∈ finPlacesAbove k p`:**
constructs `α : 𝓞 k` such that:
1. `α` generates the residue field `𝓞 k ⧸ q.asIdeal` over `𝔽_p`;
2. for every `N : ℕ` and every `x : 𝓞 k`, `x` is congruent modulo `q.asIdeal ^ (N * e_q)` to a
   `ℤ`-linear combination of `α ^ 0, …, α ^ (q.localDeg - 1)`. -/
theorem exists_local_monogenic_gen {k : Type} [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
    ∃ α : 𝓞 k,
      (∀ x : 𝓞 k, ∃ g : ℤ[X], x - Polynomial.aeval α g ∈ q.asIdeal) ∧
      ∀ (N : ℕ) (x : 𝓞 k),
        ∃ c : Fin q.localDeg → ℤ,
          x - ∑ j : Fin q.localDeg, c j • α ^ (j : ℕ) ∈
            q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
  let e : ℕ := q.asIdeal.ramificationIdx ℤ
  let f : ℕ := q.asIdeal.inertiaDeg ℤ
  have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
  let : Ideal.IsMaximal q.asIdeal := hq_max
  let κ := 𝓞 k ⧸ q.asIdeal
  have hp_mem : (p : 𝓞 k) ∈ q.asIdeal := (mem_finPlacesAbove_iff hp.out).1 hq
  have hp_zero_κ : (p : κ) = 0 := by
    change Ideal.Quotient.mk q.asIdeal (p : 𝓞 k) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp_mem
  have hchar : CharP κ p := by
    refine ⟨fun n ↦ ⟨fun hn ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, Nat.cast_mul, hp_zero_κ, zero_mul]⟩⟩
    by_contra hnot
    have hcop : Nat.Coprime n p := (hp.out.coprime_iff_not_dvd.2 hnot).symm
    have h1 : (1 : κ) = 0 := by
      have hbez : (n : ℤ) * Nat.gcdA n p + (p : ℤ) * Nat.gcdB n p = 1 := by
        have h := Nat.gcd_eq_gcd_ab n p
        rw [hcop.gcd_eq_one] at h
        exact h.symm
      have hc := congrArg (Int.cast : ℤ → κ) hbez
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one, hn, hp_zero_κ,
        zero_mul, add_zero] at hc
      exact hc.symm
    exact one_ne_zero h1
  let : Algebra (ZMod p) κ := ZMod.algebra κ p
  have h_fin_κ : Finite κ :=
    Ideal.finiteQuotientOfFreeOfNeBot q.asIdeal q.ne_bot
  let : Fintype κ := Fintype.ofFinite κ
  have h_finrank_κ : Module.finrank (ZMod p) κ = f := by
    have h1 : Nat.card κ = p ^ Module.finrank (ZMod p) κ := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p) (V := κ),
        ZMod.card p]
    have h_under : q.asIdeal.under ℤ = Ideal.span {(p : ℤ)} := by
      have hpZ_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible
          (Int.prime_iff_natAbs_prime.2 (by simpa using hp.out)).irreducible
      exact (hpZ_max.eq_of_le (Ideal.IsPrime.comap _).ne_top
        ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using hp_mem))).symm
    have h2 : Nat.card κ = p ^ f := by
      have h_card : Nat.card κ = Ideal.absNorm q.asIdeal := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      have : q.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := ⟨h_under.symm⟩
      have h_pow : (Ideal.absNorm (Ideal.span {(p : ℤ)})) ^ f = Ideal.absNorm q.asIdeal :=
        Ideal.absNorm_pow_inertiaDeg (Ideal.span {(p : ℤ)}) q.asIdeal
      have hp_norm : Ideal.absNorm (Ideal.span {(p : ℤ)}) = p := by
        rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
        simp
      rw [hp_norm] at h_pow
      exact h_card.trans h_pow.symm
    exact Nat.pow_right_injective hp.out.one_lt (h1.symm.trans h2)
  have hf_pos : 0 < f := by
    rw [← h_finrank_κ]; exact Module.finrank_pos
  -- Pick a cyclic generator `ξbar` of `κˣ`, so `κ = (ZMod p)[ξbar]` and `minpoly (ZMod p) ξbar` has degree `f`.
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := κˣ)
  let ξbar : κ := u.val
  have h_gen_κ (z : κ) : ∃ g : (ZMod p)[X], Polynomial.aeval ξbar g = z := by
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨m, hm⟩ := hu (Units.mk0 z hz)
      have h_pos_pow : ∃ n : ℕ, ξbar ^ n = z := by
        let d := orderOf u
        have hd_pos : 0 < d := orderOf_pos u
        let n : ℕ := (m % (d : ℤ)).toNat
        refine ⟨n, ?_⟩
        have hn_eq : (n : ℤ) = m % (d : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.2 hd_pos.ne'))
        have hm_eq : u ^ m = u ^ n := by
          rw [← zpow_natCast, hn_eq, zpow_mod_orderOf]
        have := congrArg Units.val (hm_eq.symm.trans hm)
        simpa [ξbar] using this
      obtain ⟨n, hn⟩ := h_pos_pow
      exact ⟨X ^ n, by simp [hn]⟩
  have h_adjoin_top : Algebra.adjoin (ZMod p) ({ξbar} : Set κ) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨g, rfl⟩ := h_gen_κ z
    exact Polynomial.aeval_mem_adjoin_singleton (ZMod p) ξbar
  let P_min : (ZMod p)[X] := minpoly (ZMod p) ξbar
  have h_int_ξ : IsIntegral (ZMod p) ξbar := Algebra.IsIntegral.isIntegral ξbar
  have hP_monic : P_min.Monic := minpoly.monic h_int_ξ
  have hP_irr : Irreducible P_min := minpoly.irreducible h_int_ξ
  have hP_deg : P_min.natDegree = f := by
    let pb := Algebra.adjoin.powerBasis' h_int_ξ
    have h_dim : pb.dim = P_min.natDegree := rfl
    have h_rk : Module.finrank (ZMod p) (Algebra.adjoin (ZMod p) ({ξbar} : Set κ)) = f := by
      rw [h_adjoin_top, LinearEquiv.finrank_eq Subalgebra.topEquiv.toLinearEquiv, h_finrank_κ]
    rw [← h_dim, ← pb.finrank, h_rk]
  have hP_deriv_ne : Polynomial.aeval ξbar P_min.derivative ≠ 0 := by
    have hsep : P_min.Separable := PerfectField.separable_of_irreducible hP_irr
    intro h0
    have hdvd : P_min ∣ P_min.derivative := minpoly.dvd (ZMod p) ξbar h0
    have hcop : IsCoprime P_min P_min.derivative := hsep
    have hunit : IsUnit P_min := by
      obtain ⟨a, b, hab⟩ := hcop
      obtain ⟨c, hc⟩ := hdvd
      rw [hc] at hab
      exact isUnit_iff_exists_inv.2 ⟨a + b * c, by linear_combination hab⟩
    exact hP_irr.not_isUnit hunit
  -- Lift `P_min` to a monic polynomial `P : ℤ[X]` of degree `f`.
  let P : ℤ[X] := X ^ f + ∑ j : Fin f, C ((P_min.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)
  have hP_Z_monic : P.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt (Finset.sup_lt_iff (WithBot.bot_lt_coe f) |>.2 fun j _ ↦ ?_)
    calc (C ((P_min.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)).degree
        ≤ (C ((P_min.coeff (j : ℕ)).val : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j : ℕ) := by
            gcongr
            · exact Polynomial.degree_C_le
            · simp
      _ < (f : WithBot ℕ) := by rw [zero_add]; exact_mod_cast j.2
  have hP_Z_deg : P.natDegree = f := by
    have h_lt : (∑ j : Fin f, C ((P_min.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)).degree < (X ^ f : ℤ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      refine (Polynomial.degree_sum_le _ _).trans_lt (Finset.sup_lt_iff (WithBot.bot_lt_coe f) |>.2 fun j _ ↦ ?_)
      calc (C ((P_min.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)).degree
          ≤ (C ((P_min.coeff (j : ℕ)).val : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
        _ ≤ 0 + (j : ℕ) := by gcongr; exact Polynomial.degree_C_le; simp
        _ < (f : WithBot ℕ) := by rw [zero_add]; exact_mod_cast j.2
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt h_lt, Polynomial.natDegree_X_pow]
  have hP_map : P.map (Int.castRingHom (ZMod p)) = P_min := by
    ext n
    simp only [P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val,
      Polynomial.coeff_add, Polynomial.coeff_X_pow]
    have h_sum_coeff :
        (∑ j : Fin f, C (P_min.coeff (j : ℕ)) * X ^ (j : ℕ)).coeff n =
          ∑ j : Fin f, if (j : ℕ) = n then P_min.coeff (j : ℕ) else 0 := by
      change (Polynomial.lcoeff (ZMod p) n) (∑ j : Fin f, C (P_min.coeff (j : ℕ)) * X ^ (j : ℕ)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (C (P_min.coeff (j : ℕ)) * X ^ (j : ℕ)).coeff n = _
      rw [Polynomial.coeff_C_mul_X_pow]
      by_cases h : n = (j : ℕ) <;> simp [h, eq_comm]
    rw [h_sum_coeff]
    by_cases hlt : n < f
    · have hne : n ≠ f := hlt.ne
      simp only [hne, ite_false, zero_add]
      rw [Finset.sum_eq_single ⟨n, hlt⟩ (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext h)))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]
      rw [add_zero]
      by_cases heq : n = f
      · subst heq; simp [← hP_deg, hP_monic.leadingCoeff]
      · have hgt : P_min.natDegree < n := by omega
        simp [heq, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  -- Lift `ξbar` to `ξ : 𝓞 k` and pick `π₀ ∈ q \ q^2`, then set `α := ξ` or `ξ + π₀`.
  obtain ⟨ξ, hξ⟩ := Ideal.Quotient.mk_surjective (I := q.asIdeal) ξbar
  have hq2_lt : q.asIdeal ^ 2 < q.asIdeal := by
    refine lt_of_le_of_ne (Ideal.pow_le_self (by norm_num)) fun heq ↦ ?_
    have h_dvd : q.asIdeal ^ 2 ∣ q.asIdeal ^ 1 := by rw [pow_one, heq]
    have hq_unit : q.asIdeal ∣ ⊤ := by
      rw [pow_two, pow_one] at h_dvd
      have h1 : q.asIdeal * q.asIdeal ∣ q.asIdeal * ⊤ := by simpa using h_dvd
      exact (mul_dvd_mul_iff_left q.ne_bot).1 h1
    exact hq_max.ne_top (top_unique (Ideal.dvd_iff_le.1 hq_unit))
  obtain ⟨π₀, hπ₀_mem, hπ₀_not⟩ := IsConcreteLE.exists_of_lt hq2_lt
  let α : 𝓞 k := if Polynomial.aeval ξ P ∈ q.asIdeal ^ 2 then ξ + π₀ else ξ
  have hα_mk : Ideal.Quotient.mk q.asIdeal α = ξbar := by
    dsimp only [α]
    split_ifs
    · rw [map_add, hξ, Ideal.Quotient.eq_zero_iff_mem.2 hπ₀_mem, add_zero]
    · exact hξ
  -- Helper: reducing `Polynomial.aeval a g` modulo `q` equals `Polynomial.aeval (mk a) (g.map cast)`.
  have h_mk_aeval (a : 𝓞 k) (g : ℤ[X]) :
      Ideal.Quotient.mk q.asIdeal (Polynomial.aeval a g) =
        Polynomial.aeval (Ideal.Quotient.mk q.asIdeal a) (g.map (Int.castRingHom (ZMod p))) := by
    induction g using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, eq_intCast, map_mul,
        map_intCast, map_pow]
  have hPξ_mem : Polynomial.aeval ξ P ∈ q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_mk_aeval, hξ, hP_map]
    exact minpoly.aeval (ZMod p) ξbar
  have hP'ξ_not : Polynomial.aeval ξ P.derivative ∉ q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_mk_aeval, hξ, ← Polynomial.derivative_map, hP_map]
    exact hP_deriv_ne
  -- Key property (a): `α` generates `κ` with polynomials of degree `< f`.
  have h_res_gen (x : 𝓞 k) :
      ∃ g : ℤ[X], g.natDegree < f ∧ x - Polynomial.aeval α g ∈ q.asIdeal := by
    obtain ⟨g0, hg0⟩ := h_gen_κ (Ideal.Quotient.mk q.asIdeal x)
    let g1 : (ZMod p)[X] := g0 %ₘ P_min
    have hg1_eval : Polynomial.aeval ξbar g1 = Ideal.Quotient.mk q.asIdeal x := by
      have hdiv := Polynomial.modByMonic_add_div g0 P_min
      have h_ev := congrArg (Polynomial.aeval ξbar) hdiv
      have hP0 : Polynomial.aeval ξbar P_min = 0 := minpoly.aeval (ZMod p) ξbar
      simp only [map_add, map_mul, hP0, zero_mul, add_zero] at h_ev
      exact h_ev.trans hg0
    have hg1_deg : g1.degree < (f : WithBot ℕ) := by
      rw [← hP_deg, ← Polynomial.degree_eq_natDegree hP_monic.ne_zero]
      exact Polynomial.degree_modByMonic_lt g0 hP_monic
    let gZ : ℤ[X] := ∑ j : Fin f, C ((g1.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)
    have hgZ_deg : gZ.natDegree < f := by
      have h_deg_lt : gZ.degree < (f : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt
          (Finset.sup_lt_iff (WithBot.bot_lt_coe f) |>.2 fun j _ ↦ ?_)
        calc (C ((g1.coeff (j : ℕ)).val : ℤ) * X ^ (j : ℕ)).degree
            ≤ (C ((g1.coeff (j : ℕ)).val : ℤ)).degree + (X ^ (j : ℕ)).degree := Polynomial.degree_mul_le _ _
          _ ≤ 0 + (j : ℕ) := by gcongr; exact Polynomial.degree_C_le; simp
          _ < (f : WithBot ℕ) := by rw [zero_add]; exact_mod_cast j.2
      by_cases hg0 : gZ = 0
      · rw [hg0, Polynomial.natDegree_zero]; exact hf_pos
      · rw [Polynomial.degree_eq_natDegree hg0] at h_deg_lt
        exact_mod_cast h_deg_lt
    have hgZ_map : gZ.map (Int.castRingHom (ZMod p)) = g1 := by
      ext n
      simp only [gZ, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Int.coe_castRingHom, Int.cast_natCast, ZMod.natCast_zmod_val]
      have h_sum_coeff :
          (∑ j : Fin f, C (g1.coeff (j : ℕ)) * X ^ (j : ℕ)).coeff n =
            ∑ j : Fin f, if (j : ℕ) = n then g1.coeff (j : ℕ) else 0 := by
        change (Polynomial.lcoeff (ZMod p) n) (∑ j : Fin f, C (g1.coeff (j : ℕ)) * X ^ (j : ℕ)) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (C (g1.coeff (j : ℕ)) * X ^ (j : ℕ)).coeff n = _
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases h : n = (j : ℕ) <;> simp [h, eq_comm]
      rw [h_sum_coeff]
      by_cases hlt : n < f
      · rw [Finset.sum_eq_single ⟨n, hlt⟩ (fun j _ hj ↦ ite_eq_right (fun h ↦ hj (Fin.ext h)))
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega)]
        symm
        exact Polynomial.coeff_eq_zero_of_degree_lt (hg1_deg.trans_le (by exact_mod_cast not_lt.1 hlt))
    refine ⟨gZ, hgZ_deg, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h_mk_aeval, hα_mk, hgZ_map, hg1_eval, sub_self]
  -- Key property (b): `π := P.aeval α ∈ q \ q^2`.
  let π : 𝓞 k := Polynomial.aeval α P
  have hπ_mem : π ∈ q.asIdeal := by
    dsimp only [π]
    rw [← Ideal.Quotient.eq_zero_iff_mem, h_mk_aeval, hα_mk, hP_map]
    exact minpoly.aeval (ZMod p) ξbar
  have hπ_not : π ∉ q.asIdeal ^ 2 := by
    dsimp only [π, α]
    split_ifs with hξ2
    · intro hmem2
      have htaylor := aeval_add_sub_taylor_mem_sq q.asIdeal P ξ π₀ hπ₀_mem
      have hmul_mem : Polynomial.aeval ξ P.derivative * π₀ ∈ q.asIdeal ^ 2 := by
        have h_id : Polynomial.aeval ξ P.derivative * π₀ =
            Polynomial.aeval (ξ + π₀) P - Polynomial.aeval ξ P -
              (Polynomial.aeval (ξ + π₀) P - (Polynomial.aeval ξ P + Polynomial.aeval ξ P.derivative * π₀)) := by
          ring
        rw [h_id]
        exact (q.asIdeal ^ 2).sub_mem ((q.asIdeal ^ 2).sub_mem hmem2 hξ2) htaylor
      have hcop : Ideal.span {Polynomial.aeval ξ P.derivative} ⊔ q.asIdeal = ⊤ := by
        by_contra hne
        have heq := hq_max.eq_of_le hne le_sup_right
        exact hP'ξ_not ((heq ▸ le_sup_left : Ideal.span {Polynomial.aeval ξ P.derivative} ≤ q.asIdeal)
          (Ideal.subset_span rfl))
      have h1_mem : (1 : 𝓞 k) ∈ Ideal.span {Polynomial.aeval ξ P.derivative} ⊔ q.asIdeal :=
        hcop ▸ Submodule.mem_top
      obtain ⟨u₁, hu₁, u₂, hu₂, h1⟩ := Submodule.mem_sup.1 h1_mem
      obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton.1 hu₁
      have hπ₀_in2 : π₀ ∈ q.asIdeal ^ 2 := by
        have h_eq : π₀ = r₁ * (Polynomial.aeval ξ P.derivative * π₀) + u₂ * π₀ := by
          have := congrArg (· * π₀) h1.symm
          simp only [one_mul, add_mul] at this
          linear_combination this
        rw [h_eq, sq]
        exact (q.asIdeal * q.asIdeal).add_mem
          ((q.asIdeal * q.asIdeal).mul_mem_left r₁ (sq q.asIdeal ▸ hmul_mem))
          (Ideal.mul_mem_mul hu₂ hπ₀_mem)
      exact hπ₀_not hπ₀_in2
    · exact hξ2
  -- Helper: any polynomial `g : ℤ[X]` of degree `< e * f` evaluates to a `ℤ`-linear combination of `α^j`.
  have h_poly_span (g : ℤ[X]) (hg : g.natDegree < e * f) :
      ∃ c : Fin (e * f) → ℤ, Polynomial.aeval α g = ∑ j : Fin (e * f), c j • α ^ (j : ℕ) := by
    refine ⟨fun j ↦ g.coeff (j : ℕ), ?_⟩
    rw [Polynomial.aeval_eq_sum_range' hg, ← Fin.sum_univ_eq_sum_range]
  -- Key property (c1): every `x : 𝓞 k` is congruent mod `q^e` to a `ℤ`-combination of `α^j` (`j < e * f`).
  have h_mod_qe (x : 𝓞 k) :
      ∃ c : Fin (e * f) → ℤ, x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) ∈ q.asIdeal ^ e := by
    suffices h_ind : ∀ m : ℕ, m ≤ e →
        ∃ c : Fin (e * f) → ℤ, x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) ∈ q.asIdeal ^ m by
      exact h_ind e le_rfl
    intro m hm
    induction m with
    | zero => exact ⟨0, by simp [pow_zero]⟩
    | succ m ih =>
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hm)
      set y : 𝓞 k := x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ)
      have hy_sup : y ∈ Ideal.span {π ^ m} ⊔ q.asIdeal ^ (m + 1) := by
        rw [span_pow_sup_pow_succ_eq hq_max q.ne_bot hπ_mem hπ_not m]
        exact hc
      obtain ⟨u₁, hu₁, u₂, hu₂, hy_eq⟩ := Submodule.mem_sup.1 hy_sup
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hu₁
      obtain ⟨g, hg_deg, ha_sub⟩ := h_res_gen a
      -- `g * P ^ m` has degree `< f + m * f = (m + 1) * f ≤ e * f`.
      have hdeg_gP : (g * P ^ m).natDegree < e * f := by
        calc (g * P ^ m).natDegree
            ≤ g.natDegree + (P ^ m).natDegree := Polynomial.natDegree_mul_le
          _ ≤ g.natDegree + m * P.natDegree := by grw [Polynomial.natDegree_pow_le]
          _ < f + m * f := by rw [hP_Z_deg]; omega
          _ = (m + 1) * f := by ring
          _ ≤ e * f := Nat.mul_le_mul_right f hm
      obtain ⟨d, hd⟩ := h_poly_span (g * P ^ m) hdeg_gP
      refine ⟨c + d, ?_⟩
      have h_diff :
          x - ∑ j : Fin (e * f), (c + d) j • α ^ (j : ℕ) =
            (a - Polynomial.aeval α g) * π ^ m + u₂ := by
        have h_sum_add :
            ∑ j : Fin (e * f), (c + d) j • α ^ (j : ℕ) =
              (∑ j : Fin (e * f), c j • α ^ (j : ℕ)) + ∑ j : Fin (e * f), d j • α ^ (j : ℕ) := by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        have h_d_eq : ∑ j : Fin (e * f), d j • α ^ (j : ℕ) = Polynomial.aeval α g * π ^ m := by
          rw [← hd, map_mul, map_pow]
        rw [h_sum_add, h_d_eq]
        have hy_def : x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) = π ^ m * a + u₂ := by
          dsimp only [y] at hy_eq
          exact hy_eq.symm
        linear_combination hy_def
      rw [h_diff]
      refine (q.asIdeal ^ (m + 1)).add_mem ?_ hu₂
      rw [pow_succ']
      exact Ideal.mul_mem_mul ha_sub (Ideal.pow_mem_pow hπ_mem m)
  -- Key property (c2): by induction on `r ≤ N`, lift mod `q ^ (r * e)` to `q ^ (N * e)`.
  have h_mod_qNe (N : ℕ) (x : 𝓞 k) :
      ∃ c : Fin (e * f) → ℤ, x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) ∈ q.asIdeal ^ (N * e) := by
    suffices h_ind : ∀ r : ℕ, r ≤ N →
        ∃ c : Fin (e * f) → ℤ, x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) ∈ q.asIdeal ^ (r * e) by
      exact h_ind N le_rfl
    intro r hr
    induction r with
    | zero => exact ⟨0, by simp⟩
    | succ r ih =>
      obtain ⟨c, hc⟩ := ih (Nat.le_of_succ_le hr)
      set y : 𝓞 k := x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ)
      have hy_sup : y ∈ Ideal.span {((p ^ r : ℕ) : 𝓞 k)} ⊔ q.asIdeal ^ (N * e) := by
        rw [span_prime_pow_sup_pow_eq hq (Nat.le_of_succ_le hr)]
        exact hc
      obtain ⟨u₁, hu₁, u₂, hu₂, hy_eq⟩ := Submodule.mem_sup.1 hy_sup
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.1 hu₁
      obtain ⟨d, hd⟩ := h_mod_qe a
      refine ⟨fun j ↦ c j + (p ^ r : ℤ) * d j, ?_⟩
      have h_diff :
          x - ∑ j : Fin (e * f), (c j + (p ^ r : ℤ) * d j) • α ^ (j : ℕ) =
            ((p ^ r : ℕ) : 𝓞 k) * (a - ∑ j : Fin (e * f), d j • α ^ (j : ℕ)) + u₂ := by
        have h_sum :
            ∑ j : Fin (e * f), (c j + (p ^ r : ℤ) * d j) • α ^ (j : ℕ) =
              (∑ j : Fin (e * f), c j • α ^ (j : ℕ)) +
                ((p ^ r : ℕ) : 𝓞 k) * ∑ j : Fin (e * f), d j • α ^ (j : ℕ) := by
          simp_rw [add_smul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_pow, mul_assoc]
        rw [h_sum]
        have hy_def : x - ∑ j : Fin (e * f), c j • α ^ (j : ℕ) = ((p ^ r : ℕ) : 𝓞 k) * a + u₂ := by
          dsimp only [y] at hy_eq
          linear_combination -hy_eq
        linear_combination hy_def
      rw [h_diff]
      have h_pr_mem : ((p ^ r : ℕ) : 𝓞 k) ∈ q.asIdeal ^ (r * e) := by
        have h_le : Ideal.span {((p ^ r : ℕ) : 𝓞 k)} ≤ q.asIdeal ^ (r * e) := by
          rw [← span_prime_pow_sup_pow_eq hq (Nat.le_of_succ_le hr)]
          exact le_sup_left
        exact h_le (Ideal.subset_span rfl)
      have h_u2_mem : u₂ ∈ q.asIdeal ^ ((r + 1) * e) :=
        Ideal.pow_le_pow_right (Nat.mul_le_mul_right e hr) hu₂
      refine (q.asIdeal ^ ((r + 1) * e)).add_mem ?_ h_u2_mem
      rw [Nat.add_mul, one_mul, pow_add]
      exact Ideal.mul_mem_mul h_pr_mem hd
  exact ⟨α, fun x ↦ let ⟨g, _, hg⟩ := h_res_gen x; ⟨g, hg⟩, h_mod_qNe⟩

/-! ## §3. CRT Block-Diagonal Vandermonde Basis & Exact Local Discriminant Factorization (ANY Number Field) -/

/-- The finite place `𝔮 = {x ∈ 𝓞 k | ‖ιₚ (ψ x)‖ < 1}` of ANY number field `k` induced by a
complex embedding `ψ : k →ₐ[ℚ] ℂ` and a `p`-adic place `ιₚ : ℂ →+* ℂ_[p]`. -/
def primeOfEmb (k : Type) [Field k] [NumberField k] (ψ : k →ₐ[ℚ] ℂ)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] : FinPlace k where
  asIdeal :=
    { carrier := {x : 𝓞 k | ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖ < 1}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        simp only [smul_eq_mul, Set.mem_ofPred_eq, map_mul, norm_mul] at hx ⊢
        have hc : ‖(New.ιₚ (ψ (c : k)) : ℂ_[p])‖ ≤ 1 :=
          New.norm_le_one_of_isIntegral (New.ιₚ.comp ψ.toRingHom) c.prop
        calc ‖(New.ιₚ (ψ (c : k)) : ℂ_[p])‖ * ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖
            ≤ 1 * ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg _)
          _ < 1 := by simpa using hx }
  isPrime := by
    refine ⟨?_, fun {x y} hxy ↦ ?_⟩
    · intro htop
      have h1 : ‖(New.ιₚ (ψ ((1 : 𝓞 k) : k)) : ℂ_[p])‖ < 1 := (Ideal.eq_top_iff_one _).1 htop
      simp at h1
    · by_contra h
      push Not at h
      obtain ⟨hx, hy⟩ := h
      have hmul : ‖(New.ιₚ (ψ ((x * y : 𝓞 k) : k)) : ℂ_[p])‖ < 1 := hxy
      simp only [map_mul, norm_mul] at hmul
      have hge : 1 ≤ ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖ * ‖(New.ιₚ (ψ (y : k)) : ℂ_[p])‖ :=
        one_le_mul_of_one_le_of_one_le (not_lt.1 hx) (not_lt.1 hy)
      linarith
  ne_bot := by
    intro hbot
    have hp_mem : (p : 𝓞 k) ∈ ({x : 𝓞 k | ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖ < 1} : Set (𝓞 k)) := by
      simp [New.norm_p_eq_inv, inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt : (1 : ℝ) < p)]
    have hp_zero : (p : 𝓞 k) = 0 := by
      have : (p : 𝓞 k) ∈ (⊥ : Ideal (𝓞 k)) := hbot ▸ hp_mem
      simpa using this
    exact hp.out.ne_zero (Nat.cast_eq_zero.1 hp_zero)

lemma natCast_mem_primeOfEmb (k : Type) [Field k] [NumberField k] (ψ : k →ₐ[ℚ] ℂ)
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    (p : 𝓞 k) ∈ (primeOfEmb k ψ p).asIdeal := by
  change ‖(New.ιₚ (ψ ((p : 𝓞 k) : k)) : ℂ_[p])‖ < 1
  simp [New.norm_p_eq_inv, inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt : (1 : ℝ) < p)]

lemma mem_primeOfEmb_iff (k : Type) [Field k] [NumberField k]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (ψ : k →ₐ[ℚ] ℂ) (x : 𝓞 k) :
    x ∈ (primeOfEmb k ψ p).asIdeal ↔ ‖(New.ιₚ (ψ (x : k)) : ℂ_[p])‖ < 1 :=
  Iff.rfl

/-- The embeddings `ψ : k →ₐ[ℚ] ℂ` lying over a finite place `q : FinPlace k` at `(p, ιₚ)`. -/
def embFiber (k : Type) [Field k] [NumberField k]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] (q : FinPlace k) : Finset (k →ₐ[ℚ] ℂ) :=
  Finset.univ.filter fun ψ : k →ₐ[ℚ] ℂ ↦ primeOfEmb k ψ p = q

/-- If `y ∈ q ^ (N * e_q)` and `ψ ∈ embFiber k p q`, then `‖ιₚ (ψ y)‖ ≤ p ^ (-N)`. -/
lemma norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx
    {k : Type} [Field k] [NumberField k]
    {p : ℕ} [hp : Fact p.Prime] [New.PadicPlace p]
    {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) {N : ℕ} {y : 𝓞 k}
    (hy : y ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ))
    {ψ : k →ₐ[ℚ] ℂ} (hψ : primeOfEmb k ψ p = q) :
    ‖(New.ιₚ (ψ (y : k)) : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ N := by
  let J : Ideal (𝓞 k) := ∏ q' ∈ (finPlacesAbove k p).erase q,
    q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ)
  have hfac : Ideal.span {((p ^ N : ℕ) : 𝓞 k)} =
      q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) * J := by
    rw [Nat.cast_pow, ← Ideal.span_singleton_pow, span_natCast_eq_prod_finPlacesAbove,
      ← Finset.mul_prod_erase _ _ hq, mul_pow, ← pow_mul, mul_comm _ N, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun q' _ ↦ ?_
    rw [← pow_mul, mul_comm]
  have hJ_not_le : ¬(J ≤ q.asIdeal) := by
    intro hle
    have hprime := q.isPrime
    obtain ⟨q', hq', hle'⟩ := (Ideal.IsPrime.prod_le hprime).1 hle
    have hle1 : q'.asIdeal ≤ q.asIdeal := hprime.le_of_pow_le hle'
    have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
    have heq : q'.asIdeal = q.asIdeal := hq'_max.eq_of_le hprime.ne_top hle1
    exact (Finset.mem_erase.1 hq').1 (IsDedekindDomain.HeightOneSpectrum.ext heq)
  obtain ⟨u, hu_J, hu_not_q⟩ := IsConcreteLE.not_le_iff_exists.1 hJ_not_le
  have hu_norm : ‖(New.ιₚ (ψ (u : k)) : ℂ_[p])‖ = 1 := by
    have hle : ‖(New.ιₚ (ψ (u : k)) : ℂ_[p])‖ ≤ 1 :=
      New.norm_le_one_of_isIntegral New.ιₚ (u.2.map ψ.toRingHom.toIntAlgHom)
    have hnot_lt : ¬‖(New.ιₚ (ψ (u : k)) : ℂ_[p])‖ < 1 := by
      rw [← mem_primeOfEmb_iff, hψ]
      exact hu_not_q
    exact le_antisymm hle (not_lt.1 hnot_lt)
  have huy_mem : y * u ∈ Ideal.span {((p ^ N : ℕ) : 𝓞 k)} := by
    rw [hfac]
    exact Ideal.mul_mem_mul hy hu_J
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 huy_mem
  have hz_le : ‖(New.ιₚ (ψ (z : k)) : ℂ_[p])‖ ≤ 1 :=
    New.norm_le_one_of_isIntegral New.ιₚ (z.2.map ψ.toRingHom.toIntAlgHom)
  have h_eq : ψ (u : k) * ψ (y : k) = ((p : ℂ) ^ N) * ψ (z : k) := by
    let φ : 𝓞 k →+* ℂ := ψ.toRingHom.comp (algebraMap (𝓞 k) k)
    have h1 : φ (y * u) = φ (((p ^ N : ℕ) : 𝓞 k) * z) := congrArg φ hz
    simp only [map_mul, Nat.cast_pow, map_pow, map_natCast] at h1
    change φ u * φ y = ((p : ℂ) ^ N) * φ z
    linear_combination h1
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  calc ‖(New.ιₚ (ψ (y : k)) : ℂ_[p])‖
      = 1 * ‖(New.ιₚ (ψ (y : k)) : ℂ_[p])‖ := (one_mul _).symm
    _ = ‖(New.ιₚ (ψ (u : k) * ψ (y : k)) : ℂ_[p])‖ := by rw [map_mul, norm_mul, hu_norm]
    _ = ‖(New.ιₚ (((p : ℂ) ^ N) * ψ (z : k)) : ℂ_[p])‖ := by rw [h_eq]
    _ = ((p : ℝ)⁻¹) ^ N * ‖(New.ιₚ (ψ (z : k)) : ℂ_[p])‖ := by
          rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, New.norm_p_eq_inv]
    _ ≤ ((p : ℝ)⁻¹) ^ N := mul_le_of_le_one_right (pow_nonneg (inv_nonneg.2 hp_pos.le) N) hz_le

/-- Chinese Remainder Theorem idempotents for the pairwise coprime ideals
`I_q = q ^ (N * e_q)` (`q ∈ finPlacesAbove k p`). -/
lemma exists_crt_idempotents {k : Type} [Field k] [NumberField k]
    {p : ℕ} [Fact p.Prime] (N : ℕ) :
    ∃ g : FinPlace k → 𝓞 k,
      ∀ q ∈ finPlacesAbove k p,
        g q - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ finPlacesAbove k p, q' ≠ q →
          g q ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
  have h_one (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
      ∃ g : 𝓞 k,
        g - 1 ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) ∧
        ∀ q' ∈ finPlacesAbove k p, q' ≠ q →
          g ∈ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
    let I_q : Ideal (𝓞 k) := q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)
    let J_q : Ideal (𝓞 k) := ∏ q' ∈ (finPlacesAbove k p).erase q,
      q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ)
    have hcop : IsCoprime I_q J_q := by
      refine IsCoprime.prod_right fun q' hq' ↦ ?_
      have hne : q' ≠ q := (Finset.mem_erase.1 hq').1
      have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
      have hq'_max : q'.asIdeal.IsMaximal := q'.isPrime.isMaximal q'.ne_bot
      have h_ne_id : q.asIdeal ≠ q'.asIdeal := fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h.symm)
      have h1 : IsCoprime q.asIdeal q'.asIdeal :=
        Ideal.isCoprime_iff_sup_eq.2 (hq_max.coprime_of_ne hq'_max h_ne_id)
      exact h1.pow_left.pow_right
    have hsup : I_q ⊔ J_q = ⊤ := Ideal.isCoprime_iff_sup_eq.1 hcop
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hsup ▸ Submodule.mem_top : (1 : 𝓞 k) ∈ I_q ⊔ J_q)
    refine ⟨v, ?_, fun q' hq' hne ↦ ?_⟩
    · have h_eq : v - 1 = -u := by linear_combination huv
      rw [h_eq]
      exact I_q.neg_mem hu
    · have hle : J_q ≤ q'.asIdeal ^ (N * q'.asIdeal.ramificationIdx ℤ) := by
        have hmem : q' ∈ (finPlacesAbove k p).erase q := Finset.mem_erase.2 ⟨hne, hq'⟩
        dsimp only [J_q]
        rw [← Finset.mul_prod_erase _ _ hmem]
        exact Ideal.mul_le_left
      exact hle hv
  refine ⟨fun q ↦ if hq : q ∈ finPlacesAbove k p then (h_one q hq).choose else 0,
    fun q hq ↦ ?_⟩
  simp only [dite_eq_left hq]
  exact (h_one q hq).choose_spec

/-- **Main Local Discriminant Factorization for EVERY Totally Real Number Field `k`:**
at EVERY prime `p` and `p`-adic place `ιₚ`, there exists a family `α : FinPlace k → 𝓞 k` such that:
1. for every `q ∈ finPlacesAbove k p`, `α q` generates `𝓞 k ⧸ q.asIdeal` over `𝔽_p`;
2. the product of `‖ιₚ (ψ₁ (α q) - ψ₂ (α q))‖` over all `q ∈ finPlacesAbove k p` and distinct
   embeddings `ψ₁ ≠ ψ₂ ∈ embFiber k p q` equals `‖(NumberField.discr k : ℂ_[p])‖` EXACTLY! -/
theorem exists_local_disc_generators (k : Type) [Field k] [NumberField k]
    (p : ℕ) [hp : Fact p.Prime] [New.PadicPlace p] :
    ∃ α : FinPlace k → 𝓞 k,
      (∀ q ∈ finPlacesAbove k p, ∀ x : 𝓞 k, ∃ g : ℤ[X], x - Polynomial.aeval (α q) g ∈ q.asIdeal) ∧
      (∏ q ∈ finPlacesAbove k p,
        ∏ ψ₁ ∈ embFiber k p q, ∏ ψ₂ ∈ (embFiber k p q).erase ψ₁,
          ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖) =
        ‖(NumberField.discr k : ℂ_[p])‖ ∧
      (∀ q ∈ finPlacesAbove k p, (embFiber k p q).card = q.localDeg) ∧
      (∀ q ∈ finPlacesAbove k p, ∀ (N : ℕ) (x : 𝓞 k),
        ∃ c : Fin q.localDeg → ℤ,
          x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
            q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) := by
  -- Step 1: Choose local monogenic generators `α q` for all `q ∈ finPlacesAbove k p`.
  let α : FinPlace k → 𝓞 k := fun q ↦
    if hq : q ∈ finPlacesAbove k p then (exists_local_monogenic_gen (k := k) (p := p) hq).choose else 0
  have hα_res (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
      ∀ x : 𝓞 k, ∃ g : ℤ[X], x - Polynomial.aeval (α q) g ∈ q.asIdeal := by
    dsimp only [α]; rw [dite_eq_left hq]
    exact (exists_local_monogenic_gen (k := k) (p := p) hq).choose_spec.1
  have hα_span (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) (N : ℕ) (x : 𝓞 k) :
      ∃ c : Fin q.localDeg → ℤ,
        x - ∑ j : Fin q.localDeg, c j • (α q) ^ (j : ℕ) ∈
          q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
    dsimp only [α]; rw [dite_eq_left hq]
    exact (exists_local_monogenic_gen (k := k) (p := p) hq).choose_spec.2 N x
  suffices h_both :
      (∏ q ∈ finPlacesAbove k p,
        ∏ ψ₁ ∈ embFiber k p q, ∏ ψ₂ ∈ (embFiber k p q).erase ψ₁,
          ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖) =
        ‖(NumberField.discr k : ℂ_[p])‖ ∧
      (∀ q ∈ finPlacesAbove k p, (embFiber k p q).card = q.localDeg) from
    ⟨α, hα_res, h_both.1, h_both.2, hα_span⟩
  -- Step 2: Fix `N = v_p(|discr k|) + 1` and build the CRT `ℤ_(p)`-basis `v ⟨q, j⟩ = g q * α q ^ j`.
  let N : ℕ := (NumberField.discr k).natAbs.factorization p + 1
  have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨g, hg⟩ := exists_crt_idempotents (k := k) (p := p) N
  let Idx := Σ q : finPlacesAbove k p, Fin q.1.localDeg
  let v : Idx → 𝓞 k := fun x ↦ g x.1.1 * (α x.1.1) ^ (x.2 : ℕ)
  -- Check `Fintype.card Idx = Module.finrank ℚ k = Fintype.card (k →ₐ[ℚ] ℂ)`.
  have hcard_Idx : Fintype.card Idx = Module.finrank ℚ k := by
    dsimp only [Idx]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h_att : ∑ q : finPlacesAbove k p, q.1.localDeg =
        ∑ q ∈ finPlacesAbove k p, q.localDeg :=
      Finset.sum_coe_sort (finPlacesAbove k p) (fun q ↦ q.localDeg)
    rw [h_att]
    exact New.sum_localDeg_eq_finrank k hp.out
  -- Step 3: `v` spans `𝓞 k` modulo `p 𝓞 k`, hence its integer change-of-basis matrix `M` has `p ∤ det M`.
  have hv_span_mod_p (x : 𝓞 k) :
      ∃ c : Idx → ℤ, x - ∑ i : Idx, c i • v i ∈ Ideal.span {(p : 𝓞 k)} := by
    choose c_loc hc_loc using fun q : finPlacesAbove k p ↦ hα_span q.1 q.2 N x
    refine ⟨fun i ↦ c_loc i.1 i.2, ?_⟩
    have h_in_each (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
        x - ∑ i : Idx, c_loc i.1 i.2 • v i ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
      -- Split `∑ i : Idx` into the `q`-fiber and all other fibers `q' ≠ q`.
      have h_split :
          ∑ i : Idx, c_loc i.1 i.2 • v i =
            g q * (∑ j : Fin q.localDeg, c_loc ⟨q, hq⟩ j • (α q) ^ (j : ℕ)) +
            ∑ q' ∈ (Finset.univ : Finset (finPlacesAbove k p)).erase ⟨q, hq⟩,
              g q'.1 * (∑ j : Fin q'.1.localDeg, c_loc q' j • (α q'.1) ^ (j : ℕ)) := by
        dsimp only [Idx, v]
        rw [Fintype.sum_sigma, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨q, hq⟩)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [zsmul_eq_mul]; ring
        · refine Finset.sum_congr rfl fun q' _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [zsmul_eq_mul]; ring
      rw [h_split]
      set S_q := ∑ j : Fin q.localDeg, c_loc ⟨q, hq⟩ j • (α q) ^ (j : ℕ)
      have h_id :
          x - (g q * S_q +
              ∑ q' ∈ (Finset.univ : Finset (finPlacesAbove k p)).erase ⟨q, hq⟩,
                g q'.1 * (∑ j : Fin q'.1.localDeg, c_loc q' j • (α q'.1) ^ (j : ℕ))) =
            (x - S_q) - (g q - 1) * S_q -
              ∑ q' ∈ (Finset.univ : Finset (finPlacesAbove k p)).erase ⟨q, hq⟩,
                g q'.1 * (∑ j : Fin q'.1.localDeg, c_loc q' j • (α q'.1) ^ (j : ℕ)) := by
        ring
      rw [h_id]
      refine (q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)).sub_mem
        ((q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)).sub_mem (hc_loc ⟨q, hq⟩)
          (Ideal.mul_mem_right _ _ (hg q hq).1)) ?_
      refine Submodule.sum_mem _ fun q' hq' ↦ ?_
      have hne : q'.1 ≠ q := fun h ↦ (Finset.mem_erase.1 hq').1 (Subtype.ext h)
      exact Ideal.mul_mem_right _ _ ((hg q'.1 q'.2).2 q hq hne.symm)
    -- Intersection of pairwise coprime ideals `q ^ (N * e_q)` equals their product `= (p ^ N) ≤ (p)`.
    have h_in_prod :
        x - ∑ i : Idx, c_loc i.1 i.2 • v i ∈
          ∏ q ∈ finPlacesAbove k p, q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
      have h_mem_prod : ∀ (s : Finset (FinPlace k)), (∀ q ∈ s, q ∈ finPlacesAbove k p) →
          ∀ y : 𝓞 k, (∀ q ∈ s, y ∈ q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) →
          y ∈ ∏ q ∈ s, q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ) := by
        intro s hs y hy
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          have hcop : IsCoprime (a.asIdeal ^ (N * a.asIdeal.ramificationIdx ℤ))
              (∏ q ∈ s, q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) := by
            refine IsCoprime.prod_right fun q hq ↦ ?_
            have hne : a ≠ q := fun h ↦ ha (h ▸ hq)
            have ha_max : a.asIdeal.IsMaximal := a.isPrime.isMaximal a.ne_bot
            have hq_max : q.asIdeal.IsMaximal := q.isPrime.isMaximal q.ne_bot
            have h1 : IsCoprime a.asIdeal q.asIdeal :=
              Ideal.isCoprime_iff_sup_eq.2 (ha_max.coprime_of_ne hq_max
                (fun h ↦ hne (IsDedekindDomain.HeightOneSpectrum.ext h)))
            exact h1.pow_left.pow_right
          rw [Ideal.mul_eq_inf_of_isCoprime hcop]
          exact ⟨hy a (Finset.mem_insert_self a s),
            ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))
              (fun q hq ↦ hy q (Finset.mem_insert_of_mem hq))⟩
      exact h_mem_prod (finPlacesAbove k p) (fun _ h ↦ h) _ h_in_each
    have h_le_p :
        (∏ q ∈ finPlacesAbove k p, q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) ≤
          Ideal.span {(p : 𝓞 k)} := by
      rw [span_natCast_eq_prod_finPlacesAbove]
      have h_pow_eq :
          (∏ q ∈ finPlacesAbove k p, q.asIdeal ^ (N * q.asIdeal.ramificationIdx ℤ)) =
            (∏ q ∈ finPlacesAbove k p, q.asIdeal ^ q.asIdeal.ramificationIdx ℤ) ^ N := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        rw [← pow_mul, mul_comm]
      rw [h_pow_eq]
      exact Ideal.pow_le_self (by omega)
    exact h_le_p h_in_prod
  -- Express `v` in terms of `b₀' : Basis Idx ℤ (𝓞 k)` and prove `‖(M.det : ℂ_[p])‖ = 1`.
  let b₀ := RingOfIntegers.basis k
  have hcard_b₀ : Fintype.card Idx = Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k)) := by
    rw [hcard_Idx, ← RingOfIntegers.rank k, Module.finrank_eq_card_basis b₀]
  let e_b₀ := Fintype.equivOfCardEq hcard_b₀
  let b₀' : Module.Basis Idx ℤ (𝓞 k) := b₀.reindex e_b₀.symm
  let M : Matrix Idx Idx ℤ := Matrix.of fun i j ↦ b₀'.repr (v j) i
  have hM_det_norm : ‖(M.det : ℂ_[p])‖ = 1 := by
    -- `M.map (Int.castRingHom (ZMod p))` is surjective as a `ZMod p`-linear map, hence invertible!
    let M_p : Matrix Idx Idx (ZMod p) := M.map (Int.castRingHom (ZMod p))
    have h_sum_apply (f : Idx → Idx →₀ ℤ) (i : Idx) :
        (∑ j : Idx, f j) i = ∑ j : Idx, f j i := by
      suffices h : ∀ s : Finset Idx, (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i from h Finset.univ
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    have hMp_surj : Function.Surjective M_p.mulVec := by
      intro w
      let x : 𝓞 k := ∑ i : Idx, (w i).val • b₀' i
      obtain ⟨c, hc⟩ := hv_span_mod_p x
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hc
      refine ⟨fun j ↦ (c j : ZMod p), ?_⟩
      ext i
      have h_coord : b₀'.repr (x - ∑ j : Idx, c j • v j) i = (p : ℤ) * b₀'.repr z i := by
        rw [hz, show (p : 𝓞 k) * z = (p : ℤ) • z by simp [zsmul_eq_mul], map_zsmul,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h_lhs : b₀'.repr (x - ∑ j : Idx, c j • v j) i =
          ((w i).val : ℤ) - ∑ j : Idx, M i j * c j := by
        rw [map_sub, Finsupp.coe_sub, Pi.sub_apply]
        congr 1
        · dsimp only [x]
          rw [map_sum, h_sum_apply]
          simp only [map_nsmul, Finsupp.coe_smul, Pi.smul_apply,
            Module.Basis.repr_self, Finsupp.single_apply]
          simp
        · rw [map_sum, h_sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
      have h_mod : ((((w i).val : ℤ) - ∑ j : Idx, M i j * c j : ℤ) : ZMod p) = 0 := by
        rw [← h_lhs, h_coord, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
      simp only [Matrix.mulVec, dotProduct, M_p, Matrix.map_apply, Int.coe_castRingHom]
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_sum,
        Int.cast_mul] at h_mod
      linear_combination -h_mod
    have hMp_bij : Function.Bijective M_p.mulVec :=
      ⟨Finite.injective_iff_surjective.2 hMp_surj, hMp_surj⟩
    have hMp_det_ne : M_p.det ≠ 0 := by
      intro h0
      have h_not_unit : ¬IsUnit M_p.det := by rw [h0]; exact not_isUnit_zero
      let f : (Idx → ZMod p) ≃ₗ[ZMod p] (Idx → ZMod p) :=
        LinearEquiv.ofBijective M_p.mulVecLin hMp_bij
      have h_inv : M_p * LinearMap.toMatrix' f.symm.toLinearMap = 1 := by
        ext i j
        let ej : Idx → ZMod p := Pi.single j 1
        have h1 : (M_p.mulVecLin (f.symm ej)) i = ej i := congrFun (f.apply_symm_apply ej) i
        simpa [Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ej,
          LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply] using h1
      have h_det_unit : IsUnit M_p.det :=
        isUnit_iff_exists_inv.2 ⟨(LinearMap.toMatrix' f.symm.toLinearMap).det, by
          rw [← Matrix.det_mul, h_inv, Matrix.det_one]⟩
      exact h_not_unit h_det_unit
    have h_not_dvd : ¬(p : ℤ) ∣ M.det := by
      intro hdvd
      apply hMp_det_ne
      have h1 : M_p.det = (M.det : ZMod p) := ((Int.castRingHom (ZMod p)).map_det M).symm
      rw [h1, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    have h_cop : p.Coprime M.det.natAbs :=
      hp.out.coprime_iff_not_dvd.2 fun h ↦ h_not_dvd (Int.natCast_dvd.2 h)
    have h_nat : ‖(M.det : ℂ_[p])‖ = ‖(M.det.natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq M.det with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [h_nat]
    exact h_cop.norm_natCast_eq_one ℂ_[p]
  -- Step 4: Compare `E_v` (`ιₚ (ψ (v i))`) and block-diagonal Vandermonde `E_block`.
  have hcard_emb : Fintype.card Idx = Fintype.card (k →ₐ[ℚ] ℂ) := by
    rw [hcard_Idx, AlgHom.card ℚ k ℂ]
  let e_emb : Idx ≃ (k →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard_emb
  let E_v : Matrix Idx Idx ℂ_[p] := Matrix.of fun i j ↦ New.ιₚ (e_emb i (v j : k))
  let E_block : Matrix Idx Idx ℂ_[p] := Matrix.of fun i j ↦
    if primeOfEmb k (e_emb i) p = j.1.1 then
      New.ιₚ (e_emb i (α j.1.1 : k) ^ (j.2 : ℕ))
    else 0
  have hEv_det_sq : ‖E_v.det‖ ^ 2 = ‖(NumberField.discr k : ℂ_[p])‖ := by
    let b₀'Q : Module.Basis Idx ℚ k := b₀'.localizationLocalization ℚ (nonZeroDivisors ℤ) k
    have h_discr_b₀' : Algebra.discr ℤ b₀' = NumberField.discr k := by
      dsimp only [b₀', NumberField.discr, b₀]
      rw [Module.Basis.coe_reindex]
      exact Algebra.discr_reindex ℤ (RingOfIntegers.basis k) e_b₀.symm
    have h_discr_C :
        (NumberField.discr k : ℂ) = (Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).det ^ 2 := by
      have h1 : (NumberField.discr k : ℚ) = Algebra.discr ℚ b₀'Q := by
        rw [← h_discr_b₀']
        exact (Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) k b₀').symm
      have h1c := congrArg (algebraMap ℚ ℂ) h1
      simpa only [map_intCast] using
        h1c.trans (Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b₀'Q e_emb)
    have h_Ev_eq :
        E_v = ((Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).transpose).map New.ιₚ *
          M.map (Int.castRingHom ℂ_[p]) := by
      ext i j
      simp only [E_v, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply,
        Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, Algebra.embeddingsMatrix_apply,
        b₀'Q, Module.Basis.localizationLocalization_apply, M, Int.coe_castRingHom]
      have hrepr := (Module.Basis.sum_repr b₀' (v j)).symm
      change New.ιₚ ((e_emb i) (algebraMap (𝓞 k) k (v j))) = _
      conv_lhs => rw [hrepr]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, map_mul, map_intCast, mul_comm]
    have h_det_Ev :
        E_v.det = New.ιₚ (Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).det * (M.det : ℂ_[p]) := by
      have h1 : (((Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).transpose).map New.ιₚ).det =
          New.ιₚ (Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).det := by
        rw [← Matrix.det_transpose (Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb)]
        exact (New.ιₚ.map_det ((Algebra.embeddingsMatrixReindex ℚ ℂ b₀'Q e_emb).transpose)).symm
      have h2 : (M.map (Int.castRingHom ℂ_[p])).det = (M.det : ℂ_[p]) :=
        ((Int.castRingHom ℂ_[p]).map_det M).symm
      rw [h_Ev_eq, Matrix.det_mul, h1, h2]
    rw [h_det_Ev, norm_mul, hM_det_norm, mul_one, ← norm_pow, ← map_pow, ← h_discr_C, map_intCast]
  -- Entrywise bounds and perturbation bound `‖E_v.det - E_block.det‖ ≤ p ^ (-N)`.
  have hEv_le (i j : Idx) : ‖E_v i j‖ ≤ 1 :=
    New.norm_le_one_of_isIntegral New.ιₚ ((v j).2.map (e_emb i).toRingHom.toIntAlgHom)
  have hEb_le (i j : Idx) : ‖E_block i j‖ ≤ 1 := by
    simp only [E_block, Matrix.of_apply]
    split_ifs
    · rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        (New.norm_le_one_of_isIntegral New.ιₚ ((α j.1.1).2.map (e_emb i).toRingHom.toIntAlgHom))
    · simp
  have hdiff_le (i j : Idx) : ‖E_v i j - E_block i j‖ ≤ ((p : ℝ)⁻¹) ^ N := by
    simp only [E_v, E_block, Matrix.of_apply, v]
    have hα_le : ‖(New.ιₚ (e_emb i (α j.1.1 : k) ^ (j.2 : ℕ)) : ℂ_[p])‖ ≤ 1 := by
      rw [map_pow, norm_pow]
      exact pow_le_one₀ (norm_nonneg _)
        (New.norm_le_one_of_isIntegral New.ιₚ ((α j.1.1).2.map (e_emb i).toRingHom.toIntAlgHom))
    by_cases hq : primeOfEmb k (e_emb i) p = j.1.1
    · rw [ite_eq_left hq]
      have h_sub : New.ιₚ (e_emb i ((g j.1.1 * (α j.1.1) ^ (j.2 : ℕ) : 𝓞 k) : k)) -
          New.ιₚ (e_emb i (α j.1.1 : k) ^ (j.2 : ℕ)) =
          New.ιₚ (e_emb i ((g j.1.1 - 1 : 𝓞 k) : k)) * New.ιₚ (e_emb i (α j.1.1 : k) ^ (j.2 : ℕ)) := by
        change New.ιₚ (e_emb i (algebraMap (𝓞 k) k (g j.1.1 * (α j.1.1) ^ (j.2 : ℕ)))) -
            New.ιₚ (e_emb i (algebraMap (𝓞 k) k (α j.1.1)) ^ (j.2 : ℕ)) =
          New.ιₚ (e_emb i (algebraMap (𝓞 k) k (g j.1.1 - 1))) *
            New.ιₚ (e_emb i (algebraMap (𝓞 k) k (α j.1.1)) ^ (j.2 : ℕ))
        simp only [map_mul, map_pow, map_sub, map_one]
        ring
      rw [h_sub, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans
        (norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx j.1.2 (hg j.1.1 j.1.2).1 hq)
    · rw [ite_eq_right hq, sub_zero]
      set q' := primeOfEmb k (e_emb i) p
      have hq'_mem : q' ∈ finPlacesAbove k p :=
        (mem_finPlacesAbove_iff hp.out).2 (natCast_mem_primeOfEmb k (e_emb i) p)
      have h_mul : New.ιₚ (e_emb i ((g j.1.1 * (α j.1.1) ^ (j.2 : ℕ) : 𝓞 k) : k)) =
          New.ιₚ (e_emb i (g j.1.1 : k)) * New.ιₚ (e_emb i (α j.1.1 : k) ^ (j.2 : ℕ)) := by
        change New.ιₚ (e_emb i (algebraMap (𝓞 k) k (g j.1.1 * (α j.1.1) ^ (j.2 : ℕ)))) = _
        simp only [map_mul, map_pow]
      rw [h_mul, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hα_le).trans
        (norm_iota_le_pow_inv_of_mem_pow_mul_ramificationIdx hq'_mem
          ((hg j.1.1 j.1.2).2 q' hq'_mem hq) rfl)
  have hdet_diff : ‖E_v.det - E_block.det‖ ≤ ((p : ℝ)⁻¹) ^ N :=
    norm_det_sub_det_le (by positivity) hEv_le hEb_le hdiff_le
  -- Since `((p : ℝ)⁻¹) ^ N < ‖E_v.det‖`, we get `‖E_block.det‖ = ‖E_v.det‖`!
  have h_discr_norm :
      ‖(NumberField.discr k : ℂ_[p])‖ =
        ((p : ℝ)⁻¹) ^ (NumberField.discr k).natAbs.factorization p := by
    have h_nat : ‖(NumberField.discr k : ℂ_[p])‖ = ‖((NumberField.discr k).natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [h_nat]
    have hne : (NumberField.discr k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
    have h_fac : (NumberField.discr k).natAbs =
        p ^ (NumberField.discr k).natAbs.factorization p *
          ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm
    have h_cop : p.Coprime
        ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) := by
      rw [hp.out.coprime_iff_not_dvd]
      intro hdvd
      have h_pow_dvd : p ^ ((NumberField.discr k).natAbs.factorization p + 1) ∣
          (NumberField.discr k).natAbs := by
        rw [pow_succ]
        conv_rhs => rw [h_fac]
        exact mul_dvd_mul_left _ hdvd
      have h_le := (hp.out.pow_dvd_iff_le_factorization hne).1 h_pow_dvd
      omega
    conv_lhs => rw [h_fac]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, h_cop.norm_natCast_eq_one ℂ_[p],
      mul_one, New.norm_p_eq_inv]
  have h_lt_Ev : ((p : ℝ)⁻¹) ^ N < ‖E_v.det‖ := by
    have hp1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by positivity)
    have h_sq_lt : (((p : ℝ)⁻¹) ^ N) ^ 2 < ‖E_v.det‖ ^ 2 := by
      rw [hEv_det_sq, h_discr_norm, ← pow_mul]
      have hexp : (NumberField.discr k).natAbs.factorization p < N * 2 := by dsimp only [N]; omega
      exact pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt hexp
    nlinarith [norm_nonneg E_v.det, pow_nonneg hinv_pos.le N]
  have hEb_det_eq : ‖E_block.det‖ = ‖E_v.det‖ := by
    have h1 : E_block.det = E_v.det + (E_block.det - E_v.det) := by ring
    have h_sub_lt : ‖E_block.det - E_v.det‖ < ‖E_v.det‖ := by
      rw [← norm_neg, neg_sub]
      exact hdet_diff.trans_lt h_lt_Ev
    have h_le : ‖E_block.det‖ ≤ ‖E_v.det‖ := by
      rw [h1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h_sub_lt.le)
    have h_ge : ‖E_v.det‖ ≤ ‖E_block.det‖ := by
      by_contra hlt
      push Not at hlt
      have h2 : E_v.det = E_block.det + (E_v.det - E_block.det) := by ring
      have h_le' : ‖E_v.det‖ ≤ max ‖E_block.det‖ ‖E_v.det - E_block.det‖ := by
        conv_lhs => rw [h2]
        exact IsUltrametricDist.norm_add_le_max _ _
      have hmax_lt : max ‖E_block.det‖ ‖E_v.det - E_block.det‖ < ‖E_v.det‖ :=
        max_lt hlt (hdet_diff.trans_lt h_lt_Ev)
      linarith
    exact le_antisymm h_le h_ge
  have hEb_det_ne : E_block.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hEb_det_eq
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
    have hpos : 0 < ‖E_v.det‖ := (pow_pos (inv_pos.2 hp_pos) N).trans h_lt_Ev
    linarith
  -- Step 5: From `E_block.det ≠ 0`, deduce `(embFiber k p q).card = q.localDeg` for EVERY `q ∣ p`!
  have h_fiber_card (q : FinPlace k) (hq : q ∈ finPlacesAbove k p) :
      (embFiber k p q).card = q.localDeg := by
    have h_le_each (q' : FinPlace k) (hq' : q' ∈ finPlacesAbove k p) :
        q'.localDeg ≤ (embFiber k p q').card := by
      by_contra hlt
      push Not at hlt
      let rows_q' : Finset Idx := Finset.univ.filter fun i : Idx ↦
        primeOfEmb k (e_emb i) p = q'
      have hcard_rows : rows_q'.card = (embFiber k p q').card := by
        refine Finset.card_bij (fun i _ ↦ e_emb i)
          (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
          (fun _ _ _ _ h ↦ e_emb.injective h)
          (fun ψ hψ ↦ ⟨e_emb.symm ψ, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.1 hψ).2⟩, e_emb.apply_symm_apply ψ⟩)
      let L : (Fin q'.localDeg → ℂ_[p]) →ₗ[ℂ_[p]] (rows_q' → ℂ_[p]) :=
        { toFun := fun u r ↦ ∑ j : Fin q'.localDeg, E_block r.1 ⟨⟨q', hq'⟩, j⟩ * u j
          map_add' := fun u₁ u₂ ↦ by ext r; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a u ↦ by ext r; simp [Finset.mul_sum]; congr 1; ext j; ring }
      have hdim_lt : Module.finrank ℂ_[p] (rows_q' → ℂ_[p]) < Module.finrank ℂ_[p] (Fin q'.localDeg → ℂ_[p]) := by
        rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_fin, hcard_rows]
        exact hlt
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt hdim_lt)
      let c : Idx → ℂ_[p] := fun j ↦
        if h : j.1 = ⟨q', hq'⟩ then u (Fin.cast (congrArg (fun z : finPlacesAbove k p ↦ z.1.localDeg) h) j.2)
        else 0
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hu_ne
        ext j
        have := congrFun hc0 ⟨⟨q', hq'⟩, j⟩
        simpa [c] using this
      have h_mulVec : E_block.mulVec c = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        have h_sum_c : ∑ j : Idx, E_block i j * c j =
            ∑ j : Fin q'.localDeg, E_block i ⟨⟨q', hq'⟩, j⟩ * u j := by
          dsimp only [Idx]
          rw [Fintype.sum_sigma]
          rw [Finset.sum_eq_single ⟨q', hq'⟩
            (fun q'' _ hne ↦ Finset.sum_eq_zero fun j _ ↦ by simp [c, hne])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun j _ ↦ by simp [c]
        rw [h_sum_c]
        by_cases hi : i ∈ rows_q'
        · have h0 : L u ⟨i, hi⟩ = 0 := congrFun (LinearMap.mem_ker.1 hu_ker) ⟨i, hi⟩
          exact h0
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hne : primeOfEmb k (e_emb i) p ≠ q' := by
            intro heq; exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩)
          simp only [E_block, Matrix.of_apply, ite_eq_right hne, zero_mul]
      exact hc_ne (Matrix.eq_zero_of_mulVec_eq_zero hEb_det_ne h_mulVec)
    have h_sum_fibers :
        ∑ q' ∈ finPlacesAbove k p, (embFiber k p q').card = ∑ q' ∈ finPlacesAbove k p, q'.localDeg := by
      rw [New.sum_localDeg_eq_finrank k hp.out, ← AlgHom.card ℚ k ℂ, ← Finset.card_univ]
      rw [← Finset.card_biUnion]
      · congr 1
        ext ψ
        simp only [Finset.mem_biUnion, embFiber, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨YuanZhangDisc.primeOfEmb k ψ p,
          (mem_finPlacesAbove_iff hp.out).2 (YuanZhangDisc.natCast_mem_primeOfEmb k ψ p),
          rfl⟩
      · intro q₁ _ q₂ _ hne
        exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    by_contra hne
    have hgt : q.localDeg < (embFiber k p q).card := lt_of_le_of_ne (h_le_each q hq) (Ne.symm hne)
    have h_strict :
        ∑ q' ∈ finPlacesAbove k p, q'.localDeg < ∑ q' ∈ finPlacesAbove k p, (embFiber k p q').card :=
      Finset.sum_lt_sum (fun q' hq' ↦ h_le_each q' hq') ⟨q, hq, hgt⟩
    omega
  -- Step 6: Reindex rows of `E_block` onto `Idx` by fiber bijections and compute `‖E_block.det‖ ^ 2`!
  let fibEquiv (q : finPlacesAbove k p) : Fin q.1.localDeg ≃ embFiber k p q.1 :=
    (Fintype.equivOfCardEq (show Fintype.card (Fin q.1.localDeg) = Fintype.card (embFiber k p q.1) by
      rw [Fintype.card_coe, Fintype.card_fin, h_fiber_card q.1 q.2]))
  let rowEquiv : Idx ≃ (k →ₐ[ℚ] ℂ) :=
    { toFun := fun ⟨q, j⟩ ↦ (fibEquiv q j).1
      invFun := fun ψ ↦
        let q : finPlacesAbove k p :=
          ⟨YuanZhangDisc.primeOfEmb k ψ p,
            (mem_finPlacesAbove_iff hp.out).2 (YuanZhangDisc.natCast_mem_primeOfEmb k ψ p)⟩
        ⟨q, (fibEquiv q).symm ⟨ψ, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩⟩
      left_inv := fun ⟨q, j⟩ ↦ by
        have hq_eq : primeOfEmb k (fibEquiv q j).1 p = q.1 :=
          (Finset.mem_filter.1 (fibEquiv q j).2).2
        have hq_sub :
            (⟨primeOfEmb k (fibEquiv q j).1 p,
              (mem_finPlacesAbove_iff hp.out).2
                (natCast_mem_primeOfEmb k (fibEquiv q j).1 p)⟩ :
              finPlacesAbove k p) = q := Subtype.ext hq_eq
        have h_dep : ∀ (q₁ q₂ : finPlacesAbove k p) (hq : q₁ = q₂) (j₁ : Fin q₁.1.localDeg)
            (j₂ : Fin q₂.1.localDeg), (fibEquiv q₁ j₁).1 = (fibEquiv q₂ j₂).1 →
            (⟨q₁, j₁⟩ : Idx) = ⟨q₂, j₂⟩ := by
          rintro q₁ _ rfl j₁ j₂ h
          exact congrArg (Sigma.mk q₁) ((fibEquiv q₁).injective (Subtype.ext h))
        refine h_dep _ _ hq_sub _ _ ?_
        exact congrArg Subtype.val ((fibEquiv _).apply_symm_apply ⟨(fibEquiv q j).1, _⟩)
      right_inv := fun ψ ↦ by
        exact congrArg Subtype.val ((fibEquiv _).apply_symm_apply ⟨ψ, _⟩) }
  let permRow : Equiv.Perm Idx := rowEquiv.trans e_emb.symm
  have hEb_sub :
      (E_block.submatrix permRow (Equiv.refl Idx)).det =
        ∏ q : finPlacesAbove k p,
          (Matrix.vandermonde (fun j : Fin q.1.localDeg ↦
            (New.ιₚ ((fibEquiv q j).1 (α q.1 : k)) : ℂ_[p]))).det := by
    have h_mat_eq :
        E_block.submatrix permRow (Equiv.refl Idx) =
          Matrix.of fun (x y : Idx) ↦
            if h : x.1 = y.1 then
              (Matrix.vandermonde (fun j : Fin x.1.1.localDeg ↦
                (New.ιₚ ((fibEquiv x.1 j).1 (α x.1.1 : k)) : ℂ_[p]))) x.2 (h ▸ y.2)
            else 0 := by
      ext ⟨q₁, j₁⟩ ⟨q₂, j₂⟩
      simp only [Matrix.submatrix_apply, Equiv.refl_apply, permRow, Equiv.trans_apply,
        Equiv.apply_symm_apply, E_block, Matrix.of_apply, rowEquiv, Equiv.coe_fn_mk]
      have hx_q : primeOfEmb k (fibEquiv q₁ j₁).1 p = q₁.1 :=
        (Finset.mem_filter.1 (fibEquiv q₁ j₁).2).2
      rw [hx_q]
      by_cases h : q₁ = q₂
      · subst h
        simp [Matrix.vandermonde_apply, map_pow]
      · have hne : q₁.1 ≠ q₂.1 := fun h1 ↦ h (Subtype.ext h1)
        simp [h, hne]
    rw [h_mat_eq]
    exact det_sigmaBlockDiagonal (fun q : finPlacesAbove k p ↦
      Matrix.vandermonde (fun j : Fin q.1.localDeg ↦
        (New.ιₚ ((fibEquiv q j).1 (α q.1 : k)) : ℂ_[p])))
  have h_norm_sub : ‖(E_block.submatrix permRow (Equiv.refl Idx)).det‖ = ‖E_block.det‖ := by
    change ‖(E_block.submatrix permRow id).det‖ = ‖E_block.det‖
    rw [Matrix.det_permute, norm_mul]
    have hsign : ‖((Equiv.Perm.sign permRow : ℤ) : ℂ_[p])‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign permRow) with h | h <;> simp [h]
    rw [hsign, one_mul]
  -- Evaluate each block's Vandermonde determinant squared as `∏ ψ₁ ∈ S_q, ∏ ψ₂ ∈ S_q.erase ψ₁, ‖ιₚ (ψ₁ α_q - ψ₂ α_q)‖`!
  have h_block_vdm (q : finPlacesAbove k p) :
      ‖(Matrix.vandermonde (fun j : Fin q.1.localDeg ↦
          (New.ιₚ ((fibEquiv q j).1 (α q.1 : k)) : ℂ_[p]))).det‖ ^ 2 =
        ∏ ψ₁ ∈ embFiber k p q.1, ∏ ψ₂ ∈ (embFiber k p q.1).erase ψ₁,
          ‖(New.ιₚ (ψ₁ (α q.1 : k) - ψ₂ (α q.1 : k)) : ℂ_[p])‖ := by
    let f : Fin q.1.localDeg → ℂ_[p] := fun j ↦ New.ιₚ ((fibEquiv q j).1 (α q.1 : k))
    rw [Matrix.det_vandermonde, norm_prod]
    simp_rw [norm_prod]
    have h_split :
        (∏ i : Fin q.1.localDeg, ∏ j ∈ Finset.univ.erase i, ‖f i - f j‖) =
          (∏ i : Fin q.1.localDeg, ∏ j ∈ Finset.Ioi i, ‖f j - f i‖) ^ 2 := by
      have h_each (i : Fin q.1.localDeg) : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio, ne_iff_lt_or_gt, or_comm]
      have h_disj (i : Fin q.1.localDeg) : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        exact lt_asymm (Finset.mem_Ioi.1 hj1) (Finset.mem_Iio.1 hj2)
      have h_sym (i j : Fin q.1.localDeg) : ‖f i - f j‖ = ‖f j - f i‖ := by
        rw [← norm_neg, neg_sub]
      simp_rw [h_each, Finset.prod_union (h_disj _), Finset.prod_mul_distrib, sq]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ h_sym i j
      · have h_sigma1 :
            (∏ i : Fin q.1.localDeg, ∏ j ∈ Finset.Iio i, ‖f i - f j‖) =
              ∏ x ∈ (Finset.univ : Finset (Fin q.1.localDeg × Fin q.1.localDeg)).filter (fun x ↦ x.2 < x.1),
                ‖f x.1 - f x.2‖ := by
          rw [Finset.prod_filter, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [Finset.mem_Iio]
        have h_sigma2 :
            (∏ i : Fin q.1.localDeg, ∏ j ∈ Finset.Ioi i, ‖f j - f i‖) =
              ∏ x ∈ (Finset.univ : Finset (Fin q.1.localDeg × Fin q.1.localDeg)).filter (fun x ↦ x.1 < x.2),
                ‖f x.2 - f x.1‖ := by
          rw [Finset.prod_filter, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← Finset.prod_filter]
          refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp [Finset.mem_Ioi]
        rw [h_sigma1, h_sigma2]
        refine Finset.prod_bij (fun x _ ↦ (x.2, x.1)) (fun x hx ↦ by simpa using hx)
          (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          (fun y hy ↦ ⟨(y.2, y.1), by simpa using hy, rfl⟩) (fun _ _ ↦ rfl)
    rw [← h_split, ← Finset.prod_coe_sort (embFiber k p q.1)]
    refine Fintype.prod_equiv (fibEquiv q) _ _ (fun i ↦ ?_)
    refine Finset.prod_bij (fun j _ ↦ (fibEquiv q j).1)
      (fun j hj ↦ Finset.mem_erase.2
        ⟨fun h ↦ (Finset.mem_erase.1 hj).1 ((fibEquiv q).injective (Subtype.ext h)), (fibEquiv q j).2⟩)
      (fun _ _ _ _ h ↦ (fibEquiv q).injective (Subtype.ext h))
      (fun ψ₂ hψ₂ ↦ ⟨(fibEquiv q).symm ⟨ψ₂, (Finset.mem_erase.1 hψ₂).2⟩,
        Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hψ₂).1
          (by simpa [h] using (congrArg Subtype.val ((fibEquiv q).apply_symm_apply ⟨ψ₂, (Finset.mem_erase.1 hψ₂).2⟩)).symm),
          Finset.mem_univ _⟩,
        congrArg Subtype.val ((fibEquiv q).apply_symm_apply ⟨ψ₂, (Finset.mem_erase.1 hψ₂).2⟩)⟩)
      (fun j _ ↦ by dsimp only [f]; rw [← map_sub])
  refine ⟨?_, h_fiber_card⟩
  calc (∏ q ∈ finPlacesAbove k p,
          ∏ ψ₁ ∈ embFiber k p q, ∏ ψ₂ ∈ (embFiber k p q).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖)
      = ∏ q : finPlacesAbove k p,
          ∏ ψ₁ ∈ embFiber k p q.1, ∏ ψ₂ ∈ (embFiber k p q.1).erase ψ₁,
            ‖(New.ιₚ (ψ₁ (α q.1 : k) - ψ₂ (α q.1 : k)) : ℂ_[p])‖ :=
          (Finset.prod_coe_sort (finPlacesAbove k p) _).symm
    _ = ∏ q : finPlacesAbove k p,
          ‖(Matrix.vandermonde (fun j : Fin q.1.localDeg ↦
            (New.ιₚ ((fibEquiv q j).1 (α q.1 : k)) : ℂ_[p]))).det‖ ^ 2 :=
          Finset.prod_congr rfl fun q _ ↦ (h_block_vdm q).symm
    _ = (∏ q : finPlacesAbove k p,
          ‖(Matrix.vandermonde (fun j : Fin q.1.localDeg ↦
            (New.ιₚ ((fibEquiv q j).1 (α q.1 : k)) : ℂ_[p]))).det‖) ^ 2 :=
          Finset.prod_pow _ _ _
    _ = ‖(E_block.submatrix permRow (Equiv.refl Idx)).det‖ ^ 2 := by rw [hEb_sub, norm_prod]
    _ = ‖E_block.det‖ ^ 2 := by rw [h_norm_sub]
    _ = ‖E_v.det‖ ^ 2 := by rw [hEb_det_eq]
    _ = ‖(NumberField.discr k : ℂ_[p])‖ := hEv_det_sq

/-- Exact cardinality of the embedding fiber above every prime `q ∣ p` for ANY number field `k`. -/
theorem card_embFiber_eq_localDeg (k : Type) [Field k] [NumberField k]
    (p : ℕ) [Fact p.Prime] [New.PadicPlace p] {q : FinPlace k} (hq : q ∈ finPlacesAbove k p) :
    (embFiber k p q).card = q.localDeg :=
  (exists_local_disc_generators k p).choose_spec.2.2.1 q hq

end ERH.YuanZhangDisc

/-! ## §4. Unconditional General-`k` Yuan–Zhang Corollary 2.6 (Zero Monogenicity, Zero Abstract Weights) -/

namespace ERH

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **Canonical general-`k` local discriminant pair-weight** at prime `p` and `p`-adic place `pl p`:
uses the unconditional local monogenic generators `α_q : 𝓞 k` from
`ERH.YuanZhangDisc.exists_local_disc_generators` at every `q ∈ finPlacesAbove k p` (works for EVERY
totally real field `k`, monogenic or non-monogenic!). -/
def localDiscWeight (k : Type) [Field k] [NumberField k] [NumberField.IsTotallyReal k]
    (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (p : ℕ) (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) : ℝ :=
  if hp : p.Prime then
    let : Fact p.Prime := ⟨hp⟩
    let : New.PadicPlace p := pl p
    let α := (YuanZhangDisc.exists_local_disc_generators k p).choose
    let q := YuanZhangDisc.primeOfEmb k ψ₁ p
    if YuanZhangDisc.primeOfEmb k ψ₂ p = q ∧ ψ₁ ≠ ψ₂ then
      -Real.log ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖
    else 0
  else 0

lemma localDiscWeight_diag (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (p : ℕ) (ψ : k →ₐ[ℚ] ℂ) :
    localDiscWeight k pl p ψ ψ = 0 := by
  unfold localDiscWeight
  by_cases hp : p.Prime <;> simp [hp]

lemma localDiscWeight_supp (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    (p : ℕ) [hp : Fact p.Prime] (ψ₁ ψ₂ : k →ₐ[ℚ] ℂ) :
    letI : New.PadicPlace p := pl p
    localDiscWeight k pl p ψ₁ ψ₂ ≠ 0 →
      ∀ x : 𝓞 k, ‖(New.ιₚ (ψ₁ (x : k) - ψ₂ (x : k)) : ℂ_[p])‖ < 1 := by
  let : New.PadicPlace p := pl p
  intro hne x
  let α := (YuanZhangDisc.exists_local_disc_generators k p).choose
  have hα_res := (YuanZhangDisc.exists_local_disc_generators k p).choose_spec.1
  set q := YuanZhangDisc.primeOfEmb k ψ₁ p
  have hq_mem : q ∈ finPlacesAbove k p :=
    (mem_finPlacesAbove_iff hp.out).2 (YuanZhangDisc.natCast_mem_primeOfEmb k ψ₁ p)
  have hcond : YuanZhangDisc.primeOfEmb k ψ₂ p = q ∧ ψ₁ ≠ ψ₂ := by
    by_contra hnot
    apply hne
    unfold localDiscWeight
    rw [dite_eq_left hp.out]
    exact ite_eq_right hnot
  have h_w : localDiscWeight k pl p ψ₁ ψ₂ =
      -Real.log ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖ := by
    unfold localDiscWeight
    rw [dite_eq_left hp.out]
    exact ite_eq_left hcond
  have h_int_gen (ψ : k →ₐ[ℚ] ℂ) : ‖(New.ιₚ (ψ (α q : k)) : ℂ_[p])‖ ≤ 1 :=
    New.norm_le_one_of_isIntegral New.ιₚ ((α q).2.map ψ.toRingHom.toIntAlgHom)
  have h_gen_le : ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖ ≤ 1 := by
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h_int_gen ψ₁) (by rw [norm_neg]; exact h_int_gen ψ₂))
  have h_gen_lt : ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖ < 1 := by
    refine lt_of_le_of_ne h_gen_le fun heq ↦ hne ?_
    rw [h_w, heq, Real.log_one, neg_zero]
  -- Approximate `x` modulo `q.asIdeal` by a polynomial `g(α q)` with `g : ℤ[X]`!
  obtain ⟨g, hg⟩ := hα_res q hq_mem x
  have h_poly_lt : ∀ f : ℤ[X],
      ‖(New.ιₚ (ψ₁ ((Polynomial.aeval (α q) f : 𝓞 k) : k) -
        ψ₂ ((Polynomial.aeval (α q) f : 𝓞 k) : k)) : ℂ_[p])‖ < 1 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f₁ f₂ ih₁ ih₂ =>
      have h_id :
          ψ₁ ((Polynomial.aeval (α q) (f₁ + f₂) : 𝓞 k) : k) -
              ψ₂ ((Polynomial.aeval (α q) (f₁ + f₂) : 𝓞 k) : k) =
            (ψ₁ ((Polynomial.aeval (α q) f₁ : 𝓞 k) : k) -
              ψ₂ ((Polynomial.aeval (α q) f₁ : 𝓞 k) : k)) +
            (ψ₁ ((Polynomial.aeval (α q) f₂ : 𝓞 k) : k) -
              ψ₂ ((Polynomial.aeval (α q) f₂ : 𝓞 k) : k)) := by
        change ψ₁ (algebraMap (𝓞 k) k (Polynomial.aeval (α q) (f₁ + f₂))) -
            ψ₂ (algebraMap (𝓞 k) k (Polynomial.aeval (α q) (f₁ + f₂))) = _
        simp only [map_add]; ring
      rw [h_id, map_add]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih₁ ih₂)
    | monomial n c =>
      have h_pow_lt : ∀ m : ℕ, ‖(New.ιₚ (ψ₁ (α q : k) ^ m - ψ₂ (α q : k) ^ m) : ℂ_[p])‖ < 1 := by
        intro m
        induction m with
        | zero => simp
        | succ r ihr =>
          have h_id : ψ₁ (α q : k) ^ (r + 1) - ψ₂ (α q : k) ^ (r + 1) =
              (ψ₁ (α q : k) - ψ₂ (α q : k)) * ψ₁ (α q : k) ^ r +
                ψ₂ (α q : k) * (ψ₁ (α q : k) ^ r - ψ₂ (α q : k) ^ r) := by ring
          rw [h_id, map_add, map_mul, map_mul]
          refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
          · rw [norm_mul, map_pow, norm_pow]
            exact (mul_le_of_le_one_right (norm_nonneg _)
              (pow_le_one₀ (norm_nonneg _) (h_int_gen ψ₁))).trans_lt h_gen_lt
          · rw [norm_mul]
            exact (mul_le_of_le_one_left (norm_nonneg _) (h_int_gen ψ₂)).trans_lt ihr
      have h_eq :
          ψ₁ ((Polynomial.aeval (α q) (Polynomial.monomial n c) : 𝓞 k) : k) -
              ψ₂ ((Polynomial.aeval (α q) (Polynomial.monomial n c) : 𝓞 k) : k) =
            (c : ℂ) * (ψ₁ (α q : k) ^ n - ψ₂ (α q : k) ^ n) := by
        change ψ₁ (algebraMap (𝓞 k) k (Polynomial.aeval (α q) (Polynomial.monomial n c))) -
            ψ₂ (algebraMap (𝓞 k) k (Polynomial.aeval (α q) (Polynomial.monomial n c))) = _
        simp only [Polynomial.aeval_monomial, eq_intCast, map_mul, map_intCast, map_pow]
        ring
      rw [h_eq, map_mul, map_intCast, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_intCast_le_one ℂ_[p] c)).trans_lt (h_pow_lt n)
  have h1_lt : ‖(New.ιₚ (ψ₁ ((x - Polynomial.aeval (α q) g : 𝓞 k) : k)) : ℂ_[p])‖ < 1 :=
    (YuanZhangDisc.mem_primeOfEmb_iff k p ψ₁ _).1 hg
  have h2_lt : ‖(New.ιₚ (ψ₂ ((x - Polynomial.aeval (α q) g : 𝓞 k) : k)) : ℂ_[p])‖ < 1 :=
    (YuanZhangDisc.mem_primeOfEmb_iff k p ψ₂ _).1 (hcond.1.symm ▸ hg)
  have h_split :
      ψ₁ (x : k) - ψ₂ (x : k) =
        ψ₁ ((x - Polynomial.aeval (α q) g : 𝓞 k) : k) -
          ψ₂ ((x - Polynomial.aeval (α q) g : 𝓞 k) : k) +
          (ψ₁ ((Polynomial.aeval (α q) g : 𝓞 k) : k) -
            ψ₂ ((Polynomial.aeval (α q) g : 𝓞 k) : k)) := by
    change ψ₁ (algebraMap (𝓞 k) k x) - ψ₂ (algebraMap (𝓞 k) k x) =
      ψ₁ (algebraMap (𝓞 k) k (x - Polynomial.aeval (α q) g)) -
        ψ₂ (algebraMap (𝓞 k) k (x - Polynomial.aeval (α q) g)) + _
    simp only [map_sub]; ring
  rw [h_split, map_add, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (h_poly_lt g))
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1_lt (by rwa [norm_neg]))

lemma localDiscWeight_sum (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p)
    {p : ℕ} (hp_mem : p ∈ (NumberField.discr k).natAbs.primeFactors) :
    ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, localDiscWeight k pl p ψ₁ ψ₂ =
      (padicValNat p (NumberField.discr k).natAbs : ℝ) * Real.log (p : ℝ) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  let : Fact p.Prime := ⟨hp⟩
  let : New.PadicPlace p := pl p
  let α := (YuanZhangDisc.exists_local_disc_generators k p).choose
  have h_prod := (YuanZhangDisc.exists_local_disc_generators k p).choose_spec.2.1
  have h_discr_ne : ‖(NumberField.discr k : ℂ_[p])‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Int.cast_ne_zero.2 (NumberField.discr_ne_zero k))
  have h_each_ne : ∀ q ∈ finPlacesAbove k p, ∀ ψ₁ ∈ YuanZhangDisc.embFiber k p q,
      ∀ ψ₂ ∈ (YuanZhangDisc.embFiber k p q).erase ψ₁,
        ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖ ≠ 0 := by
    intro q hq ψ₁ hψ₁ ψ₂ hψ₂ h0
    apply h_discr_ne
    rw [← h_prod]
    exact Finset.prod_eq_zero hq (Finset.prod_eq_zero hψ₁ (Finset.prod_eq_zero hψ₂ h0))
  have h_sum_eq :
      ∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, localDiscWeight k pl p ψ₁ ψ₂ =
        -Real.log ‖(NumberField.discr k : ℂ_[p])‖ := by
    have h_outer :
        (∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, localDiscWeight k pl p ψ₁ ψ₂) =
          ∑ q ∈ finPlacesAbove k p, ∑ ψ₁ ∈ YuanZhangDisc.embFiber k p q,
            ∑ ψ₂ ∈ (YuanZhangDisc.embFiber k p q).erase ψ₁,
              -Real.log ‖(New.ιₚ (ψ₁ (α q : k) - ψ₂ (α q : k)) : ℂ_[p])‖ := by
      have h_part : (Finset.univ : Finset (k →ₐ[ℚ] ℂ)) =
          (finPlacesAbove k p).biUnion (YuanZhangDisc.embFiber k p) := by
        ext ψ
        simp only [Finset.mem_univ, Finset.mem_biUnion, YuanZhangDisc.embFiber, Finset.mem_filter,
          true_and, true_iff]
        exact ⟨YuanZhangDisc.primeOfEmb k ψ p,
          (mem_finPlacesAbove_iff hp).2 (YuanZhangDisc.natCast_mem_primeOfEmb k ψ p),
          rfl⟩
      have h_disj : Set.PairwiseDisjoint (finPlacesAbove k p : Set (FinPlace k))
          (YuanZhangDisc.embFiber k p) := by
        intro q₁ _ q₂ _ hne
        exact Finset.disjoint_left.2 fun ψ h1 h2 ↦
          hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
      have h_outer_step :
          (∑ ψ₁ : k →ₐ[ℚ] ℂ, ∑ ψ₂ : k →ₐ[ℚ] ℂ, localDiscWeight k pl p ψ₁ ψ₂) =
            ∑ ψ₁ ∈ (finPlacesAbove k p).biUnion (YuanZhangDisc.embFiber k p),
              ∑ ψ₂ : k →ₐ[ℚ] ℂ, localDiscWeight k pl p ψ₁ ψ₂ := by
        rw [← h_part]
      rw [h_outer_step, Finset.sum_biUnion h_disj]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun ψ₁ hψ₁ ↦ ?_
      have hψ₁_q : YuanZhangDisc.primeOfEmb k ψ₁ p = q :=
        (Finset.mem_filter.1 hψ₁).2
      rw [← Finset.sum_subset (Finset.subset_univ ((YuanZhangDisc.embFiber k p q).erase ψ₁))]
      · refine Finset.sum_congr rfl fun ψ₂ hψ₂ ↦ ?_
        have hψ₂_q : YuanZhangDisc.primeOfEmb k ψ₂ p = q :=
          (Finset.mem_filter.1 (Finset.mem_erase.1 hψ₂).2).2
        have hne : ψ₁ ≠ ψ₂ := Ne.symm (Finset.mem_erase.1 hψ₂).1
        unfold localDiscWeight
        rw [dite_eq_left hp]
        simp only [hψ₁_q]
        exact ite_eq_left ⟨hψ₂_q, hne⟩
      · intro ψ₂ _ hnot
        unfold localDiscWeight
        rw [dite_eq_left hp]
        simp only [hψ₁_q]
        refine ite_eq_right fun ⟨hψ₂_q, hne⟩ ↦ hnot ?_
        exact Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_filter.2 ⟨Finset.mem_univ _, hψ₂_q⟩⟩
    rw [h_outer, ← h_prod]
    rw [Real.log_prod fun q hq ↦ Finset.prod_ne_zero_iff.2 fun ψ₁ hψ₁ ↦
      Finset.prod_ne_zero_iff.2 fun ψ₂ hψ₂ ↦ h_each_ne q hq ψ₁ hψ₁ ψ₂ hψ₂]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Real.log_prod fun ψ₁ hψ₁ ↦
      Finset.prod_ne_zero_iff.2 fun ψ₂ hψ₂ ↦ h_each_ne q hq ψ₁ hψ₁ ψ₂ hψ₂]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ψ₁ hψ₁ ↦ ?_
    rw [Real.log_prod fun ψ₂ hψ₂ ↦ h_each_ne q hq ψ₁ hψ₁ ψ₂ hψ₂, ← Finset.sum_neg_distrib]
  have h_norm_int :
      ‖(NumberField.discr k : ℂ_[p])‖ =
        ((p : ℝ)⁻¹) ^ padicValNat p (NumberField.discr k).natAbs := by
    have h_nat : ‖(NumberField.discr k : ℂ_[p])‖ = ‖((NumberField.discr k).natAbs : ℂ_[p])‖ := by
      rcases Int.natAbs_eq (NumberField.discr k) with h | h
      · conv_lhs => rw [h]; rw [Int.cast_natCast]
      · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, norm_neg]
    rw [h_nat]
    have hne : (NumberField.discr k).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.2 (NumberField.discr_ne_zero k)
    have h_val_eq : padicValNat p (NumberField.discr k).natAbs =
        (NumberField.discr k).natAbs.factorization p := by
      rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    rw [h_val_eq]
    have h_fac : (NumberField.discr k).natAbs =
        p ^ (NumberField.discr k).natAbs.factorization p *
          ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ p)).symm
    have h_cop : p.Coprime
        ((NumberField.discr k).natAbs / p ^ (NumberField.discr k).natAbs.factorization p) := by
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have h_pow_dvd : p ^ ((NumberField.discr k).natAbs.factorization p + 1) ∣
          (NumberField.discr k).natAbs := by
        rw [pow_succ]
        conv_rhs => rw [h_fac]
        exact mul_dvd_mul_left _ hdvd
      have h_le := (hp.pow_dvd_iff_le_factorization hne).1 h_pow_dvd
      omega
    conv_lhs => rw [h_fac]
    rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, h_cop.norm_natCast_eq_one ℂ_[p],
      mul_one, New.norm_p_eq_inv]
  rw [h_sum_eq, h_norm_int, Real.log_pow, Real.log_inv]
  ring

/-- **P3c — Unconditional Yuan–Zhang Corollary 2.6 for EVERY Totally Real Number Field `k`
(ZERO monogenicity hypothesis, ZERO abstract pair-weights `w`):**
for EVERY totally real field `k` (monogenic or non-monogenic) and EVERY `P : New.Parameters k`,
the average over all `2^[k : ℚ]` bottom CM types of `cmTypeLocalDiscContribution P pl (localDiscWeight k pl)`
equals `(1 / 4) * Real.log |discr k|` identically! -/
theorem avg_cmTypeLocalDiscContribution_general_eq_quarter_log_discr
    (P : New.Parameters k) (pl : ∀ (p : ℕ) [Fact p.Prime], New.PadicPlace p) :
    (∑ Φ : P.BottomCMType,
        cmTypeLocalDiscContribution P pl (localDiscWeight k pl) Φ) /
        (Fintype.card P.BottomCMType : ℝ) =
      (1 / 4 : ℝ) * Real.log ((NumberField.discr k).natAbs : ℝ) :=
  avg_cmTypeLocalDiscContribution_eq_quarter_log_discr P pl (localDiscWeight k pl)
    (localDiscWeight_diag pl)
    (fun p _ ψ₁ ψ₂ ↦ localDiscWeight_supp pl p ψ₁ ψ₂)
    (fun _ hp ↦ localDiscWeight_sum pl hp)

end ERH

end
