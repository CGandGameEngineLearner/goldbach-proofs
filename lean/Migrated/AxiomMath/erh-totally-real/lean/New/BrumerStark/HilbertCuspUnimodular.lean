import New.BrumerStark.HilbertCuspSlash
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Every cusp of level `n` is congruent modulo `n` to a cusp with a unimodular marked vector

A primitive cusp `(𝔞, 𝔟; a₀, b₀)` of level `n ≠ 0` (`IsPrimitiveCusp`: the marked vector is in
`q (𝔞 ⊕ 𝔟)` for no prime `q ∣ n`) has a marked vector `(a₁, b₁) ≡ (a₀, b₀)` modulo `n (𝔞 ⊕ 𝔟)`
that is unimodular: `x a₁ + y b₁ = 1` with `x ∈ 𝔞⁻¹`, `y ∈ 𝔟⁻¹`
(`exists_unimodular_congr`). With `HilbertCuspSlash` and the law (A0), the value of a form at any
cusp of level `n` is a slash by a matrix of `SL₂(K)` of a component on a standard chart
(`apply_primitiveCusp_eq_slash`).

The proof: `a₁` is `a₀`, or a nonzero element of `n 𝔞` when `a₀ = 0`; the primes `q` with
`a₁ ∈ q 𝔞` are finitely many, and `b₁ ∈ b₀ + n 𝔟` is chosen outside `q 𝔟` for all of them
(`exists_add_notMem`, by induction on the set of primes).
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

/-- `a 𝔞⁻¹` is integral for `a ∈ 𝔞`. -/
theorem spanSingleton_mul_inv_le_one {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) {a : K}
    (ha : a ∈ 𝔞) : spanSingleton O⁰ a * 𝔞⁻¹ ≤ 1 := by
  have h1 := mul_le_mul_left ((spanSingleton_le_iff_mem (S := O⁰)).2 ha) 𝔞⁻¹
  rwa [mul_inv_cancel₀ h𝔞] at h1

/-- `a ∈ 𝔮 𝔞` when `a 𝔞⁻¹ ⊆ 𝔮`. -/
theorem mem_mul_of_spanSingleton_mul_inv_le {𝔞 𝔮 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) {a : K}
    (h : spanSingleton O⁰ a * 𝔞⁻¹ ≤ 𝔮) : a ∈ 𝔮 * 𝔞 := by
  have h2 := mul_le_mul_left h 𝔞
  rw [mul_assoc, inv_mul_cancel₀ h𝔞, mul_one] at h2
  exact (spanSingleton_le_iff_mem (S := O⁰)).1 h2

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- For `ν ∉ q` and `β ∈ 𝔟` outside `q 𝔟`, `ν β` is outside `q 𝔟`. -/
theorem mul_notMem_of_notMem {q : Ideal O} (hq : q.IsMaximal) {ν : O} (hν : ν ∉ q)
    {𝔟 : FractionalIdeal O⁰ K} {β : K} (hβ : β ∈ 𝔟)
    (hβq : β ∉ (q : FractionalIdeal O⁰ K) * 𝔟) :
    algebraMap O K ν * β ∉ (q : FractionalIdeal O⁰ K) * 𝔟 := by
  intro h
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hν
  have h1 : y • (algebraMap O K ν * β) ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
    fractionalIdeal_smul_mem y h
  have h2 : algebraMap O K i * β ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
    mul_mem_mul (mem_coeIdeal_of_mem O⁰ hi) hβ
  have e : y • (algebraMap O K ν * β) + algebraMap O K i * β = β := by
    rw [Algebra.smul_def, ← mul_assoc, ← add_mul, ← map_mul, ← map_add, hyi, map_one, one_mul]
  exact hβq (e ▸ fractionalIdeal_add_mem h1 h2)

/-- Avoiding finitely many primes inside a class modulo `n 𝔟`: if `b₀ ∉ q 𝔟` for the primes `q`
of `T` that divide `n`, some `b₀ + m`, `m ∈ n 𝔟`, is outside `q 𝔟` for every `q ∈ T`. -/
theorem exists_add_notMem (n : Ideal O) {𝔟 : FractionalIdeal O⁰ K} (h𝔟 : 𝔟 ≠ 0) {b₀ : K}
    (T : Finset (Ideal O)) (hT : ∀ q ∈ T, q.IsMaximal)
    (hprim : ∀ q ∈ T, n ≤ q → b₀ ∉ (q : FractionalIdeal O⁰ K) * 𝔟) :
    ∃ m ∈ (n : FractionalIdeal O⁰ K) * 𝔟, ∀ q ∈ T, b₀ + m ∉ (q : FractionalIdeal O⁰ K) * 𝔟 := by
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨0, Submodule.zero_mem
      (((n : FractionalIdeal O⁰ K) * 𝔟 : FractionalIdeal O⁰ K) : Submodule O K),
      fun q hq ↦ absurd hq (Finset.notMem_empty q)⟩
  | insert q T hqT ih =>
    obtain ⟨m, hm, hav⟩ := ih (fun q' hq' ↦ hT q' (Finset.mem_insert_of_mem hq'))
      (fun q' hq' ↦ hprim q' (Finset.mem_insert_of_mem hq'))
    have hqmax : q.IsMaximal := hT q (Finset.mem_insert_self q T)
    by_cases hq : b₀ + m ∈ (q : FractionalIdeal O⁰ K) * 𝔟
    swap
    · refine ⟨m, hm, fun q' hq' ↦ ?_⟩
      rcases Finset.mem_insert.1 hq' with rfl | h1
      · exact hq
      · exact hav q' h1
    -- `n` is not contained in `q`
    have hnq : ¬n ≤ q := by
      intro hle
      have hm' : m ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
        mul_le_mul_left ((coeIdeal_le_coeIdeal K).2 hle) 𝔟 hm
      have h1 := fractionalIdeal_sub_mem hq hm'
      rw [add_sub_cancel_right] at h1
      exact hprim q (Finset.mem_insert_self q T) hle h1
    -- an element of `n ∏ T` outside `q`
    have hN : ¬n * ∏ q' ∈ T, q' ≤ q := by
      intro hle
      rcases hqmax.isPrime.mul_le.1 hle with h1 | h1
      · exact hnq h1
      · obtain ⟨q', hq', hle'⟩ := hqmax.isPrime.prod_le.1 h1
        have e : q' = q := (hT q' (Finset.mem_insert_of_mem hq')).eq_of_le hqmax.ne_top hle'
        exact hqT (e ▸ hq')
    obtain ⟨ν, hνN, hνq⟩ := IsConcreteLE.not_le_iff_exists.1 hN
    have hνn : ν ∈ n := (Ideal.mul_le_inf.trans inf_le_left) hνN
    have hνT : ∀ q' ∈ T, ν ∈ q' := fun q' hq' ↦
      (Ideal.prod_le_inf.trans (Finset.inf_le hq')) ((Ideal.mul_le_inf.trans inf_le_right) hνN)
    have := hqmax
    obtain ⟨β, hβ, hβq⟩ := exists_mem_not_mem_mul q h𝔟
    have hδq : algebraMap O K ν * β ∉ (q : FractionalIdeal O⁰ K) * 𝔟 :=
      mul_notMem_of_notMem hqmax hνq hβ hβq
    refine ⟨m + algebraMap O K ν * β,
      fractionalIdeal_add_mem hm (mul_mem_mul (mem_coeIdeal_of_mem O⁰ hνn) hβ), fun q' hq' ↦ ?_⟩
    rw [← add_assoc]
    rcases Finset.mem_insert.1 hq' with rfl | h1
    · intro h2
      have h3 := fractionalIdeal_sub_mem h2 hq
      rw [add_sub_cancel_left] at h3
      exact hδq h3
    · intro h2
      have h3 : algebraMap O K ν * β ∈ (q' : FractionalIdeal O⁰ K) * 𝔟 :=
        mul_mem_mul (mem_coeIdeal_of_mem O⁰ (hνT q' h1)) hβ
      have h4 := fractionalIdeal_sub_mem h2 h3
      rw [add_sub_cancel_right] at h4
      exact hav q' h1 h4

omit [Field K] [Algebra O K] [IsFractionRing O K] in
/-- The primes containing a nonzero ideal are finitely many. -/
theorem exists_finset_maximal_of_ne_bot {I : Ideal O} (hI : I ≠ ⊥) :
    ∃ T : Finset (Ideal O), (∀ q ∈ T, q.IsMaximal ∧ I ≤ q) ∧
      ∀ q : Ideal O, q.IsMaximal → I ≤ q → q ∈ T := by
  refine ⟨(UniqueFactorizationMonoid.normalizedFactors I).toFinset, fun q hq ↦ ?_,
    fun q hq hle ↦ ?_⟩
  · have hmem := Multiset.mem_toFinset.1 hq
    have hprime := UniqueFactorizationMonoid.prime_of_normalized_factor q hmem
    have hq0 : q ≠ ⊥ := hprime.ne_zero
    exact ⟨((Ideal.prime_iff_isPrime hq0).1 hprime).isMaximal hq0,
      Ideal.dvd_iff_le.1 (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hmem)⟩
  · have hq0 : q ≠ ⊥ := by
      rintro rfl
      exact hI (le_bot_iff.1 hle)
    have hprime : Prime q := (Ideal.prime_iff_isPrime hq0).2 hq.isPrime
    obtain ⟨q', hq', hass⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hI
      hprime.irreducible (Ideal.dvd_iff_le.2 hle)
    rw [associated_iff_eq.1 hass]
    exact Multiset.mem_toFinset.2 hq'

/-- A primitive cusp of level `n ≠ 0` is congruent modulo `n` to a cusp with a unimodular marked
vector. -/
theorem exists_unimodular_congr {n : Ideal O} (hn : n ≠ ⊥) {𝔞 𝔟 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) :
    ∃ a₁ ∈ 𝔞, ∃ b₁ ∈ 𝔟, a₁ - a₀ ∈ (n : FractionalIdeal O⁰ K) * 𝔞 ∧
      b₁ - b₀ ∈ (n : FractionalIdeal O⁰ K) * 𝔟 ∧
      ∃ x ∈ 𝔞⁻¹, ∃ y ∈ 𝔟⁻¹, x * a₁ + y * b₁ = 1 := by
  have hn𝔞 : (n : FractionalIdeal O⁰ K) * 𝔞 ≠ 0 := mul_ne_zero (coeIdeal_ne_zero.2 hn) h𝔞
  -- a nonzero `a₁`
  obtain ⟨a₁, ha₁, ha₁0, ha₁n⟩ : ∃ a₁ ∈ 𝔞, a₁ ≠ 0 ∧ a₁ - a₀ ∈ (n : FractionalIdeal O⁰ K) * 𝔞 := by
    by_cases h0 : a₀ = 0
    · have h1 : ∃ x ∈ (n : FractionalIdeal O⁰ K) * 𝔞, x ≠ 0 := by
        by_contra hcon
        refine hn𝔞 (FractionalIdeal.eq_zero_iff.2 fun x hx ↦ ?_)
        by_contra hx0
        exact hcon ⟨x, hx, hx0⟩
      obtain ⟨x, hx, hx0⟩ := h1
      refine ⟨x, coeIdeal_mul_le_self n 𝔞 hx, hx0, ?_⟩
      rw [h0, sub_zero]
      exact hx
    · refine ⟨a₀, ha₀, h0, ?_⟩
      rw [sub_self]
      exact Submodule.zero_mem
        (((n : FractionalIdeal O⁰ K) * 𝔞 : FractionalIdeal O⁰ K) : Submodule O K)
  -- the integral ideal `a₁ 𝔞⁻¹` and its primes
  obtain ⟨I₁, hI₁⟩ := le_one_iff_exists_coeIdeal.1 (spanSingleton_mul_inv_le_one h𝔞 ha₁)
  have hI₁0 : I₁ ≠ ⊥ := by
    rintro rfl
    rw [coeIdeal_bot] at hI₁
    exact mul_ne_zero (spanSingleton_ne_zero_iff.2 ha₁0) (inv_ne_zero h𝔞) hI₁.symm
  have hmemq : ∀ q : Ideal O, I₁ ≤ q → a₁ ∈ (q : FractionalIdeal O⁰ K) * 𝔞 := fun q hle ↦
    mem_mul_of_spanSingleton_mul_inv_le h𝔞 (hI₁ ▸ (coeIdeal_le_coeIdeal K).2 hle)
  obtain ⟨T, hT, hTall⟩ := exists_finset_maximal_of_ne_bot hI₁0
  -- `b₁`
  obtain ⟨m, hm, hav⟩ := exists_add_notMem n h𝔟 (b₀ := b₀) T (fun q hq ↦ (hT q hq).1)
    (fun q hq hnq hb ↦ by
      have h1 : a₁ - a₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔞 :=
        mul_le_mul_left ((coeIdeal_le_coeIdeal K).2 hnq) 𝔞 ha₁n
      have h2 := fractionalIdeal_sub_mem (hmemq q (hT q hq).2) h1
      rw [sub_sub_cancel] at h2
      exact hprim q (hT q hq).1 hnq ⟨h2, hb⟩)
  have hb₁ : b₀ + m ∈ 𝔟 := fractionalIdeal_add_mem hb₀ (coeIdeal_mul_le_self n 𝔟 hm)
  refine ⟨a₁, ha₁, b₀ + m, hb₁, ha₁n, by rwa [add_sub_cancel_left], ?_⟩
  -- the ideal `a₁ 𝔞⁻¹ + b₁ 𝔟⁻¹` is `O`
  have hG : spanSingleton O⁰ a₁ * 𝔞⁻¹ + spanSingleton O⁰ (b₀ + m) * 𝔟⁻¹ ≤ 1 := by
    rw [← FractionalIdeal.sup_eq_add]
    exact sup_le (spanSingleton_mul_inv_le_one h𝔞 ha₁) (spanSingleton_mul_inv_le_one h𝔟 hb₁)
  obtain ⟨G, hG'⟩ := le_one_iff_exists_coeIdeal.1 hG
  have hGtop : G = ⊤ := by
    by_contra hcon
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal G hcon
    have hle' : spanSingleton O⁰ a₁ * 𝔞⁻¹ + spanSingleton O⁰ (b₀ + m) * 𝔟⁻¹ ≤
        (q : FractionalIdeal O⁰ K) := hG' ▸ (coeIdeal_le_coeIdeal K).2 hle
    have hI₁q : I₁ ≤ q := (coeIdeal_le_coeIdeal K).1 (hI₁ ▸ le_trans le_self_add hle')
    have hbq : b₀ + m ∈ (q : FractionalIdeal O⁰ K) * 𝔟 :=
      mem_mul_of_spanSingleton_mul_inv_le h𝔟 (le_trans le_add_self hle')
    exact hav q (hTall q hq hI₁q) hbq
  have h1 : (1 : K) ∈ spanSingleton O⁰ a₁ * 𝔞⁻¹ + spanSingleton O⁰ (b₀ + m) * 𝔟⁻¹ := by
    rw [← hG', hGtop, coeIdeal_top]
    exact one_mem_one O⁰
  obtain ⟨u, hu, w, hw, huw⟩ := (FractionalIdeal.mem_add _ _ _).1 h1
  obtain ⟨x, hx, rfl⟩ := (mem_singleton_mul (S := O⁰)).1 hu
  obtain ⟨y, hy, rfl⟩ := (mem_singleton_mul (S := O⁰)).1 hw
  exact ⟨x, hx, y, hy, by rw [mul_comm x, mul_comm y]; exact huw⟩

variable (emb : ι → K →+* ℝ) [Fintype ι]

/-- The value of a function with the laws (A0), (A1) at a cusp of level `n` is a slash, by a
matrix `(y, -x; a₁, b₁)` of determinant `1`, of its component on the standard chart
`𝔞 𝔟 z ⊕ O`. The matrix depends on the cusp only. -/
theorem apply_primitiveCusp_eq_slash {n : Ideal O} (hn : n ≠ ⊥)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsPrimitiveCusp n 𝔞 𝔟 a₀ b₀) :
    ∃ a₁ b₁ x y : K, x * a₁ + y * b₁ = 1 ∧
      ∀ (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) (k : ℤ),
        (∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
          Φ L e = Φ L e') →
        (∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
          Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e) →
        ∀ z ∈ hilbertTube ι,
          Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
            (∏ i, cuspFactor emb z a₁ b₁ i) ^ (-k) *
              Φ (chartLattice emb (𝔞 * 𝔟) 1 (cuspMoebius emb z a₁ b₁ x y)) (oneVec emb) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, han, hbn, x, hx, y, hy, hdet⟩ :=
    exists_unimodular_congr hn h𝔞 h𝔟 ha₀ hb₀ hprim
  refine ⟨a₁, b₁, x, y, hdet, fun Φ k hcongr hhom z hz ↦ ?_⟩
  rw [← apply_cusp_eq_slash emb hhom h𝔞 h𝔟 ha₁ hb₁ hx hy hdet hz]
  refine hcongr _ _ _ ?_
  rw [smul_chartLattice]
  have e : chartVec emb z a₀ b₀ - chartVec emb z a₁ b₁ =
      chartVec emb z (-(a₁ - a₀)) (-(b₁ - b₀)) := by
    funext i
    show (emb i a₀ : ℂ) * z i + (emb i b₀ : ℂ) - ((emb i a₁ : ℂ) * z i + (emb i b₁ : ℂ)) =
      (emb i (-(a₁ - a₀)) : ℂ) * z i + (emb i (-(b₁ - b₀)) : ℂ)
    rw [map_neg, map_neg, map_sub, map_sub]
    push_cast
    ring
  rw [e]
  exact ⟨_, Submodule.neg_mem _ han, _, Submodule.neg_mem _ hbn, rfl⟩

end New.BrumerStark
