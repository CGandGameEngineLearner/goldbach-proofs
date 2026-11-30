import New.BrumerStark.HilbertSuperlattices
import New.BrumerStark.HilbertHeckeFinite

/-!
# The Hecke operators `T_q` and `U_q` on Hilbert modular forms of level `n`

A form of level `Γ₁(n)` is a function `Φ(L, e)` of an `O`-lattice `L` of `ℂ^ι` and a vector `e`:
the level structure is `x ↦ x e mod L` on `n⁻¹ / O`, so `Φ(L, e)` depends on `e` modulo `n L`
only. Every lattice with a level structure is, up to a scalar, `(𝔞 z ⊕ 𝔠⁻¹, 1)` with `𝔠` an
integral ideal prime to `n` and `z` in the tube. `IsLevelForm emb n D k χ Φ c c₀` says:

* `Φ(L, e) = Φ(L, e')` for `e - e' ∈ n L`;
* weight `k`: `Φ(α L, α e) = (∏ αᵢ)^(-k) Φ(L, e)`;
* central character: `Φ(𝔢⁻¹ 𝔞 z ⊕ 𝔢⁻¹ 𝔠⁻¹, 1) = χ(𝔢) Φ(𝔞 z ⊕ 𝔠⁻¹, 1)` for integral ideals `𝔢`, `𝔠`
  prime to `n` (the lattice on the left is `(L : 𝔢)` with the same marked vector; for nebentypus
  `ψ`, `χ(𝔢) = ψ(𝔢) N(𝔢)^k`);
* `z ↦ Φ(𝔞 z ⊕ O, 1)` has the expansion `stdCoeff emb D c c₀ 𝔞`.

The Hecke operators sum over the superlattices `L ⊊ L'' ⊊ (L : q)`, which keep the vector `e`:
`heckeT ν q Φ (L, e) = ν ∑ Φ(L'', e)` for `q` prime to `n`, and `heckeU ν q Φ` is the same sum
without the superlattice in which `e` becomes divisible by `q` (`e ∈ q L''`), for `q ∣ n`.

* `IsLevelForm.heckeT`: for `q` prime to `n` and `ν = N(q)⁻¹`, `T_q Φ` is a form of level `n` with
  `c(𝔪) ↦ c(q 𝔪) + χ(q) N(q)⁻¹ c(𝔪 q⁻¹)` and `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞) + χ(q) N(q)⁻¹ c₀(q 𝔞)`.
* `IsLevelForm.heckeU`: for `q ∣ n`, `U_q Φ` is a form of level `n` with `c(𝔪) ↦ c(q 𝔪)` and
  `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞)`.

These are Shimura (2.20)–(2.23) and Dasgupta–Kakde (97); `χ(q) N(q)⁻¹ = ψ(q) N(q)^(k-1)`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)

theorem scaleMap_surjective {α : ι → ℂ} (hα : ∀ i, α i ≠ 0) :
    Function.Surjective (scaleMap (O := O) emb α) := by
  intro v
  refine ⟨(fun i ↦ (α i)⁻¹ * v i : EmbSpace emb), ?_⟩
  funext i
  show α i * ((α i)⁻¹ * v i) = v i
  rw [mul_inv_cancel_left₀ (hα i)]

/-- A bijective linear map carries `(L : q)` to the corresponding submodule of the image. -/
theorem colonLattice_map (q : Ideal O) {f : EmbSpace emb →ₗ[O] EmbSpace emb}
    (hf : Function.Injective f) (hf' : Function.Surjective f) (L : Submodule O (EmbSpace emb)) :
    colonLattice emb q (L.map f) = (colonLattice emb q L).map f := by
  ext v
  constructor
  · intro hv
    obtain ⟨w, rfl⟩ := hf' v
    refine ⟨w, fun r hr ↦ ?_, rfl⟩
    obtain ⟨u, hu, hue⟩ := hv r hr
    rw [← map_smul] at hue
    rw [← hf hue]
    exact hu
  · rintro ⟨w, hw, rfl⟩ r hr
    rw [← map_smul]
    exact ⟨_, hw r hr, rfl⟩

/-- A bijective linear map carries the superlattices of prime index of `L` to those of its
image. -/
theorem supLattices_map (q : Ideal O) {f : EmbSpace emb →ₗ[O] EmbSpace emb}
    (hf : Function.Injective f) (hf' : Function.Surjective f) (L : Submodule O (EmbSpace emb)) :
    supLattices emb q (L.map f) = Submodule.map f '' supLattices emb q L := by
  have hmapinj := Submodule.map_injective_of_injective hf
  ext L''
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    rw [colonLattice_map emb q hf hf'] at h2 h4
    have hL'' : (L''.comap f).map f = L'' := Submodule.map_comap_eq_of_surjective hf' L''
    refine ⟨L''.comap f, ⟨?_, ?_, ?_, ?_⟩, hL''⟩
    · rw [← Submodule.map_le_iff_le_comap]
      exact h1
    · have h5 := Submodule.comap_mono (f := f) h2
      rwa [Submodule.comap_map_eq_of_injective hf] at h5
    · intro h
      exact h3 (by rw [← hL'', h])
    · intro h
      exact h4 (by rw [← hL'', h])
  · rintro ⟨L', ⟨h1, h2, h3, h4⟩, rfl⟩
    rw [supLattices, Set.mem_ofPred_eq, colonLattice_map emb q hf hf']
    exact ⟨Submodule.map_mono h1, Submodule.map_mono h2, fun h ↦ h3 (hmapinj h),
      fun h ↦ h4 (hmapinj h)⟩

/-- The Hecke operator of a prime not dividing the level: the sum over the superlattices of
prime index, with the same marked vector. -/
def heckeT (ν : ℂ) (q : Ideal O) (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) :
    Submodule O (EmbSpace emb) → EmbSpace emb → ℂ :=
  fun L e ↦ ν * ∑ᶠ L'' ∈ supLattices emb q L, Φ L'' e

/-- The Hecke operator of a prime dividing the level: the sum over the superlattices of prime
index in which the marked vector is not divisible by `q`. -/
def heckeU (ν : ℂ) (q : Ideal O) (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ) :
    Submodule O (EmbSpace emb) → EmbSpace emb → ℂ :=
  fun L e ↦ ν * ∑ᶠ L'' ∈ supLattices emb q L, if e ∈ q • L'' then 0 else Φ L'' e

variable [IsDedekindDomain O] [IsFractionRing O K] [Fintype ι]

/-- `Φ` is a Hilbert modular form of level `Γ₁(n)`, weight `k` and central character `χ`, with
the Fourier coefficients `c` and the constant terms `c₀` at the cusps `∞` of the components. -/
structure IsLevelForm (n : Ideal O) (D : FractionalIdeal O⁰ K) (k : ℤ) (χ : Ideal O → ℂ)
    (Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ)
    (c c₀ : FractionalIdeal O⁰ K → ℂ) : Prop where
  congr : ∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
    Φ L e = Φ L e'
  homog : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
    Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e
  ideal_homog : ∀ 𝔢 𝔠 : Ideal O, 𝔢 ≠ ⊥ → 𝔠 ≠ ⊥ → 𝔢 ⊔ n = ⊤ → 𝔠 ⊔ n = ⊤ →
    ∀ 𝔞 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → ∀ z ∈ hilbertTube ι,
      Φ (chartLattice emb ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
          ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) z) (oneVec emb) =
        χ 𝔢 * Φ (chartLattice emb 𝔞 (𝔠 : FractionalIdeal O⁰ K)⁻¹ z) (oneVec emb)
  expansion : ∀ 𝔞 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 →
    HasExpansion emb (fun z ↦ Φ (chartLattice emb 𝔞 1 z) (oneVec emb)) (stdCoeff emb D c c₀ 𝔞)

omit [Fintype ι] in
/-- The coefficients of `A f₁ + (the part of f₂ with frequencies in D 𝔞)`, for `f₁` and `f₂` the
standard expansions at `q 𝔞` and `q⁻¹ 𝔞`: the standard expansion at `𝔞` of the coefficient system
`c(q 𝔪) + A c(𝔪 q⁻¹)`, `c₀(q⁻¹ 𝔞) + A c₀(q 𝔞)`. -/
theorem stdCoeff_hecke (q : Ideal O) (hq : q ≠ ⊥) {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (c c₀ : FractionalIdeal O⁰ K → ℂ) {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (A : ℂ) (ξ : K) :
    A * stdCoeff emb D c c₀ ((q : FractionalIdeal O⁰ K) * 𝔞) ξ +
        (if ξ ∈ D * 𝔞 then stdCoeff emb D c c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) ξ else 0) =
      stdCoeff emb D
        (fun 𝔪 ↦ c ((q : FractionalIdeal O⁰ K) * 𝔪) +
          A * if 𝔪 ≤ (q : FractionalIdeal O⁰ K) then c (𝔪 * (q : FractionalIdeal O⁰ K)⁻¹) else 0)
        (fun 𝔞 ↦ c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) + A * c₀ ((q : FractionalIdeal O⁰ K) * 𝔞))
        𝔞 ξ := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  have hD𝔞 : D * 𝔞 ≠ 0 := mul_ne_zero hD h𝔞
  have hle1 : D * (𝔮 * 𝔞) ≤ D * 𝔞 := mul_le_mul_right (coeIdeal_mul_le_self q 𝔞) D
  have hle2 : D * 𝔞 ≤ D * (𝔮⁻¹ * 𝔞) := by
    have h1 := coeIdeal_mul_le_self q (𝔮⁻¹ * 𝔞)
    rw [mul_inv_cancel_left₀ h𝔮] at h1
    exact mul_le_mul_right h1 D
  have hid1 : ∀ X : FractionalIdeal O⁰ K, X * (D * (𝔮⁻¹ * 𝔞))⁻¹ = 𝔮 * (X * (D * 𝔞)⁻¹) := by
    intro X
    rw [mul_inv, mul_inv, mul_inv, inv_inv, mul_left_comm D⁻¹ 𝔮 𝔞⁻¹, mul_left_comm X 𝔮]
  have hid2 : ∀ X : FractionalIdeal O⁰ K, X * (D * (𝔮 * 𝔞))⁻¹ = X * (D * 𝔞)⁻¹ * 𝔮⁻¹ := by
    intro X
    rw [mul_inv, mul_inv, mul_inv, mul_comm 𝔮⁻¹ 𝔞⁻¹, ← mul_assoc D⁻¹, ← mul_assoc X]
  have hmem : ξ ∈ D * (𝔮 * 𝔞) ↔ spanSingleton O⁰ ξ * (D * 𝔞)⁻¹ ≤ 𝔮 := by
    rw [← spanSingleton_le_iff_mem (S := O⁰)]
    constructor
    · intro h1
      have h2 := mul_le_mul_left h1 (D * 𝔞)⁻¹
      rwa [mul_left_comm D 𝔮 𝔞, mul_assoc, mul_inv_cancel₀ hD𝔞, mul_one] at h2
    · intro h1
      have h2 := mul_le_mul_left h1 (D * 𝔞)
      rwa [inv_mul_cancel_right₀ hD𝔞, ← mul_left_comm D 𝔮 𝔞] at h2
  by_cases h0 : ξ = 0
  · subst h0
    have hz : (0 : K) ∈ D * 𝔞 :=
      Submodule.zero_mem ((D * 𝔞 : FractionalIdeal O⁰ K) : Submodule O K)
    rw [stdCoeff_zero, stdCoeff_zero, stdCoeff_zero, ite_eq_left_of_eq_true _ _ (eq_true hz)]
    ring
  · by_cases h1 : ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1.1), stdCoeff_of_mem emb D _ _ 𝔞 h0 h1,
        stdCoeff_of_mem emb D c c₀ (𝔮⁻¹ * 𝔞) h0 ⟨hle2 h1.1, h1.2⟩, hid1]
      by_cases h2 : spanSingleton O⁰ ξ * (D * 𝔞)⁻¹ ≤ 𝔮
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
          stdCoeff_of_mem emb D c c₀ (𝔮 * 𝔞) h0 ⟨hmem.2 h2, h1.2⟩, hid2]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
          stdCoeff_of_not emb D c c₀ (𝔮 * 𝔞) h0 fun h3 ↦ h2 (hmem.1 h3.1)]
        ring
    · rw [stdCoeff_of_not emb D _ _ 𝔞 h0 h1,
        stdCoeff_of_not emb D c c₀ (𝔮 * 𝔞) h0 fun h3 ↦ h1 ⟨hle1 h3.1, h3.2⟩]
      by_cases hP1 : ξ ∈ D * 𝔞
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hP1),
          stdCoeff_of_not emb D c c₀ (𝔮⁻¹ * 𝔞) h0 fun h3 ↦ h1 ⟨hP1, h3.2⟩]
        ring
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hP1)]
        ring

variable [Nonempty ι]

omit [Nonempty ι] in
/-- The expansion of the sum of the translates of the chart `q⁻¹ 𝔞` over representatives of
`𝔞⁻¹` modulo `q 𝔞⁻¹`, divided by their number: the frequencies of `D 𝔞` are kept. -/
theorem IsLevelForm.expansion_sum_translate {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀) (q : Ideal O)
    (hq : q ≠ ⊥)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 1)) (colonSubgroup 𝔞 1) S)
    (hS0 : (S.card : ℂ) ≠ 0) :
    HasExpansion emb
      (fun z ↦ (S.card : ℂ)⁻¹ * ∑ s ∈ S,
        Φ (chartLattice emb ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) 1 (z + realPoint emb s))
          (oneVec emb))
      (fun ξ ↦ if ξ ∈ D * 𝔞 then
        stdCoeff emb D c c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) ξ else 0) := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  have h𝔮i𝔞 : 𝔮⁻¹ * 𝔞 ≠ 0 := mul_ne_zero (inv_ne_zero h𝔮) h𝔞
  have hP : ∀ ξ : K, (∀ b ∈ colonSubgroup 𝔞 (1 : FractionalIdeal O⁰ K),
      ∃ n : ℤ, embTrace emb (ξ * b) = n) ↔ ξ ∈ D * 𝔞 := by
    intro ξ
    have h1 := hdual 𝔞⁻¹ (inv_ne_zero h𝔞) ξ
    rw [inv_inv] at h1
    rw [h1]
    constructor
    · intro h2 b hb
      refine h2 b ((mem_inv_mul_iff h𝔞).1 ?_)
      rwa [mul_one]
    · intro h2 b hb
      have h3 := (mem_inv_mul_iff h𝔞).2 hb
      rw [mul_one] at h3
      exact h2 b h3
  have hper : ∀ ξ : K, stdCoeff emb D c c₀ (𝔮⁻¹ * 𝔞) ξ ≠ 0 →
      ∀ b ∈ colonSubgroup 𝔞 (𝔮 * 1), ∃ n : ℤ, embTrace emb (ξ * b) = n := by
    intro ξ hξ b hb
    by_cases h0 : ξ = 0
    · refine ⟨0, ?_⟩
      rw [h0, zero_mul, Int.cast_zero]
      simp [embTrace]
    · have h1 : ξ ∈ D * (𝔮⁻¹ * 𝔞) := by
        by_contra hcon
        exact hξ (stdCoeff_of_not emb D c c₀ _ h0 fun h2 ↦ hcon h2.1)
      have h2 := (hdual (𝔮⁻¹ * 𝔞)⁻¹ (inv_ne_zero h𝔮i𝔞) ξ).1 (by rwa [inv_inv])
      refine h2 b ?_
      have h3 := (mem_inv_mul_iff h𝔞).2 hb
      have e : (𝔮⁻¹ * 𝔞)⁻¹ = 𝔞⁻¹ * (𝔮 * 1) := by
        rw [mul_inv, inv_inv, mul_one, mul_comm]
      rw [e]
      exact h3
  refine (((h.expansion (𝔮⁻¹ * 𝔞) h𝔮i𝔞).sum_translate emb hS hper).const_mul
    (S.card : ℂ)⁻¹).congr_coeff fun ξ ↦ ?_
  by_cases hξ : ξ ∈ D * 𝔞
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hξ), ite_eq_left_of_eq_true _ _ (eq_true ((hP ξ).2 hξ)),
      inv_mul_cancel_left₀ hS0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hξ),
      ite_eq_right_of_eq_false _ _ (eq_false fun h1 ↦ hξ ((hP ξ).1 h1)), mul_zero]

end New.BrumerStark
