import New.BrumerStark.HilbertEigensystem
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.Filtration

/-!
# Uniqueness of the Fourier expansion on the Hilbert tube

An expansion `∑_ξ a ξ e(ξ z)` with frequencies in a fractional ideal `D 𝔞` that vanishes on the
tube has all its coefficients zero (`HasExpansion.eq_zero_of_support`), so a function has at most
one expansion with frequencies in `D 𝔞` (`HasExpansion.unique`) and a form of level `n` has one
coefficient system (`IsLevelForm.coeff_unique`, `IsLevelForm.const_unique`).

The proof uses no integration. Averaging over the translations by `q⁻ʲ 𝔞⁻¹ / 𝔞⁻¹` (`q` a prime)
keeps the frequencies of `D 𝔞 qʲ` (`hasExpansion_average`); these ideals decrease to `0`
(Krull), and the sum of an absolutely convergent series over index sets decreasing to one point
tends to the term of that point (`eq_zero_of_hasSum_restrict`).
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

/-- If the sums of a summable family over sets `T j` decreasing to `{x₀}` all vanish, the term of
`x₀` vanishes. -/
theorem eq_zero_of_hasSum_restrict {X : Type*} {u : X → ℂ} (hu : Summable u) {T : ℕ → Set X}
    (hT : Antitone T) {x₀ : X} (hx₀ : ∀ j, x₀ ∈ T j) (hinter : ∀ x, x ≠ x₀ → ∃ j, x ∉ T j)
    (hs : ∀ j, HasSum (fun x ↦ if x ∈ T j then u x else 0) 0) : u x₀ = 0 := by
  have hw : ∀ j, HasSum
      (fun x ↦ (if x ∈ T j then u x else 0) - (if x = x₀ then u x₀ else 0)) (0 - u x₀) :=
    fun j ↦ (hs j).sub (hasSum_ite_eq x₀ (u x₀))
  have htend : Filter.Tendsto
      (fun j ↦ ∑' x, ((if x ∈ T j then u x else 0) - (if x = x₀ then u x₀ else 0)))
      Filter.atTop (nhds (∑' _ : X, (0 : ℂ))) := by
    refine tendsto_tsum_of_dominated_convergence (g := fun _ ↦ (0 : ℂ))
      (bound := fun x ↦ ‖u x‖) hu.norm (fun x ↦ ?_) (Filter.Eventually.of_forall fun j x ↦ ?_)
    · by_cases hx : x = x₀
      · have e : (fun j ↦ (if x ∈ T j then u x else 0) - (if x = x₀ then u x₀ else 0)) =
            fun _ ↦ (0 : ℂ) := funext fun j ↦ by simp [hx, hx₀ j]
        rw [e]
        exact tendsto_const_nhds
      · obtain ⟨j₀, hj₀⟩ := hinter x hx
        refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
        filter_upwards [Filter.eventually_ge_atTop j₀] with j hj
        have hxj : x ∉ T j := fun h ↦ hj₀ (hT hj h)
        simp [hxj, hx]
    · by_cases hx : x = x₀
      · simp [hx, hx₀ j]
      · by_cases hxT : x ∈ T j <;> simp [hx, hxT]
  have hconst : (fun j ↦ ∑' x, ((if x ∈ T j then u x else 0) - (if x = x₀ then u x₀ else 0))) =
      fun _ ↦ 0 - u x₀ := funext fun j ↦ (hw j).tsum_eq
  rw [hconst, tsum_zero] at htend
  have h1 := tendsto_nhds_unique htend tendsto_const_nhds
  rw [zero_sub] at h1
  exact neg_eq_zero.1 h1.symm

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ) [Fintype ι]

omit [IsDedekindDomain O] [IsFractionRing O K] in
theorem expTr_add_freq (ξ η : K) (z : ι → ℂ) :
    expTr emb (ξ + η) z = expTr emb ξ z * expTr emb η z := by
  rw [expTr, expTr, expTr, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_add, Complex.ofReal_add, add_mul]

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- A frequency shift: `f(z) e(-ξ₀ z)` has the expansion `ξ ↦ a (ξ + ξ₀)`. -/
theorem HasExpansion.shift {f : (ι → ℂ) → ℂ} {a : K → ℂ} (hf : HasExpansion emb f a) (ξ₀ : K) :
    HasExpansion emb (fun z ↦ f z * expTr emb (-ξ₀) z) (fun ξ ↦ a (ξ + ξ₀)) := by
  intro z hz
  have h1 := (hf z hz).mul_right (expTr emb (-ξ₀) z)
  have e2 : (fun ξ : K ↦ a ξ * expTr emb ξ z * expTr emb (-ξ₀) z) =
      (fun ξ : K ↦ a (ξ + ξ₀) * expTr emb ξ z) ∘ (Equiv.addRight (-ξ₀)) := by
    funext ξ
    show a ξ * expTr emb ξ z * expTr emb (-ξ₀) z = a (ξ + -ξ₀ + ξ₀) * expTr emb (ξ + -ξ₀) z
    rw [neg_add_cancel_right, mul_assoc, expTr_add_freq]
  rw [e2] at h1
  exact (Equiv.hasSum_iff (Equiv.addRight (-ξ₀))).1 h1

/-- Averaging over the translations by `𝔞⁻¹ / q 𝔞⁻¹` keeps, of an expansion with frequencies in
`D q⁻¹ 𝔞`, the frequencies of `D 𝔞`. -/
theorem hasExpansion_average (q : Ideal O) (hq : q ≠ ⊥) {D : FractionalIdeal O⁰ K}
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {f : (ι → ℂ) → ℂ} {a : K → ℂ} (hf : HasExpansion emb f a) {𝔞 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (hsupp : ∀ ξ, a ξ ≠ 0 → ξ ∈ D * ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞))
    {S : Finset K}
    (hS : IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 1)) (colonSubgroup 𝔞 1) S)
    (hS0 : (S.card : ℂ) ≠ 0) :
    HasExpansion emb (fun z ↦ (S.card : ℂ)⁻¹ * ∑ s ∈ S, f (z + realPoint emb s))
      (fun ξ ↦ if ξ ∈ D * 𝔞 then a ξ else 0) := by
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
  have hper : ∀ ξ : K, a ξ ≠ 0 →
      ∀ b ∈ colonSubgroup 𝔞 (𝔮 * 1), ∃ n : ℤ, embTrace emb (ξ * b) = n := by
    intro ξ hξ b hb
    have h2 := (hdual (𝔮⁻¹ * 𝔞)⁻¹ (inv_ne_zero h𝔮i𝔞) ξ).1 (by rw [inv_inv]; exact hsupp ξ hξ)
    refine h2 b ?_
    have h3 := (mem_inv_mul_iff h𝔞).2 hb
    have e : (𝔮⁻¹ * 𝔞)⁻¹ = 𝔞⁻¹ * (𝔮 * 1) := by
      rw [mul_inv, inv_inv, mul_one, mul_comm]
    rw [e]
    exact h3
  refine ((hf.sum_translate emb hS hper).const_mul (S.card : ℂ)⁻¹).congr_coeff fun ξ ↦ ?_
  by_cases hξ : ξ ∈ D * 𝔞
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hξ),
      ite_eq_left_of_eq_true _ _ (eq_true ((hP ξ).2 hξ)), inv_mul_cancel_left₀ hS0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hξ),
      ite_eq_right_of_eq_false _ _ (eq_false fun h1 ↦ hξ ((hP ξ).1 h1)), mul_zero]

omit emb [Fintype ι] in
/-- Krull: a nonzero element lies outside `𝔠 qʲ` for some `j`. -/
theorem exists_notMem_mul_pow (q : Ideal O) [hqm : q.IsMaximal] {𝔠 : FractionalIdeal O⁰ K}
    (h𝔠 : 𝔠 ≠ 0) {ξ : K} (hξ : ξ ≠ 0) :
    ∃ j : ℕ, ξ ∉ 𝔠 * (q : FractionalIdeal O⁰ K) ^ j := by
  by_contra hcon
  have hall : ∀ j : ℕ, ξ ∈ 𝔠 * (q : FractionalIdeal O⁰ K) ^ j := fun j ↦
    by_contra fun h ↦ hcon ⟨j, h⟩
  -- the integral ideal `ξ 𝔠⁻¹`
  have h0 : spanSingleton O⁰ ξ * 𝔠⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_left ((spanSingleton_le_iff_mem (S := O⁰)).2 (hall 0)) 𝔠⁻¹
    rwa [pow_zero, mul_one, mul_inv_cancel₀ h𝔠] at h1
  obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.1 h0
  have hJle : ∀ j : ℕ, J ≤ q ^ j := by
    intro j
    have h1 := mul_le_mul_left ((spanSingleton_le_iff_mem (S := O⁰)).2 (hall j)) 𝔠⁻¹
    rw [mul_comm 𝔠, mul_assoc, mul_inv_cancel₀ h𝔠, mul_one, ← hJ, ← coeIdeal_pow] at h1
    exact (coeIdeal_le_coeIdeal K).1 h1
  have hJbot : J = ⊥ := by
    rw [eq_bot_iff, ← Ideal.iInf_pow_eq_bot_of_isDomain q hqm.ne_top]
    exact le_iInf hJle
  have h2 : spanSingleton O⁰ ξ * 𝔠⁻¹ = 0 := by
    rw [← hJ, hJbot]
    exact coeIdeal_bot
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hξ (spanSingleton_eq_zero_iff.1 h3)
  · exact inv_ne_zero h𝔠 h3

/-- An expansion with frequencies in `D 𝔞` that vanishes on the tube has all its coefficients
zero. -/
theorem HasExpansion.eq_zero_of_support (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥)
    {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {a : K → ℂ} {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (hf : HasExpansion emb (fun _ ↦ 0) a) (hsupp : ∀ ξ, a ξ ≠ 0 → ξ ∈ D * 𝔞) (ξ₀ : K) :
    a ξ₀ = 0 := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  have hN0 : ((Nat.card (O ⧸ q) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  by_cases hξ₀ : ξ₀ ∈ D * 𝔞
  swap
  · by_contra h
    exact hξ₀ (hsupp ξ₀ h)
  -- shift the frequency `ξ₀` to `0`
  have hf' : HasExpansion emb (fun _ ↦ 0) (fun ξ ↦ a (ξ + ξ₀)) := by
    have h1 := hf.shift emb ξ₀
    have e : (fun z : ι → ℂ ↦ (0 : ℂ) * expTr emb (-ξ₀) z) = fun _ ↦ 0 :=
      funext fun z ↦ zero_mul _
    rwa [e] at h1
  have hsupp' : ∀ ξ, a (ξ + ξ₀) ≠ 0 → ξ ∈ D * 𝔞 := fun ξ h ↦ by
    have h1 := fractionalIdeal_sub_mem (hsupp _ h) hξ₀
    rwa [add_sub_cancel_right] at h1
  -- the zero function has the expansions restricted to `D 𝔮ʲ 𝔞`
  have hstep : ∀ j : ℕ, HasExpansion emb (fun _ ↦ 0)
      (fun ξ ↦ if ξ ∈ D * (𝔮 ^ j * 𝔞) then a (ξ + ξ₀) else 0) := by
    intro j
    induction j with
    | zero =>
      refine hf'.congr_coeff fun ξ ↦ ?_
      rw [pow_zero, one_mul]
      by_cases h : ξ ∈ D * 𝔞
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
        by_contra h1
        exact h (hsupp' ξ h1)
    | succ j ih =>
      have h𝔞j : 𝔮 ^ (j + 1) * 𝔞 ≠ 0 := mul_ne_zero (pow_ne_zero _ h𝔮) h𝔞
      obtain ⟨S, hS, hcard⟩ := exists_cosetReps q h𝔞j (one_ne_zero (α := FractionalIdeal O⁰ K))
      have hS0 : (S.card : ℂ) ≠ 0 := by rw [hcard]; exact hN0
      have e𝔞 : 𝔮⁻¹ * (𝔮 ^ (j + 1) * 𝔞) = 𝔮 ^ j * 𝔞 := by
        rw [pow_succ', mul_assoc, inv_mul_cancel_left₀ h𝔮]
      have h1 := hasExpansion_average emb q hq hdual ih h𝔞j
        (fun ξ hξ ↦ by
          rw [e𝔞]
          by_contra h2
          exact hξ (ite_eq_right_of_eq_false _ _ (eq_false h2))) hS hS0
      have e0 : (fun z : ι → ℂ ↦ (S.card : ℂ)⁻¹ * ∑ s ∈ S, (0 : ℂ)) = fun _ ↦ 0 :=
        funext fun z ↦ by rw [Finset.sum_const_zero, mul_zero]
      rw [e0] at h1
      refine h1.congr_coeff fun ξ ↦ ?_
      have hle : D * (𝔮 ^ (j + 1) * 𝔞) ≤ D * (𝔮 ^ j * 𝔞) := by
        have h2 := coeIdeal_mul_le_self q (𝔮 ^ j * 𝔞)
        rw [← mul_assoc, ← pow_succ'] at h2
        exact mul_le_mul_right h2 D
      by_cases h : ξ ∈ D * (𝔮 ^ (j + 1) * 𝔞)
      · simp only [h, hle h, ↓reduceIte]
      · simp only [h, ↓reduceIte]
  -- evaluate at the point `i` of the tube
  have hz : (fun _ : ι ↦ Complex.I) ∈ hilbertTube ι := fun _ ↦ by simp
  have hD𝔞 : D * 𝔞 ≠ 0 := mul_ne_zero hD h𝔞
  have key := eq_zero_of_hasSum_restrict
    (u := fun ξ : K ↦ a (ξ + ξ₀) * expTr emb ξ (fun _ ↦ Complex.I))
    (hf' _ hz).summable (T := fun j ↦ {ξ : K | ξ ∈ D * (𝔮 ^ j * 𝔞)}) (x₀ := 0)
    (fun j j' hjj' ξ hξ ↦ by
      have hle : D * (𝔮 ^ j' * 𝔞) ≤ D * (𝔮 ^ j * 𝔞) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjj'
        have h2 : 𝔮 ^ d ≤ 1 := by
          rw [← coeIdeal_pow]
          exact coeIdeal_le_one
        have h3 := mul_le_mul_right h2 (D * (𝔮 ^ j * 𝔞))
        rw [mul_one] at h3
        have e : D * (𝔮 ^ (j + d) * 𝔞) = D * (𝔮 ^ j * 𝔞) * 𝔮 ^ d := by
          rw [pow_add]
          ring
        rw [e]
        exact h3
      exact hle hξ)
    (fun j ↦ Submodule.zero_mem ((D * (𝔮 ^ j * 𝔞) : FractionalIdeal O⁰ K) : Submodule O K))
    (fun ξ hξ ↦ by
      obtain ⟨j, hj⟩ := exists_notMem_mul_pow q hD𝔞 hξ
      refine ⟨j, fun h ↦ hj ?_⟩
      have e : D * 𝔞 * 𝔮 ^ j = D * (𝔮 ^ j * 𝔞) := by ring
      rw [e]
      exact h)
    (fun j ↦ by
      have h1 := hstep j _ hz
      have e : (fun ξ : K ↦ (if ξ ∈ D * (𝔮 ^ j * 𝔞) then a (ξ + ξ₀) else 0) *
          expTr emb ξ (fun _ ↦ Complex.I)) =
          fun ξ ↦ if ξ ∈ {ξ : K | ξ ∈ D * (𝔮 ^ j * 𝔞)} then
            a (ξ + ξ₀) * expTr emb ξ (fun _ ↦ Complex.I) else 0 := by
        funext ξ
        by_cases h : ξ ∈ D * (𝔮 ^ j * 𝔞)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
            ite_eq_left_of_eq_true _ _ (eq_true (show ξ ∈ {ξ : K | ξ ∈ D * (𝔮 ^ j * 𝔞)} from h))]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul,
            ite_eq_right_of_eq_false _ _
              (eq_false (show ξ ∉ {ξ : K | ξ ∈ D * (𝔮 ^ j * 𝔞)} from h))]
      rw [e] at h1
      exact h1)
  rw [zero_add, expTr_zero, mul_one] at key
  exact key

/-- A function on the tube has at most one expansion with frequencies in `D 𝔞`. -/
theorem HasExpansion.unique (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥)
    {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {f : (ι → ℂ) → ℂ} {a b : K → ℂ} {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0)
    (ha : HasExpansion emb f a) (hb : HasExpansion emb f b)
    (hsa : ∀ ξ, a ξ ≠ 0 → ξ ∈ D * 𝔞) (hsb : ∀ ξ, b ξ ≠ 0 → ξ ∈ D * 𝔞) (ξ : K) : a ξ = b ξ := by
  have h1 := ha.add (hb.const_mul (-1))
  have e : (fun z : ι → ℂ ↦ f z + -1 * f z) = fun _ ↦ 0 := funext fun z ↦ by ring
  rw [e] at h1
  have h2 := HasExpansion.eq_zero_of_support emb q hq hD hdual h𝔞 h1 (fun ξ hξ ↦ by
    by_contra hcon
    have ha0 : a ξ = 0 := by
      by_contra h3
      exact hcon (hsa ξ h3)
    have hb0 : b ξ = 0 := by
      by_contra h3
      exact hcon (hsb ξ h3)
    exact hξ (by rw [ha0, hb0]; ring)) ξ
  linear_combination h2

omit [Fintype ι] in
/-- The standard expansion at the chart `𝔞` has its frequencies in `D 𝔞`. -/
theorem stdCoeff_support (D : FractionalIdeal O⁰ K) (c c₀ : FractionalIdeal O⁰ K → ℂ)
    (𝔞 : FractionalIdeal O⁰ K) (ξ : K) (h : stdCoeff emb D c c₀ 𝔞 ξ ≠ 0) : ξ ∈ D * 𝔞 := by
  by_cases h0 : ξ = 0
  · rw [h0]
    exact Submodule.zero_mem ((D * 𝔞 : FractionalIdeal O⁰ K) : Submodule O K)
  · by_contra hcon
    exact h (stdCoeff_of_not emb D c c₀ 𝔞 h0 fun h1 ↦ hcon h1.1)

/-- The constant terms of a form of level `n` are determined by the form. -/
theorem IsLevelForm.const_unique (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥)
    {n : Ideal O} {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {k : ℤ} {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ c' c₀' : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀)
    (h' : IsLevelForm emb n D k χ Φ c' c₀') {𝔞 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) :
    c₀ 𝔞 = c₀' 𝔞 := by
  have h1 := HasExpansion.unique emb q hq hD hdual h𝔞 (h.expansion 𝔞 h𝔞) (h'.expansion 𝔞 h𝔞)
    (stdCoeff_support emb D c c₀ 𝔞) (stdCoeff_support emb D c' c₀' 𝔞) 0
  rwa [stdCoeff_zero, stdCoeff_zero] at h1

/-- The Fourier coefficients of a form of level `n` at the nonzero integral ideals are determined
by the form. -/
theorem IsLevelForm.coeff_unique (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥)
    {n : Ideal O} {D : FractionalIdeal O⁰ K} (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {k : ℤ} {χ : Ideal O → ℂ} {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {c c₀ c' c₀' : FractionalIdeal O⁰ K → ℂ} (h : IsLevelForm emb n D k χ Φ c c₀)
    (h' : IsLevelForm emb n D k χ Φ c' c₀') {𝔪 : Ideal O} (h𝔪 : 𝔪 ≠ ⊥) :
    c (𝔪 : FractionalIdeal O⁰ K) = c' (𝔪 : FractionalIdeal O⁰ K) := by
  have h𝔪' : (𝔪 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔪
  set 𝔞 : FractionalIdeal O⁰ K := D⁻¹ * (𝔪 : FractionalIdeal O⁰ K)⁻¹ with h𝔞def
  have h𝔞 : 𝔞 ≠ 0 := mul_ne_zero (inv_ne_zero hD) (inv_ne_zero h𝔪')
  have hD𝔞 : D * 𝔞 = (𝔪 : FractionalIdeal O⁰ K)⁻¹ := by
    rw [h𝔞def, mul_inv_cancel_left₀ hD]
  have h1 := HasExpansion.unique emb q hq hD hdual h𝔞 (h.expansion 𝔞 h𝔞) (h'.expansion 𝔞 h𝔞)
    (stdCoeff_support emb D c c₀ 𝔞) (stdCoeff_support emb D c' c₀' 𝔞) 1
  have hmem : (1 : K) ∈ D * 𝔞 ∧ ∀ i, 0 < emb i (1 : K) := by
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [hD𝔞]
      exact one_mem_inv_coeIdeal h𝔪
    · rw [map_one]
      exact one_pos
  have e : spanSingleton O⁰ (1 : K) * (D * 𝔞)⁻¹ = (𝔪 : FractionalIdeal O⁰ K) := by
    have e1 : spanSingleton O⁰ (1 : K) = 1 := map_one _
    rw [e1, one_mul, hD𝔞, inv_inv]
  rwa [stdCoeff_of_mem emb D c c₀ 𝔞 one_ne_zero hmem,
    stdCoeff_of_mem emb D c' c₀' 𝔞 one_ne_zero hmem, e] at h1

end New.BrumerStark
