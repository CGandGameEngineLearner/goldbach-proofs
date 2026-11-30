import New.BrumerStark.HilbertHecke
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Representatives of `𝔞⁻¹ 𝔟` modulo `q 𝔞⁻¹ 𝔟`, and the Hecke theorem with `N = |O / q|`

For a maximal ideal `q` with finite residue field and nonzero fractional ideals `𝔞`, `𝔟`,
`exists_cosetReps` gives a set of representatives of `𝔞⁻¹ 𝔟` modulo `q 𝔞⁻¹ 𝔟` with `|O / q|`
elements: the multiples `r c₀` of a generator `c₀` of `𝔞⁻¹ 𝔟` modulo `q`, `r` running over
representatives of `O / q`. This removes the hypothesis on representatives from
`IsHilbertForm.heckeOp` (`IsHilbertForm.heckeOp_of_finite`).
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K]

omit [IsDedekindDomain O] in
/-- A set of representatives of `O` modulo an ideal of finite index, with as many elements as the
quotient. -/
theorem exists_ideal_reps (q : Ideal O) [Finite (O ⧸ q)] :
    ∃ T : Finset O, (∀ x : O, ∃! r, r ∈ T ∧ x - r ∈ q) ∧ T.card = Nat.card (O ⧸ q) := by
  have : Fintype (O ⧸ q) := Fintype.ofFinite _
  have hout : ∀ y : O ⧸ q, Ideal.Quotient.mk q (Quotient.out y) = y := fun y ↦ Quotient.out_eq y
  have hinj : Function.Injective (Quotient.out : O ⧸ q → O) := fun y y' h ↦ by
    rw [← hout y, ← hout y', h]
  refine ⟨Finset.univ.image (Quotient.out : O ⧸ q → O), fun x ↦ ?_, ?_⟩
  · refine ⟨Quotient.out (Ideal.Quotient.mk q x), ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩,
      ?_⟩
    · rw [← Ideal.Quotient.eq, hout]
    · rintro r ⟨hr, hxr⟩
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hr
      have h1 : Ideal.Quotient.mk q x = y := by
        rw [Ideal.Quotient.eq.2 hxr, hout]
      rw [h1]
  · rw [Finset.card_image_of_injective _ hinj, Nat.card_eq_fintype_card]
    exact Finset.card_univ

/-- Representatives of `𝔞⁻¹ 𝔟` modulo `q 𝔞⁻¹ 𝔟`: there are `|O / q|` of them. -/
theorem exists_cosetReps (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)]
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) :
    ∃ S : Finset K,
      IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S ∧
        S.card = Nat.card (O ⧸ q) := by
  set 𝔠 : FractionalIdeal O⁰ K := 𝔞⁻¹ * 𝔟 with h𝔠def
  have h𝔠 : 𝔠 ≠ 0 := mul_ne_zero (inv_ne_zero h𝔞) h𝔟
  have hcol : ∀ β : K, β ∈ colonSubgroup 𝔞 𝔟 ↔ β ∈ 𝔠 := fun β ↦ (mem_inv_mul_iff h𝔞).symm
  have hcolq : ∀ β : K, β ∈ colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟) ↔
      β ∈ (q : FractionalIdeal O⁰ K) * 𝔠 := fun β ↦ by
    rw [mem_colonSubgroup, ← mem_inv_mul_iff h𝔞, h𝔠def, mul_left_comm]
  obtain ⟨c₀, hc₀, j, t, ht, hjt, hj⟩ := exists_generator_mod q h𝔠
  -- `j x` is a multiple of `c₀` for `x ∈ 𝔠`
  have hjx : ∀ x ∈ 𝔠, ∃ r : O, r • c₀ = algebraMap O K j * x := fun x hx ↦ by
    have h1 := mul_mem_mul hj hx
    rw [mul_assoc, inv_mul_cancel₀ h𝔠, mul_one] at h1
    exact (mem_spanSingleton (S := O⁰)).1 h1
  have hqmem : ∀ r ∈ q, ∀ x ∈ 𝔠, r • x ∈ (q : FractionalIdeal O⁰ K) * 𝔠 := fun r hr x hx ↦ by
    rw [Algebra.smul_def]
    exact mul_mem_mul (mem_coeIdeal_of_mem O⁰ hr) hx
  -- `c₀` is not in `q 𝔠`
  have hc₀q : c₀ ∉ (q : FractionalIdeal O⁰ K) * 𝔠 := by
    intro hcon
    refine coeIdeal_mul_ne_self q h𝔠 (le_antisymm (coeIdeal_mul_le_self q 𝔠) fun x hx ↦ ?_)
    obtain ⟨r, hr⟩ := hjx x hx
    have e : x = r • c₀ + t • x := by
      rw [hr, Algebra.smul_def t, ← add_mul, ← map_add, hjt, map_one, one_mul]
    rw [e]
    exact fractionalIdeal_add_mem (fractionalIdeal_smul_mem r hcon) (hqmem t ht x hx)
  -- a multiple `r c₀` lies in `q 𝔠` only for `r ∈ q`
  have hker : ∀ r : O, r • c₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔠 → r ∈ q := by
    intro r hr
    by_contra hrq
    obtain ⟨u, v, hv, huv⟩ := Ideal.IsMaximal.exists_inv (I := q) inferInstance hrq
    refine hc₀q ?_
    have e : c₀ = u • (r • c₀) + v • c₀ := by
      rw [smul_smul, ← add_smul, huv, one_smul]
    rw [e]
    exact fractionalIdeal_add_mem (fractionalIdeal_smul_mem u hr) (hqmem v hv c₀ hc₀)
  obtain ⟨T, hT, hTcard⟩ := exists_ideal_reps q
  have hTinj : ∀ r ∈ T, ∀ r' ∈ T, r - r' ∈ q → r = r' := by
    intro r hr r' hr' h
    obtain ⟨r₀, -, hun⟩ := hT r
    have e1 : r = r₀ := hun r ⟨hr, by rw [sub_self]; exact q.zero_mem⟩
    have e2 : r' = r₀ := hun r' ⟨hr', h⟩
    exact e1.trans e2.symm
  have hinj : Set.InjOn (fun r : O ↦ r • c₀) (T : Set O) := by
    intro r hr r' hr' h
    refine hTinj r hr r' hr' (hker _ ?_)
    have e : (r - r') • c₀ = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 h
    rw [e]
    exact Submodule.zero_mem
      (((q : FractionalIdeal O⁰ K) * 𝔠 : FractionalIdeal O⁰ K) : Submodule O K)
  refine ⟨T.image fun r : O ↦ r • c₀, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
    exact (hcol _).2 (fractionalIdeal_smul_mem r hc₀)
  · intro b hb
    have hb𝔠 : b ∈ 𝔠 := (hcol b).1 hb
    obtain ⟨r₁, hr₁⟩ := hjx b hb𝔠
    obtain ⟨r, ⟨hrT, hr⟩, -⟩ := hT r₁
    have hbe : b = r₁ • c₀ + t • b := by
      rw [hr₁, Algebra.smul_def t, ← add_mul, ← map_add, hjt, map_one, one_mul]
    refine ⟨r • c₀, ⟨Finset.mem_image_of_mem _ hrT, (hcolq _).2 ?_⟩, ?_⟩
    · have e : b - r • c₀ = (r₁ - r) • c₀ + t • b := by
        rw [sub_smul]
        linear_combination hbe
      rw [e]
      exact fractionalIdeal_add_mem (hqmem _ hr c₀ hc₀) (hqmem t ht b hb𝔠)
    · rintro s ⟨hs, hbs⟩
      obtain ⟨r', hr'T, rfl⟩ := Finset.mem_image.1 hs
      have h1 : (r' - r₁) • c₀ ∈ (q : FractionalIdeal O⁰ K) * 𝔠 := by
        have e : (r' - r₁) • c₀ = t • b - (b - r' • c₀) := by
          rw [sub_smul]
          linear_combination hbe
        rw [e]
        exact fractionalIdeal_sub_mem (hqmem t ht b hb𝔠) ((hcolq _).1 hbs)
      have h2 : r' - r ∈ q := by
        have e : r' - r = (r' - r₁) + (r₁ - r) := by ring
        rw [e]
        exact q.add_mem (hker _ h1) hr
      rw [hTinj r' hr'T r hrT h2]
  · rw [Finset.card_image_of_injOn hinj, hTcard]

variable {ι : Type*} (emb : ι → K →+* ℝ) [Fintype ι] [Nonempty ι]

/-- The Hecke operator `T_q` at a prime with finite residue field: `IsHilbertForm.heckeOp` with
`N = |O / q|`. -/
theorem IsHilbertForm.heckeOp_of_finite {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ : FractionalIdeal O⁰ K → ℂ} {Φ : Submodule O (EmbSpace emb) → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsHilbertForm emb D k χ Φ c c₀) (q : Ideal O)
    [q.IsMaximal] [Finite (O ⧸ q)] (hq : q ≠ ⊥) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    (hχN : χ (q : FractionalIdeal O⁰ K) * (Nat.card (O ⧸ q) : ℕ) ≠ 0) :
    IsHilbertForm emb D k χ
      (New.BrumerStark.heckeOp emb (χ (q : FractionalIdeal O⁰ K) * (Nat.card (O ⧸ q) : ℕ))⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal O⁰ K) * 𝔪) +
        (χ (q : FractionalIdeal O⁰ K) * (Nat.card (O ⧸ q) : ℕ))⁻¹ *
          if 𝔪 ≤ (q : FractionalIdeal O⁰ K) then c (𝔪 * (q : FractionalIdeal O⁰ K)⁻¹) else 0)
      (fun 𝔞 ↦ c₀ (𝔞 * (q : FractionalIdeal O⁰ K)⁻¹) +
        (χ (q : FractionalIdeal O⁰ K) * (Nat.card (O ⧸ q) : ℕ))⁻¹ *
          c₀ ((q : FractionalIdeal O⁰ K) * 𝔞)) :=
  h.heckeOp emb q hq hD hdual (fun _ _ h𝔞 h𝔟 ↦ exists_cosetReps q h𝔞 h𝔟) hχN

end New.BrumerStark
