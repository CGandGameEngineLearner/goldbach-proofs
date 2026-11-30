import New.BrumerStark.HilbertHeckeLevel

/-!
# `T_q` and `U_q` map forms of level `n` to forms of level `n`

* `IsLevelForm.heckeT`: for a prime `q` not dividing `n`, `T_q Φ` is a form of level `n`, with
  `c(𝔪) ↦ c(q 𝔪) + χ(q) N(q)⁻¹ c(𝔪 q⁻¹)` and `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞) + χ(q) N(q)⁻¹ c₀(q 𝔞)`.
* `IsLevelForm.heckeU`: for a prime `q` dividing `n`, `U_q Φ` is a form of level `n`, with
  `c(𝔪) ↦ c(q 𝔪)` and `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞)`.

Shimura 1978 (2.20)–(2.23); Dasgupta–Kakde (97), where `χ(q) N(q)⁻¹ = ψ(q) N(q)^(k-1)`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)
  [IsDedekindDomain O] [IsFractionRing O K]

omit emb in
/-- `1 ∈ 𝔠⁻¹` for a nonzero integral ideal `𝔠`. -/
theorem one_mem_inv_coeIdeal {I : Ideal O} (hI : I ≠ ⊥) :
    (1 : K) ∈ (I : FractionalIdeal O⁰ K)⁻¹ := by
  have hI' : (I : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hI
  have h1 : (1 : FractionalIdeal O⁰ K) ≤ (I : FractionalIdeal O⁰ K)⁻¹ := by
    have h2 := mul_le_mul_left (coeIdeal_le_one (I := I) (S := O⁰) (P := K))
      (I : FractionalIdeal O⁰ K)⁻¹
    rwa [mul_inv_cancel₀ hI', one_mul] at h2
  exact h1 (one_mem_one O⁰)

omit emb in
/-- `1 ∉ q 𝔠⁻¹` for `𝔠` prime to `n` and `q` a prime dividing `n`. -/
theorem one_notMem_mul_inv_coeIdeal {q I n : Ideal O} [hq : q.IsMaximal] (hI : I ≠ ⊥)
    (hIn : I ⊔ n = ⊤) (hnq : n ≤ q) :
    (1 : K) ∉ (q : FractionalIdeal O⁰ K) * (I : FractionalIdeal O⁰ K)⁻¹ := by
  intro h
  have hI' : (I : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 hI
  have h1 : (1 : FractionalIdeal O⁰ K) ≤
      (q : FractionalIdeal O⁰ K) * (I : FractionalIdeal O⁰ K)⁻¹ := by
    have e : spanSingleton O⁰ (1 : K) = 1 := map_one _
    rw [← e]
    exact (spanSingleton_le_iff_mem (S := O⁰)).2 h
  have h2 := mul_le_mul_left h1 (I : FractionalIdeal O⁰ K)
  rw [one_mul, inv_mul_cancel_right₀ hI'] at h2
  have h3 : I ≤ q := (coeIdeal_le_coeIdeal K).1 h2
  have h4 : (⊤ : Ideal O) ≤ q := by
    rw [← hIn]
    exact sup_le h3 hnq
  exact hq.ne_top (top_le_iff.1 h4)

variable [Nonempty ι]

/-- The vector `1` lies in `q (𝔞 z ⊕ q⁻¹ 𝔟)` exactly when `1 ∈ 𝔟`. -/
theorem oneVec_mem_smul_chartLattice_inv (q : Ideal O) (hq : q ≠ ⊥)
    (𝔞 𝔟 : FractionalIdeal O⁰ K) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    oneVec emb ∈ q • chartLattice emb 𝔞 ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔟) z ↔ (1 : K) ∈ 𝔟 := by
  rw [smul_chartLattice, mul_inv_cancel_left₀ (coeIdeal_ne_zero.2 hq),
    oneVec_mem_chartLattice emb hz]

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- The vector `1` lies in `q (𝔞 z ⊕ 𝔟)` exactly when `1 ∈ q 𝔟`. -/
theorem oneVec_mem_smul_chartLattice (q : Ideal O) (𝔞 𝔟 : FractionalIdeal O⁰ K) {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) :
    oneVec emb ∈ q • chartLattice emb 𝔞 𝔟 z ↔ (1 : K) ∈ (q : FractionalIdeal O⁰ K) * 𝔟 := by
  rw [smul_chartLattice, oneVec_mem_chartLattice emb hz]

variable [Fintype ι]

/-- `T_q`, for a prime `q` not dividing the level, maps forms of level `n` to forms of level `n`
and acts on the Fourier coefficients by `c(𝔪) ↦ c(q 𝔪) + χ(q) N(q)⁻¹ c(𝔪 q⁻¹)`, on the constant
terms by `c₀(𝔞) ↦ c₀(q⁻¹ 𝔞) + χ(q) N(q)⁻¹ c₀(q 𝔞)`. -/
theorem IsLevelForm.heckeT {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ} {χ : Ideal O → ℂ}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} {c c₀ : FractionalIdeal O⁰ K → ℂ}
    (h : IsLevelForm emb n D k χ Φ c c₀) (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)]
    (hq : q ≠ ⊥) (hqn : q ⊔ n = ⊤) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    IsLevelForm emb n D k χ
      (New.BrumerStark.heckeT emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal O⁰ K) * 𝔪) +
        χ q * ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ *
          if 𝔪 ≤ (q : FractionalIdeal O⁰ K) then c (𝔪 * (q : FractionalIdeal O⁰ K)⁻¹) else 0)
      (fun 𝔞 ↦ c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞) +
        χ q * ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ * c₀ ((q : FractionalIdeal O⁰ K) * 𝔞)) := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  have h𝔮i : 𝔮⁻¹ ≠ 0 := inv_ne_zero h𝔮
  set ν : ℂ := ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ with hνdef
  have hN0 : ((Nat.card (O ⧸ q) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- dependence on the marked vector
    intro L e e' hee
    show ν * ∑ᶠ L'' ∈ supLattices emb q L, Φ L'' e = ν * ∑ᶠ L'' ∈ supLattices emb q L, Φ L'' e'
    have key : ∀ L'' ∈ supLattices emb q L, Φ L'' e = Φ L'' e' := fun L'' hL'' ↦
      h.congr L'' e e' (Submodule.smul_mono (le_refl n) hL''.1 hee)
    rw [finsum_mem_congr rfl key]
  · -- homogeneity
    intro α hα L e
    show ν * ∑ᶠ L'' ∈ supLattices emb q (L.map (scaleMap emb α)),
        Φ L'' (scaleMap (O := O) emb α e) =
      (∏ i, α i) ^ (-k) * (ν * ∑ᶠ L'' ∈ supLattices emb q L, Φ L'' e)
    have key : ∀ L' ∈ supLattices emb q L,
        Φ (L'.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L' e :=
      fun L' _ ↦ h.homog α hα L' e
    rw [supLattices_map emb q (scaleMap_injective emb hα) (scaleMap_surjective emb hα),
      finsum_mem_image (Submodule.map_injective_of_injective (scaleMap_injective emb hα)).injOn,
      finsum_mem_congr rfl key, ← mul_finsum_mem]
    ring
  · -- central character
    intro 𝔢 𝔠 h𝔢 h𝔠 h𝔢n h𝔠n 𝔞 h𝔞 z hz
    have h𝔢' : (𝔢 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔢
    have h𝔠' : (𝔠 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔠
    obtain ⟨S, hS, -⟩ := exists_cosetReps q h𝔞 (inv_ne_zero h𝔠')
    have hS' : IsCosetReps
        (colonSubgroup ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
          (𝔮 * ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹)))
        (colonSubgroup ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
          ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹)) S := by
      rw [mul_left_comm 𝔮, colonSubgroup_mul_left (inv_ne_zero h𝔢') h𝔞,
        colonSubgroup_mul_left (inv_ne_zero h𝔢') h𝔞]
      exact hS
    show ν * ∑ᶠ L'' ∈ supLattices emb q (chartLattice emb ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
        ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) z), Φ L'' (oneVec emb) =
      χ 𝔢 * (ν * ∑ᶠ L'' ∈ supLattices emb q
        (chartLattice emb 𝔞 (𝔠 : FractionalIdeal O⁰ K)⁻¹ z), Φ L'' (oneVec emb))
    rw [finsum_supLattices_chartLattice emb q hq (mul_ne_zero (inv_ne_zero h𝔢') h𝔞)
        (mul_ne_zero (inv_ne_zero h𝔢') (inv_ne_zero h𝔠')) hz hS' fun L'' ↦ Φ L'' (oneVec emb),
      finsum_supLattices_chartLattice emb q hq h𝔞 (inv_ne_zero h𝔠') hz hS
        fun L'' ↦ Φ L'' (oneVec emb)]
    have hcop : (q * 𝔠) ⊔ n = ⊤ := Ideal.isCoprime_iff_sup_eq.1
      ((Ideal.isCoprime_iff_sup_eq.2 hqn).mul_left (Ideal.isCoprime_iff_sup_eq.2 h𝔠n))
    have e1 : Φ (chartLattice emb ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
        (𝔮⁻¹ * ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹)) z) (oneVec emb) =
        χ 𝔢 * Φ (chartLattice emb 𝔞 (𝔮⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) z) (oneVec emb) := by
      have h1 := h.ideal_homog 𝔢 (q * 𝔠) h𝔢 (mul_ne_zero hq h𝔠) h𝔢n hcop 𝔞 h𝔞 z hz
      rw [coeIdeal_mul, mul_inv] at h1
      rwa [mul_left_comm (𝔢 : FractionalIdeal O⁰ K)⁻¹] at h1
    have e2 : ∀ s ∈ S, Φ (chartLattice emb (𝔮⁻¹ * ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞))
        ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) (z + realPoint emb s))
          (oneVec emb) =
        χ 𝔢 * Φ (chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹ (z + realPoint emb s))
          (oneVec emb) := fun s _ ↦ by
      rw [mul_left_comm 𝔮⁻¹]
      exact h.ideal_homog 𝔢 𝔠 h𝔢 h𝔠 h𝔢n h𝔠n (𝔮⁻¹ * 𝔞) (mul_ne_zero h𝔮i h𝔞) _
        (realPoint_add_mem_tube emb hz s)
    rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum]
    ring
  · -- the expansion at the chart `𝔞 z ⊕ O`
    intro 𝔞 h𝔞
    obtain ⟨S, hS, hcard⟩ := exists_cosetReps q h𝔞 (one_ne_zero (α := FractionalIdeal O⁰ K))
    have hS0 : (S.card : ℂ) ≠ 0 := by rw [hcard]; exact hN0
    have hval : ∀ z ∈ hilbertTube ι,
        New.BrumerStark.heckeT emb ν q Φ (chartLattice emb 𝔞 1 z) (oneVec emb) =
          χ q * ν * Φ (chartLattice emb (𝔮 * 𝔞) 1 z) (oneVec emb) +
            (S.card : ℂ)⁻¹ * ∑ s ∈ S,
              Φ (chartLattice emb (𝔮⁻¹ * 𝔞) 1 (z + realPoint emb s)) (oneVec emb) := by
      intro z hz
      show ν * ∑ᶠ L'' ∈ supLattices emb q (chartLattice emb 𝔞 1 z), Φ L'' (oneVec emb) = _
      rw [finsum_supLattices_chartLattice emb q hq h𝔞 one_ne_zero hz hS
        fun L'' ↦ Φ L'' (oneVec emb)]
      have e3 := h.ideal_homog q ⊤ hq top_ne_bot hqn (top_sup_eq n) (𝔮 * 𝔞) (mul_ne_zero h𝔮 h𝔞)
        z hz
      rw [inv_mul_cancel_left₀ h𝔮, coeIdeal_top, inv_one] at e3
      rw [e3, hcard]
      ring
    have hE := ((h.expansion (𝔮 * 𝔞) (mul_ne_zero h𝔮 h𝔞)).const_mul (χ q * ν)).add
      (h.expansion_sum_translate emb q hq hdual h𝔞 hS hS0)
    intro z hz
    show HasSum _ (New.BrumerStark.heckeT emb ν q Φ (chartLattice emb 𝔞 1 z) (oneVec emb))
    rw [hval z hz]
    exact (hE.congr_coeff fun ξ ↦ stdCoeff_hecke emb q hq hD c c₀ h𝔞 (χ q * ν) ξ) z hz

/-- `U_q`, for a prime `q` dividing the level, maps forms of level `n` to forms of level `n` and
acts on the Fourier coefficients by `c(𝔪) ↦ c(q 𝔪)`, on the constant terms by
`c₀(𝔞) ↦ c₀(q⁻¹ 𝔞)`. -/
theorem IsLevelForm.heckeU {n : Ideal O} {D : FractionalIdeal O⁰ K} {k : ℤ} {χ : Ideal O → ℂ}
    {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ} {c c₀ : FractionalIdeal O⁰ K → ℂ}
    (h : IsLevelForm emb n D k χ Φ c c₀) (q : Ideal O) [q.IsMaximal] [Finite (O ⧸ q)]
    (hq : q ≠ ⊥) (hnq : n ≤ q) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n) :
    IsLevelForm emb n D k χ
      (New.BrumerStark.heckeU emb ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal O⁰ K) * 𝔪))
      (fun 𝔞 ↦ c₀ ((q : FractionalIdeal O⁰ K)⁻¹ * 𝔞)) := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  have h𝔮i : 𝔮⁻¹ ≠ 0 := inv_ne_zero h𝔮
  set ν : ℂ := ((Nat.card (O ⧸ q) : ℕ) : ℂ)⁻¹ with hνdef
  have hN0 : ((Nat.card (O ⧸ q) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  -- the value of `U_q Φ` at a chart `𝔞 z ⊕ 𝔠⁻¹`
  have hchart : ∀ (𝔠 : Ideal O), 𝔠 ≠ ⊥ → 𝔠 ⊔ n = ⊤ → ∀ 𝔞 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 →
      ∀ z ∈ hilbertTube ι, ∀ S : Finset K,
        IsCosetReps (colonSubgroup 𝔞 (𝔮 * (𝔠 : FractionalIdeal O⁰ K)⁻¹))
          (colonSubgroup 𝔞 (𝔠 : FractionalIdeal O⁰ K)⁻¹) S →
        New.BrumerStark.heckeU emb ν q Φ
            (chartLattice emb 𝔞 (𝔠 : FractionalIdeal O⁰ K)⁻¹ z) (oneVec emb) =
          ν * ∑ s ∈ S, Φ (chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹
            (z + realPoint emb s)) (oneVec emb) := by
    intro 𝔠 h𝔠 h𝔠n 𝔞 h𝔞 z hz S hS
    have h𝔠' : (𝔠 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔠
    show ν * ∑ᶠ L'' ∈ supLattices emb q (chartLattice emb 𝔞 (𝔠 : FractionalIdeal O⁰ K)⁻¹ z),
        (if oneVec emb ∈ q • L'' then 0 else Φ L'' (oneVec emb)) = _
    rw [finsum_supLattices_chartLattice emb q hq h𝔞 (inv_ne_zero h𝔠') hz hS
      fun L'' ↦ if oneVec emb ∈ q • L'' then 0 else Φ L'' (oneVec emb)]
    have e1 : oneVec emb ∈ q • chartLattice emb 𝔞 (𝔮⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) z :=
      (oneVec_mem_smul_chartLattice_inv emb q hq 𝔞 _ hz).2 (one_mem_inv_coeIdeal h𝔠)
    have e2 : ∀ s ∈ S, (if oneVec emb ∈ q • chartLattice emb (𝔮⁻¹ * 𝔞)
          (𝔠 : FractionalIdeal O⁰ K)⁻¹ (z + realPoint emb s) then 0
        else Φ (chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹ (z + realPoint emb s))
          (oneVec emb)) =
        Φ (chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹ (z + realPoint emb s))
          (oneVec emb) := fun s _ ↦ by
      have h1 : oneVec emb ∉ q • chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹
          (z + realPoint emb s) := fun h2 ↦
        one_notMem_mul_inv_coeIdeal h𝔠 h𝔠n hnq
          ((oneVec_mem_smul_chartLattice emb q _ _ (realPoint_add_mem_tube emb hz s)).1 h2)
      rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    rw [ite_eq_left_of_eq_true _ _ (eq_true e1), zero_add, Finset.sum_congr rfl e2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- dependence on the marked vector
    intro L e e' hee
    show ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e ∈ q • L'' then 0 else Φ L'' e) =
      ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e' ∈ q • L'' then 0 else Φ L'' e')
    have key : ∀ L'' ∈ supLattices emb q L,
        (if e ∈ q • L'' then 0 else Φ L'' e) = (if e' ∈ q • L'' then 0 else Φ L'' e') := by
      intro L'' hL''
      have hmem : e - e' ∈ q • L'' := Submodule.smul_mono hnq hL''.1 hee
      have hΦ : Φ L'' e = Φ L'' e' :=
        h.congr L'' e e' (Submodule.smul_mono (le_refl n) hL''.1 hee)
      by_cases he : e ∈ q • L''
      · have he' : e' ∈ q • L'' := by
          have e0 : e' = e - (e - e') := by abel
          rw [e0]
          exact Submodule.sub_mem _ he hmem
        rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true he')]
      · have he' : e' ∉ q • L'' := fun h1 ↦ by
          have e0 : e = e' + (e - e') := by abel
          exact he (by rw [e0]; exact Submodule.add_mem _ h1 hmem)
        rw [ite_eq_right_of_eq_false _ _ (eq_false he),
          ite_eq_right_of_eq_false _ _ (eq_false he'), hΦ]
    rw [finsum_mem_congr rfl key]
  · -- homogeneity
    intro α hα L e
    have hinj := scaleMap_injective (O := O) emb hα
    show ν * ∑ᶠ L'' ∈ supLattices emb q (L.map (scaleMap emb α)),
        (if scaleMap (O := O) emb α e ∈ q • L'' then 0
          else Φ L'' (scaleMap (O := O) emb α e)) =
      (∏ i, α i) ^ (-k) * (ν * ∑ᶠ L'' ∈ supLattices emb q L, (if e ∈ q • L'' then 0 else Φ L'' e))
    have key : ∀ L' ∈ supLattices emb q L,
        (if scaleMap (O := O) emb α e ∈ q • L'.map (scaleMap emb α) then 0
          else Φ (L'.map (scaleMap emb α)) (scaleMap (O := O) emb α e)) =
        (∏ i, α i) ^ (-k) * (if e ∈ q • L' then 0 else Φ L' e) := by
      intro L' _
      have hiff : scaleMap (O := O) emb α e ∈ q • L'.map (scaleMap emb α) ↔ e ∈ q • L' := by
        rw [← Submodule.map_smul'']
        exact ⟨fun ⟨w, hw, hwe⟩ ↦ hinj hwe ▸ hw, fun h1 ↦ ⟨e, h1, rfl⟩⟩
      by_cases he : e ∈ q • L'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.2 he)),
          ite_eq_left_of_eq_true _ _ (eq_true he), mul_zero]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h1 ↦ he (hiff.1 h1)),
          ite_eq_right_of_eq_false _ _ (eq_false he), h.homog α hα L' e]
    rw [supLattices_map emb q hinj (scaleMap_surjective emb hα),
      finsum_mem_image (Submodule.map_injective_of_injective hinj).injOn,
      finsum_mem_congr rfl key, ← mul_finsum_mem]
    ring
  · -- central character
    intro 𝔢 𝔠 h𝔢 h𝔠 h𝔢n h𝔠n 𝔞 h𝔞 z hz
    have h𝔢' : (𝔢 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔢
    have h𝔠' : (𝔠 : FractionalIdeal O⁰ K) ≠ 0 := coeIdeal_ne_zero.2 h𝔠
    obtain ⟨S, hS, -⟩ := exists_cosetReps q h𝔞 (inv_ne_zero h𝔠')
    have hcop : (𝔢 * 𝔠) ⊔ n = ⊤ := Ideal.isCoprime_iff_sup_eq.1
      ((Ideal.isCoprime_iff_sup_eq.2 h𝔢n).mul_left (Ideal.isCoprime_iff_sup_eq.2 h𝔠n))
    have hprod : ((𝔢 * 𝔠 : Ideal O) : FractionalIdeal O⁰ K)⁻¹ =
        (𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹ := by
      rw [coeIdeal_mul, mul_inv]
    have hS' : IsCosetReps
        (colonSubgroup ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
          (𝔮 * ((𝔢 * 𝔠 : Ideal O) : FractionalIdeal O⁰ K)⁻¹))
        (colonSubgroup ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
          ((𝔢 * 𝔠 : Ideal O) : FractionalIdeal O⁰ K)⁻¹) S := by
      rw [hprod, mul_left_comm 𝔮, colonSubgroup_mul_left (inv_ne_zero h𝔢') h𝔞,
        colonSubgroup_mul_left (inv_ne_zero h𝔢') h𝔞]
      exact hS
    have hL := hchart (𝔢 * 𝔠) (mul_ne_zero h𝔢 h𝔠) hcop ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞)
      (mul_ne_zero (inv_ne_zero h𝔢') h𝔞) z hz S hS'
    rw [hprod] at hL
    rw [hL, hchart 𝔠 h𝔠 h𝔠n 𝔞 h𝔞 z hz S hS]
    have e2 : ∀ s ∈ S, Φ (chartLattice emb (𝔮⁻¹ * ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * 𝔞))
        ((𝔢 : FractionalIdeal O⁰ K)⁻¹ * (𝔠 : FractionalIdeal O⁰ K)⁻¹) (z + realPoint emb s))
          (oneVec emb) =
        χ 𝔢 * Φ (chartLattice emb (𝔮⁻¹ * 𝔞) (𝔠 : FractionalIdeal O⁰ K)⁻¹ (z + realPoint emb s))
          (oneVec emb) := fun s _ ↦ by
      rw [mul_left_comm 𝔮⁻¹]
      exact h.ideal_homog 𝔢 𝔠 h𝔢 h𝔠 h𝔢n h𝔠n (𝔮⁻¹ * 𝔞) (mul_ne_zero h𝔮i h𝔞) _
        (realPoint_add_mem_tube emb hz s)
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    ring
  · -- the expansion at the chart `𝔞 z ⊕ O`
    intro 𝔞 h𝔞
    obtain ⟨S, hS, hcard⟩ := exists_cosetReps q h𝔞 (one_ne_zero (α := FractionalIdeal O⁰ K))
    have hS0 : (S.card : ℂ) ≠ 0 := by rw [hcard]; exact hN0
    have htop : ((⊤ : Ideal O) : FractionalIdeal O⁰ K)⁻¹ = 1 := by rw [coeIdeal_top, inv_one]
    have hval : ∀ z ∈ hilbertTube ι,
        New.BrumerStark.heckeU emb ν q Φ (chartLattice emb 𝔞 1 z) (oneVec emb) =
          (S.card : ℂ)⁻¹ * ∑ s ∈ S,
            Φ (chartLattice emb (𝔮⁻¹ * 𝔞) 1 (z + realPoint emb s)) (oneVec emb) := by
      intro z hz
      have h1 := hchart ⊤ top_ne_bot (top_sup_eq n) 𝔞 h𝔞 z hz S (by rw [htop]; exact hS)
      rw [htop] at h1
      rw [h1, hcard]
    have hE := h.expansion_sum_translate emb q hq hdual h𝔞 hS hS0
    have hc : (fun 𝔪 : FractionalIdeal O⁰ K ↦ c (𝔮 * 𝔪) +
        0 * if 𝔪 ≤ 𝔮 then c (𝔪 * 𝔮⁻¹) else 0) = fun 𝔪 ↦ c (𝔮 * 𝔪) :=
      funext fun 𝔪 ↦ by rw [zero_mul, add_zero]
    have hc₀ : (fun 𝔞 : FractionalIdeal O⁰ K ↦ c₀ (𝔮⁻¹ * 𝔞) + 0 * c₀ (𝔮 * 𝔞)) =
        fun 𝔞 ↦ c₀ (𝔮⁻¹ * 𝔞) := funext fun 𝔞 ↦ by rw [zero_mul, add_zero]
    intro z hz
    show HasSum _ (New.BrumerStark.heckeU emb ν q Φ (chartLattice emb 𝔞 1 z) (oneVec emb))
    rw [hval z hz]
    refine (hE.congr_coeff fun ξ ↦ ?_) z hz
    have h2 := stdCoeff_hecke emb q hq hD c c₀ h𝔞 0 ξ
    rw [zero_mul, zero_add, hc, hc₀] at h2
    exact h2

end New.BrumerStark
