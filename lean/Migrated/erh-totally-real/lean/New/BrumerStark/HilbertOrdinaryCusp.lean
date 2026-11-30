import New.BrumerStark.HilbertCuspConstants

/-!
# A `U_p`-eigenform with unit eigenvalue has no constant term at the cusps not above `∞` at `p`

Dasgupta–Kakde, *On constant terms of Eisenstein series* (arXiv 2010.00650), Theorem 5.1, Proof 2,
in the language of functions of lattices. `Φ(L, e)` is a function with the laws (A0) and (A1) of
`IsLevelForm` and constant terms `κ 𝔞 𝔟 a₀ b₀` at the cusps of level `n` (`HasCuspConstants`: the
primitive cusps, marked vector of exact order `n`), an eigenvector of `U_p` with eigenvalue `lam`
on the cusp charts, whose constant terms vanish at the cusps above `∞` at `p` (`a₀ ∈ p 𝔞`).

* `cuspConst_eigen_step`: `lam κ(𝔞, 𝔟; a₀, b₀) = ν κ(𝔞, p⁻¹ 𝔟; a₀, b₀)` at a cusp with `a₀ ∉ p 𝔞`.
* `cuspConst_smul`, `cuspConst_dilate`, `cuspConst_translate`: homogeneity, dilation of `z`,
  and independence of `b₀` modulo `a₀ 𝔞⁻¹ 𝔟 + n 𝔟`.
* `cuspConst_eq_zero_of_step`: the cycle argument from the step alone (used for generalized
  eigenvectors in `HilbertOrdinaryGeneralized`).
* `cuspConst_eq_zero`: if `pʳ = (π)` with `π` totally positive, `r > 0`, and `(π - 1) pᵛ ⊆ n` for
  some `v`, then `(lamʳ - νʳ N(π)^k) κ(𝔞, 𝔟; a₀, b₀) = 0`; so the constant term vanishes when
  `lamʳ ≠ νʳ N(π)^k`. With `ν = N(p)⁻¹` this is `lamʳ ≠ N(p)^(r(k-1))`, which holds for a `p`-adic
  unit `lam` and `k > 1`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ) [Fintype ι] [Nonempty ι]

/-- Dilating `z` by a totally positive element keeps the constant term. -/
theorem HasConstant.dilate {f : (ι → ℂ) → ℂ} {C : ℂ} (hf : HasConstant (O := O) emb f C) {α : K}
    (hα : ∀ i, 0 < emb i α) :
    HasConstant (O := O) emb (fun z ↦ f (realPoint emb α * z)) C := by
  obtain ⟨a, 𝔠, h𝔠, ha, hsa, ha0⟩ := hf
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h := hα (Classical.arbitrary ι)
    rw [map_zero] at h
    exact lt_irrefl _ h
  refine ⟨fun ξ ↦ a (ξ / α), spanSingleton O⁰ α * 𝔠,
    mul_ne_zero (spanSingleton_ne_zero_iff.2 hα0) h𝔠, ha.dilate hα, fun ξ hξ ↦ ?_, ?_⟩
  · refine (mem_singleton_mul (S := O⁰)).2 ⟨ξ / α, hsa _ hξ, ?_⟩
    rw [mul_div_cancel₀ _ hα0]
  · show a (0 / α) = C
    rw [zero_div, ha0]

variable {emb}

omit [IsDedekindDomain O] [Fintype ι] [Nonempty ι] in
/-- `β (𝔞 z ⊕ 𝔟) = β 𝔞 z ⊕ β 𝔟`. -/
theorem chartLattice_spanSingleton_mul (β : K) (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    chartLattice emb (spanSingleton O⁰ β * 𝔞) (spanSingleton O⁰ β * 𝔟) z =
      (chartLattice emb 𝔞 𝔟 z).map (scaleMap emb (realPoint emb β)) := by
  ext v
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := (mem_singleton_mul (S := O⁰)).1 ha
    obtain ⟨b', hb', rfl⟩ := (mem_singleton_mul (S := O⁰)).1 hb
    exact ⟨chartVec emb z a' b', ⟨a', ha', b', hb', rfl⟩, realPoint_mul_chartVec emb z β a' b'⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨β * a, (mem_singleton_mul (S := O⁰)).2 ⟨a, ha, rfl⟩, β * b,
      (mem_singleton_mul (S := O⁰)).2 ⟨b, hb, rfl⟩, realPoint_mul_chartVec emb z β a b⟩

omit [IsDedekindDomain O] [Fintype ι] [Nonempty ι] in
/-- `α 𝔞 z ⊕ 𝔟 = 𝔞 (α z) ⊕ 𝔟`. -/
theorem chartLattice_spanSingleton_mul_left (α : K) (𝔞 𝔟 : FractionalIdeal O⁰ K) (z : ι → ℂ) :
    chartLattice emb (spanSingleton O⁰ α * 𝔞) 𝔟 z =
      chartLattice emb 𝔞 𝔟 (realPoint emb α * z) := by
  have e : ∀ a b : K, chartVec emb z (α * a) b = chartVec emb (realPoint emb α * z) a b :=
    fun a b ↦ funext fun i ↦ by
      show (emb i (α * a) : ℂ) * z i + (emb i b : ℂ) =
        (emb i a : ℂ) * ((emb i α : ℂ) * z i) + (emb i b : ℂ)
      rw [map_mul, Complex.ofReal_mul]
      ring
  ext v
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := (mem_singleton_mul (S := O⁰)).1 ha
    exact ⟨a', ha', b, hb, e a' b⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨α * a, (mem_singleton_mul (S := O⁰)).2 ⟨a, ha, rfl⟩, b, hb, (e a b).symm⟩

variable {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
  {κ : FractionalIdeal O⁰ K → FractionalIdeal O⁰ K → K → K → ℂ} {T : Finset (Ideal O)}

section Invariance

variable (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥) {D : FractionalIdeal O⁰ K}
  (hD : D ≠ 0)
  (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
    ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
  {n : Ideal O} (h : HasCuspConstants emb n T Φ κ)

include hp hD hdual h

omit [Nonempty ι] in
/-- Homogeneity of the constant terms: `κ(β 𝔞, β 𝔟; β a₀, β b₀) = N(β)^(-k) κ(𝔞, 𝔟; a₀, b₀)`. -/
theorem cuspConst_smul {k : ℤ}
    (hhom : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
      Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e)
    {β : K} (hβ : β ≠ 0) {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K}
    (ha₀ : a₀ ∈ 𝔞) (hb₀ : b₀ ∈ 𝔟) (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ (spanSingleton O⁰ β * 𝔞) (spanSingleton O⁰ β * 𝔟) (β * a₀) (β * b₀) =
      (∏ i, (emb i β : ℂ)) ^ (-k) * κ 𝔞 𝔟 a₀ b₀ := by
  have hs : spanSingleton O⁰ β ≠ 0 := spanSingleton_ne_zero_iff.2 hβ
  have h1 := h.const (spanSingleton O⁰ β * 𝔞) (spanSingleton O⁰ β * 𝔟) (mul_ne_zero hs h𝔞)
    (mul_ne_zero hs h𝔟) (β * a₀) ((mem_singleton_mul (S := O⁰)).2 ⟨a₀, ha₀, rfl⟩) (β * b₀)
    ((mem_singleton_mul (S := O⁰)).2 ⟨b₀, hb₀, rfl⟩) (hprim.smul hβ)
  have h2 := (h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).const_mul ((∏ i, (emb i β : ℂ)) ^ (-k))
  refine HasConstant.unique p hp hD hdual h1 (h2.congr_tube fun z _ ↦ ?_)
  have hne : ∀ i, realPoint emb β i ≠ 0 := fun i ↦ by
    show (emb i β : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.2 ((map_ne_zero (emb i)).2 hβ)
  have e := hhom (realPoint emb β) hne (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀)
  rw [← chartLattice_spanSingleton_mul] at e
  have e2 : scaleMap (O := O) emb (realPoint emb β) (chartVec emb z a₀ b₀) =
      chartVec emb z (β * a₀) (β * b₀) := realPoint_mul_chartVec emb z β a₀ b₀
  rw [e2] at e
  exact e

/-- Dilation: `κ(α 𝔞, 𝔟; α a₀, b₀) = κ(𝔞, 𝔟; a₀, b₀)` for `α` totally positive. -/
theorem cuspConst_dilate {α : K} (hα : ∀ i, 0 < emb i α) {𝔞 𝔟 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    κ (spanSingleton O⁰ α * 𝔞) 𝔟 (α * a₀) b₀ = κ 𝔞 𝔟 a₀ b₀ := by
  have hα0 : α ≠ 0 := by
    rintro rfl
    have h0 := hα (Classical.arbitrary ι)
    rw [map_zero] at h0
    exact lt_irrefl _ h0
  have hs : spanSingleton O⁰ α ≠ 0 := spanSingleton_ne_zero_iff.2 hα0
  have h1 := h.const (spanSingleton O⁰ α * 𝔞) 𝔟 (mul_ne_zero hs h𝔞) h𝔟 (α * a₀)
    ((mem_singleton_mul (S := O⁰)).2 ⟨a₀, ha₀, rfl⟩) b₀ hb₀ (hprim.dilate hα0)
  have h2 := (h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).dilate emb hα
  refine HasConstant.unique p hp hD hdual h1 (h2.congr_tube fun z _ ↦ ?_)
  rw [chartLattice_spanSingleton_mul_left]
  congr 1
  funext i
  show (emb i (α * a₀) : ℂ) * z i + (emb i b₀ : ℂ) =
    (emb i a₀ : ℂ) * ((emb i α : ℂ) * z i) + (emb i b₀ : ℂ)
  rw [map_mul, Complex.ofReal_mul]
  ring

omit [Nonempty ι] in
/-- The constant term depends on `b₀` only modulo `a₀ 𝔞⁻¹ 𝔟 + n 𝔟`. -/
theorem cuspConst_translate
    (hcongr : ∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
      Φ L e = Φ L e')
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ s m : K} (ha₀ : a₀ ∈ 𝔞)
    (hb₀ : b₀ ∈ 𝔟) (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) (hs : s ∈ colonSubgroup 𝔞 𝔟)
    (hm : m ∈ (n : FractionalIdeal O⁰ K) * 𝔟) :
    κ 𝔞 𝔟 a₀ (b₀ + s * a₀ + m) = κ 𝔞 𝔟 a₀ b₀ := by
  have hsb : s * a₀ ∈ 𝔟 := hs a₀ ha₀
  have hmb : m ∈ 𝔟 := coeIdeal_mul_le_self n 𝔟 hm
  have h1 := h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ (b₀ + s * a₀ + m)
    (fractionalIdeal_add_mem (fractionalIdeal_add_mem hb₀ hsb) hmb) (hprim.translate h𝔞 hs hm)
  have h2 := (h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).translate s
  refine HasConstant.unique p hp hD hdual h1 (h2.congr_tube fun z _ ↦ ?_)
  -- the lattice is unchanged by the translation, the marked vector changes by an element of `n L`
  have e1 : chartLattice emb 𝔞 𝔟 (z + realPoint emb s) = chartLattice emb 𝔞 𝔟 z := by
    have e0 : z + realPoint emb (0 : K) = z := by
      funext i
      show z i + ((emb i 0 : ℝ) : ℂ) = z i
      rw [map_zero, Complex.ofReal_zero, add_zero]
    have h3 := chartLattice_translate_congr emb (𝔞 := 𝔞) (𝔟 := 𝔟) z (β := s) (γ := 0)
      (fun a ha ↦ by rw [sub_zero]; exact hs a ha)
    rwa [e0] at h3
  rw [e1, chartVec_translate]
  refine hcongr _ _ _ ?_
  rw [smul_chartLattice]
  refine ⟨0, Submodule.zero_mem
    (((n : FractionalIdeal O⁰ K) * 𝔞 : FractionalIdeal O⁰ K) : Submodule O K), m, hm, ?_⟩
  funext i
  show (emb i a₀ : ℂ) * z i + (emb i (b₀ + s * a₀ + m) : ℂ) -
      ((emb i a₀ : ℂ) * z i + (emb i (b₀ + s * a₀) : ℂ)) = (emb i 0 : ℂ) * z i + (emb i m : ℂ)
  rw [map_add (emb i) (b₀ + s * a₀) m, Complex.ofReal_add, map_zero, Complex.ofReal_zero]
  ring

/-- The eigenvalue equation on constant terms at a cusp not above `∞` at `p`:
`lam κ(𝔞, 𝔟; a₀, b₀) = ν κ(𝔞, p⁻¹ 𝔟; a₀, b₀)`. -/
theorem cuspConst_eigen_step {ν lam : ℂ}
    (heig : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsLevelCusp n T 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube ι,
        heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
          lam * Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) :
    lam * κ 𝔞 𝔟 a₀ b₀ = ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀ := by
  have h1 := heckeU_cuspConstant emb p hp h hvan ν h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim
  have h2 := (h.const 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim).const_mul lam
  exact HasConstant.unique p hp hD hdual
    (h2.congr_tube fun z hz ↦ heig 𝔞 𝔟 h𝔞 h𝔟 a₀ ha₀ b₀ hb₀ hprim z hz) h1

end Invariance

omit emb [Fintype ι] [Nonempty ι] in
/-- For `a₀ ∈ 𝔞` outside `p 𝔞`, the ideal `a₀ 𝔞⁻¹` is prime to every power of `p`: `1 = j + w` with
`w ∈ pᵛ` and `j ∈ a₀ 𝔞⁻¹`. -/
theorem exists_add_eq_one_of_notMem (p : Ideal O) [hpm : p.IsMaximal] {𝔞 : FractionalIdeal O⁰ K}
    (h𝔞 : 𝔞 ≠ 0) {a₀ : K} (ha₀ : a₀ ∈ 𝔞) (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (v : ℕ) :
    ∃ j w : O, w ∈ p ^ v ∧ j + w = 1 ∧ ∃ t ∈ 𝔞⁻¹, algebraMap O K j = a₀ * t := by
  have hI : spanSingleton O⁰ a₀ * 𝔞⁻¹ ≤ 1 := by
    have h1 := mul_le_mul_left ((spanSingleton_le_iff_mem (S := O⁰)).2 ha₀) 𝔞⁻¹
    rwa [mul_inv_cancel₀ h𝔞] at h1
  obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.1 hI
  have hJp : ¬J ≤ p := by
    intro hle
    have h1 : (J : FractionalIdeal O⁰ K) ≤ p := (coeIdeal_le_coeIdeal K).2 hle
    have h2 := mul_le_mul_left h1 𝔞
    rw [hJ, mul_assoc, inv_mul_cancel₀ h𝔞, mul_one] at h2
    exact ha₀p ((spanSingleton_le_iff_mem (S := O⁰)).1 h2)
  have hsup : J ⊔ p = ⊤ := by
    by_contra hcon
    have h1 : p = J ⊔ p := hpm.eq_of_le hcon le_sup_right
    exact hJp (h1 ▸ le_sup_left)
  have hsup' : J ⊔ p ^ v = ⊤ := Ideal.sup_pow_eq_top hsup
  have h1 : (1 : O) ∈ J ⊔ p ^ v := by rw [hsup']; trivial
  obtain ⟨j, hj, w, hw, hjw⟩ := Submodule.mem_sup.1 h1
  refine ⟨j, w, hw, hjw, ?_⟩
  have h2 : algebraMap O K j ∈ spanSingleton O⁰ a₀ * 𝔞⁻¹ := by
    rw [← hJ]
    exact mem_coeIdeal_of_mem O⁰ hj
  obtain ⟨t, ht, hjt⟩ := (mem_singleton_mul (S := O⁰)).1 h2
  exact ⟨t, ht, hjt⟩

/-- `lamʳ κ(𝔞, 𝔟; a₀, b₀) = νʳ κ(𝔞, p⁻ʳ 𝔟; a₀, b₀)` at a cusp with `a₀ ∉ p 𝔞`, from the step
`lam κ(𝔞, 𝔟; a₀, b₀) = ν κ(𝔞, p⁻¹ 𝔟; a₀, b₀)`. -/
theorem cuspConst_step_iterate (p : Ideal O) [p.IsMaximal] (hp : p ≠ ⊥) {n : Ideal O}
    {ν lam : ℂ}
    (hstep : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞,
      a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞 → ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        lam * κ 𝔞 𝔟 a₀ b₀ = ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) (r : ℕ) :
    lam ^ r * κ 𝔞 𝔟 a₀ b₀ = ν ^ r * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ ^ r * 𝔟) a₀ b₀ ∧
      b₀ ∈ (p : FractionalIdeal O⁰ K)⁻¹ ^ r * 𝔟 ∧
      IsLevelCusp n T 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ ^ r * 𝔟) a₀ b₀ := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  have h𝔭 : 𝔭 ≠ 0 := coeIdeal_ne_zero.2 hp
  have hle : ∀ 𝔠 : FractionalIdeal O⁰ K, 𝔠 ≤ 𝔭⁻¹ * 𝔠 := fun 𝔠 ↦ by
    have h1 := coeIdeal_mul_le_self p (𝔭⁻¹ * 𝔠)
    rwa [mul_inv_cancel_left₀ h𝔭] at h1
  induction r with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, one_mul, one_mul, one_mul]
    exact ⟨rfl, hb₀, hprim⟩
  | succ r ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have h𝔟r : 𝔭⁻¹ ^ r * 𝔟 ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero h𝔭)) h𝔟
    have step := hstep 𝔞 (𝔭⁻¹ ^ r * 𝔟) h𝔞 h𝔟r a₀ ha₀ ha₀p b₀ ih2 ih3
    have e𝔟 : 𝔭⁻¹ ^ (r + 1) * 𝔟 = 𝔭⁻¹ * (𝔭⁻¹ ^ r * 𝔟) := by rw [pow_succ', mul_assoc]
    rw [e𝔟]
    refine ⟨?_, hle _ ih2, ih3.inv_right hp ih2 ha₀p⟩
    calc lam ^ (r + 1) * κ 𝔞 𝔟 a₀ b₀ = lam * (lam ^ r * κ 𝔞 𝔟 a₀ b₀) := by rw [pow_succ']; ring
      _ = lam * (ν ^ r * κ 𝔞 (𝔭⁻¹ ^ r * 𝔟) a₀ b₀) := by rw [ih1]
      _ = ν ^ r * (lam * κ 𝔞 (𝔭⁻¹ ^ r * 𝔟) a₀ b₀) := by ring
      _ = ν ^ r * (ν * κ 𝔞 (𝔭⁻¹ * (𝔭⁻¹ ^ r * 𝔟)) a₀ b₀) := by rw [step]
      _ = ν ^ (r + 1) * κ 𝔞 (𝔭⁻¹ * (𝔭⁻¹ ^ r * 𝔟)) a₀ b₀ := by rw [pow_succ']; ring

section Cycle

variable (p : Ideal O) [p.IsMaximal] [Finite (O ⧸ p)] (hp : p ≠ ⊥) {D : FractionalIdeal O⁰ K}
  (hD : D ≠ 0)
  (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
    ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
  {n : Ideal O} (h : HasCuspConstants emb n T Φ κ)

include hp hD hdual h

/-- The cycle argument: if the constant terms of `Φ` satisfy the step
`lam κ(𝔞, 𝔟; a₀, b₀) = ν κ(𝔞, p⁻¹ 𝔟; a₀, b₀)` at the cusps not above `∞` at `p`, then
`κ(𝔞, 𝔟; a₀, b₀) = 0` at these cusps, as soon as `lamʳ ≠ νʳ N(π)^k` for a totally positive
generator `π` of `pʳ` with `(π - 1) pᵛ ⊆ n`. -/
theorem cuspConst_eq_zero_of_step {k : ℤ}
    (hcongr : ∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
      Φ L e = Φ L e')
    (hhom : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
      Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e)
    {ν lam : ℂ}
    (hstep : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞,
      a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞 → ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        lam * κ 𝔞 𝔟 a₀ b₀ = ν * κ 𝔞 ((p : FractionalIdeal O⁰ K)⁻¹ * 𝔟) a₀ b₀)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) {r : ℕ} {π₀ : O} (hπpos : ∀ i, 0 < emb i (algebraMap O K π₀))
    (hπ : spanSingleton O⁰ (algebraMap O K π₀) = (p : FractionalIdeal O⁰ K) ^ r)
    {v : ℕ} (hπn : ∀ w ∈ p ^ v, (π₀ - 1) * w ∈ n)
    (hne : lam ^ r ≠ ν ^ r * (∏ i, (emb i (algebraMap O K π₀) : ℂ)) ^ k) :
    κ 𝔞 𝔟 a₀ b₀ = 0 := by
  set 𝔭 : FractionalIdeal O⁰ K := (p : FractionalIdeal O⁰ K) with h𝔭def
  set π : K := algebraMap O K π₀ with hπdef
  have hπ0 : π ≠ 0 := by
    intro h0
    have h1 := hπpos (Classical.arbitrary ι)
    rw [h0, map_zero] at h1
    exact lt_irrefl _ h1
  have hsπ : spanSingleton O⁰ π ≠ 0 := spanSingleton_ne_zero_iff.2 hπ0
  have hsπi : spanSingleton O⁰ π⁻¹ ≠ 0 := spanSingleton_ne_zero_iff.2 (inv_ne_zero hπ0)
  obtain ⟨hit, hmem, hprimr⟩ :=
    cuspConst_step_iterate p hp hstep h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim r
  have e𝔭 : 𝔭⁻¹ ^ r = spanSingleton O⁰ π⁻¹ := by rw [inv_pow, ← hπ, spanSingleton_inv]
  rw [e𝔭] at hit hmem hprimr
  -- homogeneity by `π`
  have hH := cuspConst_smul p hp hD hdual h hhom hπ0 h𝔞 (mul_ne_zero hsπi h𝔟) ha₀ hmem hprimr
  have ecancel : spanSingleton O⁰ π * (spanSingleton O⁰ π⁻¹ * 𝔟) = 𝔟 := by
    have e1 : spanSingleton O⁰ (1 : K) = 1 := map_one _
    rw [← mul_assoc, ← map_mul (spanSingleton O⁰), mul_inv_cancel₀ hπ0, e1, one_mul]
  rw [ecancel] at hH
  -- dilation by `π`
  have hπb : π * b₀ ∈ 𝔟 := by
    rw [hπdef, ← Algebra.smul_def]
    exact fractionalIdeal_smul_mem π₀ hb₀
  -- translation: `π b₀ = b₀ + s a₀ + m`
  obtain ⟨j, w, hw, hjw, t, ht, hjt⟩ := exists_add_eq_one_of_notMem p h𝔞 ha₀ ha₀p v
  have hc : (π - 1) * b₀ ∈ 𝔟 := by
    have e1 : (π - 1) * b₀ = (π₀ - 1) • b₀ := by
      rw [Algebra.smul_def, map_sub, map_one]
    rw [e1]
    exact fractionalIdeal_smul_mem (π₀ - 1) hb₀
  have hs : t * ((π - 1) * b₀) ∈ colonSubgroup 𝔞 𝔟 :=
    (mem_inv_mul_iff h𝔞).1 (mul_mem_mul ht hc)
  have hm : algebraMap O K ((π₀ - 1) * w) * b₀ ∈ (n : FractionalIdeal O⁰ K) * 𝔟 :=
    mul_mem_mul (mem_coeIdeal_of_mem O⁰ (hπn w hw)) hb₀
  have hTr := cuspConst_translate p hp hD hdual h hcongr h𝔞 h𝔟 ha₀ hb₀ hprim hs hm
  have hprimπ := hprim.translate h𝔞 hs hm
  have esum : b₀ + t * ((π - 1) * b₀) * a₀ + algebraMap O K ((π₀ - 1) * w) * b₀ = π * b₀ := by
    have h1 : algebraMap O K j + algebraMap O K w = 1 := by rw [← map_add, hjw, map_one]
    rw [map_mul, map_sub, map_one]
    linear_combination ((π - 1) * b₀) * h1 - ((π - 1) * b₀) * hjt
  rw [esum] at hTr hprimπ
  have hDl := cuspConst_dilate p hp hD hdual h hπpos h𝔞 h𝔟 ha₀ hπb hprimπ
  -- assemble
  set Nπ : ℂ := ∏ i, (emb i π : ℂ) with hNdef
  have hN0 : Nπ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦
    Complex.ofReal_ne_zero.2 (hπpos i).ne'
  have h1 : κ 𝔞 (spanSingleton O⁰ π⁻¹ * 𝔟) a₀ b₀ = Nπ ^ k * κ 𝔞 𝔟 a₀ b₀ := by
    have h2 : Nπ ^ (-k) * κ 𝔞 (spanSingleton O⁰ π⁻¹ * 𝔟) a₀ b₀ = κ 𝔞 𝔟 a₀ b₀ := by
      rw [← hH, hDl, hTr]
    rw [← h2, ← mul_assoc, ← zpow_add₀ hN0, add_neg_cancel, zpow_zero, one_mul]
  rw [h1] at hit
  have h3 : (lam ^ r - ν ^ r * Nπ ^ k) * κ 𝔞 𝔟 a₀ b₀ = 0 := by
    linear_combination hit
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd (sub_eq_zero.1 h4) hne
  · exact h4

/-- A `U_p`-eigenfunction whose constant terms vanish at the cusps above `∞` at `p` has no
constant term at a cusp `(𝔞, 𝔟; a₀, b₀)` not above `∞` at `p`, as soon as
`lamʳ ≠ νʳ N(π)^k` for a totally positive generator `π` of `pʳ` with `(π - 1) pᵛ ⊆ n`. -/
theorem cuspConst_eq_zero {k : ℤ}
    (hcongr : ∀ (L : Submodule O (EmbSpace emb)) (e e' : EmbSpace emb), e - e' ∈ n • L →
      Φ L e = Φ L e')
    (hhom : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
      Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e)
    {ν lam : ℂ}
    (heig : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∀ a₀ ∈ 𝔞, ∀ b₀ ∈ 𝔟,
      IsLevelCusp n T 𝔞 𝔟 a₀ b₀ → ∀ z ∈ hilbertTube ι,
        heckeU emb ν p Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀) =
          lam * Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₀ b₀))
    (hvan : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 →
      ∀ a₀ ∈ (p : FractionalIdeal O⁰ K) * 𝔞, ∀ b₀ ∈ 𝔟, IsLevelCusp n T 𝔞 𝔟 a₀ b₀ →
        κ 𝔞 𝔟 a₀ b₀ = 0)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) {a₀ b₀ : K} (ha₀ : a₀ ∈ 𝔞)
    (ha₀p : a₀ ∉ (p : FractionalIdeal O⁰ K) * 𝔞) (hb₀ : b₀ ∈ 𝔟)
    (hprim : IsLevelCusp n T 𝔞 𝔟 a₀ b₀) {r : ℕ} {π₀ : O} (hπpos : ∀ i, 0 < emb i (algebraMap O K π₀))
    (hπ : spanSingleton O⁰ (algebraMap O K π₀) = (p : FractionalIdeal O⁰ K) ^ r)
    {v : ℕ} (hπn : ∀ w ∈ p ^ v, (π₀ - 1) * w ∈ n)
    (hne : lam ^ r ≠ ν ^ r * (∏ i, (emb i (algebraMap O K π₀) : ℂ)) ^ k) :
    κ 𝔞 𝔟 a₀ b₀ = 0 :=
  cuspConst_eq_zero_of_step p hp hD hdual h hcongr hhom
    (fun _ _ h𝔞 h𝔟 _ ha₀ ha₀p _ hb₀ hprim ↦
      cuspConst_eigen_step p hp hD hdual h heig hvan h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim)
    h𝔞 h𝔟 ha₀ ha₀p hb₀ hprim hπpos hπ hπn hne

end Cycle

end New.BrumerStark
