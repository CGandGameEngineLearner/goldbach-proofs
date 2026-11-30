import New.BrumerStark.HilbertSublattices

/-!
# The Hecke operator `T_q` on Hilbert modular forms and its Fourier coefficients

Shimura, *The special values of the zeta functions associated with Hilbert modular forms* (1978),
(2.20)–(2.23), as used in Dasgupta–Kakde §7.2: for a form `f` of weight `k` and nebentypus `ψ`,

`c(m, T_q f) = c(q m, f) + ψ(q) N(q)^(k-1) c(m / q, f)`,
`c_λ(0, T_q f) = c_{λ q}(0, f) + ψ(q) N(q)^(k-1) c_{λ q⁻¹}(0, f)`.

Here a form is a function `Φ` of the `O`-lattices of `ℂ^ι` (Katz's description):

* homogeneous of weight `k`: `Φ(α L) = (∏ᵢ αᵢ)^(-k) Φ(L)`;
* with central character: `Φ(𝔠 𝔞 z ⊕ 𝔠 𝔟) = χ(𝔠) Φ(𝔞 z ⊕ 𝔟)` for every fractional ideal `𝔠`
  (`𝔠 𝔞 z ⊕ 𝔠 𝔟` is the lattice `𝔠 (𝔞 z ⊕ 𝔟)`; for nebentypus `ψ`, `χ(𝔠) = ψ(𝔠)⁻¹ N(𝔠)^(-k)`);
* with a Fourier expansion at the cusp `∞` of every component: `z ↦ Φ(𝔞 z ⊕ O)` has the expansion
  `stdCoeff emb D c c₀ 𝔞`, i.e. constant term `c₀ 𝔞` and coefficient `c (ξ (D 𝔞)⁻¹)` at the
  totally positive `ξ ∈ D 𝔞`, where `D` is the dual of `O` for the trace form (the inverse
  different). The classical components are `f_λ(z) = Φ(𝔱_λ 𝔡 z ⊕ O)`, with frequencies in `𝔱_λ`.

`IsHilbertForm emb D k χ Φ c c₀` says that `Φ` is such a form with the coefficient system
`(c, c₀)`. The invariance of `Φ` under the modular groups is the fact that `Φ` is a function of
the lattice.

The Hecke operator is `heckeOp μ q Φ L = μ ∑_{q L ⊊ L' ⊊ L} Φ(L')`.

* `IsHilbertForm.heckeOp`: for `μ = (χ(q) N)⁻¹`, `N` the number of classes of `𝔞⁻¹ 𝔟` modulo
  `q 𝔞⁻¹ 𝔟`, `heckeOp μ q Φ` is again a form, with the coefficient system
  `𝔪 ↦ c (q 𝔪) + μ c (𝔪 q⁻¹)` (second term only for `𝔪 ≤ q`) and
  `𝔞 ↦ c₀ (𝔞 q⁻¹) + μ c₀ (q 𝔞)`. For nebentypus `ψ`, `μ = ψ(q) N(q)^(k-1)`.
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [Field K] [Algebra O K] (emb : ι → K →+* ℝ)

/-- Multiplication by `α ∈ ℂ^ι`, an `O`-linear map of `ℂ^ι`. -/
def scaleMap (α : ι → ℂ) : EmbSpace emb →ₗ[O] EmbSpace emb where
  toFun v := fun i ↦ α i * v i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' x v := funext fun i ↦ by
    show α i * ((emb i (algebraMap O K x) : ℂ) * v i) =
      (emb i (algebraMap O K x) : ℂ) * (α i * v i)
    ring

theorem scaleMap_injective {α : ι → ℂ} (hα : ∀ i, α i ≠ 0) :
    Function.Injective (scaleMap (O := O) emb α) := by
  intro v w h
  funext i
  exact mul_left_cancel₀ (hα i) (congrFun h i)

/-- An injective linear map carries the sublattices of prime index of `L` to those of its
image. -/
theorem midLattices_map (q : Ideal O) {f : EmbSpace emb →ₗ[O] EmbSpace emb}
    (hf : Function.Injective f) (L : Submodule O (EmbSpace emb)) :
    midLattices emb q (L.map f) = Submodule.map f '' midLattices emb q L := by
  have hmapinj := Submodule.map_injective_of_injective hf
  ext L''
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hL'' : (L''.comap f).map f = L'' :=
      Submodule.map_comap_eq_of_le (h2.trans LinearMap.map_le_range)
    refine ⟨L''.comap f, ⟨?_, ?_, ?_, ?_⟩, hL''⟩
    · rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact h1
    · have h5 := Submodule.comap_mono (f := f) h2
      rwa [Submodule.comap_map_eq_of_injective hf] at h5
    · intro h
      exact h3 (by rw [← hL'', h])
    · intro h
      exact h4 (by rw [← hL'', h, Submodule.map_smul''])
  · rintro ⟨L', ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨?_, Submodule.map_mono h2, fun h ↦ h3 (hmapinj h), fun h ↦ h4 (hmapinj ?_)⟩
    · rw [← Submodule.map_smul'']
      exact Submodule.map_mono h1
    · rw [Submodule.map_smul'']
      exact h

/-- The sum of `Φ` over the sublattices `L'` with `q L ⊊ L' ⊊ L`. -/
def heckeSum (q : Ideal O) (Φ : Submodule O (EmbSpace emb) → ℂ)
    (L : Submodule O (EmbSpace emb)) : ℂ :=
  ∑ᶠ L' ∈ midLattices emb q L, Φ L'

theorem heckeSum_map (q : Ideal O) {f : EmbSpace emb →ₗ[O] EmbSpace emb}
    (hf : Function.Injective f) (Φ : Submodule O (EmbSpace emb) → ℂ)
    (L : Submodule O (EmbSpace emb)) :
    heckeSum emb q Φ (L.map f) = heckeSum emb q (fun L' ↦ Φ (L'.map f)) L := by
  unfold heckeSum
  rw [midLattices_map emb q hf,
    finsum_mem_image (Submodule.map_injective_of_injective hf).injOn]

/-- The Hecke operator of `q` on functions of lattices, with the normalising factor `μ`. -/
def heckeOp (μ : ℂ) (q : Ideal O) (Φ : Submodule O (EmbSpace emb) → ℂ) :
    Submodule O (EmbSpace emb) → ℂ :=
  fun L ↦ μ * heckeSum emb q Φ L

variable [IsDedekindDomain O] [IsFractionRing O K]

section Coefficients

variable {R : Type*} [Zero R]

/-- The expansion at the cusp `∞` of the chart `𝔞 z ⊕ O` that the coefficient system `(c, c₀)`
prescribes: `c₀ 𝔞` at `0`, `c (ξ (D 𝔞)⁻¹)` at the totally positive `ξ` of `D 𝔞`. -/
def stdCoeff (D : FractionalIdeal O⁰ K) (c c₀ : FractionalIdeal O⁰ K → R)
    (𝔞 : FractionalIdeal O⁰ K) (ξ : K) : R :=
  if ξ = 0 then c₀ 𝔞
  else if ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ then c (spanSingleton O⁰ ξ * (D * 𝔞)⁻¹) else 0

theorem stdCoeff_zero (D : FractionalIdeal O⁰ K) (c c₀ : FractionalIdeal O⁰ K → R)
    (𝔞 : FractionalIdeal O⁰ K) : stdCoeff emb D c c₀ 𝔞 0 = c₀ 𝔞 :=
  ite_eq_left_of_eq_true _ _ (eq_true rfl)

theorem stdCoeff_of_mem (D : FractionalIdeal O⁰ K) (c c₀ : FractionalIdeal O⁰ K → R)
    (𝔞 : FractionalIdeal O⁰ K) {ξ : K} (h0 : ξ ≠ 0) (h : ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ) :
    stdCoeff emb D c c₀ 𝔞 ξ = c (spanSingleton O⁰ ξ * (D * 𝔞)⁻¹) := by
  rw [stdCoeff, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem stdCoeff_of_not (D : FractionalIdeal O⁰ K) (c c₀ : FractionalIdeal O⁰ K → R)
    (𝔞 : FractionalIdeal O⁰ K) {ξ : K} (h0 : ξ ≠ 0) (h : ¬(ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ)) :
    stdCoeff emb D c c₀ 𝔞 ξ = 0 := by
  rw [stdCoeff, ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h)]

end Coefficients

variable [Fintype ι]

/-- `Φ` is a Hilbert modular form of weight `k` and central character `χ`, with the Fourier
coefficients `c` and the constant terms `c₀` at the cusps `∞` of the components. -/
structure IsHilbertForm (D : FractionalIdeal O⁰ K) (k : ℤ) (χ : FractionalIdeal O⁰ K → ℂ)
    (Φ : Submodule O (EmbSpace emb) → ℂ) (c c₀ : FractionalIdeal O⁰ K → ℂ) : Prop where
  homog : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ L : Submodule O (EmbSpace emb),
    Φ (L.map (scaleMap emb α)) = (∏ i, α i) ^ (-k) * Φ L
  ideal_homog : ∀ 𝔠 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔠 ≠ 0 → 𝔞 ≠ 0 → 𝔟 ≠ 0 →
    ∀ z ∈ hilbertTube ι,
      Φ (chartLattice emb (𝔠 * 𝔞) (𝔠 * 𝔟) z) = χ 𝔠 * Φ (chartLattice emb 𝔞 𝔟 z)
  expansion : ∀ 𝔞 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 →
    HasExpansion emb (fun z ↦ Φ (chartLattice emb 𝔞 1 z)) (stdCoeff emb D c c₀ 𝔞)

omit [Fintype ι] in
/-- `β (𝔠 𝔞) ⊆ 𝔠 𝔟` exactly when `β 𝔞 ⊆ 𝔟`. -/
theorem colonSubgroup_mul_left {𝔠 𝔞 : FractionalIdeal O⁰ K} (h𝔠 : 𝔠 ≠ 0) (h𝔞 : 𝔞 ≠ 0)
    (𝔟 : FractionalIdeal O⁰ K) : colonSubgroup (𝔠 * 𝔞) (𝔠 * 𝔟) = colonSubgroup 𝔞 𝔟 := by
  ext β
  rw [mem_colonSubgroup, mem_colonSubgroup, ← mem_inv_mul_iff (mul_ne_zero h𝔠 h𝔞),
    ← mem_inv_mul_iff h𝔞]
  have e : (𝔠 * 𝔞)⁻¹ * (𝔠 * 𝔟) = 𝔞⁻¹ * 𝔟 := by
    rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ h𝔠, one_mul]
  rw [e]

variable [Nonempty ι]

/-- The Hecke operator `T_q` maps forms to forms, and acts on the Fourier coefficients by
`c(𝔪) ↦ c(q 𝔪) + μ c(𝔪 q⁻¹)` and on the constant terms by `c₀(𝔞) ↦ c₀(𝔞 q⁻¹) + μ c₀(q 𝔞)`,
`μ = (χ(q) N)⁻¹`. -/
theorem IsHilbertForm.heckeOp {D : FractionalIdeal O⁰ K} {k : ℤ}
    {χ : FractionalIdeal O⁰ K → ℂ} {Φ : Submodule O (EmbSpace emb) → ℂ}
    {c c₀ : FractionalIdeal O⁰ K → ℂ} (h : IsHilbertForm emb D k χ Φ c c₀) (q : Ideal O)
    [q.IsMaximal] (hq : q ≠ ⊥) (hD : D ≠ 0)
    (hdual : ∀ 𝔟 : FractionalIdeal O⁰ K, 𝔟 ≠ 0 → ∀ ξ : K,
      ξ ∈ D * 𝔟⁻¹ ↔ ∀ b ∈ 𝔟, ∃ n : ℤ, embTrace emb (ξ * b) = n)
    {N : ℕ} (hN : ∀ 𝔞 𝔟 : FractionalIdeal O⁰ K, 𝔞 ≠ 0 → 𝔟 ≠ 0 → ∃ S : Finset K,
      IsCosetReps (colonSubgroup 𝔞 ((q : FractionalIdeal O⁰ K) * 𝔟)) (colonSubgroup 𝔞 𝔟) S ∧
        S.card = N)
    (hχN : χ (q : FractionalIdeal O⁰ K) * N ≠ 0) :
    IsHilbertForm emb D k χ
      (New.BrumerStark.heckeOp emb (χ (q : FractionalIdeal O⁰ K) * N)⁻¹ q Φ)
      (fun 𝔪 ↦ c ((q : FractionalIdeal O⁰ K) * 𝔪) + (χ (q : FractionalIdeal O⁰ K) * N)⁻¹ *
        if 𝔪 ≤ (q : FractionalIdeal O⁰ K) then c (𝔪 * (q : FractionalIdeal O⁰ K)⁻¹) else 0)
      (fun 𝔞 ↦ c₀ (𝔞 * (q : FractionalIdeal O⁰ K)⁻¹) + (χ (q : FractionalIdeal O⁰ K) * N)⁻¹ *
        c₀ ((q : FractionalIdeal O⁰ K) * 𝔞)) := by
  set 𝔮 : FractionalIdeal O⁰ K := (q : FractionalIdeal O⁰ K) with h𝔮def
  have h𝔮 : 𝔮 ≠ 0 := coeIdeal_ne_zero.2 hq
  set μ : ℂ := (χ 𝔮 * N)⁻¹ with hμdef
  have hμ : μ * (χ 𝔮 * N) = 1 := inv_mul_cancel₀ hχN
  refine ⟨?_, ?_, ?_⟩
  · -- homogeneity
    intro α hα L
    show μ * heckeSum emb q Φ (L.map (scaleMap emb α)) =
      (∏ i, α i) ^ (-k) * (μ * heckeSum emb q Φ L)
    rw [heckeSum_map emb q (scaleMap_injective emb hα)]
    unfold heckeSum
    have e : (fun L' : Submodule O (EmbSpace emb) ↦ Φ (L'.map (scaleMap emb α))) =
        fun L' ↦ (∏ i, α i) ^ (-k) * Φ L' := funext fun L' ↦ h.homog α hα L'
    rw [e, ← mul_finsum_mem]
    ring
  · -- central character
    intro 𝔠 𝔞 𝔟 h𝔠 h𝔞 h𝔟 z hz
    obtain ⟨S, hS, -⟩ := hN 𝔞 𝔟 h𝔞 h𝔟
    have hS' : IsCosetReps (colonSubgroup (𝔠 * 𝔞) (𝔮 * (𝔠 * 𝔟)))
        (colonSubgroup (𝔠 * 𝔞) (𝔠 * 𝔟)) S := by
      rw [mul_left_comm 𝔮 𝔠 𝔟, colonSubgroup_mul_left h𝔠 h𝔞, colonSubgroup_mul_left h𝔠 h𝔞]
      exact hS
    show μ * heckeSum emb q Φ (chartLattice emb (𝔠 * 𝔞) (𝔠 * 𝔟) z) =
      χ 𝔠 * (μ * heckeSum emb q Φ (chartLattice emb 𝔞 𝔟 z))
    unfold heckeSum
    rw [finsum_midLattices_chartLattice emb q (mul_ne_zero h𝔠 h𝔞) (mul_ne_zero h𝔠 h𝔟) hz hS',
      finsum_midLattices_chartLattice emb q h𝔞 h𝔟 hz hS]
    have e1 : Φ (chartLattice emb (𝔮 * (𝔠 * 𝔞)) (𝔠 * 𝔟) z) =
        χ 𝔠 * Φ (chartLattice emb (𝔮 * 𝔞) 𝔟 z) := by
      rw [mul_left_comm 𝔮 𝔠 𝔞]
      exact h.ideal_homog 𝔠 (𝔮 * 𝔞) 𝔟 h𝔠 (mul_ne_zero h𝔮 h𝔞) h𝔟 z hz
    have e2 : ∀ s ∈ S, Φ (chartLattice emb (𝔠 * 𝔞) (𝔮 * (𝔠 * 𝔟)) (z + realPoint emb s)) =
        χ 𝔠 * Φ (chartLattice emb 𝔞 (𝔮 * 𝔟) (z + realPoint emb s)) := fun s _ ↦ by
      rw [mul_left_comm 𝔮 𝔠 𝔟]
      exact h.ideal_homog 𝔠 𝔞 (𝔮 * 𝔟) h𝔠 h𝔞 (mul_ne_zero h𝔮 h𝔟) _
        (realPoint_add_mem_tube emb hz s)
    rw [e1, Finset.sum_congr rfl e2, ← Finset.mul_sum]
    ring
  · -- the expansion at the chart `𝔞 z ⊕ O`
    intro 𝔞 h𝔞
    obtain ⟨S, hS, hcard⟩ := hN 𝔞 1 h𝔞 one_ne_zero
    have h𝔮𝔞 : 𝔮 * 𝔞 ≠ 0 := mul_ne_zero h𝔮 h𝔞
    have h𝔮i𝔞 : 𝔮⁻¹ * 𝔞 ≠ 0 := mul_ne_zero (inv_ne_zero h𝔮) h𝔞
    have hD𝔞 : D * 𝔞 ≠ 0 := mul_ne_zero hD h𝔞
    -- the value of `T_q Φ` at the chart
    have hval : ∀ z ∈ hilbertTube ι,
        New.BrumerStark.heckeOp emb μ q Φ (chartLattice emb 𝔞 1 z) =
          μ * (Φ (chartLattice emb (𝔮 * 𝔞) 1 z) +
            χ 𝔮 * ∑ s ∈ S, Φ (chartLattice emb (𝔮⁻¹ * 𝔞) 1 (z + realPoint emb s))) := by
      intro z hz
      show μ * heckeSum emb q Φ (chartLattice emb 𝔞 1 z) = _
      unfold heckeSum
      rw [finsum_midLattices_chartLattice emb q h𝔞 one_ne_zero hz hS]
      have e2 : ∀ s ∈ S, Φ (chartLattice emb 𝔞 (𝔮 * 1) (z + realPoint emb s)) =
          χ 𝔮 * Φ (chartLattice emb (𝔮⁻¹ * 𝔞) 1 (z + realPoint emb s)) := fun s _ ↦ by
        have e3 := h.ideal_homog 𝔮 (𝔮⁻¹ * 𝔞) 1 h𝔮 h𝔮i𝔞 one_ne_zero _
          (realPoint_add_mem_tube emb hz s)
        rwa [mul_inv_cancel_left₀ h𝔮] at e3
      rw [Finset.sum_congr rfl e2, ← Finset.mul_sum]
    -- the frequencies integral on `𝔞⁻¹` are those of `D 𝔞`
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
    -- the chart `𝔮⁻¹ 𝔞` is periodic under `𝔞⁻¹ 𝔮`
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
    have hE := ((h.expansion (𝔮 * 𝔞) h𝔮𝔞).add
      (((h.expansion (𝔮⁻¹ * 𝔞) h𝔮i𝔞).sum_translate emb hS hper).const_mul (χ 𝔮))).const_mul μ
    -- inclusions and identities of ideals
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
    have hmem : ∀ ξ : K, ξ ∈ D * (𝔮 * 𝔞) ↔ spanSingleton O⁰ ξ * (D * 𝔞)⁻¹ ≤ 𝔮 := by
      intro ξ
      rw [← spanSingleton_le_iff_mem (S := O⁰)]
      constructor
      · intro h1
        have h2 := mul_le_mul_left h1 (D * 𝔞)⁻¹
        rwa [mul_left_comm D 𝔮 𝔞, mul_assoc, mul_inv_cancel₀ hD𝔞, mul_one] at h2
      · intro h1
        have h2 := mul_le_mul_left h1 (D * 𝔞)
        rwa [inv_mul_cancel_right₀ hD𝔞, ← mul_left_comm D 𝔮 𝔞] at h2
    intro z hz
    show HasSum _ (New.BrumerStark.heckeOp emb μ q Φ (chartLattice emb 𝔞 1 z))
    rw [hval z hz]
    refine (hE.congr_coeff fun ξ ↦ ?_) z hz
    by_cases h0 : ξ = 0
    · subst h0
      have hP0 : ∀ b ∈ colonSubgroup 𝔞 (1 : FractionalIdeal O⁰ K),
          ∃ n : ℤ, embTrace emb (0 * b) = n :=
        (hP 0).2 (Submodule.zero_mem ((D * 𝔞 : FractionalIdeal O⁰ K) : Submodule O K))
      rw [stdCoeff_zero, stdCoeff_zero, stdCoeff_zero, ite_eq_left_of_eq_true _ _ (eq_true hP0), hcard, mul_comm 𝔞 𝔮⁻¹]
      linear_combination (c₀ (𝔮⁻¹ * 𝔞)) * hμ
    · by_cases h1 : ξ ∈ D * 𝔞 ∧ ∀ i, 0 < emb i ξ
      · have hP1 := (hP ξ).2 h1.1
        rw [ite_eq_left_of_eq_true _ _ (eq_true hP1), hcard, stdCoeff_of_mem emb D _ _ 𝔞 h0 h1,
          stdCoeff_of_mem emb D c c₀ (𝔮⁻¹ * 𝔞) h0 ⟨hle2 h1.1, h1.2⟩, hid1]
        by_cases h2 : spanSingleton O⁰ ξ * (D * 𝔞)⁻¹ ≤ 𝔮
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2), stdCoeff_of_mem emb D c c₀ (𝔮 * 𝔞) h0 ⟨(hmem ξ).2 h2, h1.2⟩, hid2]
          linear_combination (c (𝔮 * (spanSingleton O⁰ ξ * (D * 𝔞)⁻¹))) * hμ
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2), stdCoeff_of_not emb D c c₀ (𝔮 * 𝔞) h0 fun h3 ↦ h2 ((hmem ξ).1 h3.1)]
          linear_combination (c (𝔮 * (spanSingleton O⁰ ξ * (D * 𝔞)⁻¹))) * hμ
      · rw [stdCoeff_of_not emb D _ _ 𝔞 h0 h1,
          stdCoeff_of_not emb D c c₀ (𝔮 * 𝔞) h0 fun h3 ↦ h1 ⟨hle1 h3.1, h3.2⟩]
        by_cases hP1 : ∀ b ∈ colonSubgroup 𝔞 (1 : FractionalIdeal O⁰ K),
            ∃ n : ℤ, embTrace emb (ξ * b) = n
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hP1), stdCoeff_of_not emb D c c₀ (𝔮⁻¹ * 𝔞) h0 fun h3 ↦
            h1 ⟨(hP ξ).1 hP1, h3.2⟩]
          ring
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hP1)]
          ring

end New.BrumerStark
