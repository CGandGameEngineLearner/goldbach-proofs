import New.BrumerStark.HilbertCuspConstants

/-!
# A cusp with a unimodular marked vector is a slash of a standard chart

Let `(𝔞, 𝔟; a₁, b₁)` be a cusp whose marked vector is unimodular: `x a₁ + y b₁ = 1` with
`x ∈ 𝔞⁻¹`, `y ∈ 𝔟⁻¹`. The matrix `A = (y, -x; a₁, b₁)` has determinant `1`, and

  `𝔞 z ⊕ 𝔟 = (a₁ z + b₁) · (𝔞 𝔟 · A z ⊕ O)`,   `a₁ z + b₁ = (a₁ z + b₁) · 1`

(`chartLattice_eq_map_cusp`, `scaleMap_cuspFactor_oneVec`; the lattice `𝔞 e₁ ⊕ 𝔟 e₂` of `K²`
splits as `O (a₁, b₁) ⊕ 𝔞 𝔟 (y, -x)`). So for a homogeneous function `Φ` of weight `k`

  `Φ(𝔞 z ⊕ 𝔟, a₁ z + b₁) = (∏ᵢ (a₁ z + b₁)ᵢ)^(-k) Φ(𝔞 𝔟 · A z ⊕ O, 1)`

(`apply_cusp_eq_slash`): the function of `z` at the cusp is the slash by `A ∈ SL₂(K)` of the
component `z ↦ Φ(𝔞 𝔟 z ⊕ O, 1)` of the standard chart. `A z` is in the tube
(`cuspMoebius_mem_tube`).
-/

noncomputable section

open scoped Classical
open nonZeroDivisors FractionalIdeal

namespace New.BrumerStark

variable {O K ι : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
  [IsFractionRing O K] (emb : ι → K →+* ℝ)

/-- The factor `a₁ z + b₁`. -/
def cuspFactor (z : ι → ℂ) (a₁ b₁ : K) : ι → ℂ :=
  fun i ↦ (emb i a₁ : ℂ) * z i + (emb i b₁ : ℂ)

/-- The point `(y z - x) / (a₁ z + b₁)`. -/
def cuspMoebius (z : ι → ℂ) (a₁ b₁ x y : K) : ι → ℂ :=
  fun i ↦ ((emb i y : ℂ) * z i - (emb i x : ℂ)) / cuspFactor emb z a₁ b₁ i

omit [CommRing O] [IsDedekindDomain O] [Algebra O K] [IsFractionRing O K] in
theorem cuspFactor_ne_zero {z : ι → ℂ} (hz : z ∈ hilbertTube ι) {a₁ b₁ : K}
    (h : a₁ ≠ 0 ∨ b₁ ≠ 0) (i : ι) : cuspFactor emb z a₁ b₁ i ≠ 0 := by
  intro h0
  have him : (emb i a₁ : ℝ) * (z i).im = 0 := by
    have h1 := congrArg Complex.im h0
    simpa [cuspFactor] using h1
  have ha : emb i a₁ = 0 := by
    rcases mul_eq_zero.1 him with h1 | h1
    · exact h1
    · exact absurd h1 (hz i).ne'
  have hb : emb i b₁ = 0 := by
    have h1 := congrArg Complex.re h0
    simpa [cuspFactor, ha] using h1
  rcases h with h | h
  · exact h ((map_eq_zero (emb i)).1 ha)
  · exact h ((map_eq_zero (emb i)).1 hb)

omit [CommRing O] [IsDedekindDomain O] [Algebra O K] [IsFractionRing O K] in
theorem ne_zero_or_of_det {a₁ b₁ x y : K} (hdet : x * a₁ + y * b₁ = 1) : a₁ ≠ 0 ∨ b₁ ≠ 0 := by
  by_contra hcon
  have h1 : a₁ = 0 := by_contra fun h ↦ hcon (Or.inl h)
  have h2 : b₁ = 0 := by_contra fun h ↦ hcon (Or.inr h)
  rw [h1, h2, mul_zero, mul_zero, add_zero] at hdet
  exact zero_ne_one hdet

omit [CommRing O] [IsDedekindDomain O] [Algebra O K] [IsFractionRing O K] in
/-- `A z` is in the tube for `A = (y, -x; a₁, b₁)` of determinant `1`. -/
theorem cuspMoebius_mem_tube {z : ι → ℂ} (hz : z ∈ hilbertTube ι) {a₁ b₁ x y : K}
    (hdet : x * a₁ + y * b₁ = 1) : cuspMoebius emb z a₁ b₁ x y ∈ hilbertTube ι := by
  intro i
  have hj := cuspFactor_ne_zero emb hz (ne_zero_or_of_det hdet) i
  have hN : 0 < Complex.normSq (cuspFactor emb z a₁ b₁ i) := Complex.normSq_pos.2 hj
  have hd : emb i x * emb i a₁ + emb i y * emb i b₁ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hdet, map_one]
  have key : (cuspMoebius emb z a₁ b₁ x y i).im =
      (z i).im / Complex.normSq (cuspFactor emb z a₁ b₁ i) := by
    show (((emb i y : ℂ) * z i - (emb i x : ℂ)) / cuspFactor emb z a₁ b₁ i).im = _
    rw [Complex.div_im, ← sub_div, div_left_inj₀ hN.ne']
    simp only [cuspFactor, Complex.sub_im, Complex.sub_re, Complex.add_im, Complex.add_re,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      sub_zero]
    linear_combination (z i).im * hd
  rw [key]
  exact div_pos (hz i) hN

private theorem aux_cancel (J T N C : ℂ) (h : J ≠ 0) : J * (T * (N / J) + C) = T * N + C * J := by
  field_simp

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- `(a₁ z + b₁) (t · A z + c) = (t y + c a₁) z + (c b₁ - t x)`. -/
theorem scaleMap_cuspFactor_chartVec {z : ι → ℂ} {a₁ b₁ : K}
    (hj : ∀ i, cuspFactor emb z a₁ b₁ i ≠ 0) (x y t c : K) :
    scaleMap (O := O) emb (cuspFactor emb z a₁ b₁)
        (chartVec emb (cuspMoebius emb z a₁ b₁ x y) t c) =
      chartVec emb z (t * y + c * a₁) (c * b₁ - t * x) := by
  funext i
  show cuspFactor emb z a₁ b₁ i * ((emb i t : ℂ) *
      (((emb i y : ℂ) * z i - (emb i x : ℂ)) / cuspFactor emb z a₁ b₁ i) + (emb i c : ℂ)) =
    (emb i (t * y + c * a₁) : ℂ) * z i + (emb i (c * b₁ - t * x) : ℂ)
  rw [aux_cancel _ _ _ _ (hj i)]
  show (emb i t : ℂ) * ((emb i y : ℂ) * z i - (emb i x : ℂ)) +
      (emb i c : ℂ) * ((emb i a₁ : ℂ) * z i + (emb i b₁ : ℂ)) = _
  rw [map_add, map_sub, map_mul, map_mul, map_mul, map_mul]
  push_cast
  ring

omit [IsDedekindDomain O] [IsFractionRing O K] in
/-- The marked vector: `(a₁ z + b₁) · 1 = a₁ z + b₁`. -/
theorem scaleMap_cuspFactor_oneVec (z : ι → ℂ) (a₁ b₁ : K) :
    scaleMap (O := O) emb (cuspFactor emb z a₁ b₁) (oneVec emb) = chartVec emb z a₁ b₁ :=
  funext fun i ↦ by
    show cuspFactor emb z a₁ b₁ i * 1 = (emb i a₁ : ℂ) * z i + (emb i b₁ : ℂ)
    rw [mul_one]
    rfl

/-- `𝔞 z ⊕ 𝔟 = (a₁ z + b₁) · (𝔞 𝔟 · A z ⊕ O)` for a unimodular vector `(a₁, b₁)` of `𝔞 ⊕ 𝔟`:
`x a₁ + y b₁ = 1`, `x ∈ 𝔞⁻¹`, `y ∈ 𝔟⁻¹`, `A = (y, -x; a₁, b₁)`. -/
theorem chartLattice_eq_map_cusp {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0)
    {a₁ b₁ x y : K} (ha₁ : a₁ ∈ 𝔞) (hb₁ : b₁ ∈ 𝔟) (hx : x ∈ 𝔞⁻¹) (hy : y ∈ 𝔟⁻¹)
    (hdet : x * a₁ + y * b₁ = 1) {z : ι → ℂ} (hj : ∀ i, cuspFactor emb z a₁ b₁ i ≠ 0) :
    chartLattice emb 𝔞 𝔟 z =
      (chartLattice emb (𝔞 * 𝔟) 1 (cuspMoebius emb z a₁ b₁ x y)).map
        (scaleMap emb (cuspFactor emb z a₁ b₁)) := by
  ext v
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have hc : x * a + y * b ∈ (1 : FractionalIdeal O⁰ K) := by
      have h1 := mul_mem_mul hx ha
      have h2 := mul_mem_mul hy hb
      rw [inv_mul_cancel₀ h𝔞] at h1
      rw [inv_mul_cancel₀ h𝔟] at h2
      exact fractionalIdeal_add_mem h1 h2
    have ht : b₁ * a - a₁ * b ∈ 𝔞 * 𝔟 := by
      have h1 : b₁ * a ∈ 𝔞 * 𝔟 := by
        rw [mul_comm b₁ a]
        exact mul_mem_mul ha hb₁
      exact fractionalIdeal_sub_mem h1 (mul_mem_mul ha₁ hb)
    refine ⟨chartVec emb (cuspMoebius emb z a₁ b₁ x y) (b₁ * a - a₁ * b) (x * a + y * b),
      ⟨_, ht, _, hc, rfl⟩, ?_⟩
    have e1 : (b₁ * a - a₁ * b) * y + (x * a + y * b) * a₁ = a := by
      linear_combination a * hdet
    have e2 : (x * a + y * b) * b₁ - (b₁ * a - a₁ * b) * x = b := by
      linear_combination b * hdet
    rw [scaleMap_cuspFactor_chartVec emb hj, e1, e2]
  · rintro ⟨_, ⟨t, ht, c, hc, rfl⟩, rfl⟩
    rw [scaleMap_cuspFactor_chartVec emb hj]
    have hty : t * y ∈ 𝔞 := by
      have h1 := mul_mem_mul ht hy
      rwa [mul_assoc, mul_inv_cancel₀ h𝔟, mul_one] at h1
    have htx : t * x ∈ 𝔟 := by
      have h1 := mul_mem_mul ht hx
      rwa [mul_right_comm, mul_inv_cancel₀ h𝔞, one_mul] at h1
    have hca : c * a₁ ∈ 𝔞 := by
      have h1 := mul_mem_mul hc ha₁
      rwa [one_mul] at h1
    have hcb : c * b₁ ∈ 𝔟 := by
      have h1 := mul_mem_mul hc hb₁
      rwa [one_mul] at h1
    exact ⟨_, fractionalIdeal_add_mem hty hca, _, fractionalIdeal_sub_mem hcb htx, rfl⟩

/-- The value of a homogeneous function of weight `k` at a cusp with a unimodular marked vector
is the slash by `A = (y, -x; a₁, b₁)` of its component on the standard chart `𝔞 𝔟 z ⊕ O`. -/
theorem apply_cusp_eq_slash [Fintype ι] {Φ : Submodule O (EmbSpace emb) → EmbSpace emb → ℂ}
    {k : ℤ}
    (hhom : ∀ α : ι → ℂ, (∀ i, α i ≠ 0) → ∀ (L : Submodule O (EmbSpace emb)) (e : EmbSpace emb),
      Φ (L.map (scaleMap emb α)) (scaleMap (O := O) emb α e) = (∏ i, α i) ^ (-k) * Φ L e)
    {𝔞 𝔟 : FractionalIdeal O⁰ K} (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0)
    {a₁ b₁ x y : K} (ha₁ : a₁ ∈ 𝔞) (hb₁ : b₁ ∈ 𝔟) (hx : x ∈ 𝔞⁻¹) (hy : y ∈ 𝔟⁻¹)
    (hdet : x * a₁ + y * b₁ = 1) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    Φ (chartLattice emb 𝔞 𝔟 z) (chartVec emb z a₁ b₁) =
      (∏ i, cuspFactor emb z a₁ b₁ i) ^ (-k) *
        Φ (chartLattice emb (𝔞 * 𝔟) 1 (cuspMoebius emb z a₁ b₁ x y)) (oneVec emb) := by
  have hj := cuspFactor_ne_zero emb hz (ne_zero_or_of_det hdet)
  rw [chartLattice_eq_map_cusp emb h𝔞 h𝔟 ha₁ hb₁ hx hy hdet hj,
    ← scaleMap_cuspFactor_oneVec (O := O) emb z a₁ b₁, hhom _ hj]

end New.BrumerStark
