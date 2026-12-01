import New.Congruences.BrumerStark.HilbertAdelicEvaluation

/-!
# The rational change of frame of the marked Hilbert evaluation

Simultaneously translating the finite frame by a rational matrix and the
archimedean parameter by its fractional-linear action gives the parallel weight
factor of the original form.
-/

noncomputable section
open New New.BrumerStark NumberField Matrix
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] (emb : ι → F →+* ℝ)
local notation "GL₂" => GL (Fin 2)
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

private theorem coordinates_rational (γ : GL₂ F) (g : GL₂ (𝔸f F)) (x : Fin 2 → F) :
    hilbertFrameCoordinates (rat γ * g) x = hilbertFrameCoordinates g (x ᵥ* γ.val) := by
  change _ ᵥ* ((rat γ).val * g.val) = _ ᵥ* g.val
  rw [← vecMul_vecMul]
  exact congrArg (· ᵥ* g.val) (funext ((algebraMap F (𝔸f F)).map_vecMul γ.val x)).symm

/-- The finite-to-infinite change of coordinates uses the same rational matrix on both sides. -/
def hilbertMobius (γ : GL₂ F) (z : ι → ℂ) (i : ι) : ℂ :=
  chartVec emb z (γ.val 0 0) (γ.val 0 1) i / chartVec emb z (γ.val 1 0) (γ.val 1 1) i

omit [Fintype ι] in
private theorem den_ne (γ : GL₂ F) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) (i : ι) :
    chartVec emb z (γ.val 1 0) (γ.val 1 1) i ≠ 0 := by
  intro h
  change (emb i (γ.val 1 0) : ℂ) * z i + emb i (γ.val 1 1) = 0 at h
  have hi := congrArg Complex.im h
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.zero_im] at hi
  have hc := (map_eq_zero (emb i)).mp ((mul_eq_zero.mp hi).resolve_right (hz i).ne')
  have hd : γ.val 1 1 = 0 :=
    (map_eq_zero (emb i)).mp (Complex.ofReal_eq_zero.mp (by simpa [hc] using h))
  exact γ.det_ne_zero (by simp [det_fin_two, hc, hd])

omit [Fintype ι] in
private theorem scale_mobius (γ : GL₂ F) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) (x : Fin 2 → F) :
    scaleMap (O := 𝓞 F) emb (chartVec emb z (γ.val 1 0) (γ.val 1 1))
      (hilbertChartRow emb (hilbertMobius emb γ z) x) = hilbertChartRow emb z (x ᵥ* γ.val) := by
  funext i
  have hd := den_ne emb γ hz i
  simp only [chartVec] at hd
  change chartVec emb z _ _ i * chartVec emb (hilbertMobius emb γ z) (x 0) (x 1) i =
    chartVec emb z ((x ᵥ* γ.val) 0) ((x ᵥ* γ.val) 1) i
  simp only [chartVec, hilbertMobius,
    vecMul, dotProduct, Fin.sum_univ_two, map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp
  ring

variable {emb} {N : Ideal (𝓞 F)} {D : FractionalIdeal (𝓞 F)⁰ F} {k : ℤ}
  {χ : Ideal (𝓞 F) → ℂ} {Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ}
  {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}

/-- The rational automorphy identity at the original weight and level. -/
theorem hilbertAdelicValue_rational (hΦ : IsLevelForm emb N D k χ Φ c c₀) (hN : N ≠ ⊥)
    (γ : GL₂ F) (g : GL₂ (𝔸f F)) {z : ι → ℂ} (hz : z ∈ hilbertTube ι) :
    hilbertAdelicValue emb hN Φ g z =
      (∏ i, chartVec emb z (γ.val 1 0) (γ.val 1 1) i) ^ (-k) *
      hilbertAdelicValue emb hN Φ (rat γ * g) (hilbertMobius emb γ z) := by
  let g' := rat γ * g
  let z' := hilbertMobius emb γ z
  let d := chartVec emb z (γ.val 1 0) (γ.val 1 1)
  have coord := coordinates_rational γ g
  have hmem (x : Fin 2 → F) : x ∈ hilbertFrameLattice g' ↔ x ᵥ* γ.val ∈ hilbertFrameLattice g := by
    change hilbertFrameCoordinates g' x ∈ hilbertIntegralRows F _ ↔
      hilbertFrameCoordinates g (x ᵥ* γ.val) ∈ hilbertIntegralRows F _
    rw [coord]
  have hL : ((hilbertFrameLattice g').map (hilbertChartRow emb z')).map (scaleMap emb d) =
      (hilbertFrameLattice g).map (hilbertChartRow emb z) := by
    ext v
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, (hmem x).mp hx, (scale_mobius emb γ hz x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      let y := x ᵥ* γ⁻¹.val
      have hy : y ᵥ* γ.val = x := by simp [y, vecMul_vecMul]
      exact ⟨_, ⟨y, (hmem y).mpr (hy ▸ hx), rfl⟩, (scale_mobius emb γ hz y).trans (congrArg _ hy)⟩
  have he : (![0,1] : Fin 2 → 𝔸f F) ∈ hilbertIntegralRows F (Fin 2) := by
    intro i; fin_cases i <;> simp
  obtain ⟨x, -, hx⟩ := exists_hilbert_level_representative g' hN he
  have hx' := hx
  rw [coord] at hx'
  rw [hilbertAdelicValue_eq_of_lift hΦ hN g z hx', hilbertAdelicValue_eq_of_lift hΦ hN _ _ hx]
  have hh := hΦ.homog d (den_ne emb γ hz) ((hilbertFrameLattice g').map (hilbertChartRow emb z'))
    (hilbertChartRow emb z' x)
  rw [hL, scale_mobius emb γ hz] at hh
  exact hh

end ERH.DKRibet
