import New.Congruences.BrumerStark.HilbertAdelicComponents

/-!
# Finite adelic frames for the prime-index Hilbert neighbours

On the determinant component of an idele u, an upper triangular translate changes
the first ideal and translates the Hilbert parameter. The other diagonal translate
enlarges the second ideal and preserves the marked row modulo a level prime to w.
-/

noncomputable section

open New New.CMType New.BrumerStark NumberField Matrix FractionalIdeal
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F]
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "GL₂" => GL (Fin 2)
local notation "upper" => GeneralLinearGroup.upperRightHom
local notation "rat" => GeneralLinearGroup.map (n := Fin 2) (algebraMap F (𝔸f F))

/-- The finite uniformizer idele selecting the neighbour prime. -/
def hilbertPrimeIdele (w : FinPlace F) := locIdele w (uniformizer w)

/-- The affine Hecke representative, with diagonal (π,1) and upper-right entry t. -/
def hilbertHeckeTranslate (w : FinPlace F) (t : 𝔸f F) : GL₂ (𝔸f F) :=
  upper t * diagGL ![hilbertPrimeIdele w, 1]

theorem hilbertPrimeIdele_divisor (w : FinPlace F) :
    (ideleDivisor F (hilbertPrimeIdele w)).val = (w.asIdeal : FI) :=
  congrArg Units.val ((exists_idele_divisor_hom (K := F)).choose_spec.2.2.1 w)

/-- Integrality of a rational coefficient in one idele coordinate. -/
theorem hilbert_idele_coordinate_integral (u : (𝔸f F)ˣ) (x : F) :
    algebraMap F (𝔸f F) x * u.val ∈ Ô F ↔ x ∈ (ideleDivisor F u⁻¹).val := by
  have he := (hilbert_diagonal_chart u).1 (![x,0])
  change (∀ j, hilbertFrameCoordinates _ (![x,0]) j ∈ Ô F) ↔ _ at he
  simpa [Fin.forall_fin_two, hilbertFrameCoordinates, diagGL, vecMul_diagonal] using he

theorem hilbertHeckeTranslate_component (u : (𝔸f F)ˣ) (w : FinPlace F) (s : F) :
    diagGL ![u,1] * hilbertHeckeTranslate w (-(algebraMap F (𝔸f F) s) * u⁻¹.val) =
      rat (upper (-s)) * diagGL ![u * hilbertPrimeIdele w,1] := by
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j <;>
    simp [hilbertHeckeTranslate, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal, mul_left_comm, mul_comm]

variable {ι : Type} [Fintype ι] {emb : ι → F →+* ℝ}
  {N : Ideal (𝓞 F)} {D : FractionalIdeal (𝓞 F)⁰ F} {k : ℤ} {χ : Ideal (𝓞 F) → ℂ}
  {Φ : Submodule (𝓞 F) (EmbSpace emb) → EmbSpace emb → ℂ} {c c₀ : FractionalIdeal (𝓞 F)⁰ F → ℂ}

/-- The affine neighbours retain the original mark at every level and represent
the translated charts in the prime-index superlattice formula. -/
theorem hilbertAdelicValue_heckeTranslate (hΦ : IsLevelForm emb N D k χ Φ c c₀)
    (hN : N ≠ ⊥) (u : (𝔸f F)ˣ) (w : FinPlace F) (s : F) {z : ι → ℂ}
    (hz : z ∈ hilbertTube ι) :
    hilbertAdelicValue emb hN Φ
        (diagGL ![u,1] * hilbertHeckeTranslate w (-(algebraMap F (𝔸f F) s) * u⁻¹.val)) z =
      Φ (chartLattice emb ((w.asIdeal : FI)⁻¹ * (ideleDivisor F u⁻¹).val) 1
        (z + realPoint emb s)) (oneVec emb) := by
  let u' := u * hilbertPrimeIdele w
  let d := diagGL (![u',1] : Fin 2 → (𝔸f F)ˣ)
  let γ := (upper s : GL₂ F)
  have he : rat γ * (rat (upper (-s)) * d) = d := by
    have hinv : (upper (-s) : GL₂ F) = γ⁻¹ := AddChar.map_neg_eq_inv _ _
    rw [hinv, map_inv, mul_inv_cancel_left]
  have hz' : hilbertMobius emb γ z = z + realPoint emb s := by
    funext j
    simp [hilbertMobius, chartVec, γ, realPoint]
  have h := hilbertAdelicValue_rational hΦ hN γ (rat (upper (-s)) * d) hz
  change _ = _ * hilbertAdelicValue _ _ _ (rat γ * _) _ at h
  rw [he, hz'] at h
  have hchart := hilbertAdelicValue_chart hΦ hN (ideleDivisor F u'⁻¹) d
    (hilbert_diagonal_chart u').1 (hilbert_diagonal_chart u').2 (z + realPoint emb s)
  rw [hchart] at h
  rw [hilbertHeckeTranslate_component]
  simpa [d, u', γ, chartVec, hilbertPrimeIdele_divisor, Units.val_inv_eq_inv_val, mul_comm, _root_.one_zpow] using h

/-- Away from the level, every integral row supported at w is zero modulo N.
An element of N that is a unit at w clears both coordinates at once. -/
theorem hilbert_supported_row_mem_level {w : FinPlace F} (h : ¬w.asIdeal ∣ N)
    (y : Fin 2 → 𝔸f F) (hy : y ∈ hilbertIntegralRows F (Fin 2))
    (hoff : ∀ v ≠ w, ∀ j, y j v = 0) : y ∈ N • hilbertIntegralRows F (Fin 2) := by
  obtain ⟨b, hb, hbq⟩ := Set.not_subset.mp (show ¬N ≤ w.asIdeal from fun hl ↦ h (Ideal.dvd_iff_le.mpr hl))
  let bw := algebraMap (𝓞 F) (LocField w) b
  have hu : Valued.v bw = 1 := v_algebraMap_eq_one hbq
  let z (j : Fin 2) := singleAdele w ((y j w) / bw)
  have hz : z ∈ hilbertIntegralRows F (Fin 2) := by
    intro j
    apply mem_Ô.mpr
    intro v
    by_cases hv : v = w
    · subst v
      simpa only [z, singleAdele_same, map_div₀, hu, _root_.div_one] using! mem_Ô.mp (hy j) w
    · simp [z, singleAdele_of_ne hv]
  have he : b • z = y := by
    funext j
    ext1 v
    by_cases hv : v = w
    · subst v
      have hb0 : bw ≠ 0 := fun h0 ↦ by simp [h0] at hu
      change bw * (singleAdele w ((y j w) / bw) w) = y j w
      rw [singleAdele_same, mul_comm, div_mul_cancel₀ _ hb0]
    · simp [z, Algebra.smul_def, singleAdele_of_ne hv, hoff v hv j]
  exact he ▸ Submodule.smul_mem_smul hb hz

private theorem uniformizer_level {w : FinPlace F} (h : ¬ w.asIdeal ∣ N) :
    (![0,(hilbertPrimeIdele w).val - 1] : Fin 2 → 𝔸f F) ∈ N • hilbertIntegralRows F (Fin 2) := by
  apply hilbert_supported_row_mem_level h
  · intro j
    fin_cases j
    · exact (Ô F).zero_mem
    · apply (Ô F).sub_mem _ (Ô F).one_mem
      apply mem_Ô.mpr
      intro v
      by_cases hv : v = w
      · subst v
        simp [hilbertPrimeIdele, ← WithZero.exp_zero, WithZero.exp_le_exp]
      · simp [hilbertPrimeIdele, locIdele_apply_of_ne hv]
  · intro v hv j
    fin_cases j <;> simp [hilbertPrimeIdele, locIdele_apply_of_ne hv]

/-- The complementary good-prime neighbour has the original marked vector even
at nonprincipal level. Its chart has second ideal w⁻¹. -/
theorem hilbertAdelicValue_vertical (hΦ : IsLevelForm emb N D k χ Φ c c₀)
    (hN : N ≠ ⊥) (u : (𝔸f F)ˣ) (w : FinPlace F) (hoff : ¬ w.asIdeal ∣ N) (z : ι → ℂ) :
    hilbertAdelicValue emb hN Φ (diagGL ![u,hilbertPrimeIdele w]) z =
      Φ (chartLattice emb (ideleDivisor F u⁻¹).val (w.asIdeal : FI)⁻¹ z) (oneVec emb) := by
  let g := diagGL (![u,hilbertPrimeIdele w] : Fin 2 → (𝔸f F)ˣ)
  have hc (x : Fin 2 → F) (j : Fin 2) : hilbertFrameCoordinates g x j =
      algebraMap F (𝔸f F) (x j) * ((![u,hilbertPrimeIdele w] j : (𝔸f F)ˣ).val) := by
    simp [g, hilbertFrameCoordinates, diagGL, vecMul_diagonal]
  have he : hilbertFrameCoordinates g ![0,1] - ![0,1] = ![0,(hilbertPrimeIdele w).val - 1] := by
    ext1 j
    fin_cases j <;> simp [hc]
  have hL (x : Fin 2 → F) : x ∈ hilbertFrameLattice g ↔
      x 0 ∈ (ideleDivisor F u⁻¹).val ∧ x 1 ∈ (w.asIdeal : FI)⁻¹ := by
    change (∀ j, hilbertFrameCoordinates g x j ∈ Ô F) ↔ _
    simp only [Fin.forall_fin_two, hc, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hilbert_idele_coordinate_integral, map_inv,
      Units.val_inv_eq_inv_val, hilbertPrimeIdele_divisor]
  have hmark : hilbertFrameCoordinates g ![0,1] - ![0,1] ∈ N • hilbertIntegralRows F (Fin 2) :=
    he.symm ▸ uniformizer_level hoff
  change hilbertAdelicValue emb hN Φ g z = _
  refine (hilbertAdelicValue_eq_of_lift hΦ hN g z (x := ![0,1]) hmark).trans ?_
  congr 1
  · ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ((hL x).mp hx).1, _, ((hL x).mp hx).2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨![a,b], (hL _).mpr ⟨ha,hb⟩, rfl⟩
  · exact chartVec_zero_one emb z

end ERH.DKRibet
