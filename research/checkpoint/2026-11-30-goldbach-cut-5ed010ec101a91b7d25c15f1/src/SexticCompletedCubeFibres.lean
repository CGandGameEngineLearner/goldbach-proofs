import SexticShortRowEnvelope

namespace GoldbachSexticCompletedRowSplit

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (fixedBadPrimes columnDyadicLength finite_inverse_norm_sum ideal_reciprocal_cauchy)
open OAI.CanonicalRowCompletion
open OAI.CompletedGauss hiding O
open GoldbachSexticDirectDetector
open GoldbachSexticFreeBootstrap (UniformTransposedCapacity)
open scoped Classical BigOperators ContDiff SchwartzMap

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

def cubeScale (Y : ℝ) (J : Id) : ℝ := Y / N[J] ^ 3

def activeCompletedCubes (b Y : ℝ) : Finset Id :=
  (shortCubeRange (b * Y + 1)).filter fun J => 1 ≤ b * cubeScale Y J

theorem activeCompletedCubes_ne_zero {b Y : ℝ} {J : Id} (hJ : J ∈ activeCompletedCubes b Y) :
    J ≠ 0 := ((mem_shortCubeRange _ _).mp (Finset.mem_filter.mp hJ).1).1

theorem activeCubeScale_pos {b Y : ℝ} (hY : 0 < Y) {J : Id} (hJ : J ∈ activeCompletedCubes b Y) :
    0 < cubeScale Y J :=
  div_pos hY (pow_pos (zero_lt_one.trans_le (norm_at_least_one _ (activeCompletedCubes_ne_zero hJ))) 3)

theorem activeCubeScale_le {b Y : ℝ} (hY : 0 ≤ Y) {J : Id} (hJ : J ∈ activeCompletedCubes b Y) :
    cubeScale Y J ≤ Y :=
  div_le_self hY (one_le_pow₀ (norm_at_least_one _ (activeCompletedCubes_ne_zero hJ)))

def normalizedCubeRow (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ) (Y : ℝ) (J : Id) : ℂ :=
  (Real.sqrt (cubeScale Y J) : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ m f z W (cubeScale Y J)

/-- Open the actual completed series into its cube fibres while retaining the
original normalization and row-dependent cube weight. -/
theorem completedT_eq_active_cube_sum (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O) (W : ℝ → ℂ)
    (hWc : HasCompactSupport W) (b Y : ℝ) (hb : 0 ≤ b) (hY : 0 < Y)
    (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * Y ≤ D) :
    completedT (rowTwist Ψ (m * excludedGenerator S) f z) W Y =
      ∑ J ∈ activeCompletedCubes b Y,
        cubeWeight (rowTwist Ψ (m * excludedGenerator S) f z) J * normalizedCubeRow S D hbad Ψ m f z W Y J := by
  let Φ := rowTwist Ψ (m * excludedGenerator S) f z
  let inn (J : Id) := ∑' I : Id, summand Φ W Y I J
  have hall (J : Id) (hJ : J ≠ 0) :
      inn J = cubeWeight Φ J * normalizedCubeRow S D hbad Ψ m f z W Y J := by
    have hn : 1 ≤ N[J] := norm_at_least_one _ hJ
    have hX : 0 < cubeScale Y J := div_pos hY (pow_pos (zero_lt_one.trans_le hn) 3)
    have hscale : cubeScale Y J ≤ Y := div_le_self hY.le (one_le_pow₀ hn)
    have hD' : b * cubeScale Y J ≤ D := (mul_le_mul_of_nonneg_left hscale hb).trans hD
    have ht : inn J = cubeWeight Φ J * ((Real.sqrt (cubeScale Y J) : ℂ)⁻¹ *
        ∑' I : Id, columnWeight Φ I * W (N[I] / cubeScale Y J)) := by
      simpa only [inn, cubeScale, mul_assoc] using inner_completed_sum Φ W Y hY J hJ
    have he : outsideCanonicalRow S D hbad Ψ m f z W (cubeScale Y J) =
        ∑' I : Id, columnWeight Φ I * W (N[I] / cubeScale Y J) :=
      outsideCanonicalRow_eq_global S D hbad hSp Ψ m f z W b _ hX hW hD'
    exact ht.trans (congrArg (fun r : ℂ => cubeWeight Φ J * ((Real.sqrt (cubeScale Y J) : ℂ)⁻¹ * r))
      he.symm)
  have hsupport (J : Id) (hJ : J ∉ activeCompletedCubes b Y) : inn J = 0 := by
    by_cases hz : J = 0
    · subst J
      simp only [inn, summand_zero_right, tsum_zero]
    have hn : 1 ≤ N[J] := norm_at_least_one _ hz
    have hp : 0 < N[J] ^ 3 := pow_pos (zero_lt_one.trans_le hn) 3
    have hX : 0 < cubeScale Y J := div_pos hY hp
    have hs : b * cubeScale Y J < 1 := by
      by_contra h
      have h' := le_of_not_gt h
      have hm : N[J] ^ 3 ≤ b * Y := by
        have ht : (1 : ℝ) ≤ (b * Y) / N[J] ^ 3 := by
          simpa only [cubeScale, mul_div_assoc] using h'
        simpa only [one_mul] using (le_div_iff₀ hp).mp ht
      have hn3 : N[J] ≤ N[J] ^ 3 := by
        simpa only [pow_one] using pow_le_pow_right₀ hn (by decide : 1 ≤ 3)
      exact hJ (Finset.mem_filter.mpr ⟨(mem_shortCubeRange _ _).mpr ⟨hz,
        (hn3.trans hm).trans_lt (by linarith)⟩, h'⟩)
    rw [hall J hz]
    have hzero := outsideCanonicalRow_zero_of_subunit S D hbad Ψ m f z W b (cubeScale Y J) hX hW hs
    simp only [normalizedCubeRow, hzero, mul_zero]
  have hswap : completedT Φ W Y = ∑' J, inn J :=
    ((show Summable (Function.uncurry (summand Φ W Y)) from
      completedT_summable Φ W hWc Y hY).tsum_comm).symm
  rw [hswap, tsum_eq_sum hsupport]
  exact Finset.sum_congr rfl (fun J hJ => hall J (activeCompletedCubes_ne_zero hJ))

/-- Weighted Cauchy on the exact completed cube fibres. -/
theorem completedT_rows_energy_le_of_normalizedCubeRows
    (rows : Finset O) (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (hΨ : ∀ x, ‖Ψ x‖ ≤ 1) (m f : O)
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (b Y E : ℝ)
    (hb : 0 ≤ b) (hY : 0 < Y) (hE : 0 ≤ E) (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * Y ≤ D)
    (hCube : ∀ J ∈ activeCompletedCubes b Y,
      (∑ z ∈ rows, ‖normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2) ≤ E) :
    (∑ z ∈ rows, ‖completedT (rowTwist Ψ (m * excludedGenerator S) f z) W Y‖ ^ 2) ≤
      E * (256 * (columnDyadicLength (b * Y + 1) + 1 : ℝ)) ^ 2 := by
  let Q := activeCompletedCubes b Y
  let w (J : Id) := 1 / N[J]
  let A := ∑ J ∈ Q, w J
  let Φ (z : O) := rowTwist Ψ (m * excludedGenerator S) f z
  let v (z : O) (J : Id) := normalizedCubeRow S D hbad Ψ m f z W Y J
  have hNZ (J : Id) (hJ : J ∈ Q) : J ≠ 0 := activeCompletedCubes_ne_zero hJ
  have hA : 0 ≤ A := Finset.sum_nonneg (fun J _ => by positivity [show 0 ≤ N[J] from Nat.cast_nonneg _])
  have hz (z : O) :
      ‖completedT (Φ z) W Y‖ ^ 2 ≤ A * ∑ J ∈ Q, w J * ‖v z J‖ ^ 2 := by
    rw [completedT_eq_active_cube_sum S D hbad hSp Ψ m f z W hWc b Y hb hY hW hD]
    apply (ideal_reciprocal_cauchy Q hNZ (fun J => cubeWeight (Φ z) J * v z J)).trans
    apply mul_le_mul_of_nonneg_left _ hA
    apply Finset.sum_le_sum
    intro J hJ
    have hN : 0 < N[J] := zero_lt_one.trans_le (norm_at_least_one _ (hNZ J hJ))
    have hC := cubeWeight_norm_le (Φ z) (rowTwist_norm Ψ hΨ _ _ _) J
    rw [norm_mul]
    calc
      _ ≤ N[J] * ((1 / N[J]) * ‖v z J‖) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hC (norm_nonneg _)) 2
      _ = _ := by unfold w; field_simp
  have hWgt (J : Id) : 0 ≤ w J := by unfold w; positivity
  have hmass : A ≤ 256 * (columnDyadicLength (b * Y + 1) + 1 : ℝ) :=
    finite_inverse_norm_sum Q _ hNZ (fun J hJ => ((mem_shortCubeRange _ _).mp (Finset.mem_filter.mp hJ).1).2.le)
  calc
    _ ≤ ∑ z ∈ rows, A * ∑ J ∈ Q, w J * ‖v z J‖ ^ 2 :=
      Finset.sum_le_sum (fun z _ => hz z)
    _ = A * ∑ J ∈ Q, w J * ∑ z ∈ rows, ‖v z J‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ A * ∑ J ∈ Q, w J * E :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun J hJ => mul_le_mul_of_nonneg_left (hCube J hJ) (hWgt J))) hA
    _ = E * A ^ 2 := by rw [← Finset.sum_mul]; change A * (A * E) = _; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA hmass 2) hE

theorem shortSexticEnvelope_nonneg {ε K U L : ℝ} (hK : 0 ≤ K) (hU : 0 ≤ U) (hL : 0 ≤ L) :
    0 ≤ shortSexticEnvelope ε K U L := by unfold shortSexticEnvelope; positivity

theorem shortSexticEnvelope_column_mono {ε K U L L' : ℝ} (hε : 0 ≤ ε)
    (hK : 1 ≤ K) (hU : 1 ≤ U) (hL : 1 ≤ L) (hLL' : L ≤ L') :
    shortSexticEnvelope ε K U L ≤ shortSexticEnvelope ε K U L' := by
  have hK0 := zero_le_one.trans hK
  have hU0 := zero_le_one.trans hU
  have hL0 := zero_le_one.trans hL
  have hL'0 := hL0.trans hLL'
  have hRpow (p : ℝ) (hp : 0 ≤ p) := Real.rpow_le_rpow hL0 hLL' hp
  unfold shortSexticEnvelope
  refine mul_le_mul
    (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hLL' hK0) hε) ?_ (by positivity) (by positivity)
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLL' hU0))
    (mul_le_mul_of_nonneg_left (hRpow (1 / 3) (by norm_num)) (by positivity)))
    (mul_le_mul_of_nonneg_left (hRpow (5 / 6) (by norm_num)) (by positivity))

/-- The original completed series on short sixth-power rows.
The norm of each normalized cube fibre uses the exact Gauss coefficient mass. -/
theorem completedT_shortRows_energy_of_uniform (hU : UniformTransposedCapacity (7 / 6))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ x, ‖Ψ x‖ ≤ 1) →
      ∀ (m f : O) (W : ℝ → ℂ), HasCompactSupport W →
      ∀ b Y K U M : ℝ, 0 ≤ b → 0 < Y → 1 ≤ K → 1 ≤ U → 0 ≤ M →
        (∀ t, W t ≠ 0 → t ≤ b) → b * Y ≤ D → (∀ t, ‖W t‖ ≤ M) →
        (∑ z ∈ shortRows K U, ‖completedT (rowTwist Ψ (m * excludedGenerator S) f z) W Y‖ ^ 2) ≤
          C * b * M ^ 2 * shortSexticEnvelope ε K U (outsideColumnCap b Y) *
            (256 * (columnDyadicLength (b * Y + 1) + 1 : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hShort⟩ := shortRows_energy_le_of_uniform hU ε hε
  refine ⟨128 * C, by positivity, ?_⟩
  intro S D hbad hSp Ψ hΨ m f W hWc b Y K U M hb hY hK hU' hM hW hD hWM
  let L := outsideColumnCap b Y
  let E := 128 * C * b * M ^ 2 * shortSexticEnvelope ε K U L
  have hL : 1 ≤ L := le_max_left _ _
  have hE : 0 ≤ E := by
    have h := shortSexticEnvelope_nonneg (ε := ε)
      (zero_le_one.trans hK) (zero_le_one.trans hU') (zero_le_one.trans hL)
    dsimp only [E]
    positivity
  apply completedT_rows_energy_le_of_normalizedCubeRows (shortRows K U)
    S D hbad hSp Ψ hΨ m f W hWc b Y E hb hY hE hW hD
  intro J hJ
  let X := cubeScale Y J
  let L' := b * X
  let cols := outsideColumns S D b X
  let c := outsideCoefficient S Ψ m f W X
  have hX : 0 < X := activeCubeScale_pos hY hJ
  have hX' : X ≤ Y := activeCubeScale_le hY.le hJ
  have hL' : 1 ≤ L' := (Finset.mem_filter.mp hJ).2
  have hScale : outsideColumnCap b X = L' := max_eq_right hL'
  have hcapX : b * X ≤ D := (mul_le_mul_of_nonneg_left hX' hb).trans hD
  have hLL' : L' ≤ L := (mul_le_mul_of_nonneg_left hX' hb).trans (le_max_right _ _)
  have hCols (I : Id) (hI : I ∈ cols) : OAI.CanonicalQuadraticSieve.Supported I ∧ Squarefree I := by
    have h := OAI.InitialMeanSquare.outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    exact ⟨⟨h.1, h.2.2⟩, h.2.1⟩
  have hN (I : Id) (hI : I ∈ cols) : N[I] ≤ L' :=
    ((Finset.mem_filter.mp hI).2 : N[I] ≤ outsideColumnCap b X).trans_eq hScale
  have hMass := outsideCoefficient_mass_le S D hbad Ψ hΨ m f W b X M hM hWM
  rw [hScale] at hMass
  have hRow :
      (∑ z ∈ shortRows K U, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
        C * shortSexticEnvelope ε K U L' * (128 * L' * M ^ 2) := by
    simp_rw [outsideCanonicalRow_eq_operator S D hbad hSp Ψ m f _ W b X hX hW hcapX]
    have hEnv := shortSexticEnvelope_nonneg (ε := ε)
      (zero_le_one.trans hK) (zero_le_one.trans hU') (zero_le_one.trans hL')
    exact (hShort K U L' hK hU' hL' cols hCols hN c).trans
      (mul_le_mul_of_nonneg_left hMass (mul_nonneg hC.le hEnv))
  have hval (z : O) :
      ‖normalizedCubeRow S D hbad Ψ m f z W Y J‖ ^ 2 =
        X⁻¹ * ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 := by
    change ‖(Real.sqrt X : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 = _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hX.le]
  simp_rw [hval, ← Finset.mul_sum]
  have he := shortSexticEnvelope_column_mono hε.le hK hU' hL' hLL'
  calc
    _ ≤ X⁻¹ * (C * shortSexticEnvelope ε K U L' * (128 * L' * M ^ 2)) :=
      mul_le_mul_of_nonneg_left hRow (inv_nonneg.mpr hX.le)
    _ = 128 * C * b * M ^ 2 * shortSexticEnvelope ε K U L' := by
      dsimp only [L']
      field_simp
    _ ≤ E := mul_le_mul_of_nonneg_left he (by positivity)

end
end GoldbachSexticCompletedRowSplit

#print axioms GoldbachSexticCompletedRowSplit.completedT_eq_active_cube_sum
#print axioms GoldbachSexticCompletedRowSplit.completedT_rows_energy_le_of_normalizedCubeRows
#print axioms GoldbachSexticCompletedRowSplit.completedT_shortRows_energy_of_uniform
