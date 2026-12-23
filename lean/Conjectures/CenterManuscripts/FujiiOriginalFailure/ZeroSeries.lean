import Conjectures.CenterManuscripts.FujiiOriginalFailure.ZeroDensityBridge
import Conjectures.CenterManuscripts.FujiiOriginalFailure.VerticalDecay
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Set Finset Filter
open scoped BigOperators Topology
namespace Fujii

private def heightBin (ρ : StripZero) : ℕ := ⌊|ρ.val.im|⌋₊

private def countSlope : ℝ := 64 * LeanLab.PNTPort.DirichletZF.Z / Real.log (15/14)

private theorem countSlope_pos : 0 < countSlope := by
  unfold countSlope
  exact div_pos (mul_pos (by norm_num) LeanLab.PNTPort.DirichletZF.Z_pos) (Real.log_pos (by norm_num))

private theorem half_window_le (hRH : RH4) (n : ℕ) {T : ℝ} (hT : |T| = (n:ℝ) + 1/2) :
    (betaZeroCount (T-1/2) (T+1/2) : ℝ) ≤ countSlope * ((n:ℝ)+1) := by
  apply (betaZeroCount_unit_le hRH T).trans
  unfold betaUnitMajorant countSlope
  rw [hT, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hz := LeanLab.PNTPort.DirichletZF.Z_pos
  have h := Real.log_le_sub_one_of_pos (show 0 < 16 * LeanLab.PNTPort.DirichletZF.Z * ((n:ℝ)+1/2+3) by positivity)
  nlinarith [mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) n)]

private theorem bin_count_le (hRH : RH4) (s : Finset StripZero) (n : ℕ) :
    ∑ ρ ∈ s.filter (fun ρ ↦ heightBin ρ = n), (zeroMultiplicity ρ : ℝ) ≤
      2 * countSlope * ((n:ℝ)+1) := by
  classical
  let t : ℝ := (n:ℝ)+1/2
  let A := stripZerosIn (t-1/2) (t+1/2)
  let B := stripZerosIn (-t-1/2) (-t+1/2)
  have hsub : s.filter (fun ρ ↦ heightBin ρ = n) ⊆ A ∪ B := by
    intro ρ hρ
    have hh := (mem_filter.mp hρ).2
    have hl := Nat.floor_le (abs_nonneg ρ.val.im)
    have hu := Nat.lt_floor_add_one |ρ.val.im|
    change ⌊|ρ.val.im|⌋₊ = n at hh
    rw [hh] at hl hu
    by_cases hp : 0 ≤ ρ.val.im
    · rw [abs_of_nonneg hp] at hl hu
      exact mem_union_left _ (mem_stripZerosIn.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩)
    · rw [abs_of_nonpos (le_of_not_ge hp)] at hl hu
      exact mem_union_right _ (mem_stripZerosIn.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩)
  have hcast (b c : ℝ) : ∑ ρ ∈ stripZerosIn b c, (zeroMultiplicity ρ : ℝ) = (betaZeroCount b c : ℝ) := by
    simp [betaZeroCount]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hA := half_window_le hRH n (T := t) (abs_of_nonneg ht)
  have hB := half_window_le hRH n (T := -t) (by rw [abs_neg, abs_of_nonneg ht])
  have hsum : ∑ ρ ∈ A ∪ B, (zeroMultiplicity ρ : ℝ) + ∑ ρ ∈ A ∩ B, (zeroMultiplicity ρ : ℝ) = ∑ ρ ∈ A, (zeroMultiplicity ρ : ℝ) + ∑ ρ ∈ B, (zeroMultiplicity ρ : ℝ) := Finset.sum_union_inter
  have hpos : 0 ≤ ∑ ρ ∈ A ∩ B, (zeroMultiplicity ρ : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)).trans
  dsimp [A,B] at hsum
  rw [hcast, hcast] at hsum
  linarith only [hsum, hA, hB, hpos]


theorem betaZero_weight_summable (hRH : RH4) :
    Summable (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ)/(1+|ρ.val.im|)^3) := by
  classical
  let g : ℕ → ℝ := fun n ↦ (2*countSlope) * (1 / ((n:ℝ)+1)^2)
  have hg : Summable g := by
    have h := (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
    simpa [g] using h.mul_left (2*countSlope)
  apply summable_of_sum_le (c := ∑' n, g n) (fun _ ↦ by positivity)
  intro s
  let ids := s.image heightBin
  rw [← sum_fiberwise_of_maps_to (t := ids) (g := heightBin) (fun i hi ↦ mem_image_of_mem _ hi)]
  apply (sum_le_sum (g := g) (fun n _ ↦ ?_)).trans (hg.sum_le_tsum ids (fun i _ ↦ by dsimp [g]; positivity [countSlope_pos]))
  calc
    _ ≤ ∑ ρ ∈ s.filter (fun ρ ↦ heightBin ρ = n), (zeroMultiplicity ρ : ℝ)/((n:ℝ)+1)^3 := by
      apply sum_le_sum
      intro ρ hρ
      have hl := Nat.floor_le (abs_nonneg ρ.val.im)
      have he := (mem_filter.mp hρ).2
      change ⌊|ρ.val.im|⌋₊ = n at he
      rw [he] at hl
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (∑ ρ ∈ s.filter (fun ρ ↦ heightBin ρ = n), (zeroMultiplicity ρ : ℝ))/((n:ℝ)+1)^3 := by rw [sum_div]
    _ ≤ (2*countSlope*((n:ℝ)+1))/((n:ℝ)+1)^3 := div_le_div_of_nonneg_right (bin_count_le hRH s n) (by positivity)
    _ = g n := by dsimp [g]; field_simp


theorem mellinSymbol_polyBound {a σ r : ℝ} (ha : 0 < a) (hσ : 0 < σ) (hr : 0 < r) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖mellinSymbol a r (vertical σ t)‖ ≤ C / (1+|t|)^k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ)/r)
  have he := (div_lt_iff₀ hr).mp hn
  let C := verticalConstant a σ r n
  have hC : 0 ≤ C := by
    unfold C verticalConstant
    exact Real.rpow_nonneg (by positivity [Real.Gamma_pos_of_pos (show 0 < σ/a+(n:ℝ) by positivity)]) _
  refine ⟨C,hC,fun t ↦ ?_⟩
  have ht : 1 ≤ 1+|t| := by linarith [abs_nonneg t]
  have h := Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg he.le)
  rw [Real.rpow_neg (by linarith : 0 ≤ 1+|t|) (k:ℝ), Real.rpow_natCast] at h
  exact (mellinSymbol_decay ha hσ hr n t).trans (by simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h hC)


theorem betaZero_symbol_norm_summable (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Summable (fun ρ : StripZero ↦ (zeroMultiplicity ρ : ℝ)*‖mellinSymbol a r (vertical σ ρ.val.im)‖) := by
  obtain ⟨C,_,hC⟩ := mellinSymbol_polyBound ha hσ hr 3
  apply ((betaZero_weight_summable hRH).mul_left C).of_nonneg_of_le (fun _ ↦ by positivity)
  intro ρ
  convert mul_le_mul_of_nonneg_left (hC ρ.val.im) (Nat.cast_nonneg (zeroMultiplicity ρ)) using 1; ring


theorem norm_zeroPhase (t y : ℝ) : ‖Complex.exp (I*(t:ℂ)*(y:ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

def zeroWave (a r σ y : ℝ) : ℂ := ∑' ρ : StripZero, (zeroMultiplicity ρ : ℂ) *
    mellinSymbol a r (vertical σ ρ.val.im) * Complex.exp (I*(ρ.val.im:ℂ)*(y:ℂ))


theorem continuous_zeroWave (hRH : RH4) {a r σ : ℝ} (ha : 0 < a) (hr : 0 < r) (hσ : 0 < σ) :
    Continuous (zeroWave a r σ) := by
  apply continuous_tsum (fun _ ↦ by fun_prop) (betaZero_symbol_norm_summable hRH ha hr hσ)
  intro ρ y
  simp only [norm_mul, norm_zeroPhase, Complex.norm_natCast, mul_one, le_refl]



theorem shifted_mellin_residues_absSummable (hRH : RH4) {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    {u : ℝ} (hu : u < 1/2) (y : ℝ) :
    Summable fun ρ : StripZero ↦ ‖-(zeroMultiplicity ρ : ℂ) * mellinSymbol a r (ρ.val-u) *
      Complex.exp ((ρ.val-u)*y)‖ := by
  have hs := (betaZero_symbol_norm_summable hRH ha hr (sub_pos.mpr hu)).mul_right (Real.exp ((1/2-u)*y))
  apply hs.congr
  intro ρ
  have he : ρ.val-(u:ℂ) = vertical (1/2-u) ρ.val.im := Complex.ext (by simp [re_stripZero hRH ρ]) (by simp)
  simp [he, Complex.norm_exp, mul_assoc]

end Fujii
