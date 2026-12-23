import Conjectures.CenterManuscripts.FujiiOriginalFailure.FractionalPrimePowers

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean at 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15.
SPDX-License-Identifier: Apache-2.0
-/

noncomputable section
open Complex Filter Set MeasureTheory
namespace Fujii


theorem lineMass_uniform_box {a₀ a₁ r₀ r₁ d : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) (hd : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, lineMass a r d ≤ B := by
  obtain ⟨C,hC,h⟩ := mellinSymbol_polyBound_box (a₁:=a₁) (r₁:=r₁) (b:=d) ha₀ hr₀ hd 2
  let g (t : ℝ) := C * (1+‖t‖)^(-(2:ℝ))
  have hg : Integrable g := (integrable_one_add_norm (E:=ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul C
  have hg₀ : 0 ≤ ∫ t, g t := integral_nonneg fun t ↦ mul_nonneg hC (by positivity)
  refine ⟨(1/(2*Real.pi)) * ∫ t, g t, by positivity, ?_⟩
  intro a ha r hr
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 1/(2*Real.pi))
  apply integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hg
  apply Filter.Eventually.of_forall
  intro t
  simpa only [g,Real.norm_eq_abs,Real.rpow_neg (show 0 ≤ 1+|t| by positivity),Real.rpow_two,div_eq_mul_inv] using h a ha r hr d ⟨le_rfl,le_rfl⟩ t

private def primeMajor (p : Nat.Primes) : ℝ := (p.val : ℝ)^(-(6/5:ℝ))
private def degreeRatio : ℝ := (2:ℝ)^(-(2/5:ℝ))

private lemma primes_summable : Summable primeMajor :=
  (Real.summable_nat_rpow.mpr (by norm_num : -(6/5:ℝ) < -1)).comp_injective Subtype.val_injective

private lemma degree_summable : Summable (fun j : ℕ ↦ degreeRatio ^ j) :=
  summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num) _) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

private lemma majorize_powers (p : Nat.Primes) (j : ℕ) :
    ((p.val:ℝ)^(j+3))^(-(2/5:ℝ)) ≤ primeMajor p * degreeRatio^j := by
  have hpos : 0 < (p.val:ℝ) := by exact_mod_cast p.prop.pos
  have htwo : 2 ≤ (p.val:ℝ) := by exact_mod_cast p.prop.two_le
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) htwo (by norm_num : -(2/5:ℝ) ≤ 0)
  rw [← Real.rpow_natCast_mul hpos.le, Nat.cast_add, Nat.cast_ofNat,
    show ((j:ℝ)+3)* -(2/5:ℝ) = -(6/5:ℝ) + -(2/5:ℝ)*j by ring,
    Real.rpow_add hpos, Real.rpow_mul_natCast hpos.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hpos.le _) h j) (Real.rpow_nonneg hpos.le _)

private theorem higher_term_le {a r B : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hB : 0 ≤ B) (hM : lineMass a r (2/5) ≤ B) (y : ℝ) (p : Nat.Primes) (j : ℕ) :
    ‖logWeightedTerm a r y (p.val^(j+3))‖ ≤ (B * Real.exp ((2/5)*y)) * degreeRatio^j * primeMajor p := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.prop.pos
  have hx := div_pos (pow_pos hp (j+3)) (Real.exp_pos y)
  rw [logWeightedTerm_prime_pow a r y p (by omega : 0 < j+3), norm_mul, norm_div, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  have hcoef : |primeCoeff p.val|^(j+3) / ((j+3:ℕ):ℝ) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (pow_le_one₀ (n:=j+3) (abs_nonneg _) (abs_primeCoeff_le _)).trans (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) j])
  calc
    _ ≤ ‖inverseKernel a r ((p.val:ℝ)^(j+3)/Real.exp y)‖ := mul_le_of_le_one_left (norm_nonneg _) hcoef
    _ ≤ lineMass a r (2/5) * (((p.val:ℝ)^(j+3)/Real.exp y)^(-(2/5:ℝ))) :=
      norm_inverseKernel_le ha hr hx (by norm_num)
    _ ≤ B * (((p.val:ℝ)^(j+3)/Real.exp y)^(-(2/5:ℝ))) := mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hx.le _)
    _ = (B * Real.exp ((2/5)*y)) * ((p.val:ℝ)^(j+3))^(-(2/5:ℝ)) := by
      rw [Real.div_rpow (by positivity) (Real.exp_pos y).le,Real.rpow_neg (x:=Real.exp y) (Real.exp_pos y).le,
        div_inv_eq_mul,← Real.exp_mul, mul_comm y (2/5:ℝ)]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (majorize_powers p j) (mul_nonneg hB (Real.exp_pos _).le)).trans_eq (by ring)

private theorem norm_tsum_majorant {ι : Type*} {f : ι → ℂ} {g : ι → ℝ} (hg : Summable g)
    (h : ∀ i, ‖f i‖ ≤ g i) : ‖∑' i, f i‖ ≤ ∑' i, g i := by
  have hf := (hg.of_norm_bounded h).norm
  exact (norm_tsum_le_tsum_norm hf).trans (hf.tsum_le_tsum h hg)



theorem higherDegreeSum_uniform_box {a₀ a₁ r₀ r₁ : ℝ} (ha₀ : 0 < a₀) (hr₀ : 0 < r₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc a₀ a₁, ∀ r ∈ Icc r₀ r₁, ∀ y : ℝ,
      ‖higherDegreeSum a r y‖ ≤ C * Real.exp ((2/5)*y) := by
  obtain ⟨B,hB,hM⟩ := lineMass_uniform_box (a₁:=a₁) (r₁:=r₁) ha₀ hr₀ (by norm_num : 0 < (2/5:ℝ))
  let P := ∑' p, primeMajor p
  let D := ∑' j : ℕ, degreeRatio ^ j
  have hP : 0 ≤ P := tsum_nonneg fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hD : 0 ≤ D := tsum_nonneg fun j ↦ pow_nonneg (Real.rpow_nonneg (by norm_num) _) j
  refine ⟨B*P*D, by positivity, ?_⟩
  intro a ha r hr y
  let A := B * Real.exp ((2/5)*y)
  have hterm := higher_term_le (ha₀.trans_le ha.1) (hr₀.trans_le hr.1) hB (hM a ha r hr) y
  have hinner (j : ℕ) : ‖∑' p : Nat.Primes, logWeightedTerm a r y (p.val^(j+3))‖ ≤ A*P*degreeRatio^j := by
    refine (norm_tsum_majorant (primes_summable.mul_left (A*degreeRatio^j)) (fun p ↦ hterm p j)).trans_eq ?_
    rw [tsum_mul_left]; dsimp only [P]; ring
  refine (norm_tsum_majorant (degree_summable.mul_left (A*P)) hinner).trans_eq ?_
  rw [tsum_mul_left]; dsimp only [D,A]; ring

end Fujii
