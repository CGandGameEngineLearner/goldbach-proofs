import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassGBLinnikMajorAnalyticCompletedZeros
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Conjectures.CenterManuscripts.FujiiOriginalFailure.BetaZeroMassIdentity

/-
Adapted from GFRIEND-Eunha-Yuju/fujii-conjectures-lean
https://github.com/GFRIEND-Eunha-Yuju/fujii-conjectures-lean
Revision 8bbc4a8a765f08fa74e2c6d929ef8b6f70507e15
Ziyu Neroli, On the Fujii conjectures, formalization hosted by Taoyu Zhu.
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Modified for the Goldbach statement and the verified FujiiOriginalFailure library.
Includes adaptations of JiangZhexin, linnik-69-slab, Goldbach Proofs
d55dbbb417bb4e5f3a36f8401180c1a0057e90f9.
Hadamard library copyright 2026 Nicholas Bulka. All rights reserved.
Sources: BetaZeroMassGBLinnikMajorAnalyticMellinStrip, BetaZeroMassGBLinnikMajorAnalyticDirichletStrip, BetaZeroMassGBLinnikMajorAnalyticGammaGrowth, BetaZeroMassGBLinnikMajorAnalyticCompletionGrowth, BetaZeroMassGBLinnikMajorAnalyticCompletionOrder, BetaZeroMassGBLinnikMajorAnalyticHadamardInputs
-/

section
open MeasureTheory Set Complex
namespace GBLinnikMajorAnalyticMellinStrip

theorem mellin_strip (f : ℝ → ℂ) (a b : ℝ)
    (hA : MellinConvergent f (a:ℂ)) (hB : MellinConvergent f (b:ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellin f s‖ ≤ C := by
  let kernel (u : ℂ) (x : ℝ) := (x:ℂ)^(u-1) • f x
  let g (x : ℝ) := ‖kernel (a:ℂ) x‖ + ‖kernel (b:ℂ) x‖
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hg : Integrable g μ := (Integrable.norm hA).add (Integrable.norm hB)
  refine ⟨∫ x, g x ∂μ, integral_nonneg (fun _ => by unfold g; positivity), ?_⟩
  intro s ha hb
  unfold mellin
  apply norm_integral_le_of_norm_le hg
  have hx₀ : ∀ᵐ x ∂μ, x ∈ Ioi 0 := ae_restrict_mem measurableSet_Ioi
  filter_upwards [hx₀] with x hx
  have hx' : 0 < x := hx
  unfold g kernel
  simp only [norm_smul, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re, ofReal_re]
  by_cases h : 1 ≤ x
  · have hh := Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re-1 ≤ b-1)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hh := Real.rpow_le_rpow_of_exponent_ge hx' (le_of_not_ge h)
      (by linarith : a-1 ≤ s.re-1)
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))

theorem strong_fe_strip {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖P.Λ s‖ ≤ C := by
  rw [hP.Λ_eq]
  exact mellin_strip P.f a b (hP.hasMellin (a:ℂ)).1 (hP.hasMellin (b:ℂ)).1

theorem even_strip (u : UnitAddCircle) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖HurwitzZeta.completedHurwitzZetaEven₀ u s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair u
  have hP := P.isStrongFEPair_toStrongFEPair
  obtain ⟨C,hC,hB⟩ := mellin_strip P.toStrongFEPair.f (a/2) (b/2)
    (hP.hasMellin ((a/2:ℝ):ℂ)).1 (hP.hasMellin ((b/2:ℝ):ℂ)).1
  refine ⟨C/2,by positivity,?_⟩
  intro s ha hb
  have hRe : (s/2).re = s.re/2 := by
    change (s/((2:ℝ):ℂ)).re = _
    exact div_ofReal_re _ 2
  unfold HurwitzZeta.completedHurwitzZetaEven₀ WeakFEPair.Λ₀
  rw [norm_div, norm_ofNat]
  exact div_le_div_of_nonneg_right (hB (s/2) (by rw [hRe]; linarith)
    (by rw [hRe]; linarith)) (by norm_num)

theorem odd_strip (u : UnitAddCircle) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖HurwitzZeta.completedHurwitzZetaOdd u s‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := strong_fe_strip (HurwitzZeta.isStrong_hurwitzOddFEPair u)
    ((a+1)/2) ((b+1)/2)
  refine ⟨C/2,by positivity,?_⟩
  intro s ha hb
  have hRe : ((s+1)/2).re = (s.re+1)/2 := by
    change ((s+1)/((2:ℝ):ℂ)).re = _
    rw [div_ofReal_re, add_re,one_re]
  unfold HurwitzZeta.completedHurwitzZetaOdd
  rw [norm_div,norm_ofNat]
  exact div_le_div_of_nonneg_right (hB ((s+1)/2) (by rw [hRe]; linarith)
    (by rw [hRe]; linarith)) (by norm_num)

end GBLinnikMajorAnalyticMellinStrip

end

section
open Complex DirichletCharacter HurwitzZeta Finset
namespace GBLinnikMajorAnalyticDirichletStrip
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticMellinStrip

theorem completion_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖completion χ s‖ ≤ C := by
  classical
  choose E hE hEbound using fun j : ZMod q => even_strip (ZMod.toAddCircle j) a b
  choose O hO hObound using fun j : ZMod q => odd_strip (ZMod.toAddCircle j) a b
  let K₁ := ∑ j : ZMod q, ‖χ j‖ * E j
  let K₂ := ∑ j : ZMod q, ‖χ j‖ * O j
  have hK₁ : 0 ≤ K₁ := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hE j)
  have hK₂ : 0 ≤ K₂ := sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hO j)
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqpos : 0 < (q:ℝ) := by linarith
  have hq₁ : q ≠ 1 := fun he => hχ (DirichletCharacter.level_one' χ he)
  refine ⟨(q:ℝ)^(b/2) * ((q:ℝ)^(-a)*K₁ + (q:ℝ)^(-a)*K₂), by positivity, ?_⟩
  intro s ha hb
  have hE' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s‖ ≤ K₁ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hEbound j s ha hb) (norm_nonneg _)
  have hO' : ‖∑ j : ZMod q, χ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s‖ ≤ K₂ := by
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro j _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hObound j s ha hb) (norm_nonneg _)
  have hQ₁ : ‖(q:ℂ)^(s/2)‖ ≤ (q:ℝ)^(b/2) := by
    rw [← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hqpos]
    apply Real.rpow_le_rpow_of_exponent_le hq
    change (s/((2:ℝ):ℂ)).re ≤ _
    rw [div_ofReal_re]
    linarith
  have hQ₂ : ‖(q:ℂ)^(-s)‖ ≤ (q:ℝ)^(-a) := by
    rw [← Complex.ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hqpos,neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hC : ‖χ.completedLFunction s‖ ≤ (q:ℝ)^(-a)*K₁+(q:ℝ)^(-a)*K₂ := by
    unfold DirichletCharacter.completedLFunction
    simp only [ZMod.completedLFunction_eq,χ.map_zero' hq₁,χ.sum_eq_zero_of_ne_one hχ,
      mul_zero,mul_zero,zero_div,zero_div,sub_zero,sub_zero]
    unfold ZMod.completedLFunction₀
    apply (norm_add_le _ _).trans
    apply add_le_add
    · rw [norm_mul]
      exact mul_le_mul hQ₂ hE' (norm_nonneg _) (by positivity)
    · rw [norm_mul]
      exact mul_le_mul hQ₂ hO' (norm_nonneg _) (by positivity)
  unfold completion
  rw [norm_mul]
  exact mul_le_mul hQ₁ hC (norm_nonneg _) (by positivity)

end GBLinnikMajorAnalyticDirichletStrip

end

section
open MeasureTheory Set Complex
namespace GBLinnikMajorAnalyticGammaGrowth

theorem gamma_upper_int (n : ℕ) (s : ℂ) (hs : 1 ≤ s.re) (hN : s.re ≤ (n:ℝ)+1) :
    ‖Complex.Gamma s‖ ≤ 1 + (n.factorial:ℝ) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (x : ℝ) := Real.exp (-x) * x ^ (s.re-1)
  let A (x : ℝ) := Real.exp (-x) * x ^ ((1:ℝ)-1)
  let B (x : ℝ) := Real.exp (-x) * x ^ (((n:ℝ)+1)-1)
  have hA : Integrable A μ := Real.GammaIntegral_convergent zero_lt_one
  have hB : Integrable B μ := Real.GammaIntegral_convergent (by positivity)
  have hBg : Integrable (fun x => A x + B x) μ := hA.add hB
  have hf : ∀ᵐ x ∂μ, x ∈ Ioi (0:ℝ) := ae_restrict_mem measurableSet_Ioi
  have hG : ‖Complex.Gamma s‖ ≤ ∫ x, (A x+B x) ∂μ := by
    rw [Complex.Gamma_eq_integral (by linarith : 0 < s.re)]
    unfold Complex.GammaIntegral
    apply norm_integral_le_of_norm_le hBg
    filter_upwards [hf] with x hx
    have hx' : 0 < x := hx
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      norm_cpow_eq_rpow_re_of_pos hx',sub_re,one_re]
    by_cases h : 1 ≤ x
    · have hh := Real.rpow_le_rpow_of_exponent_le h (by linarith : s.re-1 ≤ ((n:ℝ)+1)-1)
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        (le_add_of_nonneg_left (by unfold A; positivity))
    · have hh := Real.rpow_le_rpow_of_exponent_ge hx' (le_of_not_ge h)
        (by linarith : (1:ℝ)-1 ≤ s.re-1)
      exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (by unfold B; positivity))
  refine hG.trans_eq ?_
  rw [integral_add hA hB]
  have ha : (∫ x, A x ∂μ) = Real.Gamma 1 := (Real.Gamma_eq_integral zero_lt_one).symm
  have hb : (∫ x, B x ∂μ) = Real.Gamma ((n:ℝ)+1) := (Real.Gamma_eq_integral (by positivity)).symm
  rw [ha,hb,Real.Gamma_one,Real.Gamma_nat_eq_factorial]

theorem gamma_upper_shape (s : ℂ) (hs : 1 ≤ s.re) {R : ℝ} (hR : s.re ≤ R+1)
    (hR₀ : 1 ≤ R) :
    ‖Complex.Gamma s‖ ≤ 2 * Real.exp ((R+1)*Real.log (R+1)) := by
  let n := ⌈R⌉₊
  have hnR : R ≤ (n:ℝ) := Nat.le_ceil R
  have hnR' : (n:ℝ) ≤ R+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ R)).le
  have hn : 1 ≤ (n:ℝ) := hR₀.trans hnR
  have hnPos : 0 < (n:ℝ) := by linarith
  have hn' : (((n.factorial : ℕ) : ℝ)) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have hp : (n:ℝ)^n ≤ Real.exp ((R+1)*Real.log (R+1)) := by
    rw [← Real.rpow_natCast, mul_comm (R+1) (Real.log (R+1)), ← Real.rpow_def_of_pos (by positivity : 0 < R+1)]
    exact (Real.rpow_le_rpow (by positivity) hnR' (Nat.cast_nonneg _)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hnR')
  have hE : 1 ≤ Real.exp ((R+1)*Real.log (R+1)) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  have h := gamma_upper_int n s hs (by linarith)
  linarith only [h,hn'.trans hp,hE]

end GBLinnikMajorAnalyticGammaGrowth

end

section
open Complex DirichletCharacter
namespace GBLinnikMajorAnalyticCompletionGrowth
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticGammaGrowth GBLinnikMajorAnalyticDirichletStrip

theorem char_norm_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖χ (n : ZMod q)‖ ≤ 1 := by
  by_cases hn : IsUnit (n : ZMod q)
  · rw [← hn.unit_spec]
    exact le_of_eq (Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity hn.unit))
  · simp [MulChar.map_nonunit χ hn]

theorem right_LFunction_uniform {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : ℂ, 2 ≤ s.re → ‖χ.LFunction s‖ ≤ B := by
  let W (n : ℕ) := 1/((n:ℝ)^2)
  have hsumm : Summable W := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)
  refine ⟨∑' n, W n, tsum_nonneg (fun _ => by unfold W; positivity),?_⟩
  intro s hs
  rw [χ.LFunction_eq_LSeries (by linarith : 1 < s.re)]
  unfold LSeries
  have hM (n : ℕ) : ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) s n‖ ≤ W n := by
    by_cases h : n = 0
    · subst n
      simp [W]
    · rw [LSeries.term_of_ne_zero h, norm_div, ← Complex.ofReal_natCast,
        norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h)]
      have hn : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hC := Real.rpow_le_rpow_of_exponent_le hn hs
      rw [Real.rpow_two] at hC
      exact (div_le_div_of_nonneg_right (char_norm_le_one χ n) (by positivity)).trans
        (one_div_le_one_div_of_le (by positivity) hC)
  have hN := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hM hsumm
  exact (norm_tsum_le_tsum_norm hN).trans (hN.tsum_le_tsum hM hsumm)

theorem gammaFactor_right {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 2 ≤ s.re) :
    ‖χ.gammaFactor s‖ ≤ 2*Real.exp ((‖s‖+1)*Real.log (‖s‖+1)) := by
  have hn : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have hpi : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  have hΓ (z : ℂ) (hz₀ : 1 ≤ (z/2).re) (hz₁ : (z/2).re ≤ ‖s‖+1) :
      ‖Complex.Gammaℝ z‖ ≤ 2*Real.exp ((‖s‖+1)*Real.log (‖s‖+1)) := by
    rw [Gammaℝ_def,norm_mul]
    have ha : ‖(Real.pi:ℂ)^(-z/2)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos,← Real.rpow_zero Real.pi]
      apply Real.rpow_le_rpow_of_exponent_le hpi
      have he (w : ℂ) : (w/2).re = w.re/2 := Complex.div_ofReal_re w 2
      rw [he,neg_re]
      rw [he] at hz₀
      linarith
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
      (gamma_upper_shape _ hz₀ hz₁ hn)
  rcases χ.even_or_odd with he | ho
  · rw [he.gammaFactor_def]
    apply hΓ
    · change 1 ≤ (s/((2:ℝ):ℂ)).re
      rw [div_ofReal_re]
      linarith
    · change (s/((2:ℝ):ℂ)).re ≤ _
      rw [div_ofReal_re]
      linarith [Complex.re_le_norm s]
  · rw [ho.gammaFactor_def]
    apply hΓ
    · change 1 ≤ ((s+1)/((2:ℝ):ℂ)).re
      rw [div_ofReal_re,add_re,one_re]
      linarith
    · change ((s+1)/((2:ℝ):ℂ)).re ≤ _
      rw [div_ofReal_re,add_re,one_re]
      linarith [Complex.re_le_norm s]

theorem completion_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ s.re →
      ‖completion χ s‖ ≤ C *
        Real.exp ((‖s‖+1) * (Real.log (‖s‖+1)+Real.log q)) := by
  obtain ⟨B,hB,hb⟩ := right_LFunction_uniform χ
  refine ⟨2*B,by positivity,?_⟩
  intro s hs
  have hz : s ≠ 0 := by rintro rfl; norm_num at hs
  have hg := gamma_nonzero χ (show 0 < s.re by linarith)
  have hc := (div_eq_iff hg).mp ((χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hz)).symm)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ : ‖(q:ℂ)^(s/2)‖ ≤ Real.exp ((‖s‖+1)*Real.log q) := by
    rw [← Complex.ofReal_natCast,norm_cpow_eq_rpow_re_of_pos (by linarith : (0:ℝ)<q),
      mul_comm (‖s‖+1), ← Real.rpow_def_of_pos (by linarith : (0:ℝ)<q)]
    apply Real.rpow_le_rpow_of_exponent_le hq
    change (s/((2:ℝ):ℂ)).re ≤ _
    rw [div_ofReal_re]
    linarith [Complex.re_le_norm s]
  unfold completion
  rw [hc,norm_mul,norm_mul]
  have h := mul_le_mul hQ
    (mul_le_mul (hb s hs) (gammaFactor_right χ hs) (norm_nonneg _) hB)
    (by positivity) (Real.exp_pos _).le
  refine h.trans_eq ?_
  rw [mul_add,Real.exp_add]
  ring

end GBLinnikMajorAnalyticCompletionGrowth

end

section
open Complex DirichletCharacter
namespace GBLinnikMajorAnalyticCompletionOrder
open GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionGrowth GBLinnikMajorAnalyticDirichletStrip

theorem shape_mono {q X Y : ℝ} (hq : 1 ≤ q) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    Real.exp (X*(Real.log X+Real.log q)) ≤ Real.exp (Y*(Real.log Y+Real.log q)) := by
  apply Real.exp_le_exp.mpr
  exact mul_le_mul hXY
    (add_le_add_left (Real.log_le_log (by linarith) hXY) _)
    (add_nonneg (Real.log_nonneg hX) (Real.log_nonneg hq)) (by linarith)

theorem completion_global {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      ‖completion χ s‖ ≤ C *
        Real.exp ((‖s‖+2) * (Real.log (‖s‖+2)+Real.log q)) := by
  obtain ⟨C₀,hC₀,hR⟩ := completion_right χ
  obtain ⟨C₁,hC₁,hS⟩ := completion_strip χ hχ (-1) 2
  obtain ⟨C₂,hC₂,hL⟩ := completion_right χ⁻¹
  let C := C₀+C₁+‖χ.rootNumber‖*C₂
  have hroot : 0 ≤ ‖χ.rootNumber‖*C₂ := mul_nonneg (norm_nonneg _) hC₂
  have hC : 0 ≤ C := by dsimp [C]; linarith only [hC₀,hC₁,hroot]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine ⟨C,hC,?_⟩
  intro s
  let X := ‖s‖+2
  let E := Real.exp (X*(Real.log X+Real.log q))
  have hX : 1 ≤ X := by unfold X; linarith [norm_nonneg s]
  have hE : 1 ≤ E := Real.one_le_exp_iff.mpr
    (mul_nonneg (by linarith) (add_nonneg (Real.log_nonneg hX) (Real.log_nonneg hq)))
  change ‖completion χ s‖ ≤ C*E
  by_cases hsr : 2 ≤ s.re
  · have hh : Real.exp ((‖s‖+1)*(Real.log (‖s‖+1)+Real.log q)) ≤ E := by
      apply shape_mono hq (by linarith [norm_nonneg s])
      unfold X
      linarith
    exact (hR s hsr).trans (mul_le_mul (by dsimp [C]; linarith only [hC₁,hroot]) hh
      (Real.exp_pos _).le hC)
  · by_cases hsl : -1 ≤ s.re
    · exact (hS s hsl (le_of_not_ge hsr)).trans (by
        calc
          C₁ ≤ C := by dsimp [C]; linarith only [hC₀,hroot]
          _ ≤ C*E := le_mul_of_one_le_right hC hE)
    · have hsr' : 2 ≤ (1-s).re := by
        rw [sub_re,one_re]
        linarith [lt_of_not_ge hsl]
      have he := Fujii.completion_fe χ hp (1-s)
      rw [sub_sub_cancel] at he
      rw [he,norm_mul]
      have hN : ‖1-s‖+1 ≤ X := by
        have hh := norm_sub_le (1:ℂ) s
        rw [norm_one] at hh
        unfold X
        linarith
      have hh : Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q)) ≤ E :=
        shape_mono hq (by linarith [norm_nonneg ((1:ℂ)-s)]) hN
      calc
        _ ≤ ‖χ.rootNumber‖ * (C₂*Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q))) :=
          mul_le_mul_of_nonneg_left (hL (1-s) hsr') (norm_nonneg _)
        _ = (‖χ.rootNumber‖*C₂) * Real.exp ((‖1-s‖+1)*(Real.log (‖1-s‖+1)+Real.log q)) := by ring
        _ ≤ _ := mul_le_mul (by unfold C; linarith) hh (Real.exp_pos _).le hC

theorem order_bound_shift {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {p : ℝ} (hp₀ : 1 < p) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ s : ℂ,
      ‖completion χ s‖ ≤ C * Real.exp (A*(‖s‖+2)^p) := by
  obtain ⟨C,hC,hB⟩ := completion_global χ hχ hp
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let A := 1/(p-1)+Real.log q
  have hA : 0 ≤ A := by
    unfold A
    exact add_nonneg (one_div_nonneg.mpr (by linarith)) (Real.log_nonneg hq)
  refine ⟨C,A,hC,hA,?_⟩
  intro s
  let X := ‖s‖+2
  have hX : 1 ≤ X := by unfold X; linarith [norm_nonneg s]
  apply (hB s).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  change X*(Real.log X+Real.log q) ≤ A*X^p
  have h₀ := Real.log_le_rpow_div (by linarith : 0 ≤ X) (show 0 < p-1 by linarith)
  have h₁ : 1 ≤ X^(p-1) := by
    calc
      1 = X^(0:ℝ) := (Real.rpow_zero X).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hl := mul_le_mul_of_nonneg_left h₁ (Real.log_nonneg hq)
  have he : X^p = X * X^(p-1) := by
    calc
      _ = X^((1:ℝ)+(p-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by linarith : 0 < X), Real.rpow_one]
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₀ hl) (show 0 ≤ X by linarith)
  simp only [mul_one] at hh
  refine hh.trans_eq ?_
  unfold A
  ring

theorem order_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {p : ℝ} (hp₀ : 1 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖completion χ s‖ ≤ Real.exp (A*‖s‖^p) := by
  obtain ⟨C,B,hC,hB,h⟩ := order_bound_shift χ hχ hp hp₀
  refine ⟨C+B*3^p,by positivity,?_⟩
  intro s hs
  have hS : ‖s‖+2 ≤ 3*‖s‖ := by linarith
  have hP : (‖s‖+2)^p ≤ (3:ℝ)^p*‖s‖^p := by
    rw [← Real.mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (norm_nonneg s)]
    exact Real.rpow_le_rpow (by positivity) hS (by linarith)
  have hS₁ : 1 ≤ ‖s‖^p := by
    calc
      _ = ‖s‖^(0:ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hs (by linarith)
  have hC₁ : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  apply (h s).trans
  refine (mul_le_mul hC₁ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hP hB))
    (Real.exp_pos _).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := mul_le_mul_of_nonneg_left hS₁ hC
  rw [mul_one] at hh
  linarith only [hh]

end GBLinnikMajorAnalyticCompletionOrder

end

section
open Complex Filter Set
open scoped Topology
namespace GBLinnikMajorAnalyticHadamardInputs
open GBLinnikMajorAnalyticCompletedZeros GBLinnikMajorAnalyticCompletedZeros.Primitive
  GBLinnikMajorAnalyticCompletionOrder

theorem order_eventual {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hp : χ.IsPrimitive) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ z : ℂ, ‖z‖ = r →
      ‖completion χ z‖ < Real.exp (r^(1+ε)) := by
  obtain ⟨C,hC,h⟩ := order_bound χ hχ hp (show 1 < 1+ε/2 by linarith)
  have ht : Tendsto (fun r : ℝ => r^(ε/2)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ), ht.eventually_gt_atTop C] with r hr hR
  intro z hz
  rw [← hz] at hr
  have hh := h z hr
  rw [hz] at hh
  have hrpos : 0 < r := by rw [← hz]; linarith
  refine hh.trans_lt (Real.exp_lt_exp.mpr ?_)
  have he : r^(1+ε) = r^(1+ε/2) * r^(ε/2) := by
    rw [← Real.rpow_add hrpos]
    congr 1
    ring
  rw [he,mul_comm (r^(1+ε/2))]
  exact mul_lt_mul_of_pos_right hR (Real.rpow_pos_of_pos hrpos _)

end GBLinnikMajorAnalyticHadamardInputs

end
