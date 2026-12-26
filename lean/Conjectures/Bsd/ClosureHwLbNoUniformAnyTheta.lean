import Mathlib
import Conjectures.Bsd.ClosureHwCoverSpreadLowerFamily
import Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp
import Conjectures.Bsd.ClosureHwRetErrorSignCases
import Conjectures.Bsd.ClosureHwBadPairDecomposition

/- The LB coefficient term has no uniform ratio against
`cost + layoutError` for any `theta`: on the two-slot spread
family the LB term is of order `C p^{3/2}` while
`cost + layoutError = O(sqrt p)` for every `theta`, since the
error is bounded above.  Cover, by contrast, is absorbed when
`error >= e0`.  This does not refute Budgets itself. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwCoverSpreadLowerFamilyAux

namespace ClosureHwLbNoUniformAnyThetaAux

lemma log200_ge_two : (2 : ℝ) ≤ Real.log 200 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hsq]
  nlinarith only [h1, Real.exp_pos 1]

lemma exp_twentith_le : Real.exp (1 / 20 : ℝ) ≤ 14 / 5 := by
  have h1 : Real.exp (1 / 20 : ℝ) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp 1 ≤ 14 / 5 := by
    linarith only [Real.exp_one_lt_d9]
  linarith only [h1, h2]

lemma family_denom {S : Set Nat.Primes} {p : Nat.Primes}
    (hp : p ∈ S) (θ : Nat.Primes → ℝ) :
    (layout0 p).cost + layoutError (layout0 p) θ ≤
      90000000 * Real.sqrt (p.val : ℝ) := by
  obtain ⟨hlegal, -, -, hN, -, -, hcost_le, -, -, -, -⟩ :=
    family_bounds hp
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (p.val : ℝ) := by
    have h1 : (1 : ℝ) ≤ p.val := by
      exact_mod_cast p.property.pos
    calc (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
      _ ≤ Real.sqrt (p.val : ℝ) := Real.sqrt_le_sqrt h1
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  -- cover upper bound from the sharp sqrtp ratio
  obtain ⟨-, hcover_le, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwCoverCostSharpSqrtp (layout0 p) S hlegal
  have hconst_le : 2 * Real.exp (1 / 20) * Real.sqrt (p.val : ℝ) /
        (((layout0 p).d.N : ℝ) * Real.log 200) ≤
      3 * Real.sqrt (p.val : ℝ) := by
    rw [hN]
    norm_num only [Nat.cast_one, one_mul]
    rw [div_le_iff₀ (by linarith only [log200_ge_two] :
      (0 : ℝ) < Real.log 200)]
    have h1 := exp_twentith_le
    have h2 := log200_ge_two
    nlinarith only [h1, h2, hsqrt_pos,
      mul_nonneg (sub_nonneg.mpr h2) hsqrt_pos.le,
      mul_nonneg (sub_nonneg.mpr h1) hsqrt_pos.le]
  have hcover_upper : (layout0 p).cover ≤
      36000000 * Real.sqrt (p.val : ℝ) := by
    have hcost_nonneg : (0 : ℝ) ≤ (layout0 p).cost := by
      obtain ⟨-, -, -, -, -, -, -, hcost_pos, -, -, -⟩ :=
        family_bounds hp
      exact hcost_pos.le
    have hconst_nonneg : (0 : ℝ) ≤
        2 * Real.exp (1 / 20) * Real.sqrt (p.val : ℝ) /
          (((layout0 p).d.N : ℝ) * Real.log 200) := by
      rw [hN]
      norm_num only [Nat.cast_one, one_mul]
      positivity
    calc (layout0 p).cover
        ≤ (2 * Real.exp (1 / 20) * Real.sqrt (p.val : ℝ) /
            (((layout0 p).d.N : ℝ) * Real.log 200)) *
            (layout0 p).cost := hcover_le
      _ ≤ (3 * Real.sqrt (p.val : ℝ)) * 12000000 :=
          mul_le_mul hconst_le hcost_le hcost_nonneg
            (le_trans hconst_nonneg hconst_le)
      _ = 36000000 * Real.sqrt (p.val : ℝ) := by ring
  -- layoutError upper bound for arbitrary theta
  obtain ⟨-, -, -, -, -, -, -, -, -, herr_le, -⟩ :=
    Conjectures.Bsd.ClosureHwRetErrorSignCases (layout0 p) θ
  have hcover_nonneg : (0 : ℝ) ≤ (layout0 p).cover := by
    obtain ⟨-, -, -, -, -, hcover_ge, -, -, -, -, -⟩ :=
      family_bounds hp
    have h : (0 : ℝ) ≤ 20000 * Real.sqrt (p.val : ℝ) := by
      positivity
    linarith only [hcover_ge, h]
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt 4 :=
          Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have herr_upper : layoutError (layout0 p) θ ≤
      75600000 * Real.sqrt (p.val : ℝ) := by
    calc layoutError (layout0 p) θ
        ≤ (Real.sqrt 2 + 1 / 10) * (layout0 p).cover := herr_le
      _ ≤ (21 / 10) * (36000000 * Real.sqrt (p.val : ℝ)) := by
          refine mul_le_mul ?_ hcover_upper hcover_nonneg ?_
          · linarith only [hsqrt2_le]
          · have h : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
            linarith only [h]
      _ = 75600000 * Real.sqrt (p.val : ℝ) := by ring
  have hcost_le' : (layout0 p).cost ≤
      12000000 * Real.sqrt (p.val : ℝ) := by
    calc (layout0 p).cost ≤ 12000000 := hcost_le
      _ ≤ 12000000 * Real.sqrt (p.val : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hsqrt_ge_one
            (show (0 : ℝ) ≤ 12000000 by norm_num)
          have heq : (12000000 : ℝ) * 1 = 12000000 := by ring
          linarith only [h, heq]
  linarith only [hcost_le', herr_upper, hsqrt_pos]

lemma family_diag_lb {S : Set Nat.Primes} {p : Nat.Primes}
    (hp : p ∈ S) (C : ℝ) (hC : 0 < C) :
    1000000 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) ≤
      (2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
          (layout0 p).ret.gap) / 2) / Real.log 2) *
        (∑ j, Real.sqrt (((layout0 p).slot j).diag
          (layout0 p).d)) ^ 2 := by
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  -- coefficient lower bound, as in the spread family
  have hgap : (layout0 p).ret.gap = 2 * logp p := by
    simp [layout0, return0, Return.gap]
  have hexp_span : Real.exp ((logp (layout0 p).ret.p +
        (layout0 p).ret.gap) / 2) =
      (p.val : ℝ) * Real.sqrt (p.val : ℝ) := by
    have hret : (layout0 p).ret.p = p := rfl
    rw [hret, hgap,
      show (logp p + 2 * logp p) / 2 = logp p + logp p / 2 by ring,
      Real.exp_add]
    unfold logp
    rw [Real.exp_log hp_pos]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp_pos]
    congr 1
    ring
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith only [Real.log_two_lt_d9]
  have hcoeff_ge : 2 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
          (layout0 p).ret.gap) / 2) / Real.log 2 := by
    rw [hexp_span]
    have hdiv : 2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) ≤
        2 * C * ((p.val : ℝ) * Real.sqrt (p.val : ℝ)) /
          Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]
      nlinarith only [hC, hp_pos, hsqrt_pos, hlog2_le,
        mul_nonneg (mul_nonneg hC.le hp_pos.le) hsqrt_pos.le]
    nlinarith only [hdiv, hC]
  have hcoeff_nonneg : (0 : ℝ) ≤
      2 * C + 2 * C * Real.exp ((logp (layout0 p).ret.p +
          (layout0 p).ret.gap) / 2) / Real.log 2 :=
    le_trans (by positivity) hcoeff_ge
  -- diag sum lower bound from the (false,false) slot
  have hlog20_ge : (2 : ℝ) ≤ Real.log 20 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h1 : Real.exp 1 ≤ 14 / 5 := by
      linarith only [Real.exp_one_lt_d9]
    have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hsq]
    nlinarith only [h1, Real.exp_pos 1]
  have htax_ge : (2 : ℝ) ≤
      ((layout0 p).slot (false, false)).taxLog (layout0 p).d := by
    have h := ClosureHwBadPairDecompositionAux.tax_ge_log
      ((layout0 p).slot (false, false)) (layout0 p).d
    have hℓ : ((layout0 p).slot (false, false)).ℓ = 1 / 10 := rfl
    rw [hℓ] at h
    have harg : (2 : ℝ) / (1 / 10) = 20 := by norm_num
    rw [harg] at h
    linarith only [h, hlog20_ge]
  have hdiag_ge : (800000 : ℝ) ≤
      ((layout0 p).slot (false, false)).diag (layout0 p).d := by
    rw [ClosureHwBadPairDecompositionAux.diag_exact]
    have hℓ : ((layout0 p).slot (false, false)).ℓ = 1 / 10 := rfl
    have hb : ((layout0 p).slot (false, false)).b = 2000 := rfl
    have hm : ((layout0 p).slot (false, false)).m = 1 := rfl
    rw [hℓ, hb, hm]
    nlinarith only [htax_ge]
  have hsqrt_diag_ge : (800 : ℝ) ≤
      Real.sqrt (((layout0 p).slot (false, false)).diag
        (layout0 p).d) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith only [hdiag_ge]
  have hsum_ge : (800 : ℝ) ≤
      ∑ j, Real.sqrt (((layout0 p).slot j).diag (layout0 p).d) := by
    refine le_trans hsqrt_diag_ge ?_
    refine Finset.single_le_sum (fun j _ =>
      Real.sqrt_nonneg _) (Finset.mem_univ (false, false))
  have hsq_ge : (640000 : ℝ) ≤
      (∑ j, Real.sqrt (((layout0 p).slot j).diag
        (layout0 p).d)) ^ 2 := by
    nlinarith only [hsum_ge]
  have hprod := mul_le_mul hcoeff_ge hsq_ge (by norm_num)
    hcoeff_nonneg
  have hmono : (0 : ℝ) ≤ C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) :=
    mul_nonneg (mul_nonneg hC.le hp_pos.le) hsqrt_pos.le
  nlinarith only [hprod, hmono]

lemma no_uniform {S : Set Nat.Primes}
    (hunb : ∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val)
    (θ : Nat.Primes → ℝ) (C : ℝ) (hC : 0 < C)
    (hB : ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E]
      [DecidableEq I] (L : Layout I E), L.Legal S →
      (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log 2) *
        ((Finset.univ : Finset (I × Bool)).card : ℝ) *
        ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) /
          (32 * Real.log 20)) * layoutBlemish L ≤
        B * (L.cost + layoutError L θ)) : False := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨M, hM⟩ := exists_nat_gt (90 * |B| / C)
  obtain ⟨p, hpS, hpM⟩ := hunb M
  have hle := hB (layout0 p) (legal0 hpS)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hcoeff⟩ := family_bounds hpS
  have hcoeff' := hcoeff C hC
  have hdenom := family_denom hpS θ
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  have hp_gt : 90 * |B| / C < (p.val : ℝ) := by
    refine lt_trans hM ?_
    exact_mod_cast hpM
  have hgt : B * ((layout0 p).cost + layoutError (layout0 p) θ) <
      1000000 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) := by
    have hdenom_nonneg : (0 : ℝ) ≤
        (layout0 p).cost + layoutError (layout0 p) θ := by
      obtain ⟨-, -, -, -, -, -, -, hcost_pos, -, -, -⟩ :=
        family_bounds hpS
      obtain ⟨-, -, -, -, -, -, -, -, herr_nonneg, -, -⟩ :=
        Conjectures.Bsd.ClosureHwRetErrorSignCases (layout0 p) θ
      linarith only [hcost_pos, herr_nonneg]
    have hBdenom : B * ((layout0 p).cost +
          layoutError (layout0 p) θ) ≤
        |B| * (90000000 * Real.sqrt (p.val : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        hdenom_nonneg)
        (mul_le_mul_of_nonneg_left hdenom (abs_nonneg B))
    have h1 : 90 * |B| < C * (p.val : ℝ) := by
      have h := mul_lt_mul_of_pos_left hp_gt hC
      have heq : C * (90 * |B| / C) = 90 * |B| := by field_simp
      linarith only [h, heq]
    nlinarith only [hBdenom, h1, hsqrt_pos,
      mul_nonneg (sub_nonneg.mpr h1.le) hsqrt_pos.le]
  linarith only [hle, hcoeff', hgt]

lemma no_uniform_diag {S : Set Nat.Primes}
    (hunb : ∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val)
    (θ : Nat.Primes → ℝ) (C : ℝ) (hC : 0 < C)
    (hB : ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E]
      [DecidableEq I] (L : Layout I E), L.Legal S →
      (2 * C + 2 * C * Real.exp ((logp L.ret.p + L.ret.gap) / 2) /
          Real.log 2) *
        (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤
        B * (L.cost + layoutError L θ)) : False := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨M, hM⟩ := exists_nat_gt (90 * |B| / C)
  obtain ⟨p, hpS, hpM⟩ := hunb M
  have hle := hB (layout0 p) (legal0 hpS)
  have hlb := family_diag_lb hpS C hC
  have hdenom := family_denom hpS θ
  have hp_pos : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (p.val : ℝ) :=
    Real.sqrt_pos.mpr hp_pos
  have hp_gt : 90 * |B| / C < (p.val : ℝ) := by
    refine lt_trans hM ?_
    exact_mod_cast hpM
  have hgt : B * ((layout0 p).cost + layoutError (layout0 p) θ) <
      1000000 * C * (p.val : ℝ) * Real.sqrt (p.val : ℝ) := by
    have hdenom_nonneg : (0 : ℝ) ≤
        (layout0 p).cost + layoutError (layout0 p) θ := by
      obtain ⟨-, -, -, -, -, -, -, hcost_pos, -, -, -⟩ :=
        family_bounds hpS
      obtain ⟨-, -, -, -, -, -, -, -, herr_nonneg, -, -⟩ :=
        Conjectures.Bsd.ClosureHwRetErrorSignCases (layout0 p) θ
      linarith only [hcost_pos, herr_nonneg]
    have hBdenom : B * ((layout0 p).cost +
          layoutError (layout0 p) θ) ≤
        |B| * (90000000 * Real.sqrt (p.val : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right (le_abs_self B)
        hdenom_nonneg)
        (mul_le_mul_of_nonneg_left hdenom (abs_nonneg B))
    have h1 : 90 * |B| < C * (p.val : ℝ) := by
      have h := mul_lt_mul_of_pos_left hp_gt hC
      have heq : C * (90 * |B| / C) = 90 * |B| := by field_simp
      linarith only [h, heq]
    nlinarith only [hBdenom, h1, hsqrt_pos,
      mul_nonneg (sub_nonneg.mpr h1.le) hsqrt_pos.le]
  linarith only [hle, hlb, hgt]

end ClosureHwLbNoUniformAnyThetaAux

open ClosureHwLbNoUniformAnyThetaAux in
theorem Conjectures.Bsd.ClosureHwLbNoUniformAnyTheta : (∀ (S : Set Nat.Primes), (∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ∀ (θ : Nat.Primes → ℝ) (C : ℝ), 0 < C → ¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * ((Finset.univ : Finset (I × Bool)).card : ℝ) * ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ (S : Set Nat.Primes), (∀ M : ℕ, ∃ p : Nat.Primes, p ∈ S ∧ M < p.val) → ∀ (θ : Nat.Primes → ℝ) (C : ℝ), 0 < C → ¬ ∃ B : ℝ, ∀ {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → (2 * C + 2 * C * Real.exp ((Conjectures.Bsd.SeedTests.Window.logp L.ret.p + L.ret.gap) / 2) / Real.log 2) * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ B * (L.cost + Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ)) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (θ : Nat.Primes → ℝ) (e0 : ℝ), 0 < e0 → e0 ≤ L.ret.error L.d θ → L.cover ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutError L θ / e0) := by
  refine ⟨fun S hunb θ C hC hB => no_uniform hunb θ C hC hB,
    fun S hunb θ C hC hB => no_uniform_diag hunb θ C hC hB, ?_⟩
  intro I E _ _ L θ e0 he0 herr
  obtain ⟨-, -, -, -, -, -, -, hlay_eq, -, -, -⟩ :=
    Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    obtain ⟨-, -, -, -, -, -, -, -, herr_nonneg, herr_le, -⟩ :=
      Conjectures.Bsd.ClosureHwRetErrorSignCases L θ
    by_contra hneg
    have hlt : L.cover < 0 := lt_of_not_ge hneg
    have herr_pos : (0 : ℝ) < L.ret.error L.d θ :=
      lt_of_lt_of_le he0 herr
    rw [hlay_eq] at herr_nonneg
    have hprod : L.ret.error L.d θ * L.cover < 0 :=
      mul_neg_of_pos_of_neg herr_pos hlt
    linarith only [herr_nonneg, hprod]
  rw [le_div_iff₀ he0, hlay_eq]
  have h := mul_le_mul_of_nonneg_right herr hcover_nonneg
  have heq : L.cover * e0 = e0 * L.cover := by ring
  linarith only [h, heq]
