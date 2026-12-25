import Mathlib
import Conjectures.Bsd.ClosureHwBadPairDecomposition
import Conjectures.Bsd.ClosureHwBlemishExactCostCover

open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir
open ClosureHwBadPairDecompositionAux Real Finset

private lemma strip_est (q : Strip) (d : Recipe) :
    q.taxLog d = log (2/q.ℓ) + log ((d.N:ℝ)/d.η) ∧ 0 ≤ log ((d.N:ℝ)/d.η) ∧
    32*(q.m*q.b)^2*q.ℓ*log (2/q.ℓ) ≤ blemish q ∧
    q.diag d ≤ (log 20 + log ((d.N:ℝ)/d.η))/(32*log 20)*blemish q := by
  have p := q.pos
  have u := d.jitter
  have v : d.η ≤ (d.N:ℝ) := by linarith only [d.small,d.casts]
  have pn := u.trans_le v
  have t : q.taxLog d = log (2/q.ℓ) + log ((d.N:ℝ)/d.η) := by
    rw [←Real.log_mul (by positivity) (by positivity)]
    unfold Strip.taxLog
    congr 1
    ring
  have g := Real.log_nonneg ((one_le_div u).mpr v)
  have l : log 20 ≤ log (2/q.ℓ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ p).mpr (by linarith only [q.short]))
  have pl := log20_pos.trans_le l
  have b : 32*(q.m*q.b)^2*q.ℓ*log (2/q.ℓ) ≤ blemish q := by
    rw [(Conjectures.Bsd.ClosureHwBlemishExactCostCover.1 q d).1]
    apply mul_le_mul_of_nonneg_right _ pl.le
    linarith only [mul_le_mul_of_nonneg_left
      (one_sub_exp_ge p (by linarith only [q.short])) (sq_nonneg (q.m*q.b))]
  refine ⟨t,g,b,?_⟩
  rw [diag_exact,t,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num) log20_pos)]
  linarith only [mul_le_mul_of_nonneg_left b (add_nonneg log20_pos.le g),
    mul_le_mul_of_nonneg_left (blemish_lower q d) g,
    mul_le_mul_of_nonneg_left b log20_pos.le]

theorem Conjectures.Bsd.ClosureHwDiagBlemishTaxFactor : ((∀ (q : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe), q.taxLog d = Real.log (2 / q.ℓ) + Real.log ((d.N : ℝ) / d.η) ∧ 0 ≤ Real.log ((d.N : ℝ) / d.η) ∧ 32 * (q.m * q.b) ^ 2 * q.ℓ * Real.log (2 / q.ℓ) ≤ Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q ∧ q.diag d ≤ ((Real.log 20 + Real.log ((d.N : ℝ) / d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.blemish q) ∧ (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), (∑ j, (L.slot j).diag L.d) ≤ ((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ ((Finset.univ : Finset (I × Bool)).card : ℝ) * (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L) ∧ ∀ K : ℝ, 0 ≤ K → K * (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ K * (((Finset.univ : Finset (I × Bool)).card : ℝ) * (((Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η)) / (32 * Real.log 20)) * Conjectures.Bsd.UpperAirBudgetV1.LedgerAir.layoutBlemish L)))) := by
  refine ⟨strip_est,?_⟩
  intro I E _ _ L
  let c := (log 20 + log ((L.d.N:ℝ)/L.d.η))/(32*log 20)
  have est : (∑ j, (L.slot j).diag L.d) ≤ c*layoutBlemish L := by
    unfold layoutBlemish
    rw [mul_sum]
    exact sum_le_sum fun j _ => (strip_est _ _).2.2.2
  suffices h : (∑ j, √((L.slot j).diag L.d))^2 ≤
      ((univ : Finset (I × Bool)).card : ℝ)*(c*layoutBlemish L) from
    ⟨est,h,fun _ hk => mul_le_mul_of_nonneg_left h hk⟩
  have a := sum_mul_sq_le_sq_mul_sq (univ : Finset (I × Bool)) (fun _ => (1:ℝ))
    (fun j => √((L.slot j).diag L.d))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (diag_nonneg _ _)] at a
  exact a.trans (mul_le_mul_of_nonneg_left est (by positivity))
