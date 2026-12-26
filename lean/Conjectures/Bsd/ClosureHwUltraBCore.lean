import Mathlib
import Conjectures.Bsd.ClosureHwDeltaBalanceReward
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- The balanced core with only ultra-small slots left.
With A = 2 logp (cost / N), K = log 20 + log (N / eta),
B the b m sum over slots with ell < 1 / 10 and B_t the
same sum over slots with ell < t, the shell
t <= ell < 1 / 10 contributes at most sqrt (2 cover) / t,
so B <= B_t + sqrt (2 cover) / t.  Substituting this
into the balanced core 20 A + 2 B sqrt (A K) + B ^ 2 / 5
bounds the diag square sum, and under KernelFacts the
reward, by a core in which the only unabsorbed b m sum
is the ultra-small B_t, the rest being the explicit
cover prices sqrt (2 cover) sqrt (A K) / t and
cover / t ^ 2.  As t -> 0 those prices blow up, so B_t
is quantified, not absorbed, and uniform Budgets is
not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwUltraBCoreAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwUltraBCoreAux

open ClosureHwUltraBCoreAux in
theorem Conjectures.Bsd.ClosureHwUltraBCore :
    (∀ {I E : Type} [Fintype I] [Fintype E] {S : Set Nat.Primes} (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), L.Legal S → ∀ t : ℝ, 0 < t → t ≤ 1 / 10 → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + (Real.sqrt (2 * L.cover) / t) ∧ (∑ j, Real.sqrt ((L.slot j).diag L.d)) ^ 2 ≤ 2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + 2 * (Real.sqrt (2 * L.cover) / t) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 + 4 * L.cover / (5 * t ^ 2)) ∧ (Conjectures.Bsd.SeedTests.Window.KernelFacts S → ∃ C : ℝ, 0 < C ∧ ∀ (θ : Nat.Primes → ℝ), ∃ R : Conjectures.Bsd.SeedTests.Window.Tracks S θ, (∀ (p : Nat.Primes) (hp : p ∈ S), (R.rail p hp).μ = MeasureTheory.volume.prod (Conjectures.Bsd.SeedTests.Window.gauss.prod Conjectures.Bsd.SeedTests.Window.gauss)) ∧ ∀ (χ : Conjectures.Bsd.SeedTests.Window.Color), L.reward R χ ≤ 4 * C * L.cover + (2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2) * (2 * (20 * (2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) + 2 * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + 2 * (Real.sqrt (2 * L.cover) / t) * Real.sqrt ((2 * Conjectures.Bsd.SeedTests.Window.logp L.ret.p * (L.cost / (L.d.N : ℝ))) * (Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η))) + (2 / 5) * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 + 4 * L.cover / (5 * t ^ 2))))) := by
  intro I E _ _ S L hL t ht ht10
  set A : ℝ := 2 * logp L.ret.p * (L.cost / (L.d.N : ℝ)) with hAdef
  set K : ℝ := Real.log 20 + Real.log ((L.d.N : ℝ) / L.d.η) with hKdef
  set B : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < 1 / 10), (L.slot j).b * (L.slot j).m
    with hBdef
  set Bt : ℝ := ∑ j ∈ Finset.univ.filter
    (fun j => (L.slot j).ℓ < t), (L.slot j).b * (L.slot j).m
    with hBtdef
  set u : ℝ := Real.sqrt (2 * L.cover) / t with hudef
  obtain ⟨δ, hδpos, hδ, hdiag, hrew⟩ :=
    Conjectures.Bsd.ClosureHwDeltaBalanceReward L hL
  rw [← hAdef, ← hKdef, ← hBdef] at hdiag hrew
  have hellbm_le : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.1
    nlinarith only [h, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  set SHELL : Finset (I × Bool) := Finset.univ.filter
    (fun j => t ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ < 1 / 10) with hSHELL
  have hshell_ellbm : (∑ j ∈ SHELL,
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ SHELL) (fun j _ _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le)) hellbm_le
  have hshell_bm : (∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m) ≤ u := by
    rw [hudef, le_div_iff₀ ht]
    have hterm : ∀ j ∈ SHELL, (L.slot j).b * (L.slot j).m * t ≤
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
      intro j hj
      rw [hSHELL, Finset.mem_filter] at hj
      have hcoef : (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m :=
        mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
      nlinarith only [mul_le_mul_of_nonneg_left hj.2.1 hcoef]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    linarith only [hsum, hshell_ellbm]
  have hsplit : B = Bt + (∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m) := by
    have hpart := Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10))
      (fun j => (L.slot j).ℓ < t)
      (fun j => (L.slot j).b * (L.slot j).m)
    have h1 : (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)).filter
        (fun j => (L.slot j).ℓ < t) =
        Finset.univ.filter (fun j => (L.slot j).ℓ < t) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le h ht10, h⟩
    have h2 : (Finset.univ.filter (fun j => (L.slot j).ℓ < 1 / 10)).filter
        (fun j => ¬ (L.slot j).ℓ < t) = SHELL := by
      ext j
      simp only [hSHELL, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt]
      constructor
      · intro h; exact ⟨h.2, h.1⟩
      · intro h; exact ⟨h.2, h.1⟩
    rw [h1, h2] at hpart
    rw [hBdef, hBtdef]
    linarith only [hpart]
  have hB_le : B ≤ Bt + u := by linarith only [hsplit, hshell_bm]
  have hBt_nonneg : (0 : ℝ) ≤ Bt := by
    rw [hBtdef]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hB_nonneg : (0 : ℝ) ≤ B := by
    rw [hBdef]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hu_nonneg : (0 : ℝ) ≤ u := by
    rw [hudef]
    exact div_nonneg (Real.sqrt_nonneg _) ht.le
  have hu2 : u ^ 2 = 2 * L.cover / t ^ 2 := by
    rw [hudef, div_pow, Real.sq_sqrt (by linarith only [hcover_nonneg])]
  have hs_nonneg : (0 : ℝ) ≤ Real.sqrt (A * K) := Real.sqrt_nonneg _
  have hcore : 20 * A + 2 * B * Real.sqrt (A * K) + B ^ 2 / 5 ≤
      20 * A + 2 * Bt * Real.sqrt (A * K) +
        2 * u * Real.sqrt (A * K) + (2 / 5) * Bt ^ 2 +
        4 * L.cover / (5 * t ^ 2) := by
    have hlin : 2 * B * Real.sqrt (A * K) ≤
        2 * Bt * Real.sqrt (A * K) + 2 * u * Real.sqrt (A * K) := by
      nlinarith only [mul_le_mul_of_nonneg_right hB_le hs_nonneg]
    have hsq : B ^ 2 ≤ 2 * Bt ^ 2 + 2 * u ^ 2 := by
      nlinarith only [hB_le, hB_nonneg, hBt_nonneg, hu_nonneg,
        sq_nonneg (Bt - u)]
    have hcover_eq : 4 * L.cover / (5 * t ^ 2) =
        (2 * u ^ 2) / 5 := by
      rw [hu2]
      field_simp [ht.ne'] <;> ring
    nlinarith only [hlin, hsq, hcover_eq]
  refine ⟨δ, hδpos, hδ, hB_le, ?_, ?_⟩
  · nlinarith only [hdiag, hcore]
  · intro hKF
    obtain ⟨C, hC, hθ⟩ := hrew hKF
    refine ⟨C, hC, fun θ => ?_⟩
    obtain ⟨R, hgauss, hr⟩ := hθ θ
    refine ⟨R, hgauss, fun χ => ?_⟩
    have hcoef : (0 : ℝ) ≤
        2 * C + 4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 := by
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have h1 : (0 : ℝ) ≤
          4 * C * Real.sqrt (L.ret.p.val : ℝ) / Real.log 2 :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le)
          (Real.sqrt_nonneg _)) hlog2.le
      linarith only [hC, h1]
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hcore
        (by norm_num : (0 : ℝ) ≤ 2)) hcoef
    nlinarith only [hr χ, hmul]
