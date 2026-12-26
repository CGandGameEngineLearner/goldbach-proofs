import Mathlib
import Conjectures.Bsd.ClosureHwMomentEllBmCover

/- Shell absorption for the small-slot b m sum.  On the
shell t <= ell < delta, each b m is (ell b m) / ell and
hence at most (ell b m) / t, and each b m / ell is
(ell b m) / ell ^ 2 and hence at most (ell b m) / t ^ 2.
Since the ell-weighted sum over all slots is at most
sqrt (2 cover), the whole shell contributes at most
sqrt (2 cover) / t to the b m sum and at most
sqrt (2 cover) / t ^ 2 to the b m / ell price sum.
Splitting the small slots at t, only the ultra-small
slots with ell < t remain unabsorbed, with an explicit
cover price for the rest.  As t -> 0 that price blows
up, so the ultra-small sum is quantified, not absorbed,
and uniform Budgets is not proved. -/

noncomputable section

open MeasureTheory Real
open Conjectures.Bsd.SeedTests.Window
open OAI.NumberTheory.RankCircuits.Assembly
open Conjectures.Bsd.UpperAirBudgetV1.LedgerAir

namespace ClosureHwShellBmCoverAux

lemma strip_b_pos (q : Strip) : 0 < q.b := by
  have h : (0 : ℝ) < 1000 * (1 + q.C) := by
    linarith only [q.clip]
  linarith only [h, q.bank]

end ClosureHwShellBmCoverAux

open ClosureHwShellBmCoverAux in
theorem Conjectures.Bsd.ClosureHwShellBmCover :
    (∀ {I E : Type} [Fintype I] [Fintype E] (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E), ∀ t δ : ℝ, 0 < t → t ≤ δ → δ ≤ 1 / 10 → (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ≤ Real.sqrt (2 * L.cover) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => t ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) ≤ Real.sqrt (2 * L.cover) / t ^ 2 ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) + Real.sqrt (2 * L.cover) / t ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m) ^ 2 ≤ 2 * (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m) ^ 2 + 4 * L.cover / t ^ 2 ∧ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < δ)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) ≤ (∑ j ∈ (Finset.univ.filter (fun j => (L.slot j).ℓ < t)), (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) + Real.sqrt (2 * L.cover) / t ^ 2) := by
  intro I E _ _ L t δ ht htδ hδ
  have hellbm_le : (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) :=
    (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.2.1
  have hcover_nonneg : (0 : ℝ) ≤ L.cover := by
    have h := (Conjectures.Bsd.ClosureHwMomentEllBmCover.2 L).2.2.1
    nlinarith only [h, sq_nonneg
      (∑ j, (L.slot j).ℓ * (L.slot j).b * (L.slot j).m)]
  set SHELL : Finset (I × Bool) := Finset.univ.filter
    (fun j => t ≤ (L.slot j).ℓ ∧ (L.slot j).ℓ < δ) with hSHELL
  set SMALLT : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < t) with hSMALLT
  set SMALLD : Finset (I × Bool) := Finset.univ.filter
    (fun j => (L.slot j).ℓ < δ) with hSMALLD
  have hshell_ellbm : (∑ j ∈ SHELL,
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ SHELL) (fun j _ _ =>
        mul_nonneg (mul_nonneg (L.slot j).pos.le
          (strip_b_pos _).le) (L.slot j).weight.le)) hellbm_le
  have hshell_bm : (∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m) ≤
      Real.sqrt (2 * L.cover) / t := by
    rw [le_div_iff₀ ht]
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
  have hshell_price : (∑ j ∈ SHELL,
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) ≤
      Real.sqrt (2 * L.cover) / t ^ 2 := by
    rw [le_div_iff₀ (pow_pos ht 2)]
    have hterm : ∀ j ∈ SHELL,
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ * t ^ 2 ≤
        (L.slot j).ℓ * (L.slot j).b * (L.slot j).m := by
      intro j hj
      rw [hSHELL, Finset.mem_filter] at hj
      have hcoef : (0 : ℝ) ≤ (L.slot j).b * (L.slot j).m :=
        mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
      have hsq : t ^ 2 ≤ (L.slot j).ℓ ^ 2 :=
        pow_le_pow_left₀ ht.le hj.2.1 2
      have hmul : (L.slot j).b * (L.slot j).m * t ^ 2 ≤
          (L.slot j).b * (L.slot j).m * (L.slot j).ℓ ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hcoef
      rw [div_mul_eq_mul_div, div_le_iff₀ (L.slot j).pos]
      nlinarith only [hmul]
    have hsum := Finset.sum_le_sum hterm
    rw [← Finset.sum_mul] at hsum
    linarith only [hsum, hshell_ellbm]
  have hsplit_bm : (∑ j ∈ SMALLD, (L.slot j).b * (L.slot j).m) =
      (∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m) +
      (∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m) := by
    have hpart := Finset.sum_filter_add_sum_filter_not SMALLD
      (fun j => (L.slot j).ℓ < t)
      (fun j => (L.slot j).b * (L.slot j).m)
    have h1 : SMALLD.filter (fun j => (L.slot j).ℓ < t) = SMALLT := by
      ext j
      simp only [hSMALLD, hSMALLT, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le h htδ, h⟩
    have h2 : SMALLD.filter (fun j => ¬ (L.slot j).ℓ < t) = SHELL := by
      ext j
      simp only [hSMALLD, hSHELL, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt]
      constructor
      · intro h; exact ⟨h.2, h.1⟩
      · intro h; exact ⟨h.2, h.1⟩
    rw [h1, h2] at hpart
    linarith only [hpart]
  have hsplit_price : (∑ j ∈ SMALLD,
        (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) =
      (∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) +
      (∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m / (L.slot j).ℓ) := by
    have hpart := Finset.sum_filter_add_sum_filter_not SMALLD
      (fun j => (L.slot j).ℓ < t)
      (fun j => (L.slot j).b * (L.slot j).m / (L.slot j).ℓ)
    have h1 : SMALLD.filter (fun j => (L.slot j).ℓ < t) = SMALLT := by
      ext j
      simp only [hSMALLD, hSMALLT, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨lt_of_lt_of_le h htδ, h⟩
    have h2 : SMALLD.filter (fun j => ¬ (L.slot j).ℓ < t) = SHELL := by
      ext j
      simp only [hSMALLD, hSHELL, Finset.mem_filter, Finset.mem_univ,
        true_and, not_lt]
      constructor
      · intro h; exact ⟨h.2, h.1⟩
      · intro h; exact ⟨h.2, h.1⟩
    rw [h1, h2] at hpart
    linarith only [hpart]
  have hsmallt_nonneg : (0 : ℝ) ≤
      ∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  have hshell_nonneg : (0 : ℝ) ≤
      ∑ j ∈ SHELL, (L.slot j).b * (L.slot j).m :=
    Finset.sum_nonneg fun j _ =>
      mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
  refine ⟨hshell_bm, hshell_price, ?_, ?_, ?_⟩
  · linarith only [hsplit_bm, hshell_bm]
  · have hu : (Real.sqrt (2 * L.cover) / t) ^ 2 =
        2 * L.cover / t ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by linarith only [hcover_nonneg])]
    have hsq : (∑ j ∈ SMALLD, (L.slot j).b * (L.slot j).m) ^ 2 ≤
        2 * (∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m) ^ 2 +
        2 * (Real.sqrt (2 * L.cover) / t) ^ 2 := by
      have hle : (∑ j ∈ SMALLD, (L.slot j).b * (L.slot j).m) ≤
          (∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m) +
          Real.sqrt (2 * L.cover) / t := by
        linarith only [hsplit_bm, hshell_bm]
      have hleft_nonneg : (0 : ℝ) ≤
          ∑ j ∈ SMALLD, (L.slot j).b * (L.slot j).m :=
        Finset.sum_nonneg fun j _ =>
          mul_nonneg (strip_b_pos _).le (L.slot j).weight.le
      have hu_nonneg : (0 : ℝ) ≤ Real.sqrt (2 * L.cover) / t :=
        div_nonneg (Real.sqrt_nonneg _) ht.le
      have hsq1 := pow_le_pow_left₀ hleft_nonneg hle 2
      nlinarith only [hsq1,
        sq_nonneg ((∑ j ∈ SMALLT, (L.slot j).b * (L.slot j).m) -
          Real.sqrt (2 * L.cover) / t)]
    have h2u : 2 * (Real.sqrt (2 * L.cover) / t) ^ 2 =
        4 * L.cover / t ^ 2 := by rw [hu]; ring
    linarith only [hsq, h2u]
  · linarith only [hsplit_price, hshell_price]
