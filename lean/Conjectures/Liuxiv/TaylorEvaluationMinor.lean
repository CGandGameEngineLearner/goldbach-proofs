import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Taylor series of a finite evaluation minor

This module formalizes the passage from injective evaluation at 1 to a Taylor
minor of finite order in liuxiv 2612.0205v1, Theorem 3.2, page 13.
-/

namespace Liuxiv.TaylorEvaluationMinor

open Function Module

/-- Injective evaluation on finitely many columns admits an invertible minor
with distinct rows, even for an infinite row type. -/
theorem exists_evaluation_minor {ι α K : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (M : Matrix α ι K) (h : Injective M.mulVec) :
    ∃ σ : ι ↪ α, (M.submatrix σ id).det ≠ 0 := by
  classical
  have hrow : Submodule.span K (Set.range M.row) = ⊤ :=
    (span_flip_eq_top_iff_linearIndependent (f := M.col)).2 (Matrix.mulVec_injective_iff.1 h)
  let β := (linearIndepOn_empty K id).extend (Set.empty_subset (Set.range M.row))
  let b : Basis β K (ι → K) := Basis.ofSpan hrow.ge
  let : Finite β := Module.Finite.finite_basis b
  let : Fintype β := Fintype.ofFinite β
  have hcard : Fintype.card ι = Fintype.card β :=
    (Module.finrank_eq_card_basis (Pi.basisFun K ι)).symm.trans (Module.finrank_eq_card_basis b)
  let e := Fintype.equivOfCardEq hcard
  have hex (i : ι) : ∃ a, M.row a = b (e i) :=
    Basis.ofSpan_subset hrow.ge ⟨e i, rfl⟩
  choose a ha using hex
  let σ : ι ↪ α := ⟨a, fun i j hij =>
    e.injective (b.injective ((ha i).symm.trans ((congrArg M.row hij).trans (ha j))))⟩
  let N := M.submatrix σ id
  have hrange : Set.range N.row = Set.range (b.reindex e.symm) := by
    have hrows : N.row = ⇑(b.reindex e.symm) := by
      funext i
      calc
        N.row i = M.row (a i) := rfl
        _ = b (e i) := ha i
        _ = b.reindex e.symm i := by rw [Basis.reindex_apply, Equiv.symm_symm]
    rw [hrows]
  have hs : Surjective N.vecMul := by
    rw [← Matrix.coe_vecMulLinear, ← LinearMap.range_eq_top, range_vecMulLinear, hrange]
    exact (b.reindex e.symm).span_eq
  exact ⟨σ, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det N).1
    (Matrix.vecMul_surjective_iff_isUnit.1 hs))⟩

/-- The formal Taylor series of a complex function about zero. -/
noncomputable def taylorAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

/-- The Taylor coefficients of an entire function sum to its value at one. -/
theorem hasSum_taylorAtZero (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    HasSum (fun n => PowerSeries.coeff n (taylorAtZero f)) (f 1) := by
  simpa [taylorAtZero, smul_eq_mul] using Complex.hasSum_taylorSeries_of_entire hf 0 1

private abbrev HasCoeffSum (p : PowerSeries ℂ) (a : ℂ) : Prop :=
  HasSum (fun n => PowerSeries.coeff n p) a

private theorem hasCoeffSum_one : HasCoeffSum 1 1 := by
  simpa [HasCoeffSum, PowerSeries.coeff_one] using
    (hasSum_single (f := fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 0
      (fun n hn => ite_eq_right hn))

private theorem hasCoeffSum_mul {p q : PowerSeries ℂ} {a b : ℂ}
    (hp : HasCoeffSum p a) (hq : HasCoeffSum q b) : HasCoeffSum (p * q) (a * b) := by
  have hpnorm := hp.summable.norm
  have hqnorm := hq.summable.norm
  have h := (summable_norm_sum_mul_antidiagonal_of_summable_norm hpnorm hqnorm).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hpnorm hqnorm,
    hp.tsum_eq, hq.tsum_eq] at h
  simpa only [HasCoeffSum, PowerSeries.coeff_mul] using h

private theorem hasCoeffSum_prod {κ : Type*} (s : Finset κ)
    (p : κ → PowerSeries ℂ) (a : κ → ℂ) (h : ∀ i ∈ s, HasCoeffSum (p i) (a i)) :
    HasCoeffSum (∏ i ∈ s, p i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hasCoeffSum_one
  | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using
        hasCoeffSum_mul (h i (Finset.mem_insert_self i s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Entrywise sums at one give the determinant sum at one. -/
theorem hasSum_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι (PowerSeries ℂ)) (M : Matrix ι ι ℂ)
    (h : ∀ i j, HasSum (fun n => PowerSeries.coeff n (S i j)) (M i j)) :
    HasSum (fun n => PowerSeries.coeff n S.det) M.det := by
  rw [Matrix.det_apply', Matrix.det_apply']
  simp only [map_sum, PowerSeries.coeff_intCast_mul]
  exact hasSum_sum (fun σ _ =>
    (hasCoeffSum_prod Finset.univ (fun i => S (σ i) i) (fun i => M (σ i) i)
      (fun i _ => h (σ i) i)).mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ))

/-- The Taylor series of the entries in the selected square minor. -/
noncomputable def taylorMinor {ι α : Type*} (R : ℂ → Matrix α ι ℂ) (σ : ι ↪ α) :
    Matrix ι ι (PowerSeries ℂ) :=
  fun i j => taylorAtZero (fun z => R z (σ i) j)

/-- Injectivity at one gives a finite Taylor minor whose determinant has finite order. -/
theorem exists_taylor_minor {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (R : ℂ → Matrix α ι ℂ) (h_diff : ∀ i j, Differentiable ℂ (fun z => R z i j))
    (h_inj : Injective (R 1).mulVec) :
    ∃ (σ : ι ↪ α) (d : ℕ), ((R 1).submatrix σ id).det ≠ 0 ∧
      HasSum (fun n => PowerSeries.coeff n (taylorMinor R σ).det)
        ((R 1).submatrix σ id).det ∧ (taylorMinor R σ).det.order = (d : ℕ∞) := by
  obtain ⟨σ, hσ⟩ := exists_evaluation_minor (R 1) h_inj
  have hs : HasSum (fun n => PowerSeries.coeff n (taylorMinor R σ).det)
      ((R 1).submatrix σ id).det :=
    hasSum_det _ _ (fun i j => hasSum_taylorAtZero _ (h_diff (σ i) j))
  have hne : (taylorMinor R σ).det ≠ 0 := by
    intro h
    rw [h] at hs
    apply hσ
    simpa only [map_zero, tsum_zero] using hs.tsum_eq.symm
  exact ⟨σ, _, hσ, hs, (PowerSeries.coe_toNat_order hne).symm⟩

end Liuxiv.TaylorEvaluationMinor
