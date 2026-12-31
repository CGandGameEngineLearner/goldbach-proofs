import Mathlib
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistPairPoisson
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingPrep

/-
Adapted from WindowCouplingQ31.lean by overmanou, Goldbach Proofs.
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/d7fe2572877fd86179f6aa395225273a0256fbf7/lean/Conjectures/EdgePublic/TothEarlyWindowSharpCovariance
SPDX-License-Identifier: Apache-2.0
https://www.apache.org/licenses/LICENSE-2.0
Changes: Express the two-copy box moment as a double Poisson sum.
-/
namespace History726

open Finset BigOperators
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.PoissonInsertion
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxReconnectQ25
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
noncomputable section
private theorem po_map {Y : Type} [Fintype Y] (L : (Y → ℝ) →ₗ[ℝ] ℝ)
    {u : ℝ} (hu : 0 ≤ u) (h : ℕ → ℕ → Y → ℝ) (hb : ∀ i j y, |h i j y| ≤ 1) :
    L (fun y => ∑' i, po u i * ∑' j, po u j * h i j y) =
      ∑' i, po u i * ∑' j, po u j * L (h i j) := by
  let f := fun p : ℕ × ℕ => po u p.1 • po u p.2 • h p.1 p.2
  have H : HasSum f (fun y => ∑' i, po u i * ∑' j, po u j * h i j y) := by
    refine Pi.hasSum.mpr fun y => ?_
    have hs := po_pair_summable u hu (fun i j => h i j y) (fun i j => hb i j y)
    have he := hs.tsum_prod
    simp only [tsum_mul_left] at he
    exact he ▸ hs.hasSum
  have HH := H.mapL L.toContinuousLinearMap
  have he := HH.summable.tsum_prod
  rw [HH.tsum_eq] at he
  simp only [f, map_smul, smul_eq_mul, tsum_mul_left] at he
  exact he

private theorem edge_split {Y : Type} [Fintype Y] (i j : ℕ)
    (f : (Fin i → Y) → ℝ) (g : (Fin j → Y) → ℝ) :
    ((1 / (Fintype.card Y : ℝ)^i) * ∑ e, f e) *
    ((1 / (Fintype.card Y : ℝ)^j) * ∑ e, g e) =
    (1 / (Fintype.card Y : ℝ)^(i+j)) *
    ∑ e : Fin (i+j) → Y, f (e ∘ Fin.castAdd j) * g (e ∘ Fin.natAdd i) := by
  have hh := (Fin.appendEquiv (α:=Y) i j).symm.sum_comp (fun p => f p.1 * g p.2)
  rw [Fintype.sum_prod_type] at hh
  change (∑ e : Fin (i+j) → Y, f (e ∘ Fin.castAdd j) * g (e ∘ Fin.natAdd i)) = _ at hh
  simp only [hh, ← Finset.mul_sum, ← Finset.sum_mul, pow_add, one_div, mul_inv]
  ring

set_option maxHeartbeats 400000 in
theorem cut_moment {d l r k : ℕ} (hd1 : 1 ≤ d) {a t : ℝ} (_ha0 : 0 ≤ a)
    (hat : a ≤ t) (g : (ℕ → ℝ) → ℝ) (hg : bl g) :
    let u := (d : ℝ) * (V d l : ℝ) * (t - a)
    let F_real (σ : Equiv.Perm (X d l)) : ℝ :=
      (avg d l (t - a) (fun ρ => g (ranks d l (ρ * σ)))) ^ 2
    (1 / (V d l : ℝ)) * ∑ z : X d l,
      boxInjAvg d l r k (fun t_c =>
        (1 / (k.factorial : ℝ)) * ∑ τ : Equiv.Perm (Fin k),
          avg d l a (fun σ => F_real (σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ))) =
    ∑' i : ℕ, po u i * ∑' j : ℕ, po u j *
      boxCutAvg d l r k (fun z t_c => edgeAvg d l (i+j) (fun e => avg d l a (fun σ =>
        unifK k (fun τ =>
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l i (e ∘ Fin.castAdd j))) *
          g (ranks d l ((σ * liftPerm (shiftedCut t_c z) (shiftedCut_injective t_c z) τ) * net d l j (e ∘ Fin.natAdd i))))))) := by
  intro u F_real
  let A (σ : Equiv.Perm (X d l)) (i : ℕ) (e : Fin i → E d l) :=
    g (ranks d l (σ * net d l i e))
  let H (i j : ℕ) (σ : Equiv.Perm (X d l)) := edgeAvg d l (i+j) (fun e =>
    A σ i (e ∘ Fin.castAdd j) * A σ j (e ∘ Fin.natAdd i))
  let L : (Equiv.Perm (X d l) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => boxCutAvg d l r k (fun z T => avg d l a (fun σ =>
        unifK k (fun τ => f (σ * liftPerm (shiftedCut T z) (shiftedCut_injective T z) τ))))
      map_add' := by
        intros
        simp only [Pi.add_apply, unifK_add, avg_add, boxCutAvg_add]
      map_smul' := by
        intros
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, unifK_smul,
          avg_mul_const, boxCutAvg_smul] }
  have hu : 0 ≤ u := mul_nonneg (by positivity) (sub_nonneg.mpr hat)
  have hb : ∀ i j σ, |H i j σ| ≤ 1 := by
    intro i j σ
    apply edgeAvg_le_of_bound hd1
    intro e
    rw [abs_mul]
    exact (mul_le_mul (hg.1 _) (hg.1 _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have he : F_real = fun σ => ∑' i, po u i * ∑' j, po u j * H i j σ := by
    funext σ
    have h1 : avg d l (t-a) (fun ρ => g (ranks d l (ρ * σ))) =
        ∑' i, po u i * edgeAvg d l i (A σ i) := by
      rw [avg_eq_poisson_edgeAvg d l hd1, ← tsum_mul_left]
      apply tsum_congr
      intro i
      simp only [po, u, A, mul_assoc, ranks_mul_comm d l σ]
    dsimp only [F_real]
    rw [h1, sq, ← tsum_mul_right]
    apply tsum_congr
    intro i
    rw [mul_assoc, ← tsum_mul_left]
    apply congrArg (po u i * ·)
    apply tsum_congr
    intro j
    rw [mul_left_comm]
    exact congrArg (po u j * ·) (edge_split i j (A σ i) (A σ j))
  trans L F_real
  · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [boxCutAvg, unifK, avg_mul_const, avg_sum]
  rw [he, po_map L hu H hb]
  apply tsum_congr
  intro i
  apply congrArg (po u i * ·)
  apply tsum_congr
  intro j
  apply congrArg (po u j * ·)
  dsimp only [L,H,A,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [edgeAvg, unifK_smul, unifK_sum, avg_mul_const, avg_sum]

end
end History726
