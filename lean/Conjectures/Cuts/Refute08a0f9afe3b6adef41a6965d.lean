import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.UPExistence
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.UPTensorHelper
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.CounterSheet

/-!
SPDX-License-Identifier: Apache-2.0
Refutation of Conjectures.Bsd.LowerWaveCV1.GridRichFaithfulTheory.
GridRichInstallLaw omits ProductLength on N; instantiating with finite-dimensional
KB-vector spaces N having half-integer length (every object rank in (1/2) * Nat)
yields an ultraproduct M whose object ranks all lie in (1/2) * Nat, contradicting
the existence of an object W with W.rk = 1 / 3.
Helper modules under Refute08a0f9afe3b6adef41a6965d/ include Apache-2.0 ports from
github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-/

noncomputable section

namespace Conjectures.Cuts.WordGridRefute

open Filter Topology
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.LowerWaveCV1
open Conjectures.Cuts.WordGridCounter
open Conjectures.Cuts.WordGridUPT

private def freeUlNat : Ultrafilter (ULift.{1} ℕ) :=
  Ultrafilter.of (Filter.cofinite : Filter (ULift.{1} ℕ))

private lemma freeUlNat_inst : Conjectures.Bsd.P10P12Sig.FreeUl freeUlNat := by
  refine ⟨ULift.down, ?_⟩
  rw [Filter.tendsto_atTop]
  intro b
  have hfin : ({x : ULift.{1} ℕ | x.down < b}).Finite := by
    have hsub : {x : ULift.{1} ℕ | x.down < b} ⊆ ULift.up '' (Finset.range b : Set ℕ) := by
      intro x hx
      refine ⟨x.down, ?_, rfl⟩
      simpa using hx
    exact ((Finset.range b).finite_toSet.image ULift.up).subset hsub
  have hcof : {x : ULift.{1} ℕ | b ≤ x.down} ∈ (Filter.cofinite : Filter (ULift.{1} ℕ)) := by
    rw [Filter.mem_cofinite]
    convert hfin using 1
    ext x
    simp [not_le]
  exact Ultrafilter.of_le Filter.cofinite hcof

private theorem gridRichFaithful_false : ¬ GridRichFaithfulTheory := by
  intro hTheory
  have hInst : GridRichInstallLaw := hTheory.1
  let _ : Sheet.UPTheory := Conjectures.Bsd.SeedC03.Sheet.upTheory
  let _ : Conjectures.Bsd.P10P12Sig.FreeUl freeUlNat := freeUlNat_inst
  let M : Sheet.UP.Model freeUlNat (fun _ => N) := UPP.model freeUlNat (fun _ => N)
  let _ : M.D.Tensor := UPP.instUPTensor (U := freeUlNat) (C := fun _ => N)
  let _ : M.D.Linear KB := UPP.instUPLinear (U := freeUlNat) (C := fun _ => N) (K := KB)
  have hex : ∃ X : N.Ob, 0 < X.rk ∧ X.rk < 1 := by
    refine ⟨ULift.up 1, ?_, ?_⟩
    · rw [rk_N]; norm_num
    · rw [rk_N]; norm_num
  have hRich := @hInst _ (ULift.{1} ℕ) freeUlNat _ N _ _ _ hex M _ _ Unit _
  obtain ⟨W, _, hWrk, _⟩ := hRich Unit (1 / 3 : ℝ) (by norm_num)
  obtain ⟨Y, hYfits, hYob⟩ := M.data.ob_lift W
  have hTend : Tendsto (fun i => (Y i).rk) (freeUlNat : Filter (ULift.{1} ℕ)) (𝓝 W.rk) := by
    have h1 := M.data.cut_len (UP.FitsCut.full hYfits)
    rwa [M.data.cut_full hYfits, hYob] at h1
  rw [hWrk] at hTend
  have hBall : ∀ᶠ i in (freeUlNat : Filter (ULift.{1} ℕ)), |(Y i).rk - 1 / 3| < 1 / 6 := by
    have hnhds : Metric.ball (1 / 3 : ℝ) (1 / 6) ∈ 𝓝 (1 / 3 : ℝ) :=
      Metric.ball_mem_nhds (1 / 3) (by norm_num)
    filter_upwards [hTend hnhds] with i hi
    simpa [Real.dist_eq] using hi
  obtain ⟨i, hi⟩ := hBall.exists
  rw [rk_N] at hi
  have hlt := abs_lt.mp hi
  have hnat : (Y i).down = 0 ∨ (Y i).down = 1 ∨ 2 ≤ (Y i).down := by omega
  rcases hnat with h0 | h1 | h2
  · rw [h0] at hlt; norm_num at hlt
  · rw [h1] at hlt; norm_num at hlt
  · have h2R : (2 : ℝ) ≤ ((Y i).down : ℝ) := by exact_mod_cast h2
    linarith

end Conjectures.Cuts.WordGridRefute

theorem Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d : ¬ (Conjectures.Bsd.LowerWaveCV1.GridRichFaithfulTheory) :=
  Conjectures.Cuts.WordGridRefute.gridRichFaithful_false
