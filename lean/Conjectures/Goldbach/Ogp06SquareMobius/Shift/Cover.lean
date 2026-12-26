import Conjectures.Goldbach.Ogp06SquareMobius.Shift.Sieve
import Conjectures.Goldbach.Anon03Single.AsAtypical
import Conjectures.Goldbach.Ogp03IntervalOne.Windows

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.Shift.Cover.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, Anon06Mobius.
Cover the atypical integers up to X using prime pools at scale H.
-/
noncomputable section
open Finset Filter ChowlaPoolTypeI ASingle ASingle.Atypical
open DeltaTransfer (sift small total total_nn logCost logCost_nn MertensUpper)
open scoped Classical
namespace OGP.Sieve

open ErdosStraus.PrimeEstimates.Mertens in
theorem mertens_upper : MertensUpper := by
  obtain ⟨C,hc,h⟩ := mertensSecond
  refine ⟨mertensSecondConstant+C,?_⟩
  have ht : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 1] with H hl
  let z := Real.log H ^ (1/2:ℝ)
  have hz : 1 ≤ z := Real.one_le_rpow hl (by norm_num)
  have hz2 : 2 ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have bound := (abs_le.mp (h _ hz2)).2
  rw [Real.log_exp] at bound
  have hlog : Real.log z = (1/2:ℝ) * Real.log (Real.log H) :=
    Real.log_rpow (by linarith : (0:ℝ) < Real.log H) _
  have eq : small H = primesUpTo ⌊Real.exp z⌋₊ := by
    ext p
    rw [small,mem_filter,mem_Icc,mem_primesUpTo]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2⟩,h.1⟩⟩
  rw [eq]
  change primeReciprocalSum _ ≤ _
  linarith only [bound,hlog,div_le_self hc.le hz]

-- On the exceptional set, keep only the small prime ranges which were hit.
lemma rem_small {η : ℝ} (he : 0 < η) (he' : η < 1) {H : ℕ}
    (hH : 16 ≤ H) (hl : 1 ≤ Real.log H) (S : Finset ℕ) :
    remaining η H S ⊆ small H := by
  intro p hp
  obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
  obtain ⟨hpr,_,_,hle⟩ := ChowlaPoolTypeI.poolH_mem_bounds he he' hH (mem_range.mp (mem_sdiff.mp hj).1) hjp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le,Nat.le_floor (hle.trans
    (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hl (by linarith))))⟩,hpr⟩

variable {W : ℕ → ℝ} (hW : Weight W)
include hW

lemma mass_mono {H X : ℕ} (hx : X ≤ H) (P : Finset ℕ) :
    mass W X P ≤ mass W H P :=
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (Icc_subset_Icc_right hx))
    (fun n _ _ => wpos hW n)

lemma cover_sum (η : ℝ) (H k X : ℕ) :
    (∑ n ∈ (Icc 1 X).filter (fun n => ¬ Typical η H k n), W n) ≤
    ∑ S ∈ options η H k, ∑ n ∈ (Icc 1 X).filter (fun n => ∀ p ∈ remaining η H S, ¬ p ∣ n), W n := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun n hn => ?_
  have hnn (S : Finset ℕ) (_ : S ∈ options η H k) :
      0 ≤ if ∀ p ∈ remaining η H S, ¬ p ∣ n then W n else 0 := by
    split
    · exact hW.pos n
    · exact le_rfl
  split
  next h =>
    let S := (range (poolB η H)).filter fun j => hitH η H j n
    have hs : S ∈ options η H k :=
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),lt_of_not_ge h⟩
    have hv : ∀ p ∈ remaining η H S, ¬ p ∣ n := by
      intro p hp hpn
      obtain ⟨j,hj,hjp⟩ := mem_biUnion.mp hp
      obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
      exact hj' (mem_filter.mpr ⟨hj,(hitH_iff_exists_poolH η H j n).mpr ⟨p,hjp,hpn⟩⟩)
    exact (ite_eq_left hv).symm.le.trans (single_le_sum hnn hs)
  · exact sum_nonneg hnn

theorem single_sift (hd : Power W) {A B η : ℝ}
    {H X : ℕ} (hl : 2 ≤ Real.log H) (hx : X ≤ H) (hx' : Real.log H / 2 ≤ Real.log X)
    (ha : ∑ p ∈ small H, (1:ℝ) / p ≤ (1/2:ℝ) * Real.log (Real.log H) + A)
    (hb : mass W H (small H) ≤ B * (Real.log H)^(1/2:ℝ))
    {P : Finset ℕ} (hP : P ⊆ small H)
    (hmass : (1/2 - 3*η/8) * Real.log (Real.log H) ≤ ∑ p ∈ P, (1:ℝ)/p) :
    ∑ n ∈ sift X P, W n ≤
      (2*(1+logCost) * Real.exp (8*total*A) * B) * X * Real.log H ^ (-1/2+3*total*η) := by
  have h0 := total_nn
  have h1 := logCost_nn
  have hl0 : 0 < Real.log H := by linarith
  have ht := put_all hW hd H P (small H \ P)
    (fun _ hp => (mem_filter.mp (mem_sdiff.mp hp).1).2)
  rw [sdiff_union_of_subset hP, sum_sdiff_eq_sub hP] at ht
  have he : 8*total*((∑ p ∈ small H, 1/(p:ℝ)) - ∑ p ∈ P, 1/(p:ℝ)) ≤
      8*total*A + Real.log (Real.log H) * (3*total*η) := by
    have hi : (∑ p ∈ small H, 1/(p:ℝ)) - ∑ p ∈ P, 1/(p:ℝ) ≤
        A + 3*η/8*Real.log (Real.log H) := by linarith
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 8*total)).trans_eq (by ring)
  refine (mean_by_mass hW hd (H := X) (by linarith) P).trans ?_
  have hscale : (1+logCost) * X / Real.log X ≤ 2*(1+logCost) * X / Real.log H := by
    rw [div_le_div_iff₀ (by linarith) hl0]
    linarith only [mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ 2*(1+logCost)*X)]
  refine (mul_le_mul hscale (mass_mono hW hx P) (mass_pos hW X P) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul (Real.exp_le_exp.mpr he) hb
    (mass_pos hW _ _) (Real.exp_pos _).le)) (by positivity : 0 ≤ 2*(1+logCost) * X / Real.log H)).trans_eq ?_
  rw [Real.exp_add, ← Real.rpow_def_of_pos hl0, Real.rpow_add hl0 (-1/2) (3*total*η),
    show (-1/2:ℝ) = 1/2 - 1 by norm_num,Real.rpow_sub hl0,Real.rpow_one]
  ring

theorem from_lower (hd : Power W)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ H : ℕ in atTop,
      ∀ X : ℕ, X ≤ H → Real.log H / 2 ≤ Real.log X →
        (∑ n ∈ (Icc 1 X).filter (fun n => ¬ Typical η H k n), W n) ≤
          C * X * Real.log H ^ (-1/2+ε) := by
  have h0 := total_nn
  have h1 := logCost_nn
  let η := ε / (4*total+1)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η < 1 := by unfold η; rw [div_lt_iff₀ (by positivity)]; linarith
  have hηε : η/8 + (-1/2+3*total*η) ≤ -1/2 + ε := by
    have hh : η * (4*total+1) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hη,mul_nonneg h0 hη.le]
  refine ⟨η,hη,hη1,?_⟩
  intro k
  obtain ⟨A,hA⟩ := mertens_upper
  obtain ⟨B,hB,hR⟩ := rough hW
  let C := 2*(1+logCost) * Real.exp (8*total*A) * B
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  have hpool := ASingle.Atypical.pool_bounds (B := 1) hη hη1 k (ASingle.mertens_sharp (η := η/16) hη hη1 (by positivity))
  have hlim : Tendsto (fun H : ℕ => Real.log H) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hA,hR,hpool,eventually_ge_atTop 16,hlim.eventually_ge_atTop 2]
    with H ha hr hp' h16 h2
  intro X hx hx' 
  obtain ⟨hl',ho,hgood⟩ := hp'
  have hl0 := zero_lt_one.trans_le hl'
  have estimate (S : Finset ℕ) (hS : S ∈ options η H k) :
      ∑ n ∈ (Icc 1 X).filter (fun n => ∀ p ∈ remaining η H S, ¬ p ∣ n), W n ≤
        C*X * (Real.log H)^(-1/2+3*total*η) := by
    obtain ⟨_,_,hlo,_⟩ := hgood 1 le_rfl (by simpa using hl') S hS
    exact single_sift hW hd h2 hx hx' ha hr (rem_small hη hη1 h16 hl' S) hlo
  refine (cover_sum hW η H k X).trans ((sum_le_sum estimate).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have card : ((options η H k).card:ℝ) ≤ Real.log H ^ (η/8) := by
    linarith [Nat.cast_nonneg (α := ℝ) (options η H k).card]
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans ?_
  rw [mul_left_comm,← Real.rpow_add hl0]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl' hηε) (by positivity)

end OGP.Sieve
