import Conjectures.TriangleLogSaving.Mbr10.MomentError
import Conjectures.TriangleLogSaving.Mbr10.Spread

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter MBarLog
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

open Rounding
variable {K : ℕ} {ι : Type} [DecidableEq ι] {U S R : Finset ι}
    {d B c η : ℝ} {z : ι → ℝ}

set_option maxHeartbeats 500000 in
theorem approximate (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) (hsp : Spread K d B η) :
    ∃ y : ι → ℝ, (∀ i ∈ U, y i ∈ Set.Ico (ht K) (2*ht K) ∧ |y i-z i| ≤ 1/log (ht K)) ∧
      (∀ i ∈ R, y i = z i) ∧
      ‖(∑ i ∈ U, moment K (y i)) - ∑ i ∈ U, moment K (z i)‖ ≤ 4*(K:ℝ) ∧
      η*target K ≤ 2*(|stat U (ht K) y - stat U (ht K) z| +
        penalty U * U.card + 48 * K * (U.card:ℝ)) := by
  let x := menu (ht K) (d/4) S z
  let A := Kernel.matrix (ht K) x
  let f := costs K x
  let r := stat U (ht K) z
  have hx := menu_bounds h hd hd' hK hL
  obtain ⟨p,q,hp,hq,hpq⟩ := hsp ι z U S R c h
  have hs : Symm A := kernel_symm _ _
  have hA : Small U A := fun i hi j hj o v =>
    Kernel.entry_abs (ht_gt hK).le (hx _ hi o).1.1 (hx _ hj v).1.1
  obtain ⟨w,hw,he,hm,hg⟩ := sparse hs hA r f hp.1 hq.1 hp.2 hq.2
  have hm' : ((mixedSet U w).card:ℝ) ≤ 4*K := by
    have hh : ((mixedSet U w).card:ℝ) ≤ 2*(Fintype.card (Axis K):ℝ) := by exact_mod_cast hm
    linarith [axis_size K]
  have hc : ∀ i ∈ U, ∀ a b, ‖f i a-f i b‖ ≤ 2*√(K:ℝ) :=
    fun i hi a b => small_move hK (hx _ hi a).2 (hx _ hi b).2
  obtain ⟨a,ha,ha'⟩ := discrete U w f hw hc
  let y := fun i => x i (a i)
  refine ⟨y,fun i hi => hx i hi _,fun i hi => menu_fixed h i hi _ _,?_,?_⟩
  · rw [he] at ha'
    apply le_of_sq_le_sq _ (by positivity)
    apply ha'.trans
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) K)]
  · have hh := choice_dist hs hA hw ha
    change |value U A w - value U (Kernel.matrix (ht K) x) (pointMass a)| ≤ _ at hh
    rw [pointMass_stat] at hh
    apply hpq.trans
    apply hg.trans
    have htri := abs_sub_le (value U A w) (stat U (ht K) y) r
    change |value U A w - stat U (ht K) y| ≤ _ at hh
    change _ ≤ 2*(|stat U (ht K) y-r| + _ + _)
    linarith only [htri,hh,mul_le_mul_of_nonneg_right hm' (Nat.cast_nonneg (α:=ℝ) U.card)]


end MBR
end
