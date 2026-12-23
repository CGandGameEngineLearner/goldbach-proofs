import Conjectures.TriangleLogSaving.Mbr10.Smooth
import Conjectures.TriangleLogSaving.Mbr10.Outer
import Conjectures.TriangleLogSaving.Mbr10.Residues

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real MeasureTheory Set MBarLog MBar AM110Seed
open AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section
namespace MBR

/-- A version of the truncation in Mbr19.Logs keeping the full transform. -/
theorem truncate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {b : ℝ} (hb : 0 ≤ b) (X s : ℝ)
    (hs : Summable (lor Z s))
    (hz : Summable (fun n => plot b (-s) (Z.zero n))) :
    ‖(∑' n, plot b (-s) (Z.zero n)) - actual Z b X s‖ ≤
      12 * (∑' n, exterior Z (3*X) s n) := by
  classical
  let keep (n : ℕ) := if n ∈ posNum Z (3*X) then plot b (-s) (Z.zero n) else 0
  have hk (n) (hn : n ∉ posNum Z (3*X)) : keep n = 0 := by simp [keep,hn]
  have hk' : Summable keep := summable_of_ne_finset_zero hk
  have he : Summable (exterior Z (3*X) s) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left 4)
    · intro n; unfold exterior; split <;> positivity
    · intro n
      unfold exterior lor
      split
      · positivity
      · rw [←mul_div_assoc,mul_one]
  have hcut : actual Z b X s = ∑' n, keep n := by
    rw [tsum_eq_sum hk]
    exact Finset.sum_congr rfl (fun n hn => by simp [keep,hn])
  rw [hcut,←hz.tsum_sub hk',←tsum_mul_left]
  apply zsum_le (he.mul_left 12)
  intro n
  have hz' := hcap_bound hb ((Z.zero n).im-s)
  rw [←plot_crit,critPt_eta (root_re rh (Z.mem_strip n))] at hz'
  unfold keep exterior
  simp only [mem_posNum_iff]
  split_ifs
  · simp
  rw [sub_zero]
  apply hz'.trans
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [sq_nonneg ((Z.zero n).im-s)]

theorem explicit_local (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X x : ℝ, 1 ≤ X → 1 ≤ x → x ≤ X →
      ∀ s ∈ Icc X (2*X),
      ‖primes x (-s) + actual Z (log x) X s‖ ≤ C*(L X/X) := by
  obtain ⟨B,hB,hb⟩ := tail_est Z rh
  obtain ⟨D,_,hd⟩ := zero_cauchy_sum_le Z rh
  refine ⟨138 + 156*B,by positivity,?_⟩
  intro X x hX hx hxx s h
  have hp : 0 < X := by linarith
  have hs : 0 < s := hp.trans_le h.1
  have hL := L_one hX
  obtain ⟨hz,_,he⟩ := formula Z hx (-s)
  have hr := truncate Z rh (log_nonneg hx) X s (hd s).1 hz
  have hu := hb (3*X) (by linarith) s ⟨hs.le,by linarith [h.2]⟩
  have hr' : ‖(∑' n, plot (log x) (-s) (Z.zero n)) - actual Z (log x) X s‖ ≤
      12 * (B * (6*L X/X + 6*L X/X + L X/X)) := by
    apply hr.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply hu.trans
    apply mul_le_mul_of_nonneg_left _ hB.le
    have ha : 0 ≤ 6*L X := by linarith
    exact add_le_add (add_le_add
      (div_le_div₀ (by linarith [h.1]) (L_bound hX) hp (by linarith [h.1]))
      (div_le_div₀ (by linarith [h.2]) (L_bound hX) hp (by linarith [h.2])))
      (div_le_div₀ (by linarith) hL hp (by linarith))
  have ha := (pole_sharp hx (hX.trans h.1) (hxx.trans h.1)).trans
    (div_le_div_of_nonneg_left (by norm_num) hp h.1)
  have ht := (triv_total hx hs).trans
    (div_le_div_of_nonneg_left (by norm_num) hp h.1)
  rw [he,show ∀ a b c d : ℂ, a-b-c+d = a-c-(b-d) by intros; ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add ha ht)) hr').trans
  field_simp
  linarith

theorem explicit_avg (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X x : ℝ, 1 ≤ X → 1 ≤ x → x ≤ X →
      ‖pavg X x + smeared Z X x‖ ≤ C*L X := by
  obtain ⟨B,hB,hb⟩ := explicit_local Z rh
  refine ⟨30*B,by positivity,?_⟩
  intro X x hX hx hxx
  have hp : 0 < X := by linarith
  have hi : Continuous (fun s => kernel X x s*primes x (-s)) :=
    (kernel_cont X x).mul ((primes_cont x).comp continuous_id.neg)
  have hj : Continuous (fun s => kernel X x s*actual Z (log x) X s) :=
    (kernel_cont X x).mul (actual_cont Z rh (log_nonneg hx) X)
  rw [pavg,smeared,←intervalIntegral.integral_add (hi.intervalIntegrable _ _)
    (hj.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=30*(B*(L X/X))) ?_).trans_eq
  · rw [show 2*X-X=X by ring,abs_of_pos hp]
    field_simp
  · intro t ht
    rw [Set.uIoc_of_le (by linarith : X ≤ 2*X)] at ht
    rw [←mul_add,norm_mul]
    exact mul_le_mul (kernel_upper hp x ⟨ht.1.le,ht.2⟩)
      (hb X x hX hx hxx t ⟨ht.1.le,ht.2⟩) (norm_nonneg _) (by norm_num)

theorem landau_base (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X x : ℝ, 1 ≤ X → 1 ≤ x → x ≤ X →
      ‖pavg X x + (mainScale x:ℂ) * zsum rh X x‖ ≤ C*(L X)^2 := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,ha⟩ := explicit_avg Z rh
  obtain ⟨B,hB,hb⟩ := smeared_bound Z rh
  refine ⟨A+B,by positivity,?_⟩
  intro X x hX hx hxx
  rw [show ∀ a c : ℂ, a+c = a+smeared Z X x-(smeared Z X x-c) by intros; ring, add_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((ha X x hX hx hxx).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [L_one hX]) hA.le)) (hb X x hX hx)

end MBR
end
