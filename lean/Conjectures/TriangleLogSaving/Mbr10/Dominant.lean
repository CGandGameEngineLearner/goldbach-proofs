import Conjectures.TriangleLogSaving.Mbr10.Angle

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset GoldbachR581
open scoped Classical Topology
noncomputable section
namespace MBR.Band

variable {ι : Type}

def LowerTerms (s : Finset ι) (fq : ι → ℝ) (i : ι) (l : Filter ℝ) :=
  ∀ j ∈ s, j ≠ i → Tendsto (fun x => (fq j-fq i)*x) l atBot

theorem dominant {s : Finset ι} {fq : ι → ℝ} {i : ι} {l : Filter ℝ} (hi : i ∈ s)
    (h : LowerTerms s fq i l) (c : ι → ℂ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ x in l, ∀ y : ℝ, ‖ePoly s fq c (verticalPoint x y) /
      Complex.exp ((fq i:ℂ)*verticalPoint x y) - c i‖ < δ := by
  let r (j : ι) (x : ℝ) := ‖c j‖ * exp ((fq j-fq i)*x)
  have hlim : Tendsto (fun x => ∑ j ∈ s.erase i, r j x) l (𝓝 0) := by
    have hh (j : ι) (hj : j ∈ s.erase i) : Tendsto (r j) l (𝓝 0) := by
      obtain ⟨hji,hj'⟩ := mem_erase.mp hj
      simpa [r,Function.comp_def] using
        (tendsto_exp_atBot.comp (h j hj' hji)).const_mul ‖c j‖
    simpa using tendsto_finsetSum (f:=r) (a:=fun _ => (0:ℝ)) (s.erase i) hh
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with x hx y
  let z := verticalPoint x y
  let E := Complex.exp ((fq i:ℂ)*z)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  change ‖ePoly s fq c z / E - c i‖ < δ
  rw [ePoly,←add_sum_erase _ _ hi,add_div,mul_div_cancel_right₀ _ hE,add_sub_cancel_left,sum_div]
  apply lt_of_le_of_lt (norm_sum_le_of_le _ ?_) hx
  intro j _
  rw [mul_div_assoc]
  unfold E
  rw [←Complex.exp_sub,←sub_mul,←Complex.ofReal_sub,norm_mul,Complex.norm_exp]
  simp [z,r,Complex.mul_re]

theorem sub_dominant (s : Finset ι) (fq : ι → ℝ) (c : ι → ℂ) (z : ℂ) (r : ℝ) :
    ePoly s fq (fun j => c j * ((fq j:ℂ) - r)) z =
      deriv (ePoly s fq c) z - (r:ℂ)*ePoly s fq c z := by
  rw [(ePoly_deriv s fq c z).deriv,ePoly,ePoly,ePoly,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

def Far (f : ℂ → ℂ) (A x : ℝ) :=
  ∀ y : ℝ, f (verticalPoint x y) ≠ 0 ∧ ‖logDeriv f (verticalPoint x y)‖ ≤ A

theorem far_side {s : Finset ι} {fq : ι → ℝ} {c : ι → ℂ} {i : ι} {l : Filter ℝ}
    (hi : i ∈ s) (h : LowerTerms s fq i l) (hc : c i ≠ 0) {A ε : ℝ}
    (ha : |fq i| ≤ A) (he : 0 < ε) :
    ∀ᶠ x in l, Far (ePoly s fq c) (A+ε) x := by
  have hp : 0 < ‖c i‖ := norm_pos_iff.mpr hc
  let d (j : ι) := c j * ((fq j:ℂ) - fq i)
  filter_upwards [dominant hi h c (show 0 < ‖c i‖/2 by positivity),
      dominant hi h d (show 0 < ε*(‖c i‖/2) by positivity)] with x h₁ h₂ y
  let z := verticalPoint x y
  let E := Complex.exp ((fq i:ℂ)*z)
  let f := ePoly s fq c
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  have hlo : ‖c i‖/2 < ‖f z / E‖ := by
    have hh : ‖f z / E - c i‖ < ‖c i‖/2 := h₁ y
    rw [norm_sub_rev] at hh
    linarith [norm_sub_norm_le (c i) (f z / E)]
  have hn : f z ≠ 0 := by
    intro hh
    rw [hh,zero_div,norm_zero] at hlo
    linarith
  refine ⟨hn,?_⟩
  have hsmall : ‖ePoly s fq d z / E‖ < ε*(‖c i‖/2) := by
    have hh : ‖ePoly s fq d z / E - d i‖ < ε*(‖c i‖/2) := h₂ y
    rwa [show d i = 0 by simp [d],sub_zero] at hh
  have heq : logDeriv f z - (fq i:ℂ) = ePoly s fq d z / E / (f z / E) := by
    unfold d
    rw [sub_dominant,logDeriv_apply]
    change deriv f z / f z - _ = (deriv f z - _ * f z) / E / (f z / E)
    field_simp
    <;> ring
  have hu : ‖logDeriv f z - (fq i:ℂ)‖ ≤ ε := by
    rw [heq,norm_div,div_le_iff₀ (lt_trans (by positivity) hlo)]
    exact (hsmall.trans (mul_lt_mul_of_pos_left hlo he)).le
  have ht := norm_le_norm_sub_add (logDeriv f z) (fq i:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  change ‖logDeriv f z‖ ≤ _
  linarith

theorem two_sides {s : Finset ι} {fq : ι → ℝ} {c : ι → ℂ} {A ε : ℝ}
    (hs : s.Nonempty) (hinj : Set.InjOn fq s)
    (hc : ∀ i ∈ s, c i ≠ 0) (ha : ∀ i ∈ s, |fq i| ≤ A) (he : 0 < ε) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (∀ x ≤ a, Far (ePoly s fq c) (A+ε) x) ∧
      ∀ x ≥ b, Far (ePoly s fq c) (A+ε) x := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s fq hs
  obtain ⟨j,hj,hmax⟩ := exists_max_image s fq hs
  have hl : LowerTerms s fq i atBot := by
    intro k hk hne
    exact tendsto_id.const_mul_atBot (sub_pos.mpr
      (lt_of_le_of_ne (hmin k hk) (fun heq => hne (hinj hk hi heq.symm))))
  have hr : LowerTerms s fq j atTop := by
    intro k hk hne
    exact tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr
      (lt_of_le_of_ne (hmax k hk) (fun heq => hne (hinj hk hj heq))))
  obtain ⟨a,h₁⟩ := eventually_atBot.mp (far_side hi hl (hc i hi) (ha i hi) he)
  obtain ⟨b,h₂⟩ := eventually_atTop.mp (far_side hj hr (hc j hj) (ha j hj) he)
  exact ⟨min a (-1),max b 1,lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    fun x hx => h₁ x (hx.trans (min_le_left _ _)),fun x hx => h₂ x ((le_max_left _ _).trans hx)⟩

end MBR.Band
end
