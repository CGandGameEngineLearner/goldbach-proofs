import Conjectures.TriangleLogSaving.Mbr10.Phase

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset
open scoped Classical
noncomputable section
namespace MBR

abbrev Form (ι : Type) := ι → Act → ι → Act → ℝ

def response (A : Act → Act → ℝ) (b j k : Bool) :=
  A (some (b,j)) (some (b,k)) - A (some (b,j)) none -
    A none (some (b,k)) + A none none

def cross {ι : Type} (A : Form ι) (b : Bool) (i r : ι) (j k : Bool) :=
  response (fun o v => A i o r v) b j k

def block {ι : Type} (A : Form ι) (b : Bool) (S U : Finset ι) (j k : Bool) :=
  ∑ i ∈ S, ∑ r ∈ U, cross A b i r j k

theorem response_diff {A F : Act → Act → ℝ} {C : ℝ}
    (h : ∀ u v, |A u v - F u v| ≤ C) (b j k : Bool) :
    |response A b j k - response F b j k| ≤ 4*C := by
  have h₁ := abs_le.mp (h (some (b,j)) (some (b,k)))
  have h₂ := abs_le.mp (h (some (b,j)) none)
  have h₃ := abs_le.mp (h none (some (b,k)))
  have h₄ := abs_le.mp (h none none)
  rw [response,response,abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2]

namespace Kernel

variable {ι : Type}

def matrix (T : ℝ) (x : ι → Act → ℝ) : Form ι :=
  fun i u r v => entry T (x i u) (x r v)

def crude (a : ℝ) (w : ℂ) (u v : Act) :=
  (w * (multiplier a u * multiplier a v)).re

theorem crude_response (a : ℝ) (w : ℂ) (b j k : Bool) :
    response (crude a w) b j k = (w * (diff a b j * diff a b k)).re := by
  simp only [response,crude,mult_none,←Complex.sub_re,←Complex.add_re,diff]
  congr 1
  ring

def Aligned (T a : ℝ) (z : ι → ℝ) (x : ι → Act → ℝ) (D : Finset ι) :=
  ∀ i ∈ D, ∀ u, x i u = shift T a (z i) u ∧ x i u ∈ Set.Icc T (2*T) ∧
    |x i u-z i| ≤ width a

theorem align_menu [DecidableEq ι] {K : ℕ} {d B c : ℝ} {z : ι → ℝ} {U S R D : Finset ι}
    (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) (hw : 1/log (ht K) ≤ width (d/4)) (hs : D ⊆ S) :
    Aligned (ht K) (d/4) z (menu (ht K) (d/4) S z) D := by
  intro i hi o
  have hp := menu_bounds h hd hd' hK hL i (h.moving (hs hi)) o
  exact ⟨ite_eq_left (hs hi),⟨hp.1.1,hp.1.2.le⟩,hp.2.trans hw⟩

theorem Aligned.mem {T a : ℝ} {z : ι → ℝ} {x : ι → Act → ℝ} {D : Finset ι}
    (h : Aligned T a z x D) {i : ι} (hi : i ∈ D) : z i ∈ Set.Icc T (2*T) := by
  obtain ⟨he,hy,_⟩ := h i hi none
  rwa [he,shift_none] at hy

theorem approx_entry {T a : ℝ} (ht : 2 ≤ T) {z : ι → ℝ} {x : ι → Act → ℝ}
    {D : Finset ι} (h : Aligned T a z x D) {i r : ι} (hi : i ∈ D) (hr : r ∈ D)
    {y w : ℝ} (hy : y ∈ Set.Icc T (2*T)) (hw : w ∈ Set.Icc T (2*T))
    (hy' : |z i-y| ≤ width a) (hw' : |z r-w| ≤ width a) (o v : Act) :
    |matrix T x i o r v - crude a (amp T y w * (osc T (z i)*osc T (z r))) o v| ≤
      280 * width a := by
  obtain ⟨hi',hu,hui⟩ := h i hi o
  obtain ⟨hr',hv,hvr⟩ := h r hr v
  have hh := amp_lip ht hu hy hv hw
  have h₁ := (abs_sub_le (x i o) (z i) y).trans (add_le_add hui hy')
  have h₂ := (abs_sub_le (x r v) (z r) w).trans (add_le_add hvr hw')
  have he : amp T y w * (osc T (z i)*osc T (z r)) * (multiplier a o * multiplier a v) =
      amp T y w * (osc T (x i o)*osc T (x r v)) := by
    rw [hi',hr',osc_shift (by linarith : 1 < T),osc_shift (by linarith : 1 < T)]
    ring
  rw [matrix,entry,raw,crude,he,←Complex.sub_re,←sub_mul]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,norm_mul,osc_norm,osc_norm,mul_one,mul_one]
  linarith

theorem approx_cross {T a : ℝ} (ht : 2 ≤ T) {z : ι → ℝ} {x : ι → Act → ℝ}
    {D : Finset ι} (h : Aligned T a z x D) {i r : ι} (hi : i ∈ D) (hr : r ∈ D)
    {y w : ℝ} (hy : y ∈ Set.Icc T (2*T)) (hw : w ∈ Set.Icc T (2*T))
    (hy' : |z i-y| ≤ width a) (hw' : |z r-w| ≤ width a) (b j k : Bool) :
    |cross (matrix T x) b i r j k -
      (amp T y w * (osc T (z i)*osc T (z r)) * (diff a b j * diff a b k)).re| ≤
      1120 * width a := by
  rw [cross,←crude_response]
  have hh := response_diff (A:=fun o v => matrix T x i o r v)
    (approx_entry ht h hi hr hy hw hy' hw') b j k
  exact hh.trans (by linarith)

end Kernel
end MBR
end
