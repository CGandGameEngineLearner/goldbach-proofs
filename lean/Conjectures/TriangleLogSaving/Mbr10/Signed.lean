import Conjectures.TriangleLogSaving.Mbr10.BandCount
import Conjectures.TriangleLogSaving.Mbr10.Moments

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset MBarLog GoldbachR581
open scoped Classical ComplexConjugate RealInnerProductSpace
noncomputable section
namespace MBR.Band

variable {K : ℕ}

def line (c : Freq K → ℂ) (x : ℝ) :=
  ∑ i, (c i * wave (freq i) x).re

def delta (c : Freq K → ℂ) (i : Freq K) := c i * freq i * Complex.I

def signed (a : Axis K) := if a.2 then freq a.1 else -freq a.1

def doubled (c : Freq K → ℂ) (a : Axis K) := if a.2 then c a.1 else conj (c a.1)

theorem freq_inj : Function.Injective (@freq K) := by
  intro i j hij
  have hi : 0 < (i.val:ℝ) := by linarith [(grid_range i.property).1]
  have hj : 0 < (j.val:ℝ) := by linarith [(grid_range j.property).1]
  exact Subtype.ext (Nat.cast_injective (R:=ℝ) (log_injOn_pos hi hj hij))

theorem signed_inj : Function.Injective (@signed K) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hi := (freq_range i).1
  have hj := (freq_range j).1
  cases b <;> cases c <;> simp [signed] at h ⊢
  · exact freq_inj h
  · linarith
  · linarith
  · exact freq_inj h

theorem signed_range (a : Axis K) : |signed a| ≤ log K := by
  obtain ⟨i,b⟩ := a
  obtain ⟨h,h'⟩ := freq_range i
  cases b <;> simpa [signed,abs_neg,abs_of_pos h] using h'

theorem signed_axis (c : Freq K → ℂ) (x : ℝ) :
    ePoly univ signed (doubled c) (verticalPoint 0 x) = ((2 * line c x : ℝ):ℂ) := by
  rw [ePoly,Fintype.sum_prod_type,line,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,←Complex.add_conj]
  change c i * Complex.exp ((freq i:ℂ) * verticalPoint 0 x) +
    conj (c i) * Complex.exp (((-freq i:ℝ):ℂ) * verticalPoint 0 x) = _
  simp only [verticalPoint,Complex.ofReal_zero,zero_add,wave,map_mul,←Complex.exp_conj,
    Complex.ofReal_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg]
  simp [mul_assoc]

theorem line_deriv (c : Freq K → ℂ) (x : ℝ) :
    HasDerivAt (line c) (line (delta c) x) x := by
  unfold line
  apply HasDerivAt.fun_sum
  intro i _
  let f (z : ℂ) := c i * Complex.exp ((freq i:ℂ) * z * Complex.I)
  have hd : HasDerivAt f (delta c i * wave (freq i) x) (x:ℂ) := by
    have hh := ((((hasDerivAt_id' (x:ℂ)).const_mul (freq i:ℂ)).mul_const
      Complex.I).cexp).const_mul (c i)
    unfold f
    convert hh using 1
    rw [delta,wave,Complex.ofReal_mul]
    ring
  simpa only [f,wave,Complex.ofReal_mul] using hd.real_of_complex

theorem line_cont (c : Freq K → ℂ) : Continuous (line c) :=
  continuous_iff_continuousAt.mpr fun x => (line_deriv c x).continuousAt

theorem moment_line (w : V (Axis K)) :
    ∃ c : Freq K → ℂ, ∀ x, ⟪w,moment K x⟫ = line c x := by
  refine ⟨fun i => polar w i * ((fracFreq i)⁻¹:ℝ),?_⟩
  intro x
  simp only [moment,pairC_inner,line,mul_assoc]

theorem line_roots (hK : 2 ≤ K) (c : Freq K → ℂ) (hne : line c ≠ 0)
    (t : Finset ℝ) (ht : ∀ x ∈ t, x ∈ Set.Icc (ht K) (2*ht K) ∧ line c x = 0) :
    2*π*t.card ≤ 2*(2*(K:ℝ))*π + 2*(log K+1)*(MBR.ht K+2) := by
  have hn : ePoly univ signed (doubled c) ≠ 0 := by
    intro h
    apply hne
    funext x
    have he := signed_axis c x
    rw [h] at he
    simpa using he.symm
  have hT := ht_pos (by omega : 0 < K)
  have hl : 0 ≤ log K := log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hu := count (s:=univ) hT hl signed_inj.injOn hn (fun i _ => signed_range i) t
    (fun x hx => ⟨(ht x hx).1,by rw [signed_axis,(ht x hx).2,mul_zero,Complex.ofReal_zero]⟩)
  apply hu.trans
  rw [card_univ]
  have := axis_size K
  gcongr

end MBR.Band
end
