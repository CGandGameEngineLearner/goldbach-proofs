import Conjectures.TriangleLogSaving.Mbr10.Mix
import Conjectures.TriangleLogSaving.Mbr10.Sites

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

abbrev Act := Option (Bool × Bool)

def step (a : ℝ) (b : Bool) := if b then a else -a

def offset (a : ℝ) (o : Act) := match o with
  | none => 0
  | some (b,true) => step a b
  | some (b,false) => 2 * step a b

def shift (T a z : ℝ) (o : Act) := z + offset a o / log T

theorem offset_cap {a : ℝ} (ha : 0 < a) (o : Act) : |offset a o| ≤ 2*a := by
  rcases o with _|⟨b,j⟩
  · simp [offset,ha.le]
  cases b <;> cases j <;> simp [offset,step,abs_of_pos ha] <;> linarith

theorem shift_none (T a z : ℝ) : shift T a z none = z := by simp [shift,offset]

theorem shift_le {a T : ℝ} (ha : 0 < a) (ht : 1 < T) (z : ℝ) (o : Act) :
    |shift T a z o - z| ≤ 2*a/log T := by
  rw [shift,add_sub_cancel_left,abs_div,abs_of_pos (log_pos ht)]
  exact div_le_div_of_nonneg_right (offset_cap ha o) (log_pos ht).le

def jump (K : ℕ) (a z : ℝ) (b : Bool) :=
  moment K (shift (ht K) a z (some (b,true))) +
    moment K (shift (ht K) a z (some (b,false))) - (2:ℝ) • moment K z

theorem fall {f : ℝ → ℝ} {x y z : ℝ} (h : f x + f y - 2*f z < 0) :
    f x < f z ∨ f y < f z := by by_contra! h'; linarith [h'.1,h'.2]

theorem peak_of_drop {K : ℕ} {a z : ℝ} (ha : 0 < a) (hK : 2 ≤ K)
    (w : V (Axis K)) (hw : ∀ b, ⟪w,jump K a z b⟫ < 0) :
    Band.Peak (fun x => ⟪w,moment K x⟫) (2*a/log (ht K)) z := by
  have hL := log_pos (ht_gt hK)
  have hr : 0 < a / log (ht K) := by positivity
  have hv (b : Bool) := hw b
  simp only [jump,inner_sub_right,inner_add_right,real_inner_smul_right] at hv
  have he : 2*a/log (ht K) = 2*(a/log (ht K)) := by ring
  have hx : -a/log (ht K) = -(a/log (ht K)) := by ring
  have hy : 2*(-a)/log (ht K) = -(2*(a/log (ht K))) := by ring
  constructor
  · rcases fall (f:=fun x => ⟪w,moment K x⟫) (hv false) with h|h
    · exact ⟨shift (ht K) a z (some (false,true)),by change z + (-a) / log (ht K) ∈ Set.Ico (z-2*a/log (ht K)) z; constructor <;> linarith,h⟩
    · exact ⟨shift (ht K) a z (some (false,false)),by change z + (2*(-a)) / log (ht K) ∈ Set.Ico (z-2*a/log (ht K)) z; constructor <;> linarith,h⟩
  · rcases fall (f:=fun x => ⟪w,moment K x⟫) (hv true) with h|h
    · exact ⟨shift (ht K) a z (some (true,true)),by change z + (a) / log (ht K) ∈ Set.Ioc z (z+2*a/log (ht K)); constructor <;> linarith,h⟩
    · exact ⟨shift (ht K) a z (some (true,false)),by change z + (2*a) / log (ht K) ∈ Set.Ioc z (z+2*a/log (ht K)); constructor <;> linarith,h⟩

variable {ι : Type} [DecidableEq ι] {K : ℕ} {d B c : ℝ}
  {z : ι → ℝ} {U S R : Finset ι}

theorem mass_moves (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) (hg : Band.GoodCount K) :
    ∃ u : ι → Bool → ℝ, (∀ i b, 0 ≤ u i b ∧ u i b ≤ 1) ∧
      8/100*mass (ht K) ≤ ∑ i ∈ S, ∑ b, u i b ∧
      (∑ i ∈ S, ∑ b, u i b • jump K (d/4) (z i) b) = 0 := by
  apply split_mix S (fun i => jump K (d/4) (z i))
  intro w
  let W := S.filter fun i => ∀ b, ⟪w,jump K (d/4) (z i) b⟫ < 0
  have hs : W ⊆ S := filter_subset _ _
  let r := 2*(d/4)/log (ht K)
  have hsp : Spaced z W (2*r) := by
    rw [show 2*r = d/log (ht K) by unfold r; ring]
    exact h.spaced.mono hs
  have hr : r ≤ 1 := (div_le_iff₀ (log_pos (ht_gt hK))).mpr (by linarith)
  have hb (i : ι) (hi : i ∈ W) : z i ∈ Set.Icc (ht K+r) (2*ht K-r) := by
    obtain ⟨ha,ha'⟩ := h.buffer i (mem_union_left _ (hs hi))
    exact ⟨by linarith,by linarith⟩
  have hw := hg ι W z r hsp hb w
    (fun i hi => peak_of_drop (by positivity) hK w (mem_filter.mp hi).2)
  exact hw.trans (by linarith [h.number])

def allowance (B : ℝ) := 1/(1000*(B+1))

theorem allowance_pos {B : ℝ} (hB : 0 < B) : 0 < allowance B := by
  unfold allowance
  positivity

theorem allowance_small {B : ℝ} (hB : 0 < B) : allowance B ≤ 1 := by
  unfold allowance
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

theorem count_active {s : Finset ι} {u : ι → ℝ} (hu : ∀ i, u i ≤ 1)
    {a : ℝ} (ha : 0 < a) :
    (∑ i ∈ s, u i) ≤ ((s.filter fun i => a ≤ u i).card:ℝ) + s.card*a := by
  rw [←sum_boole,←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  next => linarith [hu i]
  next h => linarith

theorem active_sign (h : Sites K d B c z U S R) (hB : 0 < B) (hK : 2 ≤ K)
    {u : ι → Bool → ℝ} (hu : ∀ i b, 0 ≤ u i b ∧ u i b ≤ 1)
    (hu' : 8/100*mass (ht K) ≤ ∑ i ∈ S, ∑ b, u i b) :
    ∃ b : Bool, 3/100*mass (ht K) ≤ ((S.filter fun i => allowance B ≤ u i b).card:ℝ) := by
  have hm := mass_pos (ht_gt hK)
  have hcard : (S.card:ℝ) ≤ 8*B*mass (ht K) := by
    refine (Nat.cast_le.mpr (card_le_card h.moving)).trans (h.count.trans ?_)
    rw [←mass_id]
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le (show 0 ≤ B * mass (ht K) by positivity)]
  have ha : S.card * allowance B ≤ 1/100*mass (ht K) := by
    rw [allowance,←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    nlinarith
  simp only [Fintype.sum_bool,sum_add_distrib] at hu'
  by_contra! hn
  have hi (b : Bool) := count_active (s:=S) (u:=fun i => u i b)
    (fun i => (hu i b).2) (allowance_pos hB)
  linarith [hi true,hi false,hn true,hn false]

end MBR
end
