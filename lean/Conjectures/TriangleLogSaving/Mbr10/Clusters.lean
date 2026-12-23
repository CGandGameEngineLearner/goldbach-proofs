import Conjectures.TriangleLogSaving.Mbr10.Envelope
import Conjectures.TriangleLogSaving.Mbr10.Fractional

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

namespace Kernel
def coord (b : Bool × Bool) (z : ℂ) :=
  let x := if b.1 then z.re else z.im
  if b.2 then x else -x

theorem coord_le (b : Bool × Bool) (z : ℂ) : coord b z ≤ ‖z‖ := by
  rcases b with ⟨p,q⟩
  cases p <;> cases q <;> simp [coord] <;>
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1,(abs_le.mp (Complex.abs_re_le_norm z)).2,
      (abs_le.mp (Complex.abs_im_le_norm z)).1,(abs_le.mp (Complex.abs_im_le_norm z)).2]

theorem coord_big (z : ℂ) : ∃ b, ‖z‖ ≤ 2 * coord b z := by
  by_contra! h
  have h1 : 2*|z.re| < ‖z‖ := by
    rcases le_total 0 z.re with hh|hh
    · rw [abs_of_nonneg hh]
      exact h (true,true)
    · rw [abs_of_nonpos hh]
      exact h (true,false)
  have h2 : 2*|z.im| < ‖z‖ := by
    rcases le_total 0 z.im with hh|hh
    · rw [abs_of_nonneg hh]
      exact h (false,true)
    · rw [abs_of_nonpos hh]
      exact h (false,false)
  linarith [Complex.norm_le_abs_re_add_abs_im z]

variable {ι : Type}

theorem coord_sum (b : Bool × Bool) (w : ι → ℂ) (S : Finset ι) :
    coord b (∑ i ∈ S, w i) = ∑ i ∈ S, coord b (w i) := by
  obtain ⟨p,q⟩ := b
  cases p <;> cases q <;> simp [coord,Complex.re_sum,Complex.im_sum,sum_neg_distrib]

theorem colorful (D : Finset ι) (z : ι → ℝ) {T : ℝ}
    (hT : 1 < T) (hD : 3/100 * mass T ≤ D.card) :
    ∃ E : Finset ι, E ⊆ D ∧ 1/2000 * (T*log T) ≤ E.card ∧
      ∀ S ⊆ E, (S.card:ℝ) ≤ 2*‖∑ i ∈ S, osc T (z i)‖ := by
  choose b hb using fun i => coord_big (osc T (z i))
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b:=(D.card:ℝ)/4) (s:=D) (t:=univ) (f:=b) (fun _ _ => mem_univ _) univ_nonempty
    (by simp [nsmul_eq_mul,Fintype.card_prod]; linarith)
  refine ⟨D.filter (fun i => b i = v),filter_subset _ _,?_,?_⟩
  · refine le_trans ?_ hv
    rw [←mass_id]
    nlinarith [mul_le_mul_of_nonneg_right pi_lt_four.le (mass_pos hT).le,mass_pos hT]
  · intro S hs
    apply le_trans _ (mul_le_mul_of_nonneg_left (coord_le v _) (by norm_num : (0:ℝ) ≤ 2))
    rw [coord_sum,mul_sum]
    calc
      _ = ∑ _i ∈ S, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have hh := hb i
        rwa [osc_norm,(mem_filter.mp (hs hi)).2] at hh

end Kernel

namespace Clusters
variable {ι : Type}

def rate (δ : ℝ) := 1/(10000*(2/δ+1))

def num (B : ℝ) := 1/(10000*B)

theorem rate_pos {δ : ℝ} (hd : 0 < δ) : 0 < rate δ := by unfold rate; positivity
theorem num_pos {B : ℝ} (hb : 0 < B) : 0 < num B := by unfold num; positivity

def bucket (δ y : ℝ) := ⌊y/δ⌋₊
def bins (T δ : ℝ) := range (bucket δ (2*T)+1)
def part (E : Finset ι) (z : ι → ℝ) (δ : ℝ) (j : ℕ) :=
  E.filter fun i => bucket δ (z i) = j
def big (E : Finset ι) (z : ι → ℝ) (T δ : ℝ) :=
  (bins T δ).filter fun j => rate δ * log T ≤ (part E z δ j).card

theorem part_range {E : Finset ι} {z : ι → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hz : ∀ i ∈ E, 0 ≤ z i) {i : ι} {j : ℕ} (hi : i ∈ part E z δ j) :
    j * δ ≤ z i ∧ z i < j*δ+δ := by
  obtain ⟨h,rfl⟩ := mem_filter.mp hi
  have hu := Nat.lt_floor_add_one (z i / δ)
  have hl := Nat.floor_le (div_nonneg (hz i h) hd.le)
  refine ⟨(le_div_iff₀ hd).mp hl,?_⟩
  unfold bucket
  linarith [(div_lt_iff₀ hd).mp hu]

theorem part_dist {E : Finset ι} {z : ι → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hz : ∀ i ∈ E, 0 ≤ z i) {i k : ι} {j : ℕ}
    (hi : i ∈ part E z δ j) (hk : k ∈ part E z δ j) : |z i-z k| ≤ δ := by
  obtain ⟨h1,h2⟩ := part_range hd hz hi
  obtain ⟨h3,h4⟩ := part_range hd hz hk
  rw [abs_le]; constructor <;> linarith

theorem part_size {E : Finset ι} {z : ι → ℝ} {δ B : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (hz : ∀ i ∈ E, 0 ≤ z i) (hl : Local z E B) (j : ℕ) : ((part E z δ j).card:ℝ) ≤ B := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hl (j*δ))
  intro i hi
  have hh := part_range hd hz hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,hh.1,by linarith [hh.2]⟩

theorem bins_size {δ T : ℝ} (hT : 1 < T) (hd : 0 < δ) :
    ((bins T δ).card:ℝ) ≤ (2/δ+1)*T := by
  have ht : 0 ≤ T := by linarith
  rw [bins,card_range,Nat.cast_add,Nat.cast_one,bucket,add_mul,one_mul,div_mul_eq_mul_div]
  linarith [Nat.floor_le (show 0 ≤ 2*T/δ by positivity)]

end Clusters
end MBR
end
