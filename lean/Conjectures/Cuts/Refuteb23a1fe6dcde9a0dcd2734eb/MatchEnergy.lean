import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchShort

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Separate the diagonal and retain the actual multiplicity of each motion in its cost.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spin

open Motion Shade Spatial
variable {P E X Y : Finset ℂ} {i : Bool} {g : Motion}
  {A : Finset Comparison} {z : Comparison} {a v l r : ℝ} {k' d U : ℕ}

theorem thick_restricted {R : ℂ → ℂ → Prop} (hz : z ∈ All P) (hc : Fits R z)
    (hw : 24/(d:ℝ) ≤ r) (ha : 0 < a)
    (hm : U ≤ (restricted R i P z d).card)
    (he : (freq (!i) P (move (!i) z):ℝ)*(4*r) ≤ a*U) (hr : 0 < r) :
    Thick (kept R (!i) P (move (!i) z)) r a z.1 := by
  refine ⟨fits_mem hz hc _,?_⟩
  apply le_trans (b := (freq (!i) P (move (!i) z):ℝ)*(4*r))
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (by positivity)
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply Nat.cast_le.mpr
  apply hm.trans
  apply card_le_card
  intro x hx
  obtain ⟨hx,hm⟩ := mem_filter.mp hx
  obtain ⟨hd,hv⟩ := mem_filter.mp (strip_subset hz hw hx)
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hm⟩,hv⟩

set_option maxHeartbeats 2000000 in
theorem energy_split (he : E ⊆ P) (hr : 0 < r) (ha : 0 ≤ a) (hv : 0 < v) :
    Shade.energy E r a ≤ (E.card:ℝ) / r + ((Near.pairs E E v).card:ℝ) / r +
      ∑ p ∈ P.offDiag, toll a (max v (lengthOf p)) := by
  let f (p : Segment) := toll a (max v (lengthOf p))
  let N := E.offDiag.filter fun p => lengthOf p ≤ v
  have hN : N ⊆ Near.pairs E E v := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hp
    exact Near.mem_pairs.mpr ⟨hx,hy,hp'⟩
  have hd : E.offDiag ⊆ P.offDiag := by
    intro p hp
    obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨he hx,he hy,hn⟩
  have hf (p : Segment) : 0 ≤ f p := toll_nonneg ha (hv.trans_le (le_max_left ..))
  apply (Shade.energy_le E hr ha hr le_rfl).trans
  rw [add_assoc]
  apply add_le_add_right
  calc
    _ ≤ ∑ p ∈ E.offDiag, ((if lengthOf p ≤ v then 1/r else 0) + f p) := by
      apply sum_le_sum
      intro p _
      split_ifs with h
      · exact (min_le_left ..).trans ((one_div_le_one_div_of_le hr (le_max_left ..)).trans
          (le_add_of_nonneg_right (hf p)))
      · rw [zero_add]
        exact toll_anti ha (hv.trans_le (le_max_left ..))
          (max_le ((le_of_not_ge h).trans (le_max_right ..)) (le_max_right ..))
    _ = (N.card:ℝ)/r + ∑ p ∈ E.offDiag, f p := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := add_le_add (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hN)) hr.le)
      (sum_le_sum_of_subset_of_nonneg hd (fun p _ _ => hf p))

def localBill (i : Bool) (P X Y : Finset ℂ) (g : Motion) (k' : ℕ) (v l a : ℝ) :=
  14*((fiber i (All P) g).card:ℝ)/l + tollSum (fiber i (All P) g) v a +
    (3*k'/l)*(((closeDom i P X Y g v).card:ℝ) + (closeDom i P Y X g v).card)

theorem localBill_nn (i : Bool) (P X Y : Finset ℂ) (g : Motion) (k' : ℕ)
    (hv : 0 < v) (hl : 0 < l) (ha : 0 < a) : 0 ≤ localBill i P X Y g k' v l a := by
  have ht : 0 ≤ tollSum (fiber i (All P) g) v a :=
    sum_nonneg fun _ _ => toll_nonneg ha.le (hv.trans_le (le_max_left ..))
  unfold localBill
  positivity

set_option maxHeartbeats 2000000 in
theorem local_energy (X Y : Finset ℂ) (hg : ‖g.u‖ = 1) (h2 : 2 ≤ freq i P g)
    (hk : (freq i P g:ℝ) ≤ k') (hv : 0 < v) (hl : 0 < l) (ha : 0 < a) :
    Shade.energy (kept (switches X Y) i P g) (l/freq i P g) a ≤
      localBill i P X Y g k' v l a := by
  let m : ℝ := freq i P g
  let E := kept (switches X Y) i P g
  let w : ℝ := ((closeDom i P X Y g v).card:ℝ) + (closeDom i P Y X g v).card
  have hm : 0 < m := Nat.cast_pos.mpr (by omega)
  have he : E ⊆ dom i P g := filter_subset ..
  have he' : (E.card:ℝ) ≤ m := Nat.cast_le.mpr (card_le_card he)
  have hp : ((Near.pairs E E v).card:ℝ) ≤ 3*(2*m+w) := by
    unfold E m w
    exact_mod_cast switch_pairs i P X Y g hv.le
  have hsq : m^2 ≤ 2*((fiber i (All P) g).card:ℝ) := fiber_sq P i hg h2
  have hw : 0 ≤ w := by unfold w; positivity
  have hm' : m ≤ k' := hk
  unfold localBill
  rw [fiber_toll P i hg,add_right_comm]
  apply (energy_split he (div_pos hl hm) ha.le hv).trans
  apply add_le_add_left
  calc
    _ ≤ m/(l/m) + (3*(2*m+w))/(l/m) := by
      exact add_le_add (div_le_div_of_nonneg_right he' (by positivity))
        (div_le_div_of_nonneg_right hp (by positivity))
    _ = 7*m^2/l + (3*m/l)*w := by field_simp; ring
    _ ≤ _ := by
      refine add_le_add (div_le_div_of_nonneg_right (by linarith only [hsq]) hl.le)
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hl.le) hw)
      gcongr

set_option maxHeartbeats 2000000 in
theorem switch_fiber (ha : A ⊆ All P) (hp : ∀ x ∈ P, ‖x‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hd : (k':ℝ)*(24/d) ≤ l)
    (hc : ∀ z ∈ A, Fits (switches X Y) z)
    (hA : ∀ z ∈ A, U < (restricted (switches X Y) i P z d).card ∧
      freq (!i) P (move (!i) z) ≤ k') (hg : ‖g.u‖ = 1) :
    ((fiber (!i) A g).card:ℝ) ≤ 60000000 * localBill (!i) P X Y g k' v l a := by
  rcases eq_empty_or_nonempty (fiber (!i) A g) with he|⟨z,hz⟩
  · rw [he,card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (localBill_nn _ _ _ _ _ _ hv hl ha')
  obtain ⟨hz',he⟩ := mem_fiber.mp hz
  let m : ℝ := freq (!i) P g
  have h2 : 2 ≤ freq (!i) P g := he ▸ freq_two (!i) (ha hz')
  have hm' : 0 < m := by unfold m; positivity
  have hk : m ≤ k' := by
    unfold m
    rw [← he]
    exact_mod_cast (hA z hz').2
  have hu : (U:ℝ) ≤ m := by
    unfold m
    rw [← he]
    apply Nat.cast_le.mpr
    exact (hA z hz').1.le.trans ((card_filter_le ..).trans (card_filter_le ..))
  have hw : 24/(d:ℝ) ≤ l/m := (le_div_iff₀ hm').mpr (by
    nlinarith [show 0 ≤ 24/(d:ℝ) by positivity])
  have hw' : l/m ≤ a := by
    rw [div_le_iff₀ hm']
    nlinarith
  let T := kept (switches X Y) (!i) P g
  have ht : ∀ p ∈ (fiber (!i) A g).image Prod.fst, Thick T (l/m) a p := by
    intro p hp'
    obtain ⟨w,hw₁,rfl⟩ := mem_image.mp hp'
    obtain ⟨hw₂,ew⟩ := mem_fiber.mp hw₁
    have hh : (freq (!i) P (move (!i) w):ℝ)*(4*(l/m)) ≤ a*U := by
      rw [ew,show (freq (!i) P g:ℝ) = m from rfl]
      convert hU using 1
      field_simp
    unfold T
    exact ew ▸ thick_restricted (ha hw₂) (hc w hw₂) hw ha' (hA w hw₂).1.le hh
      (div_pos hl hm')
  rw [← card_image_iff.mpr (source_inj ha (!i) g)]
  have he' : ∀ y ∈ T, ‖y‖ ≤ 2 := fun y hy => hp _ (mem_filter.mp (mem_filter.mp hy).1).1
  apply (thick_cost (div_pos hl hm') ((div_le_one hm').mpr (hm.trans hu)) hw' he' ht).trans
  exact mul_le_mul_of_nonneg_left (local_energy X Y hg h2 hk hv hl ha') (by norm_num)

end Erdos89.Spin
end
