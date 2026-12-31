import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchLedger
import Conjectures.Erdos.P89.LastScale

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Low multiplicities in an unbalanced pair of colours and at the last spatial scale.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin Scale Digits

variable {P X Y : Finset ℂ} {Z F v : ℝ} {n : ℕ}

set_option maxRecDepth 8192 in
theorem patch_spread (hZ : 1 ≤ Z) (hF : 0 ≤ F) (hx : X ⊆ P)
    (hs : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    localBound X (Z^100)⁻¹ (729*n*F/Z^175) := by
  have hz := one_pos.trans_le hZ
  have hv : 0 < (Z^100)⁻¹ := by positivity
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  apply (Nat.cast_le.mpr (card_le_card (patch_le (by positivity) X x))).trans
  apply (hs.mono hx x _ (by linarith)).trans
  rw [← mul_assoc 3,Real.mul_rpow (by norm_num) hv.le,inv_rpow (by positivity),
    ← rpow_natCast_mul hz.le,show ((100:ℕ):ℝ)*1.75 = ↑(175:ℕ) by norm_num,rpow_natCast]
  have h6 : ((3:ℝ)*2)^(1.75:ℝ) ≤ 729 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1.75:ℝ) ≤ 2)).trans
      (by norm_num)
  calc
    _ ≤ n*F*(729*(Z^175)⁻¹) := by gcongr
    _ = _ := by ring

set_option maxRecDepth 8192 in
theorem patch_light (hZ : 1 ≤ Z)
    (hy : ∀ l, people Y (Z^100)⁻¹ l ≤ n/Z^177) :
    localBound Y (Z^100)⁻¹ (729*(n/Z^177)) := by
  have hz := one_pos.trans_le hZ
  let v := (Z^100)⁻¹
  have hv : 0 < v := by unfold v; positivity
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  let D := disk Y x (3*(2*v))
  have hu : ((D.image (label v)).card:ℝ) ≤ 729 := by
    have h := cells_few (T:=D) (m:=12) (fun x => x) hv (by
      intro y hy z hz
      have h₁ : ‖y-x‖ ≤ 3*(2*v) := (mem_filter.mp hy).2
      have h₂ : ‖z-x‖ ≤ 3*(2*v) := (mem_filter.mp hz).2
      push_cast
      linarith [norm_sub_le_norm_sub_add_norm_sub y x z,norm_sub_rev x z])
    norm_num at h
    exact_mod_cast h
  apply (Nat.cast_le.mpr (card_le_card (patch_le (by positivity) Y x))).trans
  apply occupancy hu (by positivity)
  intro y _
  apply le_trans _ (hy (label v y))
  apply Nat.cast_le.mpr
  exact card_le_card (filter_subset_filter _ (filter_subset ..))

theorem coarse_spread (hZ : 1 ≤ Z) (hF : 1 ≤ F) (hn : P.card ≤ n)
    (hs : Spread P (n*F) (Z^100)⁻¹ 1.75) :
    Spread P (n*F) (Z^100)⁻¹ 1.05 := by
  intro x r hr
  exact scale_spread hZ hF hn hs x r
    ((inv_anti₀ (pow_pos (one_pos.trans_le hZ) _) (pow_le_pow_right₀ hZ (by decide))).trans hr)

theorem spatial_size {K : ℝ} (hZ : 1 ≤ Z) (h : LowScale K F n) (hu : Z^175 ≤ K) :
    1 ≤ (Z^100)⁻¹*n := by
  have hz := one_pos.trans_le hZ
  rw [le_inv_mul_iff₀ (by positivity),mul_one]
  exact (pow_le_pow_right₀ hZ (by decide : 100 ≤ 175)).trans (hu.trans h.kn)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cost_product (hZ : 1 ≤ Z) (hF : 100 ≤ F) (n : ℕ) :
    Z^(175.1:ℝ)*√((729*n*F/Z^175)*(729*(n/Z^177))) ≤ n*F^4 := by
  have hz := one_pos.trans_le hZ
  have hf : 0 < F := by linarith
  have hk : Z^(175.1:ℝ) ≤ Z^176 :=
    (rpow_le_rpow_of_exponent_le hZ (by norm_num : (175.1:ℝ) ≤ ↑(176:ℕ))).trans_eq
      (rpow_natCast ..)
  have hc : (729:ℝ)^2 ≤ F^7 :=
    (by norm_num : (729:ℝ)^2 ≤ 100^7).trans (pow_le_pow_left₀ (by norm_num) hF _)
  apply le_trans (mul_le_mul_of_nonneg_right hk (sqrt_nonneg _))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ = (729:ℝ)^2*(n:ℝ)^2*F := by field_simp
    _ ≤ F^7*(n:ℝ)^2*F := by gcongr
    _ = _ := by ring

def MixedCost (D : ℝ) : Prop :=
  ∀ {P X Y : Finset ℂ} {A : Finset Comparison} {B n : ℕ} {Z F : ℝ},
    LowScale (Z^(175.1:ℝ)) F n → F^400 ≤ Z → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    Spread P (n*F) (Z^100)⁻¹ 1.75 → X ⊆ P → Y ⊆ P →
    (∀ l, people Y (Z^100)⁻¹ l ≤ n/Z^177) →
    A ⊆ All P → (∀ z ∈ A, z.1 ∈ X ×ˢ Y ∧ z.2 ∈ Y ×ˢ X) →
    (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ Z^(175.1:ℝ)*F^50) →
    (A.card:ℝ) ≤ D*(B+1)*(1+log F)*n^3

set_option maxHeartbeats 2000000 in
theorem mixed_cost : ∃ D, 1 ≤ D ∧ MixedCost D := by
  obtain ⟨D,hD,hd⟩ := restricted_cost
  refine ⟨D,hD,?_⟩
  intro P X Y A B n Z F h hk hn hp hs hx hy hy' ha hr hc hf
  have hF : 1 ≤ F := by linarith [h.big]
  have hZ := (one_le_pow₀ hF).trans hk
  have hz := one_pos.trans_le hZ
  have hf' := h.fpos
  have hu : Z^175 ≤ Z^(175.1:ℝ) :=
    (rpow_natCast Z 175).symm.le.trans (rpow_le_rpow_of_exponent_le hZ (by norm_num))
  refine hd h (by positivity) (spatial_size hZ h hu) hn hp (coarse_spread hZ hF hn hs)
    hx hy (by positivity) (by positivity) (patch_spread hZ hf'.le hx hs) (patch_light hZ hy')
    (cost_product hZ h.big n) ha ?_ hc hf
  intro z hz
  obtain ⟨h₁,h₂⟩ := hr z hz
  exact ⟨Or.inl ⟨(mem_product.mp h₁).1,(mem_product.mp h₂).1⟩,
    Or.inr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩⟩

set_option maxHeartbeats 2000000 in
theorem root_local {D : ℝ} (hd : RestrictedCost D)
    (h : LowScale (√n) F n) (hZ : 1 ≤ Z) (hu : Z^175 = √n)
    (hn : P.card ≤ n) (hp : ∀ x ∈ P, ‖x‖ ≤ 1) (hs : Spread P (n*F) (Z^100)⁻¹ 1.75)
    {A : Finset Comparison} {B : ℕ}
    (ha : A ⊆ All P) (hc : ∀ r ∈ A, LineCap P B r.1)
    (hf : ∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ √n*F^50) :
    (A.card:ℝ) ≤ D*(B+1)*(1+log F)*n^3 := by
  have hF : 1 ≤ F := by linarith [h.big]
  have hz := one_pos.trans_le hZ
  have hf' := h.fpos
  have hh := patch_spread hZ hf'.le (Subset.refl P) hs
  refine hd h (by positivity) (spatial_size hZ h hu.le) hn hp (coarse_spread hZ hF hn hs)
    Subset.rfl Subset.rfl (by positivity) (by positivity) hh hh ?_ ha ?_ hc hf
  · have ht : (729:ℝ) ≤ F^3 :=
      (by norm_num : (729:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) h.big _)
    rw [← sq,Real.sqrt_sq (by positivity),← hu]
    calc
      _ = 729*n*F := by field_simp
      _ ≤ F^3*n*F := by gcongr
      _ = _ := by ring
  · intro z hz
    obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp (ha hz)
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp h₁
    obtain ⟨hx',hy',_⟩ := mem_offDiag.mp h₂
    exact ⟨Or.inl ⟨hx,hx'⟩,Or.inl ⟨hy,hy'⟩⟩

theorem root_cost : ∃ D, 1 ≤ D ∧ ∀ {E : Finset ℂ} {d c : ℂ} {n : ℕ} {Z F : ℝ},
    LowScale (√n) F n → 1 ≤ Z → Z^175 = √n → d ≠ 0 → E.card ≤ n →
    (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) →
    Spread (E.image (direct d c)) (n*F) (Z^100)⁻¹ 1.75 → LowOn E n F D := by
  obtain ⟨D,hD,hm⟩ := restricted_cost
  refine ⟨D,hD,?_⟩
  intro E d c n Z F h hZ hu hd he hp hs U hU A B ha hl hf
  have hi : Function.Injective (carry d c) :=
    (push_inj hd c).prodMap (push_inj hd c)
  have h₁ := image_mono (direct d c) hU
  rw [← card_image_of_injective A hi]
  apply root_local hm h hZ hu (card_image_le.trans ((card_le_card hU).trans he))
    (fun _ hx => hp _ (h₁ hx)) (hs.mono h₁)
  · exact image_subset_iff.mpr (fun z hz => carry_mem hd c (ha hz))
  · intro z hz'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact push_cap hd c (hl z hz)
  · intro z hz' i
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hz'
    exact (Nat.cast_le.mpr (carry_freq hd c (ha hz) i)).trans (hf z hz i)

end Erdos89.Spatial
end
