import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorPhysical
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorStep

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include retaining both colours along spread iteration and bounding low movements.
-/

noncomputable section
open Finset
open scoped Classical

open Real
open scoped ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin

variable {P E X Y U V : Finset ℂ} {u r s F w v C H : ℝ} {x y : ℂ} {n b : ℕ}
variable {i : Bool} {G : Finset Motion} {g h : Motion} {Z M m : ℝ} {p : Segment}
    {z : Comparison} {A : Finset Comparison} {S : Finset Segment}

open Scale Digits
variable {T q D : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_quota (h : BiRegime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q) :
    ∃ b, Quota P.card b (spreadF q) ∧ exp (3*q) ≤ b ∧ (h.ratio_le.data.bill:ℝ)*b^10 ≤ P.card := by
  let b := ⌈exp (3*q)⌉₊
  have hb : exp (3*q) ≤ b := Nat.le_ceil _
  have hb' : Cap (b:ℝ) (4*q) := ((Cap.unit _).ceil
    (show 0 ≤ 3*q by linarith [h.size])).mono (by linarith [h.size])
  have hbp : Cap ((b:ℝ)^10) (40*q) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [h.size]
  have hq : exp q ≤ b := (exp_le_exp.mpr (by linarith [h.size])).trans hb
  refine ⟨b,⟨?_,?_,?_,?_,⟨C,hc,h.incidences,h.const.le.trans hq,?_⟩,
    ⟨M,hm',hm,hM.trans hq⟩⟩,hb,?_⟩
  · linarith [h.size,Real.add_one_le_exp q]
  · rw [h.card]; exact hbp.le.trans (exp_le_exp.mpr (by linarith [h.big,h.size]))
  · exact hb'.le.trans (exp_le_exp.mpr (by
      linarith [h.level_ge (show (1:ℝ) ≤ 450 by norm_num),h.size]))
  · rw [spreadF,log_exp,level]
    exact (exp_le_exp.mpr (by linarith [h.size])).trans hq
  · have := h.const
    apply le_trans _ hb
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]
  · have hv := h.bi_distances h.ratio_le
    conv_rhs => rw [h.card]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.size]

set_option maxHeartbeats 2000000 in
theorem palette_image (a : CrossData P) (hp : 0 < P.card)
    (hb : (a.bill:ℝ)*b^10 ≤ P.card)
    (hu : U ⊆ P) {d : ℂ} (hd : d ≠ 0) (c : ℂ) :
    Palette (U.image (direct d c)) (a.A.image (direct d c)) (a.B.image (direct d c))
      P.card b ∧ 2*(a.A.image (direct d c)).card ≤ P.card ∧
      2*(a.B.image (direct d c)).card ≤ P.card := by
  have hi := direct_injective hd c
  have h₀ := a.countP
  have h₁ := a.balance
  refine ⟨⟨?_,?_,?_,Cross661.disjoint_image hi a.disjoint,?_⟩,?_,?_⟩
  · rw [← image_union]
    exact image_mono _ (hu.trans (le_of_eq a.whole))
  · exact (card_pos.mp (by omega : 0 < a.A.card)).image _
  · exact (card_pos.mp (by omega : 0 < a.B.card)).image _
  · apply le_trans _ hb
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold colourCost CrossData.bill
    rw [Cross661.image_scale (dist_direct d c) (norm_ne_zero_iff.mpr hd)]
    omega
  · rw [card_image_of_injective _ hi]
    omega
  · rw [card_image_of_injective _ hi]
    omega

set_option maxHeartbeats 2000000 in
theorem coarse_root (hn : Large n q C) (hs : Spread P (n*F) (exp (-(log n / 3.5))) 1.75) :
    ∃ Z : ℝ, 1 ≤ Z ∧ Z^175 = √n ∧ Spread P (n*F) (Z^100)⁻¹ 1.75 := by
  let Z := exp (log n / 350)
  have hz : 1 ≤ Z := one_le_exp (by linarith [hn.big,hn.size])
  have he : exp (-(log n / 3.5)) = (Z^100)⁻¹ := by
    rw [exp_neg]
    unfold Z
    rw [← exp_nat_mul]
    norm_num
    ring_nf
  rw [he] at hs
  refine ⟨Z,hz,?_,hs⟩
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  unfold Z
  rw [← exp_nat_mul]
  conv_rhs => rw [← exp_log hn',← Real.exp_half]
  norm_num
  ring_nf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_extended (h : BiRegime P q C) (hc : 1 ≤ C)
    (hr : Cap (1024*credit+64) q) (hm : LowCost M) (hm' : 1 ≤ M) (hM : M ≤ exp q)
    (hcost : MixedCost D) (hD : D ≤ exp q) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-q/2)*P.card ∧
      ∃ d c : ℂ, ∃ Z : ℝ, 1 ≤ Z ∧ Z^175 = √P.card ∧ d ≠ 0 ∧
        (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (P.card*spreadF q) (Z^100)⁻¹ 1.75 := by
  obtain ⟨b,hq,hb,hf⟩ := bi_quota h hc hr hm hm' hM
  obtain ⟨U,hu,hl,d,c,hd,hp,hs⟩ := Physical.bi_initial h
  let f := direct d c
  have hk : (U.image f).card = U.card := card_image_of_injective _ (direct_injective hd c)
  obtain ⟨h₁,hX,hY⟩ := palette_image h.ratio_le.data h.pos hf hu hd c
  have h₂ : (U.image f).card ≤ P.card := hk.trans_le (card_le_card hu)
  have h₃ : 3.5*(log P.card / 3.5) ≤ log P.card := by
    rw [mul_div_cancel₀ _ (by norm_num : (3.5:ℝ) ≠ 0)]
  have h₄ : (P.card:ℝ) ≤ ((U.image f).card:ℝ)+2*exp (-q)*P.card := by
    rw [hk]
    linarith only [hl,loss_card hu]
  have hD' : D ≤ b := hD.trans ((exp_le_exp.mpr (by linarith [h.size])).trans hb)
  obtain ⟨B,hB,hL,hS⟩ := bi_iterate h.toLarge hq hb hcost hD' h₂ hp h₁ hX hY h₄ hs
    (biSteps q) le_rfl h₃ (biSteps_enough h.toLarge)
  obtain ⟨Z,hZ,hroot,hS⟩ := coarse_root h.toLarge hS
  let E := U.filter fun x => f x ∈ B
  have he : E ⊆ U := filter_subset ..
  have he' : E.image f = B := by
    refine Subset.antisymm (image_subset_iff.mpr fun x hx => (mem_filter.mp hx).2) ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hy⟩)
  have he'' : (B.card:ℝ) = E.card := by
    rw [← he',card_image_of_injective _ (direct_injective hd c)]
  refine ⟨E,he.trans hu,?_,d,c,Z,hZ,hroot,hd,?_⟩
  · have hv := mul_le_mul_of_nonneg_right (biSteps_loss h.toLarge)
      (Nat.cast_nonneg (α:=ℝ) P.card)
    have hv' := loss_card hB
    rw [hk] at hv'
    linarith only [hl,hL,hv,hv',he'',loss_card hu,loss_card (he.trans hu)]
  change (∀ x ∈ E.image f, ‖x‖ ≤ 1) ∧ Spread (E.image f) _ _ _
  rw [he']
  exact ⟨fun _ h' => hp _ (hB h'),hS⟩

open Filter

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_spread_result :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n → Bip P →
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ exp (-W n/200)*n ∧
      LowOn E n (fieldSpread n) M ∧
      ∃ d c : ℂ, ∃ Z : ℝ, 1 ≤ Z ∧ Z^175 = √n ∧ d ≠ 0 ∧
        (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spread (E.image (direct d c)) (n*fieldSpread n) (Z^100)⁻¹ 1.75 := by
  obtain ⟨M,hM,hm⟩ := low_cost
  obtain ⟨D,_,hd⟩ := mixed_cost
  obtain ⟨R,hR,hr⟩ := root_cost
  obtain ⟨C,hC,hc⟩ := sparse_count
  have ht := Real.tendsto_exp_atTop.comp
    (tendsto_W.atTop_div_const (show (0:ℝ)<100 by norm_num))
  refine ⟨R,hR,?_⟩
  filter_upwards [Scale.eventually_large C (by linarith),
    ht.eventually_ge_atTop M,ht.eventually_ge_atTop (1024*credit+64),
    ht.eventually_ge_atTop D] with n hn h₁ h₂ h₃
  rintro P rfl hp
  have h : BiRegime P (W P.card/100) C := ⟨hn,hp,hc⟩
  obtain ⟨E,he,hl,d,c,Z,hZ,hroot,h₀,hE,hs⟩ := bi_extended h hC
    ⟨by have := credit_pos; positivity,h₂⟩ hm hM h₁ hd h₃
  exact ⟨E,he,by convert hl using 2; ring_nf,
    hr (root_scale hn) hZ hroot h₀ (card_le_card he) hE hs,d,c,Z,hZ,hroot,h₀,hE,hs⟩


end Erdos89.Spatial
end
