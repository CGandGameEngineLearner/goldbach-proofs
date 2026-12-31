import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorTransfer

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include two consecutive annulus estimates and mixed far pairs.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}
variable {E : Finset ℂ} {a : Coordinate P} {n : ℕ}

set_option maxHeartbeats 2000000 in
theorem SlopeBound.gap_part (d : CrossData P) {η r w : ℝ} {c : ℂ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hr : 0 < r) (hw : 0 < w)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : 16*(d.bill:ℝ)* gapCost P.card C H δ η < w^4 * P.card)
    : 64 * ((d.pick ((E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖) ×ˢ
       (E.filter fun x => ‖a.val x-c‖ ≤ r))).card : ℝ) < (w*P.card)^2 := by
  let A := E.filter fun x => 4096*n*r ≤ ‖a.val x-c‖
  let B := E.filter fun x => ‖a.val x-c‖ ≤ r
  let T := A ×ˢ B
  have h₁ : T ⊆ E.offDiag := by
    intro p ht
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨hx',hx''⟩ := mem_filter.mp hx
    obtain ⟨hy',hy''⟩ := mem_filter.mp hy
    refine mem_offDiag.mpr ⟨hx',hy',?_⟩
    intro eq
    rw [eq] at hx''
    linarith [le_mul_of_one_le_left hr.le (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have h₂ : ((Erdos89.comparisons T lengthOf).card:ℝ) ≤ gapCost P.card C H δ η * P.card^3 := by
    apply h.approx_count hn hC hc hH hp he (comparisons_mono h₁ _)
      (fun p => (a.val p.2-c)/(a.val p.1-c)) _ hd hd' hη
    intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp hx
    obtain ⟨hx',hy'⟩ := mem_product.mp hx₁
    obtain ⟨hx'',hy''⟩ := mem_product.mp hx₂
    apply approx_div hr hn (mem_filter.mp hx').2 (mem_filter.mp hx'').2
      (mem_filter.mp hy').2 (mem_filter.mp hy'').2
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact a.eq (comparisons_mono (offDiag_mono he) _ (comparisons_mono h₁ _ hx))
  have h₃ := (d.cs16 T).trans
    (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
  by_contra! hout
  linarith only [h₃,pow_le_pow_left₀ (sq_nonneg _) hout 2,
    mul_lt_mul_of_pos_right hcost (by positivity : 0 < (P.card:ℝ)^3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SlopeBound.bi_gap (d : CrossData P) {η r w : ℝ} {c : ℂ}
    (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card) (hr : 0 < r) (hw : 0 < w)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : 16*(d.bill:ℝ)*gapCost P.card C H δ η < w^4 * P.card)
    (hin : w*P.card ≤ ((E.filter fun x => ‖a.val x-c‖ ≤ r).card:ℝ)) :
    ((E.filter fun x => (4096*n:ℝ)^2*r ≤ ‖a.val x-c‖).card:ℝ) < w*P.card := by
  let k := 4096*(n:ℝ)
  let I := fun s : ℝ => E.filter fun x => ‖a.val x-c‖ ≤ s
  let O := fun s : ℝ => E.filter fun x => k*s ≤ ‖a.val x-c‖
  let R := O (k*r) ×ˢ I r
  let F := O r ×ˢ I r ∪ O (k*r) ×ˢ I (k*r)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk : 1 ≤ k := by unfold k; linarith
  have hr' : r ≤ k*r := le_mul_of_one_le_left hr.le hk
  have hr'' := hr.trans_le hr'
  have hs : R ⊆ E ×ˢ E := product_subset_product (filter_subset ..) (filter_subset ..)
  have hf : R ⊆ F := by
    intro p h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_union_right _ (mem_product.mpr ⟨hx,mem_filter.mpr
      ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans hr'⟩⟩)
  have hm : ∀ p ∈ R, ∀ z ∈ E, (p.1,z) ∈ F ∨ (z,p.2) ∈ F := by
    intro p h z hz
    obtain ⟨hx,hy⟩ := mem_product.mp h
    rcases le_total ‖a.val z-c‖ (k*r) with hai | hao
    · exact Or.inl (mem_union_right _ (mem_product.mpr ⟨hx,mem_filter.mpr ⟨hz,hai⟩⟩))
    exact Or.inr (mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hz,hao⟩,hy⟩))
  have hu : d.pick F ⊆ d.pick (O r ×ˢ I r) ∪ d.pick (O (k*r) ×ˢ I (k*r)) := by
    intro p h
    obtain ⟨ha,hb⟩ := mem_inter.mp h
    rcases mem_union.mp ha with ha | ha
    · exact mem_union_left _ (mem_inter.mpr ⟨ha,hb⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨ha,hb⟩)
  have ht := (d.transfer he hs hp hl hf hm).trans
    (Nat.mul_le_mul_left _ ((card_le_card hu).trans (card_union_le _ _)))
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  push_cast at ht'
  have h₁ := h.gap_part d (c:=c) hn hC hc hH hp he hr hw hd hd' hη hcost
  have h₂ := h.gap_part d (c:=c) hn hC hc hH hp he hr'' hw hd hd' hη hcost
  change 64 * ((d.pick (O r ×ˢ I r)).card:ℝ) < _ at h₁
  change 64 * ((d.pick (O (k*r) ×ˢ I (k*r))).card:ℝ) < _ at h₂
  by_contra! hout
  rw [sq,mul_assoc] at hout
  have hh : (w*P.card)^2 ≤ (R.card:ℝ) := by
    unfold R
    rw [sq,card_product,Nat.cast_mul]
    exact mul_le_mul hout hin (by positivity) (by positivity)
  linarith [sq_nonneg (w*P.card)]


set_option maxHeartbeats 2000000 in
theorem SlopeBound.bi_anchor (d : CrossData P) {η w : ℝ} (h : SlopeBound a E H n η) (hn : 1 ≤ n)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hp : 0 < P.card)
    (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card) (hw : 1 < w*P.card) (hw' : w * P.card ≤ E.card)
    (hd : 1/H ≤ δ^2) (hd' : 0 < δ) (hη : 0 ≤ η)
    (hcost : 16*(d.bill:ℝ)* gapCost P.card C H δ η < w^4 * P.card) :
    ∃ b : Coordinate P, b.slope = a.slope ∧ Centered P E b.val w ∧
      (((E.filter fun y => (4096*n:ℝ)^2 ≤ ‖b.val y‖).card):ℝ) < w*P.card ∧
      ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, b.val x = (a.val x-c)/(r:ℂ) := by
  have hv := zero_lt_one.trans hw
  have hu := hv.trans_le hw'
  have hen := Nat.cast_pos.mp hu
  have hw₀ : 0 < w := pos_of_mul_pos_left hv (Nat.cast_nonneg _)
  let ρ := w*P.card/E.card
  have hρ := div_pos hv hu
  obtain ⟨r,hr⟩ := get_radii a.val hen hρ ((div_le_one hu).mpr hw')
  have hrho : ρ * E.card = w*P.card := div_mul_cancel₀ _ hu.ne'
  obtain ⟨x,hx,hm⟩ := exists_min_image E r (card_pos.mp hen)
  have hr' := hr.positive (a.inj.mono (show (E:Set ℂ) ⊆ P from he)) (hrho.symm ▸ hw) hx
  obtain ⟨b,hb,hb',hh,hq⟩ := a.center (a.val x) hr'
  refine ⟨b,hb,?_,?_,r x,hr',_,hq⟩
  · intro y hy
    rw [← hrho]
    apply le_trans _ (hr.small y hy)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu',hd⟩ := mem_filter.mp hu
    rw [hh,div_lt_iff₀ hr',one_mul] at hd
    exact mem_filter.mpr ⟨hu',hd.trans_le (hm _ hy)⟩
  have hin : w*P.card ≤ ((E.filter fun y => ‖a.val y-a.val x‖ ≤ r x).card:ℝ) := by
    simp_rw [← dist_eq_norm,dist_comm _ (a.val x)]
    rw [← hrho]
    exact hr.large _ hx
  have hout := h.bi_gap d hn hC hc hH hp he hl hr' hw₀ hd hd' hη hcost hin
  simpa only [hb',le_div_iff₀ hr'] using hout

variable {w η t K ε r T R s : ℝ} {c : ℂ}

set_option maxHeartbeats 2000000 in
theorem Centered.bi_far_size (d : CrossData P) (h : Centered P E z w)
    (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card) (hw : w ≤ 1/8) :
    (P.card:ℝ)^2/4 ≤ 16 * (d.pick (far E z)).card := by
  have hp : (3:ℝ)*P.card ≤ 4*E.card := by exact_mod_cast hl
  have hs : ∀ p ∈ d.pick (far E z), p.1 ∈ E :=
    fun _ hx => (mem_offDiag.mp (mem_filter.mp (d.pick_sub _ hx)).1).1
  have h₁ : (E.card:ℝ)*(P.card/8) ≤ (d.pick (far E z)).card := by
    rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    have hV : ∃ V ⊆ E, P.card ≤ 4 * V.card ∧ ∀ y ∈ V, (x,y) ∈ d.edges := by
      obtain ⟨ha,hb⟩ := d.quarters he hl
      have hu : E ⊆ d.A ∪ d.B := he.trans (le_of_eq d.whole)
      rcases mem_union.mp (hu hx) with hA | hB
      · exact ⟨_,inter_subset_left,hb,fun y hy =>
          mem_union_left _ (mem_product.mpr ⟨hA,(mem_inter.mp hy).2⟩)⟩
      exact ⟨_,inter_subset_left,ha,fun y hy =>
        mem_union_right _ (mem_product.mpr ⟨hB,(mem_inter.mp hy).2⟩)⟩
    obtain ⟨V,hv,hv',hg⟩ := hV
    let U := V.filter fun y => ¬dist (z x) (z y) < 1
    have hu := card_filter_add_card_filter_not (s:=V) (fun y => dist (z x) (z y) < 1)
    have hu' : ((V.filter fun y => dist (z x) (z y) < 1).card:ℝ) + U.card = V.card :=
      by exact_mod_cast hu
    have hnear : ((V.filter fun y => dist (z x) (z y) < 1).card:ℝ) ≤ w*P.card :=
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hv))).trans (h x hx)
    have hv'' : (P.card:ℝ) ≤ 4 * V.card := by exact_mod_cast hv'
    apply le_trans (b:=(U.card:ℝ))
    · linarith [mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) P.card)]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun y => (x,y))
    · intro y hy
      obtain ⟨hy',hfar⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr
        ⟨mem_offDiag.mpr ⟨hx,hv hy',?_⟩,le_of_not_gt hfar⟩,hg _ hy'⟩,rfl⟩
      intro he
      change x = y at he
      exact hfar (by rw [he,dist_self]; norm_num)
    exact fun _ _ _ _ e => congrArg Prod.snd e
  nlinarith [Nat.cast_nonneg (α:=ℝ) P.card]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Centered.bi_many_cells (d : CrossData P) (h : Centered P E a.val w) (hw : w ≤ 1/8)
    (hp : 0 < P.card) (he : E ⊆ P) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (d.bill:ℝ)*(64*C*Real.log H + K^4*η) < P.card/16) :
    K < ((E.image (coarse a.val t)).card:ℝ) := by
  by_contra! hk
  let S := comparisons (far E a.val) lengthOf
  let A := S.filter fun x => Middle P H (ofPair x)
  let B := S.filter fun x => ¬Middle P H (ofPair x)
  have hf : far E a.val ⊆ E.offDiag := filter_subset _ _
  have hs : S ⊆ all E := comparisons_mono hf _
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono he) _)
  have ha : A ⊆ S := filter_subset _ _
  have hA : (A.card:ℝ) ≤ K^4 * (η*P.card^3) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (card_four (ha.trans hs) hk) (by positivity))
    apply hb.classes (ha.trans hs) (fun _ hx => (mem_filter.mp hx).2)
    intro x hx
    exact ⟨_,norm_pos_iff.mp (a.nonzero (hs' (ha hx))),
      fun _ hy hxy => a.same_four he hn ht (ha hx) (ha hy) hxy⟩
  have hB := hC.outside hc hH ((show B ⊆ S from filter_subset _ _).trans hs')
    (fun _ hx => (mem_filter.mp hx).2)
  have hS : (S.card:ℝ) ≤ (64*C*Real.log H + K^4*η)*P.card^3 := by
    rw [← (show A.card+B.card = S.card from card_filter_add_card_filter_not _),Nat.cast_add]
    linarith
  have h₁ := (d.cs16 (far E a.val)).trans
    (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
  have h₂ := pow_le_pow_left₀ (by positivity) (h.bi_far_size d he hl hw) 2
  linarith [mul_lt_mul_of_pos_right hd (by positivity : 0 < (P.card:ℝ)^3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Extraction.bi_disk (d : CrossData P) (h : Extraction P z ρ R T s E)
    (hw : ∀ x, a.val x = (z x-c)/(r:ℂ)) (hr : 0 < r)
    (ha : Centered P E a.val w) (hw' : w ≤ 1/8)
    (hp : 0 < P.card) (hl : 3*P.card ≤ 4*E.card)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hb : SlopeBound a E H n η) (hn : 1 ≤ n) (ht : 512*n ≤ t) (hη : 0 ≤ η)
    (hd : (d.bill:ℝ)*(64*C*Real.log H + (7744*T^96/ε)^4*η) < P.card/16)
    (h₁ : 1000*ρ*T^16 < ε) (hρ : 0 < ρ) (x : ℂ) :
    ((E.filter fun y => t * ‖a.val y-x‖ ≤ 1).card:ℝ) < ε*P.card := by
  by_contra! hm
  have ht' : 0 < t := by linarith [show 1 ≤ (n:ℝ) by exact_mod_cast hn]
  have he := ha.bi_many_cells d hw' hp h.sub hl hC hc hH hb hn ht hη hd
  have hε : 0 < ε := lt_of_le_of_lt (by positivity) h₁
  apply he.not_ge
  rw [le_div_iff₀ hε]
  apply h.cluster (filter_subset _ _) hw hr ht' _ hp hm h₁ hρ
  intro u hu v hv
  have hh := dist_triangle_right (a.val u) (a.val v) x
  rw [dist_eq_norm (a.val u) x,dist_eq_norm (a.val v) x] at hh
  linarith [mul_le_mul_of_nonneg_left hh ht'.le,(mem_filter.mp hu).2,(mem_filter.mp hv).2]

end Erdos89.Scale
end
