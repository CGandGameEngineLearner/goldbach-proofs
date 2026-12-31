import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorCore
import Conjectures.Erdos.P89.Heights

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include field exclusion and comparison estimates.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Beck
open Scale
variable {P : Finset ℂ} {E : Subfield ℂ}

set_option maxHeartbeats 2000000 in
theorem bi_field_exclusions (c : CrossData P) (hP : 2 ≤ P.card) (he : Stable E) (hp : ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card:ℝ) ≤ T.card + (192 * P.card^2 / t +
        2*(c.bill:ℝ)*(P.card*t)) ∧
      ∀ S ⊆ Motion.all P, (∀ z ∈ S, z.2 ∈ T) → (∀ z ∈ S, (Motion.ofPair z).u ∈ E) →
        S.card ≤ 8*t*P.card^3 := by
  obtain ⟨f,hf⟩ := projection P E
  refine ⟨thin P f t,filter_subset ..,?_,fun _ hs hh he => thin_comparisons hs hh he⟩
  have h := rich_pairs (P:=P) (card_pos.mp (by omega)) ht (bi_section_cap c hP hf he hp)
  push_cast at h
  apply le_trans _ (add_le_add le_rfl h)
  unfold thin
  exact_mod_cast (show P.offDiag.card ≤ _ from
    (by simpa only [not_lt] using
      (card_filter_add_card_filter_not (s:=P.offDiag) (fun p =>
        (sectionOf P f (join f p)).card < 8*t)).symm.le))

end Erdos89.Beck

namespace Erdos89.Motion
open Scale
variable {P : Finset ℂ}

set_option maxHeartbeats 2000000 in
theorem bi_simultaneously (c : CrossData P) (hP : 2 ≤ P.card)
    (S : Finset (Subfield ℂ)) (he : ∀ E ∈ S, Stable E ∧ ¬Over P E)
    {t : ℕ} (ht : 0 < t) :
    ∃ T ⊆ P.offDiag,
      (P.offDiag.card : ℝ) ≤ T.card + S.card *
        (192 * (P.card : ℝ)^2 / t + 2 * (c.bill : ℝ) * (P.card * (t : ℝ))) ∧
      ∀ R ⊆ all P, (∀ z ∈ R, z.2 ∈ T) →
        (∀ z ∈ R, ∃ E ∈ S, (ofPair z).u ∈ E) →
        R.card ≤ S.card * (8 * t * P.card^3) := by
  choose! A hA hB hR using fun E h =>
    Beck.bi_field_exclusions c hP (he E h).1 (he E h).2 ht
  let B := fun E => P.offDiag \ A E
  refine ⟨P.offDiag \ S.biUnion B,sdiff_subset,?_,?_⟩
  · apply le_trans (b := ((P.offDiag \ S.biUnion B).card : ℝ) + (S.biUnion B).card)
    · exact_mod_cast card_le_card_sdiff_add_card
    apply add_le_add_right
    apply le_trans (Nat.cast_le.mpr card_biUnion_le)
    rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro E h
    dsimp [B]
    rw [card_sdiff_of_subset (hA E h), Nat.cast_sub (card_le_card (hA E h))]
    linarith [hB E h]
  · intro R hr ht' er
    let F := fun E : Subfield ℂ => R.filter fun z => (ofPair z).u ∈ E
    apply le_trans (b := (S.biUnion F).card)
    · apply card_le_card
      intro z hz
      obtain ⟨E,h,hz'⟩ := er z hz
      exact mem_biUnion.mpr ⟨E,h,mem_filter.mpr ⟨hz,hz'⟩⟩
    apply card_biUnion_le_card_mul
    intro E h
    refine hR E h _ ((filter_subset _ _).trans hr) ?_ (fun _ hz => (mem_filter.mp hz).2)
    intro z hz
    obtain ⟨hz',hne⟩ := mem_sdiff.mp (ht' z (mem_filter.mp hz).1)
    by_contra hy
    exact hne (mem_biUnion.mpr ⟨E,h,mem_sdiff.mpr ⟨hz',hy⟩⟩)

end Erdos89.Motion

namespace Erdos89.Scale
open Motion Real Erdos89.Additive

variable {P S U : Finset ℂ} {q C v v' u u' : ℝ} {G G' : Motion → Prop}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_field_set (h : Large P.card q C) (hp : Bip P)
    (F : Finset (Subfield ℂ)) (hf : ∀ E ∈ F, Stable E ∧ ¬Over P E)
    (hs : Cap F.card (2*q)) : Supply P (fun g => ∀ E ∈ F, g.u ∉ E)
      (exp (-17*q)*P.card^2) (exp (23*q)*P.card^3) := by
  let t := ⌈exp (20*q)⌉₊
  have ht : 0 < t := Nat.ceil_pos.mpr (exp_pos _)
  have ht' : Cap (t:ℝ) (20*q+1) := (Cap.unit _).ceil (by linarith [h.ge])
  have hn : Cap (P.card:ℝ) (Real.log P.card) := h.num
  obtain ⟨T,hT,h₁,h₂⟩ := bi_simultaneously hp.data (by linarith [h.four] : 2 ≤ P.card) F hf ht
  refine ⟨P.offDiag \ T,?_,?_⟩
  · rw [card_sdiff_of_subset hT,Nat.cast_sub (card_le_card hT)]
    apply (sub_le_iff_le_add'.mpr h₁).trans
    have hd := h.bi_distances hp
    have hh : Cap (192 * (P.card:ℝ)^2 / t) (100+2*Real.log P.card-20*q) := by
      refine ⟨by positivity,(div_le_div_of_nonneg_left (by positivity)
        (exp_pos (20*q)) (Nat.le_ceil _)).trans ?_⟩
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      linarith
    conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def]
    split <;> linarith [h.size]
  intro R hr hbad
  rw [Finset.sdiff_sdiff_eq_self hT] at hr
  have ha := h₂ R (hr.trans (comparisons_mono hT _))
    (fun _ hz => (mem_comparisons.mp (hr hz)).2.1) (fun z hz => by
      have hb := hbad z hz
      push Not at hb
      exact hb)
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ha
  push_cast at hh
  apply hh.trans
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_separation (h : Large P.card q C) (hp : Bip P) (hC : SparseCount C)
    {K : Subfield ℂ} (ho : Over P K)
    (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    Supply P (fun g => Middle P (middle q) g ∧ separates A g.u)
      (exp (-17*q)*P.card^2) (exp (24*q)*P.card^3) := by
  have hc : Cap (conflicts A).card (2*q) := by
    refine ⟨by positivity,(Nat.cast_le.mpr (conflicts_card A)).trans ?_⟩
    rw [Nat.cast_pow];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);exact le_rfl
  have hf : ∀ E ∈ conflicts A, Stable E ∧ ¬Over P E := by
    intro E hE
    refine ⟨?_,he E hE⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp hE
    exact stable_equalizer _ _
  have ht := (h.outside hC).inter (h.bi_field_set hp (conflicts A) hf hc)
  rw [zero_add] at ht
  obtain ⟨E,hE,hR⟩ := ht
  refine ⟨E,hE,?_⟩
  intro R hr hb
  have hu : R ⊆ all P := hr.trans (comparisons_mono sdiff_subset _)
  apply (hR R hr ?_).trans
  · rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def];split <;> linarith [h.size]
  intro z hz hh
  exact hb z hz ⟨hh.1,separates_of_avoids _ (multiplier_mem ho (hu hz)) (unit (hu hz)) hh.2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_test (c : CrossData P) (h : Supply S G u v) (hs : S ⊆ P) {T : Finset Segment}
    (ht : T ⊆ S ×ˢ S)
    (ha : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ T ∧ z.2 ∈ T ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    ((c.pick T).card:ℝ) ≤ P.card + u + Real.sqrt ((c.bill:ℝ) * (v+v')) := by
  obtain ⟨E,he,hr⟩ := h
  let A := c.pick T ∩ (S.offDiag \ E)
  have hu : c.pick T ⊆ S.diag ∪ E ∪ A := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp (ht (c.pick_sub _ hxy))
    by_cases hh : x = y
    · subst y;exact mem_union_left _ (mem_union_left _ (mem_diag.mpr ⟨hx,rfl⟩))
    by_cases hb : (x,y) ∈ E
    · exact mem_union_left _ (mem_union_right _ hb)
    exact mem_union_right _ (mem_inter.mpr ⟨hxy,mem_sdiff.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hh⟩,hb⟩⟩)
  have hb := ((card_le_card hu).trans (card_union_le _ _)).trans (Nat.add_le_add_right
    (card_union_le _ _) _)
  rw [diag_card] at hb
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at hh
  apply hh.trans
  apply add_le_add (add_le_add (Nat.cast_le.mpr (card_le_card hs)) he)
  apply Real.le_sqrt_of_sq_le
  have ht' : A ⊆ S.offDiag := inter_subset_right.trans sdiff_subset
  apply (c.cs_on (R:=A) (inter_subset_left.trans inter_subset_right)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← card_filter_add_card_filter_not (s:=comparisons A lengthOf)
    (fun z => G (ofPair z)),Nat.cast_add,add_comm]
  apply add_le_add
  · exact hr _ ((filter_subset _ _).trans (comparisons_mono inter_subset_right _))
      fun _ hz => (mem_filter.mp hz).2
  apply ha _ ((filter_subset _ _).trans (comparisons_mono ht' _))
  intro z hz
  obtain ⟨hz',hg⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz'
  exact ⟨c.pick_sub _ (mem_inter.mp h₁).1,c.pick_sub _ (mem_inter.mp h₂).1,hg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_supply_small (h : Large P.card q C) (hp : Bip P)
    (hv : Limit P q v) (hv' : Limit P q v') :
    (P.card:ℝ) + 2*expense q P + Real.sqrt ((hp.data.bill:ℝ)*(2*v+v')) ≤
      exp (-11*q)*P.card^2 / 256 := by
  have hd := h.bi_distances hp
  have hn := h.num
  have hh : 2*v+v' ≤ 2*(exp (26*q)*toll P) + exp (26*q)*toll P := add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hv'
  apply le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))))
  unfold expense toll
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add,div_eq_mul_inv,
    show (256:ℝ)⁻¹ = exp (-Real.log 256) by rw [exp_neg,exp_log (by norm_num)],← Real.exp_add]
  have h64 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 256 by norm_num)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  simp only [max_def]
  split_ifs <;> linarith [h.size,h.big]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_small (h : Supply S G (expense q P) v) (hr : BiRegime P q C)
    (hs : S ⊆ P) (hv : Limit P q v) (hv' : Limit P q v')
    {A : Finset Segment} (ha : A ⊆ S ×ˢ S)
    (hh : ∀ R ⊆ all S, (∀ z ∈ R, z.1 ∈ A ∧ z.2 ∈ A ∧ G (ofPair z)) → (R.card:ℝ) ≤ v') :
    ((hr.ratio_le.data.pick A).card:ℝ) ≤ exp (-11*q)*P.card^2 / 256 := by
  have hn : 0 ≤ v := by
    obtain ⟨E,_,ht⟩ := h
    simpa using ht ∅ (empty_subset _) (by simp)
  apply (h.bi_test hr.ratio_le.data hs ha hh).trans
  apply le_trans _ (hr.bi_supply_small hr.ratio_le hv hv')
  have : 0 ≤ expense q P := by unfold expense;positivity
  gcongr <;> linarith


set_option maxHeartbeats 2000000 in
theorem Supply.bi_rich (hs : Supply S G (expense q P) v) (h : BiRegime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hh : 3 * P.card ≤ 4 * S.card) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  by_contra! hn
  have hl := h.ratio_le.data.dense_prod hp hp hh
  have hl' : P.card ^ 2 ≤ 8 * (h.ratio_le.data.pick (S ×ˢ S)).card := by
    rw [sq]
    have hhalf : P.card ≤ 2 * S.card := by omega
    have ht := Nat.mul_le_mul_left P.card hhalf
    rw [mul_left_comm] at ht
    omega
  have ha := hs.bi_small h hp hv h.limit_toll (A:=S ×ˢ S) Subset.rfl
    (fun R hr ht => hn _ hr (fun z hz => (ht z hz).2.2))
  have hb : exp (-11*q) ≤ 1 := exp_le_one_iff.mpr (by linarith [h.ge])
  have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg (P.card:ℝ))
  have hd := Nat.cast_le (α:=ℝ) |>.mpr hl'
  push_cast at hd
  linarith [pow_pos (Nat.cast_pos (α:=ℝ) |>.mpr h.pos) 2]

set_option maxHeartbeats 2000000 in
theorem BiRegime.over (h : BiRegime P q C) : Over P (coord P (middle q)) := by
  by_contra he
  have hc : Cap ({coord P (middle q)} : Finset (Subfield ℂ)).card (2*q) := by
    rw [card_singleton,Nat.cast_one]
    exact ⟨zero_le_one,Real.one_le_exp_iff.mpr (by linarith [h.ge])⟩
  have ht := (h.outside h.incidences).inter
    (h.bi_field_set h.ratio_le {coord P (middle q)} (by simpa using And.intro stable_coord he) hc)
  have hu : (0:ℝ) + exp (-17*q)*P.card^2 ≤ expense q P := by
    rw [zero_add,expense]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [exp_le_exp]
    linarith [h.ge]
  have hv : Limit P q (exp (10*q)*P.card^3 + exp (23*q)*P.card^3) := by
    rw [Limit,toll,← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ha : exp (10*q) ≤ exp (23*q) := exp_le_exp.mpr (by linarith [h.ge])
    have hb : 2 ≤ exp (3*q) := by linarith [add_one_le_exp (3*q),h.ge]
    rw [show (26:ℝ)*q = 23*q + 3*q by ring,exp_add]
    linarith [mul_le_mul_of_nonneg_left hb (exp_pos (23*q)).le]
  obtain ⟨R,hr,hg,hb⟩ := (ht.mono Subset.rfl (fun _ t => t) hu le_rfl).bi_rich
    h hv Subset.rfl (by omega)
  have hn : 0 < R.card := Nat.cast_pos.mp
    (lt_of_le_of_lt (show 0 ≤ toll P by unfold toll; positivity) hb)
  obtain ⟨z,hz⟩ := card_pos.mp hn
  obtain ⟨hm,hf⟩ := hg z hz
  exact hf _ (mem_singleton_self _) (Subfield.subset_closure ⟨z,hr hz,hm,rfl⟩)

end Erdos89.Scale
end
