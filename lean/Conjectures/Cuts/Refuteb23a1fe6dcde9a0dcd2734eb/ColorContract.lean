import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorHeights
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorScale
import Conjectures.Erdos.P89.Contract

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include sampling opposite-colour segments to obtain a simultaneous family.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real Erdos89.Additive

variable {P S U : Finset ℂ} {q C v v' u u' : ℝ} {G G' : Motion → Prop}

open scoped ComplexConjugate
section
variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {E : Finset ℂ} {A : Finset Motion}
variable {α : Type*} [DecidableEq α] {F : ℂ → α}
variable {z : ℂ → ℂ} {N : ℕ} {y : ℝ}

variable {x : ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCalibrated.common (h : BiCalibrated a I q C S E G G' v w) (hb : Broad a I q S)
    (he : 3*P.card ≤ 4*E.card) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card ∧ Detect a I q U G' := by
  let A := fun f => f ∈ rows I ∧ osc a S f ≤ exp (level q 19) ∧
    ∃ Y ⊆ E, Probe P E G' q Y ∧ osc a Y f ≤ 1
  have hh : ∀ f, A f → f ∈ rows I ∧ Nearly a E (exp (-4*q)*P.card)
      (exp (level q 12)) f := by
    rintro f ⟨hf,hs,Y,hy,hp,hu⟩
    exact ⟨hf,h.nearly he hf hs hy hp hu⟩
  obtain ⟨U,hu,hl,hU⟩ := combine A (by positivity) (exp_pos _).le hh
  have h₁ : ((E \ U).card:ℝ) ≤ exp (-3*q)*P.card := by
    apply hl.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have ht := h.dim.sub I
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [h.reg.ge]
  have h₂ : P.card ≤ 2*U.card := by
    have he' : 3*(P.card:ℝ) ≤ 4*E.card := by exact_mod_cast he
    have hk : 4*exp (-3*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.reg.size]
    have hh' : (P.card:ℝ) ≤ 2*U.card := by
      rw [card_sdiff_of_subset hu,Nat.cast_sub (card_le_card hu)] at h₁
      linarith only [h₁,he',mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hh'
  refine ⟨U,hu,h₁,?_⟩
  intro Y hy hp f hf
  apply unscale h.reg.toLarge hb (hu.trans h.sub) h₂ hf
  intro c hc hc'
  exact (hU (c • f) ⟨(rows _).smul_mem c hf,hc,Y,hy.trans hu,hp.mono hu (fun _ h => h),
    hc'⟩).trans (h.reg.save h.dim I)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_recondition (h : BiRegime P q C) (hs : Size q ι)
    (ha : Family P q a S G) (hg : Supply S G (expense q P) v)
    (hf : Faithful a S I) (hb : Broad a I q S) (hc : Action a S I G (actionBound q))
    (hu : 7*P.card ≤ 8*S.card) (hv : Limit P q (v+2*toll P)) :
    ∃ U ⊆ S, ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧ State a I q U G' (v+3*toll P) := by
  have hl : 0 ≤ toll P := by unfold toll;positivity
  have hv' : Limit P q v := le_trans (by linarith : v ≤ v+2*toll P) hv
  obtain ⟨w,hw⟩ := has_frame hf (one_le_exp_iff.mpr (level_pos ..).le)
    (exp_pos _).le hc
  obtain ⟨E,he,hE,hd,H,hh,ht⟩ := hw.bi_uniform h hs ha (by omega) hv' hg
  have h₁ := h.shrink he hu hE
  have hn := h.pos
  have hcal : BiCalibrated a I q C S E G (fun g => H g ∧ Occurs E g)
      (v+2*toll P) w :=
    ⟨h,hs,ha,hw,hc,he,card_pos.mp (by omega),hd,fun g h => hh g h.1,
      fun _ h => h.2,ht.occurs,hv⟩
  obtain ⟨U,hU,h₂,h₃⟩ := hcal.common hb h₁
  have h₄ : ((S \ U).card:ℝ) ≤ exp (-2*q)*P.card := by
    apply (loss_trans he hU hE h₂).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);rw [max_def];split <;> linarith [h.size]
  have h₅ : P.card ≤ 2*U.card := by
    have hs' : 7*(P.card:ℝ) ≤ 8*S.card := by exact_mod_cast hu
    have hk : 8*exp (-2*q) ≤ 1 := by rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    rw [card_sdiff_of_subset (hU.trans he),Nat.cast_sub (card_le_card (hU.trans he))] at h₄
    have hu' : (P.card:ℝ) ≤ 2*U.card := by
      linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
    exact_mod_cast hu'
  have hsub := hU.trans he
  let K := fun g => (H g ∧ Occurs E g) ∧ Visible P U q g
  have hk : ∀ g, K g → G g := fun g h => (hh g h.1.1).1
  refine ⟨U,hsub,h₄,K,hk,ha.mono hsub hk,?_,hf.shrink hb hsub h₅,
    h₃.mono Subset.rfl (fun _ h => h.1),fun _ h => h.2⟩
  rw [show v+3*toll P = v+2*toll P+P.card^3 by unfold toll;ring]
  exact (hcal.supply.mono hU (fun _ hg => hg) le_rfl le_rfl).bi_visible h (hsub.trans ha.sub)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_observer (hs : Supply S G (expense q P) v) (h : BiRegime P q C)
    (hv : Limit P q v) (hp : S ⊆ P) (hdense : 3*P.card ≤ 4*S.card) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) :
    ∃ g, G g ∧ Visible P U q g := by
  by_contra! hn
  have hu' := hu.trans hp
  have ht := (Nat.mul_le_mul_right U.card (card_le_card hu')).trans
    (h.ratio_le.data.dense_prod hp hu' hdense)
  have hlo := (h.product hh hh)
  rw [card_product] at hlo
  have ht' := Nat.cast_le (α:=ℝ) |>.mpr ht
  simp only [Nat.cast_mul,Nat.cast_ofNat] at ht' hlo
  suffices hb : ((h.ratio_le.data.pick (S ×ˢ U)).card:ℝ) ≤ exp (-11*q)*P.card^2/256 by
    linarith [mul_nonneg (exp_pos (-11*q)).le (sq_nonneg (P.card:ℝ))]
  apply hs.bi_small h hp hv h.limit_toll (product_subset_product Subset.rfl hu)
  intro R hr ht
  apply h.rare (hr.trans (comparisons_mono (offDiag_mono hp) _))
  intro z hz
  obtain ⟨h₁,h₂,hg⟩ := ht z hz
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hn _ hg⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.bi_independent (hs : State a I q S G v) (h : BiRegime P q C)
    (hdense : 3*P.card ≤ 4*S.card) (hv : Limit P q v) (hu : U ⊆ S) (hh : cutoff q P.card ≤ U.card) (i : ι) :
    Faithful a U (insert i I) := by
  obtain ⟨g,hg,hg'⟩ := hs.supply.bi_observer h hv hs.family.sub hdense hu hh
  have hp : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hh)
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hp
  intro b hb he
  have ht := hs.observe h.toLarge hg hu hg' hb
  rw [he,mul_zero] at ht
  have hr := hs.faithful _ (rows_residual (a:=a) (g:=g) hb)
    (ht.antisymm (osc_nonneg ..))
  have hu' (j) (hj : j ≠ i) : b j = 0 := by
    have hn : (a j).slope g ≠ (a i).slope g := fun e => hj (hs.family.sep _ hg e)
    have hj' := congrFun hr j
    simp only [residual,moved,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hj'
    rw [mul_comm _ (b j),← mul_sub] at hj'
    exact (mul_eq_zero.mp hj').resolve_right (sub_ne_zero.mpr hn)
  have hv' : b = Pi.single i (b i) := by
    ext1 j
    by_cases hj : j = i
    · subst j; simp
    rw [hu' _ hj,Pi.single_eq_of_ne hj]
  have hz := (le_osc a b hx hy).trans he.le
  have h₀ := norm_le_zero_iff.mp hz
  conv_lhs at h₀ => rw [hv']
  simp only [along,single_dotProduct,← mul_sub] at h₀
  have hi := (mul_eq_zero.mp h₀).resolve_right
    (sub_ne_zero.mpr fun h' => hxy ((a i).inj (hs.family.sub (hu hx)) (hs.family.sub (hu hy)) h'))
  exact funext fun j => by by_cases hj : j = i;exact hj.symm ▸ hi;exact hu' j hj

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.bi_exterior_small (hs : State a I q S G v) (h : BiRegime P q C)
    (hv : Limit P q v) (hf : f ∈ rows (insert i I)) (hu : U ⊆ S)
    (hdense : P.card ≤ 2*U.card) (hU : cutoff q P.card ≤ U.card) (hx : x ∈ U) (hp : 0 < osc a U f) :
    ((exterior a f S q x (osc a U f)).card:ℝ) < cutoff q P.card := by
  have hl := h.toLarge
  let E := exterior a f S q x (osc a U f)
  let η := exp (-100*firstLevel q)
  let J := gapCost P.card C (middle q) (exp (-200*q)) η
  have ht : Limit P q (J*P.card^3+toll P) := by
    have hj : Cap J (12*q) := by
      have hc := h.const
      unfold J η
      rw [gapCost,middle,Real.log_exp,h.log]
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,h.ge,large_level h.size (le_refl (firstLevel q))]
    rw [Limit,toll,← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_def];split <;> linarith [h.size]
  by_contra! hh
  have hor : Disjoint U E := by
    apply Finset.disjoint_left.mpr
    intro y hy he
    have h₁ : 1 < exp (4*level q 14) := one_lt_exp_iff.mpr
      (mul_pos (by norm_num) (level_pos ..))
    have h₂ := (mem_filter.mp he).2.trans (le_osc a f hy hx)
    exact (lt_mul_of_one_lt_left hp h₁).not_ge h₂
  have hg := h.ratio_le.data.gap_prod (hu.trans hs.family.sub)
    (show E ⊆ P from (filter_subset _ _).trans hs.family.sub) hdense hor
  have hlo := hl.product hh hh
  rw [card_product,← sq] at hlo
  have hg' := Nat.cast_le (α:=ℝ) |>.mpr hg
  rw [Nat.cast_mul,Nat.cast_ofNat] at hg'
  suffices hb : ((h.ratio_le.data.pick (E ×ˢ U)).card:ℝ) ≤ exp (-11*q)*P.card^2/256 by
    change exp (-11*q)*P.card^2 < ((E.card ^ 2 : ℕ) : ℝ) at hlo
    linarith [mul_nonneg (exp_pos (-11*q)).le (sq_nonneg (P.card:ℝ))]
  apply hs.supply.bi_small h hs.family.sub hv ht (product_subset_product (filter_subset _ _) hu)
  intro R hr he
  rw [← card_filter_add_card_filter_not (s:=R) (fun t => Visible P U q (ofPair t)),
    Nat.cast_add]
  apply add_le_add
  · apply (hs.family.slopes i _ ⟨le_rfl,h.first⟩).approx_count
      (prec_pos _) h.incidences h.const.nonneg h.middle_ge h.pos hs.family.sub
      ((filter_subset _ _).trans hr)
      (fun t => (along a f t.2 - along a f x)/(along a f t.1 - along a f x))
      _ h.Hδ (exp_pos _) (exp_pos _).le
    intro t ht
    obtain ⟨ht,hh⟩ := mem_filter.mp ht
    obtain ⟨h₁,h₂,hg⟩ := he t ht
    exact hs.outer hl hf hu hx hp (hr ht) hg hh h₁ h₂
  apply h.rare ((filter_subset _ _).trans
    (hr.trans (comparisons_mono (offDiag_mono hs.family.sub) _)))
  intro t ht
  obtain ⟨ht,hb⟩ := mem_filter.mp ht
  obtain ⟨h₁,h₂,_⟩ := he t ht
  exact ⟨mem_product.mpr ⟨(mem_product.mp h₁).2,(mem_product.mp h₂).2⟩,hb⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.bi_adjoin_row (hs : State a I q S G v) (h : BiRegime P q C) (hdense : 3*P.card ≤ 4*S.card) (hv : Limit P q v)
    (hf : f ∈ rows (insert i I)) (hu : U ⊆ S) (hh : P.card ≤ 2*U.card)
    (he : osc a U f ≤ 1) : Nearly a S (cutoff q P.card) (2*exp (4*level q 14)) f := by
  have hU := h.cutoff_small hh
  have ht : 1 < U.card := by exact_mod_cast (h.cutoff_gt.trans_le hU)
  by_cases hz : osc a U f = 0
  · have hf' := hs.bi_independent h hdense hv hu hU i f hf hz
    exact ⟨S,Subset.rfl,by simp [show 0 ≤ cutoff q P.card from zero_le_one.trans h.cutoff_gt.le],
      by simp [hf',osc];positivity⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
  have hp : 0 < osc a U f := lt_of_le_of_ne (osc_nonneg ..) (Ne.symm hz)
  let E := exterior a f S q x (osc a U f)
  refine ⟨S \ E,sdiff_subset,?_,osc_le (by positivity) ?_⟩
  · rw [Finset.sdiff_sdiff_eq_self (show E ⊆ S from filter_subset _ _)]
    exact (hs.bi_exterior_small h hv hf hu hh hU hx hp).le
  have hr (y) (hy : y ∈ S \ E) : ‖along a f y - along a f x‖ ≤ exp (4*level q 14) := by
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact (le_of_not_ge (fun he => hn (mem_filter.mpr ⟨hy,he⟩))).trans
      (mul_le_of_le_one_right (exp_pos _).le he)
  intro y hy z hz
  rw [two_mul,← sub_sub_sub_cancel_right (along a f y) (along a f z) (along a f x)]
  exact norm_sub_le_of_le (hr y hy) (hr z hz)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.bi_adjoin_broad (hs : State a I q S G v) (h : BiRegime P q C)
    (hdense : 3*P.card ≤ 4*S.card) (hd : Size q ι) (hv : Limit P q v) (i : ι) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-3*q)*P.card ∧ Broad a (insert i I) q E := by
  let J := insert i I
  let A := fun f => f ∈ rows J ∧ ∃ U ⊆ S, P.card ≤ 2*U.card ∧ osc a U f ≤ 1
  have hA : ∀ f, A f → f ∈ rows J ∧ Nearly a S (cutoff q P.card)
      (2*exp (4*level q 14)) f := by
    rintro f ⟨hf,U,hU,hh,hu⟩
    exact ⟨hf,hs.bi_adjoin_row h hdense hv hf hU hh hu⟩
  obtain ⟨E,he,hl,hm⟩ := combine A (zero_le_one.trans h.cutoff_gt.le) (by positivity) hA
  refine ⟨E,he,?_,?_⟩
  · apply hl.trans
    rw [cutoff,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have := hd.sub J
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.ge]
  intro U hu hh f hf
  by_cases hz : osc a U f = 0
  · have ht := hs.bi_independent h hdense hv (hu.trans he) (h.cutoff_small hh) i f hf hz
    simp [ht,osc]
  have hp := lt_of_le_of_ne (osc_nonneg a U f) (Ne.symm hz)
  let c := (osc a U f:ℂ)⁻¹
  have hc (V : Finset ℂ) : osc a V (c • f) = (osc a U f)⁻¹ * osc a V f := by
    rw [osc_smul];simp [c,abs_of_pos hp]
  have h₁ := hm (c • f) ⟨(rows _).smul_mem _ hf,U,hu.trans he,hh,
    by rw [hc,inv_mul_cancel₀ hp.ne']⟩
  rw [hc,inv_mul_le_iff₀ hp,mul_comm] at h₁
  apply h₁.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  have ht := hd.pow h.toLarge J (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  unfold actionBound
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.level_mono (show (2:ℝ) ≤ 14 by norm_num),
    h.level_ge (show (1:ℝ) ≤ 2 by norm_num),h.size,
    h.step (show (14:ℝ)+1 ≤ 16 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem State.bi_extend (h : BiRegime P q C) (hd : Size q ι)
    (hs : State a I q S G (totalCost P q I.card))
    (hl : ((P \ S).card:ℝ) ≤ pointLoss q I.card*P.card) (hi : i ∉ I) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q (insert i I).card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a (insert i I) q U G' (totalCost P q (insert i I).card) := by
  have hn := h.retained hs.family.sub (hl.trans
    (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)))
  have hdense : 3*P.card ≤ 4*S.card := by omega
  have hp := h.total_cost hd I
  have ht : 0 ≤ toll P := by unfold toll;positivity
  have hv : Limit P q (totalCost P q I.card) := le_trans (le_add_of_nonneg_right
    (show 0 ≤ 3*toll P by positivity)) hp
  obtain ⟨E,he,hE,hb⟩ := hs.bi_adjoin_broad h hdense hd hv i
  have he' := h.remaining he hE hn
  have hf := hs.bi_independent h hdense hv he (h.cutoff_small (by omega)) i
  let H := fun g => G g ∧ Visible P E q g
  have hx : Family P q a E H := hs.family.mono he (fun _ h => h.1)
  have hh : Supply E H (expense q P) (totalCost P q I.card+toll P) :=
    (hs.supply.mono he (fun _ hh => hh) le_rfl le_rfl).bi_visible h hx.sub
  have hu : Limit P q ((totalCost P q I.card+toll P)+2*toll P) := by
    rw [add_assoc,show toll P+2*toll P = 3*toll P by ring]
    exact hp
  obtain ⟨U,hU,hl',G',hg,hr⟩ := bi_recondition h hd hx hh hf hb
    (hs.adjoin_action h.toLarge he i) he' hu
  refine ⟨U,hU.trans he,?_,G',fun _ h' => (hg _ h').1,?_⟩
  · apply (loss_trans hs.family.sub (hU.trans he) hl (loss_trans he hU hE hl')).trans
    rw [card_insert_of_notMem hi,pointLoss,pointLoss,Nat.cast_add,Nat.cast_one]
    have hm := exp_le_exp.mpr (show -3*q ≤ -2*q by linarith [h.ge])
    linarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg P.card : (0:ℝ) ≤ _)]
  rw [card_insert_of_notMem hi,show totalCost P q (I.card+1) =
      totalCost P q I.card+toll P+3*toll P by unfold totalCost; push_cast; ring]
  exact hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiRegime.flag (h : BiRegime P q C) (hd : Size q ι)
    (ha : Family P q a S G)
    (hl : ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card)
    (hh : Supply S G (expense q P) (exp (24*q)*toll P)) (I : Finset ι) :
    ∃ U ⊆ S, ((P \ U).card:ℝ) ≤ pointLoss q I.card*P.card ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g) ∧
        State a I q U G' (totalCost P q I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    let H := fun g => G g ∧ Visible P S q g
    have he : ∀ g, H g → G g := fun _ h => h.1
    refine ⟨S,Subset.rfl,by simpa [pointLoss] using hl,H,he,ha.mono Subset.rfl he,
      ?_,fun _ hf _ => rows_empty hf,?_,fun _ h => h.2⟩
    · simp only [totalCost,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero]
      exact hh.bi_visible h ha.sub
    intro Y _ _ f hf
    simp [rows_empty hf,osc]
  | @insert i I hi ih =>
    obtain ⟨V,hv,hV,H,hh,ht⟩ := ih
    obtain ⟨U,hu,hU,H',h',ht'⟩ := ht.bi_extend h hd hV hi
    exact ⟨U,hu.trans hv,hU,H',fun _ hh' => hh _ (h' _ hh'),ht'⟩

end

variable {K : Subfield ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiRegime.simultaneous (h : BiRegime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨a,S,G,hm,hf,hl,hs⟩ := h.bi_family h.ratio_le h.incidences h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨a,U,H,hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_family_with_lift (h : Large P.card q C) (hp : Bip P) (hC : SparseCount C)
    (f : Lift P K) (ho : Over P K) (A : Finset (K →+* ℂ)) (ha : Cap A.card q)
    (he : ∀ E ∈ conflicts A, ¬Over P E) :
    ∃ (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      (∀ i : A, (a i).slope = multiplier i.val) ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) ∧
      Family P q a S G ∧
      ((P \ S).card:ℝ) ≤ exp (-5*q)*P.card ∧
      Supply S G (exp (-16*q)*P.card^2) (exp (24*q)*P.card^3) := by
  choose a T hb using fun i : A => h.bi_normalize hp hC (f.coordinate i.val)
  have hs (i : A) : (a i).slope = multiplier i.val := (hb i).2.1
  have hw : Cap (Fintype.card A) q := by simpa using ha
  obtain ⟨S,hS,ht,hl,hb'⟩ := h.common hw (fun i => (hb i).1)
  let G₀ := fun g => Middle P (middle q) g ∧ separates A g.u
  have hg : Supply S G₀ _ _ := (h.bi_separation hp hC ho A ha he).mono hS (fun _ hg => hg)
    le_rfl le_rfl
  let G := fun g => G₀ g ∧ ∀ i, Band q ((a i).slope g)
  refine ⟨a,S,G,hs,fun i => (hb i).2.2,⟨hS,fun i _ hx => (hb i).1.bounded _ (ht i hx),?_,?_,
    fun _ hh => hh.1.1,?_,fun _ hh => hh.2⟩,hl,?_⟩
  · intro i y hy c
    exact lt_of_le_of_lt (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (ht i))))
      ((hb i).1.disk y hy c)
  · exact fun i y hy => ((hb i).1.slopes y hy).mono (ht i) le_rfl
  · intro g hh i j hij
    simp only [hs] at hij
    exact Subtype.ext (multiplier_inj hh.1.2 i.property j.property hij)
  apply (hg.inter hb').mono Subset.rfl (fun _ hh => hh) _ (by simp)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_self];linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiRegime.simultaneous_lift (h : BiRegime P q C)
    (A : Finset (coord P (middle q) →+* ℂ)) (hd : Size q A) :
    ∃ (f : Lift P (coord P (middle q))) (a : A → Coordinate P) (S : Finset ℂ) (G : Motion → Prop),
      Simultaneous P q A a S G ∧
      (∀ i : A, ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ, ∀ x, (a i).val x = (i.val (f.val x)-c)/r) := by
  have hh : Cap A.card q := by
    unfold Size at hd
    rw [Fintype.card_coe] at hd
    exact hd.mono (by linarith [h.ge])
  have he (E) (hE : E ∈ conflicts A) : ¬Over P E := by
    obtain ⟨⟨σ,τ⟩,hm,rfl⟩ := mem_image.mp hE
    exact not_over_equalizer σ τ (mem_offDiag.mp hm).2.2
  obtain ⟨f⟩ := lift_of_over h.over
  obtain ⟨a,S,G,hm,hv,hf,hl,hs⟩ := h.bi_family_with_lift h.ratio_le h.incidences f h.over A hh he
  obtain ⟨U,_,hu,H,_,ht⟩ := h.flag hd hf hl hs univ
  rw [card_univ,Fintype.card_coe] at ht
  exact ⟨f,a,U,H,⟨hm,hd,hu.trans (mul_le_mul_of_nonneg_right
    (h.point_loss hd univ) (Nat.cast_nonneg _)),ht⟩,hv⟩

namespace Places

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_choose (h : BiRegime P q C) (hd : ¬FieldModel P (100 * W P.card ^ 2))
    (δ : ℝ) :
    ∃ (U A : Finset (coord P (middle q) →+* ℂ)) (j : Fin 4)
      (f : Lift P (coord P (middle q))) (a : A → Coordinate P)
      (S : Finset ℂ) (G : Motion → Prop),
      Chosen P q δ stable_coord U A j f a S G := by
  obtain ⟨S,hs⟩ := many_embeddings stable_coord h.over hd
  obtain ⟨h₁,h₂,h₃⟩ := count_bounds h.toLarge
  have hs' : 4*(4*count P.card) ≤ S.card := by
    have hr : (4:ℝ)*(4*count P.card) ≤ S.card := by
      rw [hs];push_cast
      linarith [Nat.lt_floor_add_one (100*W P.card ^ 2)]
    exact_mod_cast hr
  obtain ⟨V,_,hv,hv'⟩ := representatives stable_coord S hs'
  let A := V.biUnion (orbit stable_coord)
  have ha : Size q A := by
    apply h.dim
    rw [Fintype.card_coe]
    have ht : A.card ≤ 4*(4*count P.card) := hv ▸ union_bound stable_coord V
    have ht' : (A.card:ℝ) ≤ 4*(4*count P.card) := by exact_mod_cast ht
    linarith
  obtain ⟨f,a,T,G,sim,ha'⟩ := h.simultaneous_lift A ha
  choose color hc using kind_exists (K:=coord P (middle q)) G δ
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s:=V) (f:=color) (fun _ _ => mem_univ _) univ_nonempty
    (n:=count P.card) (by simpa using hv.ge)
  obtain ⟨U,hU,he⟩ := exists_subset_card_eq hj
  have hu := hU.trans (filter_subset _ _)
  refine ⟨U,A,j,f,a,T,G,he,hv'.subset hu,?_,?_,?_,sim,ha'⟩
  · intro σ hσ τ hτ
    exact mem_biUnion.mpr ⟨σ,hu hσ,hτ⟩
  · intro σ he
    obtain ⟨x,_,y,_,hx⟩ := one_lt_card.mp (show 1 < S.card by omega)
    exact hx (uniqueness he x y)
  · intro σ hσ
    rw [← (mem_filter.mp (hU hσ)).2]
    exact hc σ

end Places

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.bi_rich {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : BiRegime P q C) :
    ∃ R ⊆ all S, (∀ z ∈ R, G (ofPair z)) ∧ toll P < (R.card:ℝ) := by
  have hp := ha.state.family.sub
  have := h.retained hp ha.loss
  exact ha.state.supply.bi_rich h (ha.limit h.toLarge) hp (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Simultaneous.bi_difference {K : Subfield ℂ} {A : Finset (K →+* ℂ)} {a : A → Coordinate P}
    (ha : Simultaneous P q A a S G) (h : BiRegime P q C) :
    ∃ g g', G g ∧ G g' ∧ ∀ i : A,
      exp (-level q 94) < ‖multiplier i.val g'-multiplier i.val g‖ ∧
      ‖multiplier i.val g'-multiplier i.val g‖ ≤ exp (-level q 90) := by
  have he : 10*level q 1*level q 90 ≤ level q 93 := by
    rw [mul_assoc,← level_add]
    linarith [h.step (show (1:ℝ)+90+1 ≤ 93 by norm_num),level_pos q (1+90)]
  obtain ⟨R,hr,hg,hb⟩ := ha.bi_rich h
  obtain ⟨z,hz,z',hz',hu⟩ := ha.state.family.difference h.toLarge ha.size
    (h.level_mono (by norm_num)) he (h.level_range (by norm_num) (by norm_num)) hr hg hb
  refine ⟨_,_,hg z hz,hg z' hz',fun i => ?_⟩
  have hi := hu i
  rw [ha.mul] at hi
  exact ⟨lt_of_le_of_lt (exp_le_exp.mpr (by
    linarith [h.step (show (93:ℝ)+1 ≤ 94 by norm_num),level_pos q 93])) hi.1,hi.2⟩

end Erdos89.Scale
end
