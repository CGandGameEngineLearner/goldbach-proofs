import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxSieveWeights
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxNormalize
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxTrim

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
Further changes for bichromatic sets: rebalance before forming the block and after extracting the new box.
-/

/- BoxImprovement -/
section
noncomputable section
open Finset Real Filter NumberField
open scoped Classical Pointwise ComplexConjugate nonZeroDivisors

namespace Erdos89.Rotation.Signal.Wide.Terminal.Rebox

open Erdos89.Progress Growth Descent Initial

variable {P Q V : Finset ℂ} {t d : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def innerScale (t : ℝ) := (1/10000)*t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem innerScale_top : Tendsto innerScale atTop atTop :=
  Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem old_inner (t : ℝ) : old (innerScale t) = t := by unfold old innerScale; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem layout_bound :
    ∀ᶠ t : ℝ in atTop, ∀ (V : Finset ℂ) (n : ℕ), 0 < V.card → n ≤ 2*V.card →
      ((V-V).card:ℝ) ≤ n*big 0.00000000001 t →
      Nonempty (Layout V (exp (0.00001 * innerScale t))) := by
  have hb : (0:ℝ) < 0.00000000001 := by norm_num
  filter_upwards [(loss_rate hb).le (b:=0.000000001) (by norm_num),
    (rank_rate hb).le (b:=0.000000001) (by norm_num)] with t hs hr V n hv hn hd
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact layout (spread_small hv hn hd) hs hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem loss_rates (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, exp (-d*t) ≤ 1/4 ∧
      2*exp (-d*t) + exp (-0.03*innerScale t) ≤ 1 / t^4 := by
  have ha : ∀ᶠ t : ℝ in atTop, 4*t^4 ≤ exp (d*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hb : ∀ᶠ t : ℝ in atTop, 2*t^4 ≤ exp (0.000003*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [ha,hb,eventually_ge_atTop 1] with t h₁ h₂ ht
  have hp : 0 < t := by linarith
  have hh : 1 ≤ t^4 := one_le_pow₀ ht
  rw [neg_mul,exp_neg,innerScale,← mul_assoc (-0.03),
    show (-0.03:ℝ)*(1/10000) = -0.000003 by norm_num,neg_mul,exp_neg]
  have he : (exp (d*t))⁻¹ ≤ 1/(4*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₁
  have he' : (exp (0.000003*t))⁻¹ ≤ 1/(2*t^4) := by
    rw [one_div]; exact (inv_le_inv₀ (exp_pos _) (by positivity)).mpr h₂
  refine ⟨he.trans (one_div_le_one_div_of_le (by norm_num) (by linarith)),?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)) he').trans_eq (by field_simp; ring)

variable {A B R : Finset ℂ} {ε : ℝ}

theorem keep_inter (ha : A ⊆ P) (hc : P.card = 2*A.card)
    (h : ((P \ V).card:ℝ) ≤ ε*P.card) :
    (A.card:ℝ)*(1-2*ε) ≤ (A ∩ V).card := by
  have hs : A \ (A ∩ V) ⊆ P \ V := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ha hx,fun hv => hy (mem_inter.mpr ⟨hx,hv⟩)⟩
  have he : ((A \ (A ∩ V)).card:ℝ) + (A ∩ V).card = A.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show A ∩ V ⊆ A from inter_subset_left)
  have ht := (Nat.cast_le.mpr (card_le_card hs)).trans h
  rw [hc,Nat.cast_mul,Nat.cast_ofNat] at ht
  linarith only [ht,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 650000 in
theorem balance_after_loss (hp : P = A ∪ B) (hd : Disjoint A B) (he : A.card = B.card)
    (h : ((P \ V).card:ℝ) ≤ ε*P.card) (hε : ε ≤ 1/4) :
    ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = R.card ∧ (A.card:ℝ)*(1-2*ε) ≤ Q.card ∧
      Q ∪ R ⊆ V ∧ P.card ≤ 2*(Q ∪ R).card := by
  have hf := (congrArg Finset.card hp).trans (card_union_of_disjoint hd)
  have ha : A ⊆ P := by rw [hp]; exact subset_union_left
  have hb : B ⊆ P := by rw [hp]; exact subset_union_right
  have h₁ := keep_inter ha (by omega) h
  have h₂ := keep_inter hb (by omega) h
  rw [← he] at h₂
  obtain ⟨Q,hq,R,hr,heq,hs⟩ := balance_subsets h₁ h₂
  have hq' := hq.trans inter_subset_left
  have hr' := hr.trans inter_subset_left
  refine ⟨Q,hq',R,hr',heq,hs,union_subset (hq.trans inter_subset_right)
    (hr.trans inter_subset_right),?_⟩
  have hq₀ : A.card ≤ 2*Q.card := by
    exact_mod_cast (show (A.card:ℝ) ≤ 2*Q.card by
      linarith only [hs,mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg A.card)])
  rw [card_union_of_disjoint (hd.mono hq' hr')]
  omega

theorem count_after_loss (hP : 2 ≤ P.card) (hv : V ⊆ P) (hn : P.card ≤ 2*V.card)
    (hq : Q ⊆ A) (hr : R ⊆ B)
    (h : (Cross661.count A B:ℝ)*√(L P.card) ≤ (P.card:ℝ)/2) :
    (Cross661.count Q R:ℝ)*√(L V.card) ≤ V.card := by
  have hl := Real.sqrt_le_sqrt (L_mono (by omega : 1 ≤ V.card) (card_le_card hv))
  have hΔ : (Cross661.count Q R:ℝ) ≤ Cross661.count A B :=
    Nat.cast_le.mpr (Cross661.mono hq hr)
  apply (mul_le_mul hΔ hl (Real.sqrt_nonneg _) (Nat.cast_nonneg _)).trans
  have hn' : (P.card:ℝ) ≤ 2*V.card := by exact_mod_cast hn
  linarith only [h,hn']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem new_block :
    ∀ᶠ t : ℝ in atTop, ∀ {P V A B : Finset ℂ} {F : StableField}, Start P F t →
      V ⊆ P → P.card ≤ 2*V.card → V = A ∪ B → Disjoint A B → A.card = B.card →
      (Cross661.count A B:ℝ)*√(L V.card) ≤ V.card →
      ((V-V).card:ℝ) ≤ P.card * big 0.00000000001 t →
      ∃ q : BlockData V F (innerScale t), q.ctx.red = A ∧ q.ctx.blue = B := by
  have hd : ∀ᶠ t : ℝ in atTop, t^3 ≤ exp (0.000000001*t) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hd,layout_bound,innerScale_top.eventually (eventually_ge_atTop 1)]
    with t hd hL ht P V A B F s hv hn hV hdis heq hr hΔ
  have h₀ := s.many
  obtain ⟨l⟩ := hL V P.card (by omega) hn hΔ
  have hh : ∃ ctx : BiConditions V F (old (innerScale t)), ctx.red = A ∧ ctx.blue = B := by
    rw [old_inner]
    exact s.bi_conditions hv hn hV hdis heq hr
  obtain ⟨ctx,ha,hb⟩ := hh
  refine ⟨⟨l,ctx,s.deg.trans ?_,ht⟩,ha,hb⟩
  rw [innerScale,← mul_assoc,show (0.00001:ℝ)*(1/10000) = 0.000000001 by norm_num]
  exact hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem retained (hv : V ⊆ P) (hx : (P.card:ℝ)*(1-2*exp (-d*t)) ≤ V.card)
    (hs : (1-exp (-0.03*innerScale t))*V.card ≤ (Q.card:ℝ))
    (hl : 2*exp (-d*t) + exp (-0.03*innerScale t) ≤ 1/t^4) :
    (P.card:ℝ)*(1-1/t^4) ≤ Q.card := by
  have hn := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hv))
    (exp_pos (-0.03*innerScale t)).le
  have hp := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) P.card)
  linarith only [hx,hs,hn,hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem improve_normalized :
    ∀ᶠ t : ℝ in atTop, ∀ {P A B : Finset ℂ} {F : StableField}, Start P F t →
      P = A ∪ B → Disjoint A B → A.card = B.card →
      (Cross661.count A B:ℝ)*√(L P.card) ≤ (P.card:ℝ)/2 →
      ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = R.card ∧
        (A.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox (Q ∪ R) (exp (t/2)) ((t/2)^3) := by
  obtain ⟨d,hd,hset⟩ := Orders.difference_set (b:=0.00000000001) (by norm_num)
  filter_upwards [hset,Obstruction.inner_degree,new_block,innerScale_top.eventually rebox,
    loss_rates hd] with t hset hdeg hB hmodel hl P A B F s hp hdis heq hc
  have hn := s.many
  obtain ⟨ctx,_,_⟩ := s.bi_conditions Subset.rfl (by omega) hp hdis heq
    (hc.trans (by linarith [Nat.cast_nonneg (α:=ℝ) P.card]))
  obtain ⟨V,hv,hx,hΔ⟩ := hset ctx
  obtain ⟨A',ha,B',hb,heq',hra,hw,hnw⟩ := balance_after_loss hp hdis heq hx hl.1
  have hdis' := hdis.mono ha hb
  have hsub := hw.trans hv
  have hrw := count_after_loss (by omega : 2 ≤ P.card) hsub hnw ha hb hc
  have hΔw := (Nat.cast_le.mpr (card_le_card (sub_subset_sub hw hw))).trans hΔ
  obtain ⟨q,hqa,hqb⟩ := hB s hsub hnw rfl hdis' heq' hrw hΔw
  have hm := hmodel q
  rw [hqa,hqb] at hm
  obtain ⟨Q,hq,R,hr,h₁,h₂,G,_,hG,hbox⟩ := hm
  have hg : (G.degree:ℝ) ≤ (t/2)^3 := (Nat.cast_le.mpr hG).trans (hdeg ctx)
  have hbox' : InBox (Q ∪ R) (exp (20*innerScale t)) ((t/2)^3) := ⟨G,hg,hbox⟩
  have hρ : 1 ≤ (1-exp (-0.03*innerScale t))*exp 1 := by
    have h₃ : exp (-0.03*innerScale t) ≤ 1/2 := by
      have h₄ : 2 ≤ t^4 := by
        exact le_trans (by linarith [s.large] : 2 ≤ t)
          (le_self_pow₀ (by linarith [s.large]) (by decide))
      linarith only [hl.2,exp_pos (-d*t),one_div_le_one_div_of_le (by norm_num) h₄]
    exact le_trans (by norm_num : (1:ℝ) ≤ (1/2)*2)
      (mul_le_mul (by linarith) (by linarith [add_one_le_exp 1]) (by norm_num) (by linarith))
  obtain ⟨X,hx,Y,hy,hxy,hs,hbox''⟩ :=
    balance_in_box hdis' heq' hq hr h₁ h₂ (by norm_num : (0:ℝ) ≤ 1) hρ hbox'
  refine ⟨X,hx.trans ha,Y,hy.trans hb,hxy,retained ha hra hs hl.2,hbox''.mono ?_ le_rfl⟩
  rw [add_comm]
  apply grow_exp <;> unfold innerScale <;> linarith [s.large]

end Erdos89.Rotation.Signal.Wide.Terminal.Rebox

namespace Erdos89
open Rotation.Signal.Wide.Terminal.Rebox

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cross_box_improvement :
    ∀ᶠ t : ℝ in atTop, ∀ A B : Finset ℂ, Disjoint A B → A.card = B.card →
      Admissible (A ∪ B) exponent t →
      (Cross661.count A B:ℝ)*√(L (A ∪ B).card) ≤ ((A ∪ B).card:ℝ)/2 →
      ∃ Q ⊆ A, ∃ R ⊆ B, Q.card = R.card ∧
        (A.card:ℝ)*(1-1/t^4) ≤ Q.card ∧ InBox (Q ∪ R) (exp (t/2)) ((t/2)^3) := by
  filter_upwards [bi_normalize_admissible,improve_normalized] with t hn hi A B hd he ha hc
  obtain ⟨u,v,F,hu,⟨s⟩⟩ := hn A B hd he ha
    (hc.trans (by linarith [Nat.cast_nonneg (α:=ℝ) (A ∪ B).card]))
  obtain ⟨hp,hd',he'⟩ := split_copy hd he hu v
  obtain ⟨Q,hq,R,hr,hqr,hsize,hbox⟩ := hi s hp hd' he' (by
    rw [cross_copy A B hu v,Progress.copy_card _ hu v]
    exact hc)
  obtain ⟨V,hv,W,hw,hv',hw',hbox'⟩ := pull_both hu hq hr hbox
  rw [Progress.copy_card A hu v] at hsize
  exact ⟨V,hv,W,hw,hv'.trans (hqr.trans hw'.symm),by rwa [hv'],hbox'⟩

end Erdos89
end
end
