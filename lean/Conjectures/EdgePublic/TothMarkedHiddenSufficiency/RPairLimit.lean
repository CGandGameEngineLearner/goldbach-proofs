import Conjectures.EdgePublic.TothMarkedHiddenSufficiency.RPairFinite

namespace Mask847
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Filter Finset Topology Mark783 CyclicFourierFejer

variable {d l r m k p : ℕ}

open History726 Hide801
variable {h a R K n : ℕ}

variable {i j : ℕ} {β M P c : ℝ}

private lemma r_choices {α : ℕ → Type} (ne : ∀ l, Nonempty (α l))
    (P : (l : ℕ) → α l → Prop) (h : ∀ e : ∀ l, α l, ∀ᶠ l in atTop, P l (e l)) :
    ∀ᶠ l in atTop, ∀ e, P l e := by
  have hex (l) : ∃ e, P l e → ∀ x, P l x := by
    by_cases hu : ∀ x, P l x
    · exact ⟨Classical.choice (ne l),fun _ => hu⟩
    push Not at hu
    obtain ⟨e,he⟩ := hu
    exact ⟨e,fun hh => (he hh).elim⟩
  choose e he using hex
  exact (h e).mono he

private lemma r_ratio {d : ℕ} (hd : 3 ≤ d) {β M P c : ℝ}
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a : ℕ → ℕ} (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l) :
    Tendsto (fun l => (a l:ℝ) / V d l) atTop (𝓝 0) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk) (Eventually.of_forall fun l => by positivity)
  filter_upwards [sp,ha'] with l hl ha
  refine le_trans ?_ hl.hcut_ovl
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast ((ha.trans (Nat.le_succ _)).trans
    (Nat.le_mul_of_pos_left _ (by have := hl.hk_ge16; omega)))

private lemma r_lim {d r : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (hh : HitSmall d β)
    (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    (h : ℕ) (root : ∀ l, Fin r → X d l) (e : ∀ l, Fin h → E d l) (ε C : ℝ) :
    Tendsto (fun l => 12 / Real.sqrt (k_param d l:ℝ) +
      (8 * (((h+r:ℕ):ℝ) * hopLoss d (R l) (K l) β) +
      ((ε + C*(P / Real.sqrt (k_param d l:ℝ) + (a l:ℝ)/V d l + 1/k_param d l)) +
      4 * total h (r+sepN h) (k_param d l) 0 2 P 0
        (avg d l β (med (Fin.append (root l) (sepRoot (e l))) (a l) (large d a l))))))
      atTop (𝓝 ε) := by
  have hk : Tendsto (fun l => (k_param d l:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (kInf hd)
  have hq := Real.tendsto_sqrt_atTop.comp hk
  have hz := r_ratio hd sp ha'
  have hv : Tendsto (fun l => avg d l β
      (med (Fin.append (root l) (sepRoot (e l))) (a l) (large d a l))) atTop (𝓝 0) := by
    apply (medium_limit hd hh (fun l => Fin.append (root l) (sepRoot (e l))) ha hz).congr'
    filter_upwards [ha'] with l hl
    rw [small,min_eq_left hl]
  have ht := total_limit hd h (r+sepN h) 0 2 P (tendsto_const_nhds (x:=(0:ℝ))) hv
  have ht' := (ht.sub (hv.const_mul 4)).sub
    ((tendsto_const_nhds (x:=(6:ℝ))).div_atTop hq)
  simp only [add_sub_cancel_left, mul_zero, sub_zero, Function.comp_def] at ht'
  have hs := (((((tendsto_const_nhds (x:=P)).div_atTop hq).add hz).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hk)).const_mul C).const_add ε
  simpa only [mul_zero, add_zero, zero_add, Function.comp_def] using
    ((tendsto_const_nhds (x:=(12:ℝ))).div_atTop hq).add
      (((hball.const_mul ((h+r:ℕ):ℝ)).const_mul 8).add (hs.add (ht'.const_mul 4)))

private lemma r_weighted (hd : 3 ≤ d) (root : Fin r → X d l)
    {p : Fin h → E d l → ℝ} (hp : ∀ i, Prob (p i))
    {W ε : ℝ} (hW : 0 ≤ W) (hw : ∀ i u, p i u ≤ W)
    (he : 0 ≤ ε) (A : (Fin h → E d l) → ℝ) (ha : ∀ e, A e ≤ 8)
    (hs : ∀ e, PairSep d l R h e → RFar root R e → A e ≤ ε) :
    ∑ e, wt p e * A e ≤ ε + 8 * thin d h R W + 8 * rThin d h r R W := by
  have hprob := prob_wt hp
  have hpt (e) : A e ≤ ε + 8*(if PairSep d l R h e then (0:ℝ) else 1) +
      8*(if RFar root R e then (0:ℝ) else 1) := by
    split <;> split
    · simpa using hs e (by assumption) (by assumption)
    all_goals linarith only [ha e,he]
  refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hpt e) (hprob.1 e)).trans ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,hprob.2,one_mul,mul_left_comm _ (8:ℝ),← mul_sum]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bad_le hp hW hw) (by norm_num)))
    (mul_le_mul_of_nonneg_left (rfar_bad_le hd root hp hW hw) (by norm_num))

theorem r_pair_limit {d r : ℕ} (hd : 3 ≤ d) {β M P c : ℝ} (hβ : 0 ≤ β)
    (hh : HitSmall d β) (sp : ∀ᶠ l in atTop, WindowParamsSpec d l hd β M P c)
    {a K R : ℕ → ℕ} (ha : Tendsto a atTop atTop) (ha' : ∀ᶠ l in atTop, a l ≤ a_loc l)
    (hR : ∀ᶠ l in atTop, 8 ≤ R l) (hfit : ∀ᶠ l in atTop, 1 + (a l+1) * K l < R l)
    (hball : Tendsto (fun l => hopLoss d (R l) (K l) β) atTop (𝓝 0))
    {W : ℕ → ℝ} (hw : Tendsto (fun l => ((4*R l+1:ℕ):ℝ)^d * W l) atTop (𝓝 0))
    (hW : ∀ l, 0 ≤ W l)
    {root : ∀ l, Fin r → X d l} {F : ∀ l, Perm (X d l) → ℝ}
    (hf : ∀ l σ, |F l σ| ≤ 2) {i j h : ℕ} (hij : i+j=h)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop,
      RPoint (root l) (F l) hij (a l) (R l) ε C)
    {D : ∀ l, Fin h → E d l → ℝ} (hD : ∀ l i, Prob (D l i))
    (hDW : ∀ l i x, D l i x ≤ W l) :
    Tendsto (fun l => ∑ e, wt (D l) e *
      |rJ β (F l) hij e - rH β (F l) (a l) e|) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨C,hC,hp'⟩ := hp (ε/4) (by positivity)
  have hq : ∀ᶠ l in atTop, ∀ e, PairSep d l (R l) h e → RFar (root l) (R l) e →
      |rJ β (F l) hij e - rH β (F l) (a l) e| ≤ ε/2 := by
    apply r_choices (α:=fun l => Fin h → E d l) (fun _ => ⟨fun _ => (0,⟨0,by omega⟩)⟩)
    intro e
    have hx := r_lim hd hh sp ha ha' hball h root e (ε/4) C
    filter_upwards [sp,hp',hR,hfit,ha',hx.eventually (gt_mem_nhds
      (show ε/4 < ε/2 by linarith))] with l hs hl hr hft hal hsmall
    intro hsep hfar
    exact (rpair_finite hs hβ (hf l) (by positivity) hC hl hr hsep hfar hft hal
      (n:=large d a l) (Nat.le_add_left _ _)).trans hsmall.le
  have h₁ : Tendsto (fun l => thin d h (R l) (W l)) atTop (𝓝 0) := rthin_lim hw h h
  have h₂ := rthin_lim hw h r
  have ht : 0 < ε/32 := by positivity
  filter_upwards [sp,hq,h₁.eventually (gt_mem_nhds ht),h₂.eventually (gt_mem_nhds ht)]
    with l hs hl h₁l h₂l
  have hn : 0 ≤ ∑ e, wt (D l) e * |rJ β (F l) hij e - rH β (F l) (a l) e| :=
    sum_nonneg fun e _ => mul_nonneg ((prob_wt (hD l)).1 _) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (r_weighted hd (root l) (hD l) (hW l) (hDW l) (by positivity : 0 ≤ ε/2)
    _ (fun e => rjh_bd hs hβ (hf l) hij e (a l)) hl).trans_lt (by linarith only [h₁l,h₂l])

end
end Mask847
