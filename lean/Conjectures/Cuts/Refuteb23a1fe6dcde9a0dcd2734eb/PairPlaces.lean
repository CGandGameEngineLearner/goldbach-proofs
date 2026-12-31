import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.PairOrders
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ReboxUniform
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorSpread
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorLists

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Use the cross comparison bound in the first rectangles and count only the lost cross pairs.
-/

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Local
open Motion
variable {P : Finset ℂ} {C H K W d : ℝ} {D : Finset Segment}

set_option maxHeartbeats 450000 in
theorem pair_rectangle (co : Scale.CrossData P) (hn : 0 < P.card)
    (hs : D ⊆ co.edges) (hw : 0 ≤ W)
    (ha : (P.card:ℝ)^2 ≤ W * D.card) (hb : 2*W ≤ P.card) :
    (P.card:ℝ)^3 * √(L P.card) ≤ 4*W^2*(comparisons (Inner P D) lengthOf).card := by
  have hs' : D ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (co.edges_subset (hs hp))
    exact mem_product.mpr ⟨hx,hy⟩
  have h₀ : (P.card:ℝ)^2 ≤ 2*W*(Inner P D).card := by
    linarith only [ha,mul_le_mul_of_nonneg_left (card_inner hs') hw,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) P.card)]
  have h₂ := co.cs_on (R := Inner P D) (inter_subset_left.trans hs)
  have hp : (co.bill:ℝ)*√(L P.card) ≤ P.card := co.small
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h₀ 2) (sqrt_nonneg (L P.card))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < P.card)
  linarith only [h₃,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ W^2*√(L P.card)),
    mul_le_mul_of_nonneg_right hp
      (by positivity : 0 ≤ W^2*(comparisons (Inner P D) lengthOf).card)]

theorem Regular.pair_first (r : Regular P C H) (co : Scale.CrossData P)
    (hw : 0 ≤ W) (hb : 2*W ≤ P.card)
    (he : 4*W^2*(d+128*C*P.card^3*log H) < (P.card:ℝ)^3 * √(L P.card)) :
    CrossLaw P co.edges H K W d := by
  intro D hs _ ha
  apply many_of_bound r
  exact lt_of_mul_lt_mul_left (he.trans_le (pair_rectangle co r.nonempty hs hw ha hb)) (by positivity)

end Erdos89.Local
end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_region_first (C : ℝ) (hc : 1 ≤ C) (hC : SparseCount C) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → Scale.Bip P →
      ∀ N, big 0.1 (W n) ≤ N → BiRegion P C (big 0.15 (W n)) N 0.1 (W n) := by
  have he : ∀ᶠ x in atTop, 4 * (2*exp (0.001*x)*exp (0.001*x)^2)^2 *
      (C * exp (1*x) / exp (0.7*x) + 128*C*exp (0.15*x)) < exp (0.5*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hu : ∀ᶠ x in atTop, 2 * (2*exp (0.001*x)*exp (0.001*x)^2) ≤ big 0.15 x := by
    apply Rate.subpower
    · (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add)
    · norm_num
  have hn : ∀ᶠ x in atTop, 2 * big 0.15 x ≤ big 1 x := by
    filter_upwards [big_ge (show (0:ℝ) < 0.15 by norm_num) 2,
      big_pow (show (0.15:ℝ) < 1 by norm_num) 2] with x hx hy
    exact le_trans (by rw [sq]; gcongr) hy
  filter_upwards [tendsto_W.eventually he,tendsto_W.eventually hu,
    tendsto_W.eventually hn,tendsto_W.eventually (big_ge (show (0:ℝ) < 0.15 by norm_num) 2),
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n he hu hn h₂ hx h₁ P hP hp N hN
  subst n
  have hw : exp (W P.card) = L P.card := exp_log (L_pos h₁)
  have hn' : big 0.15 (W P.card) ≤ P.card := by
    have h : big 1 (W P.card) = 2 * (P.card:ℝ) := by
      rw [big,one_mul,hw,L,exp_log (by positivity)]
    rw [h] at hn
    linarith
  have hr : Regular P C (big 0.15 (W P.card)) := ⟨hC,by linarith,h₁,h₂⟩
  let co := hp.data
  refine ⟨hr,hc,hn',big_mono hx (by norm_num),hN,co.A,co.B,co.whole,co.disjoint,
    co.balance,hr.pair_first co (by positivity) (hu.trans hn') ?_⟩
  rw [one_mul,hw,show (0.5:ℝ)*W P.card = W P.card / 2 by ring,Real.exp_half,hw] at he
  unfold Local.scale big
  rw [log_exp]
  convert mul_lt_mul_of_pos_left he (by positivity : 0 < (P.card:ℝ)^3) using 1 <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_line_price :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ co : Scale.CrossData P,
      pairLine co (lineCap (W n)) ≤ exp (-0.06*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 1 / exp (0.5*x) + (192 / exp (0.08*x) +
      (4 / exp (0.5*x)) * (exp (0.08*x) + 1)) ≤ exp (-0.06*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,power_size 0.5,eventually_ge_atTop 1]
    with n ht hl hn P hP hp
  subst n
  have hn' : 1 ≤ P.card / exp (0.5*W P.card) := (one_le_div (exp_pos _)).mpr hl
  have h₁ := bip_bill hn hp
  have h₂ : 2*(hp.bill:ℝ)+2 ≤ 4 * (P.card/exp (0.5*W P.card)) := by linarith
  unfold pairLine
  calc
    _ ≤ P.card / exp (0.5*W P.card)*P.card +
        (192 * (P.card:ℝ)^2 / exp (0.08*W P.card) +
        4 * (P.card/exp (0.5*W P.card)) * (P.card * (exp (0.08*W P.card)+1))) := by
      refine add_le_add (le_mul_of_one_le_left (by positivity) hn') (add_le_add ?_ ?_)
      · exact div_le_div_of_nonneg_left (by positivity) (exp_pos _) (lineCap_ge _)
      · exact mul_le_mul h₂ (mul_le_mul_of_nonneg_left (lineCap_le _) (by positivity))
          (by positivity) (by positivity)
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_right ht (sq_nonneg (P.card:ℝ)) using 1 <;> first | rfl | ring
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_section_price (hC : 0 ≤ C) (h₀ : 0 ≤ C₀) (hg : γ ≤ 0.001) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ co : Scale.CrossData P,
      4 * exp (γ*W n) * pairSection co C C₀ (exp (4*W n)) (Spatial.fieldSpread n)
        (exp (γ*W n)) (lineCap (W n)) ≤ exp (-0.04*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, 4 * exp (γ*x) *
      (exp (-0.06*x) + exp (γ*x)*(6 / exp (4*x)) + exp (-0.15*x)) ≤ exp (-0.04*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    simp only [max_lt_iff,add_max]
    constructor <;> linarith
  filter_upwards [pair_line_price,compare_price hC h₀,tendsto_W.eventually hr,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hl hc ht hw hn P hP hp
  subst n
  have hm := bill_sqrt (b := 0.15) hn hp (hc P rfl) hw (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (P.card:ℝ)^2))
  rw [mul_assoc (4 * _),add_mul,add_mul]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hl P rfl hp) ?_) hm) (by positivity)
  exact le_of_eq (by ring)

theorem pair_cut (co : Scale.CrossData P) (hU : U ⊆ P) (hV : V ⊆ P)
    (h₁ : ((P \ U).card:ℝ) ≤ a) (h₂ : ((P \ V).card:ℝ) ≤ b)
    (h₃ : ((co.pick ((U ∩ V) ×ˢ (U ∩ V)) \ D).card:ℝ) ≤ c) :
    ((co.edges \ D).card:ℝ) ≤ 2 * P.card * (a+b) + c := by
  let J := D ∪ (P ×ˢ P \ co.edges)
  have h : (U ∩ V) ×ˢ (U ∩ V) \ J ⊆ co.pick ((U ∩ V) ×ˢ (U ∩ V)) \ D := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    have hv : U ∩ V ⊆ P := inter_subset_left.trans hU
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hp,?_⟩,fun h => hn (mem_union_left _ h)⟩
    by_contra hx
    exact hn (mem_union_right _ (mem_sdiff.mpr ⟨product_subset_product hv hv hp,hx⟩))
  have h' : co.edges \ D ⊆ P ×ˢ P \ J := by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp (co.edges_subset hp)
    refine mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩
    intro he
    exact (mem_union.mp he).elim hn fun h => (mem_sdiff.mp h).2 hp
  exact (Nat.cast_le.mpr (card_le_card h')).trans
    (cut_product hU hV h₁ h₂ ((Nat.cast_le.mpr (card_le_card h)).trans h₃))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def PairListed (co : Scale.CrossData P) (A γ : ℝ) :=
  ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W P.card)^3 →
    ∀ I : Finset (Place F.K), (∀ i ∈ I, exp (A*W P.card) ≤ (prime i:ℝ)) →
    ∀ {i : Bool} (X : Axis P F i), ∃ D ⊆ P.offDiag,
      ((co.edges \ D).card:ℝ) ≤ exp (-0.0005*W P.card)*P.card^2 ∧
      PerLength D (valuations X id I) (big (6*γ) (W P.card))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem bi_all_large (hg : 0 < γ) (hu : γ ≤ 0.001) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ∀ hp : Scale.Bip P, PairListed hp.data A γ := by
  obtain ⟨k,hk,hq⟩ := quotas hg hu
  obtain ⟨b,hb,hw⟩ := ample_windows (2*k) (by omega)
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨C₀,hc₀,hs⟩ := Spatial.bi_spread_result
  obtain ⟨A,hA,hn⟩ := bi_all_normal (show (0:ℝ)<0.1 by norm_num) (show 100 ≤ 100*b by linarith)
  have hc' : 0 ≤ C := by linarith
  have hc₀' : 0 ≤ C₀ := by linarith
  refine ⟨max A (100*b),hA.trans (le_max_left _ _),?_⟩
  filter_upwards [hq,hw,hs,bi_region_first C hc hC,tendsto_W.eventually hn,top_traffic hC hc,
    cover_range hg hb,tendsto_W.eventually (cost_lists hg),pair_section_price hc' hc₀' hu,
    tendsto_W.eventually cut_loss,tendsto_W.eventually (eventually_ge_atTop 0)]
    with n hq hw hs hr hn ht hl hcost hsec hcut hx P hP hp F hf hd I hi i X
  subst n
  let N := max (big 0.1 (W P.card)) (I.card:ℝ)
  obtain ⟨U,axes,h₁,hU⟩ := hn (hr P rfl hp N (le_max_left _ _)) hf I (le_max_right _ _)
    (fun i hi' => (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)).trans (hi i hi'))
  obtain ⟨V,hV,h₂,hLow,_⟩ := hs P rfl hp
  have hh : U ∩ V ⊆ P := (inter_subset_left : U ∩ V ⊆ U).trans hU.sub
  have hL : Spatial.LowOn (U ∩ V) P.card (Spatial.fieldSpread P.card) C₀ :=
    fun T h => hLow T (h.trans (inter_subset_right))
  have he : exp (b*W P.card)^100 = exp (100*b*W P.card) := by rw [pow_scale]; push_cast; rfl
  obtain ⟨l,hlt,hl⟩ := hl
  have hc : 0 < lineCap (W P.card) := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨D,hD,h₃,hlist⟩ := bi_large_orders hp.data hw (hU.mono (inter_subset_left : U ∩ V ⊆ U)) he.le
    (fun i hi' => he.le.trans ((exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hx)).trans (hi i hi')))
    hl (hq _ (by positivity) hd) (multiplicity I) hlt (ht.2 rfl hh) ht.1 hL hc
  have hd' := hD.trans (offDiag_mono hh)
  exact ⟨D,hd',(pair_cut hp.data hU.sub hV h₁ h₂ (h₃.trans (hsec P rfl hp.data))).trans (hcut _),
    per_length_mono (original_orders X hlist hd') hcost⟩
end Erdos89.Growth

end
