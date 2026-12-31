import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorLump
import Conjectures.Erdos.P89.WidePlane

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include two angles from comparisons of mixed segments.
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

open scoped Pointwise
variable {I : Finset (Finset Label)}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCovered.number_sq (hc : BiCovered P X Y n b Z F m I) :
    ((I ×ˢ I).card:ℝ) ≤ F^40096 := by
  rw [card_product,Nat.cast_mul,show 40096 = 20048+20048 by decide,pow_add]
  exact mul_self_le_mul_self (by positivity) hc.number

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCovered.assign (hc : BiCovered P X Y n b Z F m I)
    (hg : ‖g.u‖ = 1) (hb : Big i P n Z F g) :
    ∃ p ∈ I ×ˢ I, m/F^50000 ≤ (matched P (Z^100)⁻¹ i g p.1 p.2).card := by
  let v := (Z^100)⁻¹
  let D := labels (dom i P g) v
  let f := fun p : Finset Label × Finset Label => matched P v i g p.1 p.2
  have hf := hc.cluster.Fpos
  have hm := one_pos.trans_le hc.cluster.min
  have hd : D ⊆ (I ×ˢ I).biUnion f := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    obtain ⟨X,hX,ha⟩ := mem_biUnion.mp (hc.cover (mem_image_of_mem _ hx))
    obtain ⟨Y,hY,hb⟩ := mem_biUnion.mp (hc.cover (mem_image_of_mem _ hy))
    exact mem_biUnion.mpr ⟨(X,Y),mem_product.mpr ⟨hX,hY⟩,
      mem_filter.mpr ⟨ha,x,hx,rfl,hb⟩⟩
  have hl : m/F^62 ≤ (D.card:ℝ) := hc.cluster.sites hg hb
  have hd' : D.Nonempty := card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl))
  obtain ⟨a,ha⟩ := hd'
  obtain ⟨p,hp,-⟩ := mem_biUnion.mp (hd ha)
  refine exists_le_of_sum_le (f:=fun _ => m/F^50000) (g:=fun p => ((f p).card:ℝ))
    ⟨p,hp⟩ ?_
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum]
  apply le_trans _ (Nat.cast_le.mpr ((card_le_card hd).trans card_biUnion_le))
  apply le_trans _ hl
  apply le_trans (mul_le_mul_of_nonneg_right hc.number_sq (by positivity))
  have h₁ : 1 ≤ F := by linarith [hc.cluster.wide]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = m * F^(40096+62) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (by decide)) hm.le

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCovered.many_angles (hc : BiCovered P X Y n b Z F m I) (q : Quota n b F) (hz : F^400 ≤ Z)
    (hu : F ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b) :
    ∃ i, ∃ G : Finset Motion, u^2 < ((G.image fun g : Motion => arc (u^10)⁻¹ g.u).card:ℝ) ∧
      ∀ g ∈ G, ‖g.u‖ = 1 ∧ ∃ p ∈ I ×ˢ I,
        m/F^50000 ≤ (matched P (Z^100)⁻¹ i g p.1 p.2).card := by
  have hd := hc.dense.1.edges hc.dense.2 q.pos (by norm_num)
  obtain ⟨A,-,ha,hp,hs⟩ := q.bi_both hc.cluster.toTraffic hz hc.few
    (product_subset_product inter_subset_left inter_subset_left)
    (cross_mono inter_subset_right inter_subset_right) hd
  obtain ⟨i,B,hb,he,ht⟩ := some_way (fun i z => Big i P n Z F (move i z))
    (D:=A) (fun z h => (hp z h).1)
  let G := B.image (move i)
  have hg (g) (h : g ∈ G) : ‖g.u‖ = 1 ∧ Big i P n Z F g := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨unit_move i (ha (hb hz)),he _ hz⟩
  refine ⟨i,G,?_,fun g h => ⟨(hg g h).1,hc.assign (hg g h).1 (hg g h).2⟩⟩
  by_contra! h
  have hm := (compare_sum (hb.trans ha) i).trans
    (hc.cluster.few_angles q hu hZ hl (fun g h' => ⟨(hg g h').1,(hg g h').2.1.le⟩) h)
  have hx : (1000:ℝ)^3 ≤ (b:ℝ)^3 := pow_le_pow_left₀ (by norm_num) q.big _
  have hn := q.npos
  have hbp := q.pos
  have h₁ : (9000:ℝ) < (b:ℝ)^3 := by linarith
  linarith only [hs,ht,hm,mul_lt_mul_of_pos_right h₁ (by positivity : 0 < (b:ℝ)^2*n^3)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCovered.two_angles (hc : BiCovered P X Y n b Z F m I) (q : Quota n b F)
    (hu : F^50000 ≤ u) (hZ : u ≤ Z) (hl : log u ≤ b) :
    ∃ X Y i g h, AnglePair P Z F m u X Y i g h := by
  have h₁ := q.oneF
  have hpow {j k : ℕ} (h : j ≤ k) := pow_le_pow_right₀ h₁ h
  have hf : F ≤ u := by simpa using (hpow (show 1 ≤ 50000 by decide)).trans hu
  obtain ⟨i,G,hg,hs⟩ := hc.many_angles q ((hpow (show 400 ≤ 50000 by decide)).trans
    (hu.trans hZ)) hf hZ hl
  have hu₀ := q.posF.trans_le hf
  have hunit := fun g h => (hs g h).1
  choose! p hp hx using fun g h => (hs g h).2
  let f := fun g : Motion => arc u⁻¹ g.u
  let k := fun g : Motion => arc (u^10)⁻¹ g.u
  have ha : ((G.image f).card:ℝ) ≤ 16*(2*u)+12 := by
    refine arc_size Motion.u (by positivity) (by positivity) ?_
    intro g hg h hh
    apply (norm_sub_le ..).trans
    rw [hunit _ hg,hunit _ hh,mul_assoc,mul_inv_cancel₀ hu₀.ne']
    norm_num
  by_contra! he
  apply not_le_of_gt hg
  have ht : ((G.image k).card:ℝ) ≤ (16*(2*u)+12) * (F^40096 * (16*1+12)) := by
    apply image_by k ha (by positivity)
    intro B hB h₁
    have hB' : ((B.image p).card:ℝ) ≤ F^40096 := (Nat.cast_le.mpr (card_le_card
      (image_subset_iff.mpr fun g h => hp g (hB h)))).trans hc.number_sq
    apply image_by k hB' (by norm_num)
    intro D hD h₂
    apply arc_size Motion.u (by positivity) (by norm_num)
    intro g hg' h hh'
    have h₃ := hB (hD hg')
    have h₄ := hB (hD hh')
    have hd := arc_diam (inv_pos.mpr hu₀) (hunit g h₃) (hunit h h₄)
      (h₁ _ (hD hg') _ (hD hh'))
    rw [one_mul]
    by_contra! h₅
    have h₆ := mem_product.mp (hp g h₃)
    refine he (p g).1 (p g).2 i g h
      ⟨(hc.lumps _ h₆.1).1,(hc.lumps _ h₆.2).1,hunit g h₃,hunit h h₄,
        ⟨h₅.le,hd⟩,hx g h₃,?_⟩
    rw [h₂ _ hg' _ hh']
    exact hx h h₄
  apply ht.trans
  have hF := hc.cluster.wide
  have hh : 1232 * F^40096 ≤ u := by
    calc
      _ ≤ F^2 * F^40096 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact (hpow (by decide)).trans hu
  calc
    _ ≤ (44*u) * (F^40096 * (16*1+12)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = u*(1232*F^40096) := by ring
    _ ≤ _ := by rw [sq]; gcongr

open Scale Digits
variable {T q : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Traffic.bi_impossible (hc : Traffic P n Z (spreadF q)) (hn : Large n q C)
    (hq : Quota n b (spreadF q)) (hlog : level q 3000 ≤ b)
    (ht : level q 7000 ≤ T) (he : exp T = Z^100)
    (hf : Palette P X Y n b) (hd : PairDense P X Y n b 256) : False := by
  obtain ⟨hu,hZ⟩ := hc.arc_bounds hn ht he
  have hz := (pow_le_pow_right₀ hq.oneF (show 400 ≤ 50000 by decide)).trans (hu.trans hZ)
  obtain ⟨E,-,m,I,hI⟩ := hc.bi_cover hq hz hf hd
  obtain ⟨X,Y,i,g,h,hp⟩ := hI.two_angles hq hu hZ (by rw [arcU,log_exp];exact hlog)
  exact hI.cluster.block_pair hn ht he hp


end Erdos89.Spatial
end
