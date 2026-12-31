import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorImbalance

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include reaching the root scale by reversing steps of ratio 1751/1750.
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
def biSteps (q : ℝ) := ⌈200000*q⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem biSteps_enough (hn : Large n q C) :
    log n / 3.5 ≤ level q 8000 * (1751/1750:ℝ)^(biSteps q) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn.pos
  have hl : log n ≤ exp (100*q) := by
    rw [← hn.log]; exact Real.log_le_log hp (show (n:ℝ) ≤ 2*n by linarith)
  have h₁ : 1 ≤ level q 8000 := by linarith [hn.tall (show (1:ℝ) ≤ 8000 by norm_num)]
  apply le_trans (b:=exp (100*q)) (by rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3.5)]; linarith [exp_pos (100*q)])
  apply le_trans _ (le_mul_of_one_le_left (by positivity) h₁)
  conv_rhs => lhs; rw [← exp_log (by norm_num : (0:ℝ) < (1751/1750:ℝ))]
  rw [← exp_nat_mul,exp_le_exp]
  have h₂ : 1/2000 ≤ Real.log (1751/1750:ℝ) := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < (1751/1750:ℝ))]
  have h₃ : 200000*q ≤ (biSteps q:ℝ) := Nat.le_ceil _
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) (biSteps q))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem biSteps_loss (hn : Large n q C) :
    (2*(biSteps q:ℝ)+2)*exp (-q) ≤ exp (-q/2) := by
  have h := hn.very_small
  have hq := hn.posq
  have he : Cap (biSteps q:ℝ) (q/4) := by
    have h₀ : Cap (200000*q) (q/8) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast); linarith [hn.size]
    exact (h₀.ceil (by positivity)).mono (by linarith [hn.size])
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  rw [max_def]
  split <;> linarith [hn.size]

set_option maxHeartbeats 2000000 in
theorem dense_enough (hn : Large n q C) (hb : exp (3*q) ≤ b)
    (hd : exp (-q)*n ≤ E.card) : Dense E n b 1024 := by
  have h₀ : 1024 ≤ exp q := by linarith [hn.size,Real.add_one_le_exp q]
  unfold Dense
  calc
    _ ≤ exp q*(n:ℝ)^2 := by gcongr
    _ = exp (3*q) * (exp (-q)*n)^2 := by
      rw [mul_pow,← mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
      norm_num
      ring_nf
      simp
    _ ≤ _ := by gcongr

set_option maxHeartbeats 2000000 in
theorem dense_after_loss (hn : Large n q C) (hb : exp (3*q) ≤ b)
    (hf : Palette E X Y n b) (hY : 2*Y.card ≤ n)
    (hc : (n:ℝ) ≤ (E.card:ℝ)+exp (-q/2)*n) : Dense (E ∩ X) n b 1024 := by
  have hw : exp (-q/2) ≤ 1/4 := by
    rw [show -q/2 = -(q/2) by ring,exp_neg,← one_div,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [hn.size,Real.add_one_le_exp (q/2)]
  have hh : E ⊆ (E ∩ X) ∪ Y := by
    intro x hx
    rcases mem_union.mp (hf.sub hx) with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx,h⟩)
    exact mem_union_right _ h
  have he : (E.card:ℝ) ≤ ((E ∩ X).card:ℝ)+Y.card :=
    by exact_mod_cast (card_le_card hh).trans (card_union_le ..)
  have hy : 2*(Y.card:ℝ) ≤ n := by exact_mod_cast hY
  apply dense_enough hn hb
  have hw' : exp (-q) ≤ exp (-q/2) := exp_le_exp.mpr (by linarith [hn.size])
  linarith only [he,hy,hc,mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hw' (Nat.cast_nonneg n)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Spread.bi_extend (hs : Spread P (n*F) (Z^100)⁻¹ 1.75)
    (sc : ScaleOK n Z F) (ht : exp T = Z^100)
    (hZ : exp (T/100) = Z)
    (he : E ⊆ P) (hf : ∀ x ∈ E, people P (Z^100)⁻¹ (label (Z^100)⁻¹ x) ≤ n/Z^(175.1:ℝ)) :
    Spread E (n*F) (exp (-((1751/1750:ℝ)*T))) 1.75 := by
  intro x r hr
  have hn := sc.npos
  have hz := sc.pos
  have hf' := sc.Fpos
  have ht' : 0 ≤ T := one_le_exp_iff.mp (ht.symm ▸ one_le_pow₀ sc.one)
  rcases le_total (Z^100)⁻¹ r with hu|hu
  · exact hs.mono he x r hu
  let D := disk E x r
  let v := (Z^100)⁻¹
  have hm : ((D.image (label v)).card:ℝ) ≤ 49 := by
    refine le_trans (cells_few id (m:=2) (T:=D) sc.tiny ?_) (by norm_num)
    intro y hy z hz'
    apply (norm_sub_le_norm_sub_add_norm_sub _ x _).trans
    have hy' := (mem_filter.mp hy).2
    have hz'' := (mem_filter.mp hz').2
    simp only [id_eq,Nat.cast_ofNat]
    linarith [norm_sub_rev x z]
  have hd : D ⊆ P := (filter_subset ..).trans he
  have h₁ : (D.card:ℝ) ≤ 49*(n/Z^(175.1:ℝ)) := by
    exact occupancy hm (by positivity) (fun y hy =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hd))).trans
        (hf y (mem_filter.mp hy).1))
  apply h₁.trans
  rw [div_eq_mul_inv,mul_comm _ (_ * _),mul_right_comm]
  apply mul_le_mul (by have := sc.wide; gcongr; linarith) _ (by positivity) (by positivity)
  refine le_trans ?_ (rpow_le_rpow (exp_pos _).le hr (by norm_num : (0:ℝ) ≤ 1.75))
  rw [← hZ,← Real.exp_mul,← exp_neg,← Real.exp_mul,exp_le_exp]
  norm_num <;> linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_extend_one (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (hcost : MixedCost D) (hD : D ≤ b)
     (ht : level q 7000 ≤ T) (hu : 3.502*T ≤ log n)
    (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Palette P X Y n b)
    (hxy : PairDense P X Y n b 1024)
    (hs : Spread P (n*spreadF q) (exp (-T)) 1.75) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-((1751/1750:ℝ)*T))) 1.75 := by
  let Z := exp (T/100)
  let v := (Z^100)⁻¹
  have hz : exp T = Z^100 := by
    unfold Z
    rw [← exp_nat_mul]; congr 1; norm_num; ring
  rw [exp_neg,hz] at hs
  have sc : ScaleOK n Z (spreadF q) := by
    refine ⟨by linarith [hq.big,hq.ratio],?_,?_,?_⟩
    · unfold spreadF Z
      rw [exp_le_exp]
      linarith [hn.step (show (450:ℝ)+1 ≤ 7000 by norm_num),level_pos q 450]
    · rw [hn.log,spreadF,exp_le_exp]
      linarith [hn.level_ge (show (1:ℝ) ≤ 450 by norm_num),hn.size]
    · unfold Z
      rw [← exp_nat_mul,← le_log_iff_exp_le hq.npos]
      norm_num
      linarith [level_pos q 7000]
  have hm : (Z^(175.1:ℝ))^2 ≤ n := by
    unfold Z
    rw [← Real.exp_mul,← Real.exp_nat_mul,← le_log_iff_exp_le hq.npos]
    norm_num
    linarith
  have hlog : level q 3000 ≤ b := by
    apply le_trans _ hb
    unfold level
    rw [exp_le_exp]
    linarith [hn.size]
  let B := heavyCells P n Z
  have hB : B ⊆ P := filter_subset ..
  have hx := thin_enough hn hb (sc.sparse_side hn hq hlog ht hz hm hcost hD hp hd hs hf hxy)
  have hy := thin_enough hn hb (sc.sparse_side hn hq hlog ht hz hm hcost hD hp hd hs
    hf.symm hxy.symm)
  have ha : P \ (P \ B) ⊆ (B ∩ X) ∪ (B ∩ Y) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    have hx' : x ∈ B := Classical.byContradiction fun h => hh (mem_sdiff.mpr ⟨hx,h⟩)
    rcases mem_union.mp (hf.sub hx) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hx',h⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨hx',h⟩)
  refine ⟨P \ B,sdiff_subset,?_,hs.bi_extend sc hz rfl sdiff_subset ?_⟩
  · apply (Nat.cast_le.mpr ((card_le_card ha).trans (card_union_le ..))).trans
    rw [Nat.cast_add]
    exact (add_le_add hx hy).trans_eq (by ring)
  intro x hx
  obtain ⟨hx,hb⟩ := mem_sdiff.mp hx
  exact le_of_not_ge fun h => hb (mem_filter.mpr ⟨hx,h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_iterate (hn : Large n q C) (hq : Quota n b (spreadF q))
    (hb : exp (3*q) ≤ b) (hcost : MixedCost D) (hD : D ≤ b)
     (hp : P.card ≤ n) (hd : ∀ x ∈ P, ‖x‖ ≤ 1) (hf : Palette P X Y n b)
    (hX : 2*X.card ≤ n) (hY : 2*Y.card ≤ n) (hw₀ : (n:ℝ) ≤ (P.card:ℝ)+2*exp (-q)*n)
    (hs : Spread P (n*spreadF q) (exp (-level q 8000)) 1.75)
    (j : ℕ) (hj : j ≤ biSteps q) (hu : 3.5*T ≤ log n) (ht : T ≤ level q 8000*(1751/1750:ℝ)^j) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*j*exp (-q)*n ∧
      Spread E (n*spreadF q) (exp (-T)) 1.75 := by
  induction j generalizing T with
  | zero =>
    simp only [pow_zero,mul_one] at ht
    refine ⟨P,Subset.rfl,by simp,fun x r hr => hs x r ?_⟩
    exact (exp_le_exp.mpr (neg_le_neg ht)).trans hr
  | succ j ih =>
    by_cases hw : T ≤ level q 8000
    · refine ⟨P,Subset.rfl,by simp; positivity,fun x r hr => hs x r ?_⟩
      exact (exp_le_exp.mpr (neg_le_neg hw)).trans hr
    have h₀ : level q 7000 ≤ T/(1751/1750:ℝ) := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < (1751/1750:ℝ))]
      linarith [lt_of_not_ge hw,hn.step (show (7000:ℝ)+1 ≤ 8000 by norm_num),level_pos q 7000]
    have h₁ : 3.502*(T/(1751/1750:ℝ)) ≤ log n := by
      rw [← mul_div_assoc,div_le_iff₀ (by norm_num : (0:ℝ) < (1751/1750:ℝ))]
      linarith [lt_of_not_ge hw,level_pos q 8000]
    have h₁' : 3.5*(T/(1751/1750:ℝ)) ≤ log n := by
      linarith [level_pos q 7000]
    have h₂ : T/(1751/1750:ℝ) ≤ level q 8000*(1751/1750:ℝ)^j := by
      rw [pow_succ,← mul_assoc] at ht
      rwa [div_le_iff₀ (by norm_num : (0:ℝ) < (1751/1750:ℝ))]
    have hj' : j ≤ biSteps q := Nat.le_of_succ_le hj
    obtain ⟨E,he,hl,hs⟩ := ih hj' h₁' h₂
    have hf' := hf.restrict he
    have hv : (n:ℝ) ≤ (E.card:ℝ)+exp (-q/2)*n := by
      have h₃ : (2*(j:ℝ)+2)*exp (-q) ≤ exp (-q/2) := by
        apply le_trans _ (biSteps_loss hn)
        gcongr
      linarith only [hw₀,hl,loss_card he,mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg n)]
    obtain ⟨B,hB,hb',hs'⟩ := bi_extend_one hn hq hb hcost hD h₀ h₁
      ((card_le_card he).trans hp) (fun _ h => hd _ (he h)) hf'
      ⟨dense_after_loss hn hb hf' hY hv,dense_after_loss hn hb hf'.symm hX hv⟩ hs
    rw [mul_div_cancel₀ _ (by norm_num : (1751/1750:ℝ) ≠ 0)] at hs'
    refine ⟨B,hB.trans he,?_,hs'⟩
    push_cast
    linarith only [hl,hb',loss_card he,loss_card hB,loss_card (hB.trans he)]


end Erdos89.Spatial
end
