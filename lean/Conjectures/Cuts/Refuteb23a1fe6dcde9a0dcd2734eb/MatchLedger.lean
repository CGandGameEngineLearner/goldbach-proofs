import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.MatchEnergy

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Two scales control different parts of the projection estimate.
-/

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate

namespace Erdos89.Spatial
open Motion Spin

variable {P X Y : Finset ℂ} {C K F v a b : ℝ} {n : ℕ} {i : Bool}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LowScale.coarse (h : LowScale K F n) (hv : 0 < v) (htv : 1 ≤ v*n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) v 1.05) (hc : SparseCount C) (hc' : 0 ≤ C) :
    14*((All P).card:ℝ)/F^200 + tollSum (All P) v (F^100)⁻¹ ≤ 13000000*C*n^3 := by
  have hf := h.fpos
  have hk := h.kpos
  have hl := log_scale_nonneg n
  have hl' := log_scale_nonneg P.card
  have hn := h.npos
  have ht : (L n)^2 ≤ F^4 := (pow_le_pow_left₀ hl h.logs 2).trans
    (pow_le_pow_right₀ (by linarith [h.big]) (by decide))
  have hu : L P.card ≤ F^200 := (large_log hP).trans (h.logs.trans
    (le_self_pow₀ (by linarith [h.big]) (by decide)))
  have he : ((All P).card:ℝ) ≤ 16*C*n^3*F^200 :=
    (hc.energy_le hc' P).trans (by gcongr)
  have hr := hs.toll_rate hn hP hp hv htv hc hc' hf
      (by positivity : 0 < (F^100)⁻¹)
  rw [power_flip hf] at hr
  calc
    _ ≤ 14*(16*C*n^3*F^200)/F^200 + (12800000*C*F^4*n^3*F*(F^5)⁻¹) := by
      apply add_le_add
      · gcongr
      · exact hr.trans (by gcongr)
    _ = 12800224*C*n^3 := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LowScale.fine (h : LowScale K F n) (hv : 0 < v) (hP : P.card ≤ n)
    (hc : SparseCount C) (hc' : 0 ≤ C) (hx : X ⊆ P) (hy : Y ⊆ P)
    (ha : 0 ≤ a) (hX : localBound X v a) (hY : localBound Y v b)
    (hs : K * √(a*b) ≤ n*F^4) (i : Bool) :
    (3*(⌊K*F^50⌋₊:ℝ)/F^200) *
      (∑ g ∈ (All P).image (move i), ((closeDom i P X Y g v).card:ℝ)) ≤
      120000*C*n^3 := by
  have hf := h.fpos
  have hk := h.kpos
  have hl := log_scale_nonneg P.card
  have hx' := (close_sum_bound P X Y i v).trans (short_two hc hc' hx hy hv ha hX hY)
  have hL := (large_log hP).trans h.logs
  have hb : (⌊K*F^50⌋₊:ℝ) ≤ K*F^50 := Nat.floor_le (by positivity)
  have h₁ : F^55 ≤ F^200 := pow_le_pow_right₀ (by linarith [h.big]) (by decide)
  calc
    _ ≤ (3*(K*F^50)/F^200)*(40000*C*F*(n:ℝ)^2*√(a*b)) := by
      refine mul_le_mul ?_ (hx'.trans ?_) (by positivity) (by positivity)
      · gcongr
      · gcongr
    _ = (120000*C*(n:ℝ)^2*F^51)*(K*√(a*b))/F^200 := by ring
    _ ≤ (120000*C*(n:ℝ)^2*F^51)*(n*F^4)/F^200 := by gcongr
    _ = (120000*C*(n:ℝ)^3)*(F^55/F^200) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h₁)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem LowScale.switch_bill (h : LowScale K F n)
    (hv : 0 < v) (htv : 1 ≤ v*n) (hP : P.card ≤ n) (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (hs : Spread P (n*F) v 1.05) (hc : SparseCount C) (hc' : 0 ≤ C)
    (hx : X ⊆ P) (hy : Y ⊆ P) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hX : localBound X v a) (hY : localBound Y v b)
    (hl : K * √(a*b) ≤ n*F^4) (i : Bool) :
    (∑ g ∈ (All P).image (move i),
       localBill i P X Y g ⌊K*F^50⌋₊ v (F^200) (F^100)⁻¹) ≤ 13240000*C*n^3 := by
  have h₀ := h.coarse hv htv hP hp hs hc hc'
  have h₁ := h.fine hv hP hc hc' hx hy ha hX hY hl i
  have h₂ := h.fine hv hP hc hc' hy hx hb hY hX (by rwa [mul_comm b a]) i
  have he : (∑ g ∈ (All P).image (move i), ((fiber i (All P) g).card:ℝ)) =
      ((All P).card:ℝ) := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := All P) (t := (All P).image (move i))
      (f := move i) (fun _ hr => mem_image_of_mem _ hr)).symm
  unfold localBill
  simp only [sum_add_distrib,← sum_div,← mul_sum,he,fiberwise_toll]
  linarith only [h₀,h₁,h₂]

end Erdos89.Spatial

namespace Erdos89.Spin
open Motion Shade Spatial

variable {P X Y : Finset ℂ} {i : Bool} {A : Finset Comparison}
  {a v l C : ℝ} {k' d U : ℕ}

set_option maxHeartbeats 2000000 in
theorem switch_unhappy (ha : A ⊆ All P) (hp : ∀ x ∈ P, ‖x‖ ≤ 2)
    (hv : 0 < v) (hl : 0 < l) (ha' : 0 < a) (hm : l ≤ U)
    (hU : 4*l ≤ a*U) (hd : (k':ℝ)*(24/d) ≤ l)
    (hc : ∀ z ∈ A, Fits (switches X Y) z)
    (hA : ∀ z ∈ A, U < (restricted (switches X Y) i P z d).card ∧
      freq (!i) P (move (!i) z) ≤ k') :
    (A.card:ℝ) ≤ 60000000 * ∑ g ∈ (All P).image (move (!i)),
      localBill (!i) P X Y g k' v l a := by
  let G := (All P).image (move (!i))
  have hu (g : Motion) (hg : g ∈ G) : ‖g.u‖ = 1 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact unit_move _ hz
  have hf : (A.card:ℝ) = ∑ g ∈ G, ((fiber (!i) A g).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_fiberwise (s := A) (t := G)
      (f := move (!i)) (fun _ hr => mem_image_of_mem _ (ha hr))
  rw [hf,mul_sum]
  exact sum_le_sum fun g hg => switch_fiber ha hp hv hl ha' hm hU hd hc hA (hu g hg)

end Erdos89.Spin

namespace Erdos89.Spatial
open Motion Spin

def RestrictedCost (M : ℝ) : Prop :=
  ∀ {P X Y : Finset ℂ} {A : Finset Comparison} {B n : ℕ} {K F v a b : ℝ},
    LowScale K F n → 0 < v → 1 ≤ v*n → P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    Spread P (n*F) v 1.05 → X ⊆ P → Y ⊆ P → 0 ≤ a → 0 ≤ b →
    localBound X v a → localBound Y v b → K*√(a*b) ≤ n*F^4 →
    A ⊆ All P → (∀ z ∈ A, Fits (switches X Y) z) →
    (∀ r ∈ A, LineCap P B r.1) →
    (∀ r ∈ A, ∀ i, (Spin.freq i P (move i r):ℝ) ≤ K*F^50) →
    (A.card:ℝ) ≤ M*(B+1)*(1+log F)*n^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem restricted_cost : ∃ M, 1 ≤ M ∧ RestrictedCost M := by
  obtain ⟨D,hD⟩ := match_cut
  obtain ⟨C,hC,hc⟩ := sparse_count
  have hc' : 0 ≤ C := by linarith
  refine ⟨(D:ℝ)*802 + 60000000*13240000*C,by linarith [Nat.cast_nonneg (α:=ℝ) D],?_⟩
  intro P X Y A B n K F v a b h hv ht hP hp hs hx hy ha hb hX hY hL hA hr hl hf
  have hk := h.kpos
  have hp' := h.fpos
  have hd : 0 < ⌊K/F^50⌋₊ := Nat.le_floor (by push_cast; linarith [h.du])
  have hj : 0 ≤ log F := Real.log_nonneg (by linarith [h.big])
  let T (z : Comparison) := (restricted (switches X Y) false P z ⌊K/F^50⌋₊).card ≤ ⌊F^400⌋₊
  have hT : MatchCut (switches X Y) (A.filter T) P false ⌊K/F^50⌋₊ ⌊K*F^50⌋₊ B ⌊F^400⌋₊ :=
    ⟨(filter_subset ..).trans hA,fun z hz => hr z (mem_filter.mp hz).1,
      fun z hz => hl z (mem_filter.mp hz).1,
      fun z hz => Nat.le_floor (hf z (mem_filter.mp hz).1 false),fun _ hz => (mem_filter.mp hz).2⟩
  have h₁ : ((A.filter T).card:ℝ) ≤
      (D:ℝ)*(B+1)*((Nat.log 2 ⌊F^400⌋₊:ℝ)+1)*n^3 := by
    exact_mod_cast hD hP hp hd h.bd h.ub hT
  have h₂ : ((A.filter fun z => ¬T z).card:ℝ) ≤ 60000000*(13240000*C*n^3) := by
    apply (switch_unhappy (i := false) (X:=X) (Y:=Y) ((filter_subset ..).trans hA)
      (fun y hy => (hp y hy).trans (by norm_num)) hv (pow_pos hp' 200)
      (by positivity : 0 < (F^100)⁻¹) h.lU.1 h.lU.2 h.bd'
      (fun z hz => hr z (mem_filter.mp hz).1) (fun z hz =>
        ⟨lt_of_not_ge (mem_filter.mp hz).2,Nat.le_floor (hf z (mem_filter.mp hz).1 true)⟩)).trans
    exact mul_le_mul_of_nonneg_left (h.switch_bill hv ht hP hp hs hc hc' hx hy ha hb hX hY hL _)
      (by norm_num)
  rw [← card_filter_add_card_filter_not (s:=A) T,Nat.cast_add]
  apply (add_le_add h₁ h₂).trans
  have hj' := h.ulog
  calc
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 + 60000000*(13240000*C*n^3) := by
      gcongr
      linarith
    _ ≤ (D:ℝ)*(B+1)*(802*(1+log F))*n^3 +
        60000000*(13240000*C*n^3)*((B:ℝ)+1)*(1+log F) := by
      apply add_le_add le_rfl
      apply le_trans (le_mul_of_one_le_right (by positivity)
        (show 1 ≤ (B:ℝ)+1 by simp))
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = _ := by ring

end Erdos89.Spatial
end
