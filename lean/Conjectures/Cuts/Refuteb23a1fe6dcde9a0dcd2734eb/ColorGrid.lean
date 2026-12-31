import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorTransfer

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include the two scales in the grid extraction.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Cells
open Scale Motion
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Add ι] {d : Cells ι κ}
variable {P : Finset ℂ} {H b T C B N : ℝ} {E : Finset Segment}

set_option maxHeartbeats 2000000 in
theorem Cover.bi_poor_le (c : CrossData P) (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((c.pick (d.poor P T)).card : ℝ) ≤ P.card + ((c.pick E).card:ℝ) +
      Real.sqrt ((c.bill:ℝ) * (N + B * (304 * b^3 * C * L P.card * P.card^3) / T)) := by
  have he := h.estimate hC hc ht hb hn hd
  have ht' : 0 < T := by linarith
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (c.pick_bound (f:=fun p => ¬d.Frequent P T p) d.U E)
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (c.cs (d.restricted P T E)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith

set_option maxHeartbeats 2000000 in
theorem Cover.bi_unequal (c : CrossData P) (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((c.pick (d.unequalPairs P H T)).card:ℝ) ≤ P.card + ((c.pick E).card:ℝ) +
      Real.sqrt ((c.bill:ℝ) * (N + 128*C*P.card^3*Real.log H +
        B * (192*b*C*L P.card*P.card^3) / T)) := by
  have he := h.unequal_estimate hC hc ht hb hn hd hH
  have ht' : 0 < T := by linarith
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (c.pick_bound (f:=fun p => d.Unequal P H T p) d.U E)
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (c.cs (d.test P H T E)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith

end Erdos89.Cells

namespace Erdos89.Scale
open Motion Real
open scoped Pointwise
variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ} {r : ℂ → ℝ}

set_option maxHeartbeats 2000000 in
theorem Coordinate.bi_thin_bound (c : CrossData P) (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (f : ℂ → ℤ) :
    ((c.pick (thin P a.val f δ)).card:ℝ) ≤
      √((c.bill:ℝ) * lightCost P.card C H δ) := by
  let A := thin P a.val f δ
  have ha : A ⊆ P.offDiag := filter_subset _ _
  apply Real.le_sqrt_of_sq_le
  apply (c.cs A).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hs := comparisons_mono ha lengthOf
  apply mark_bound hC hc hH hd hd' hs
    (fun x hx => (mem_filter.mp (mem_comparisons.mp hx).1).2.1) (fun g => bin ‖a.slope g‖)
  intro x hx
  obtain ⟨hx',hy,_⟩ := mem_comparisons.mp hx
  have h₁ := abs_le.mp (mem_filter.mp hx').2.2
  have h₂ := abs_le.mp (mem_filter.mp hy).2.2
  have h₃ := bin_mul (a.nonzero (hs hx)) (a.positive (ha hx'))
  rw [← a.dist (hs hx),abs_le] at h₃
  change |f x.2.1 - f x.1.1 - bin ‖a.slope (ofPair x)‖| ≤ 20
  rw [abs_le]
  omega

set_option maxHeartbeats 2000000 in
theorem Coordinate.bi_ex_card (c : CrossData P) (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (h : Radii P a.val ρ r) :
    ((c.pick (exception P a.val r δ)).card:ℝ) ≤
      2*(ρ * P.card^2 + √((c.bill:ℝ)*lightCost P.card C H δ)) := by
  have hh := c.exception_card (short P a.val r) (thin P a.val (bin ∘ r) δ)
  have ht := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at ht
  apply ht.trans
  rw [two_mul]
  exact add_le_add (add_le_add h.short_card (a.bi_thin_bound c hC hc hH hd hd' _))
    (add_le_add h.short_card (a.bi_thin_bound c hC hc hH hd hd' _))

structure BiListed (c : CrossData P) (z : ℂ → ℂ) (B N : ℝ) : Prop where
  witness : ∃ (E : Finset Segment) (J : Finset ℤ), ((c.pick E).card:ℝ) ≤ N ∧
    (J.card:ℝ) ≤ B ∧ ∀ p ∈ P.offDiag \ E, bin (length z p) ∈ J

set_option maxHeartbeats 2000000 in
theorem Coordinate.bi_listed (c : CrossData P) (a : Coordinate P) (hC : SparseCount C) (hc : 0 ≤ C)
    (hp : 0 < P.card) (hH : 2 ≤ H) (hd : 1/H ≤ δ^2) (hd' : 0 < δ)
    (hr : 0 < ρ) (hr' : ρ ≤ 1) :
    BiListed c a.val ((1/δ^4 + (1/ρ)^2)*19)
      (2*(ρ * P.card^2 + √((c.bill:ℝ)*lightCost P.card C H δ))) := by
  obtain ⟨r,h⟩ := get_radii a.val hp hr hr'
  obtain ⟨A,_,ha,hA⟩ := h.net hp
  refine ⟨_,_,a.bi_ex_card c hC hc hH hd hd'.le h,?_,fun _ => in_scaleList (a:=a) hA⟩
  unfold scaleList
  apply (Nat.cast_le.mpr card_add_le).trans
  rw [show (Icc (-9:ℤ) 9).card = 19 by decide,Nat.cast_mul,Nat.cast_ofNat]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (Nat.cast_le.mpr ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))).trans
  rw [card_product,Nat.cast_add,Nat.cast_mul,← sq]
  exact add_le_add ((le_div_iff₀ (by positivity)).mpr (heavy_card hp _ _))
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_div_iff₀ hr).mpr ha) _)

set_option maxHeartbeats 2000000 in
theorem Coordinate.bi_cover {c : CrossData P} {a : Coordinate P} {B N T : ℝ} {U : Finset ℂ} (s : ℝ)
    (hl : BiListed c a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hu : U ⊆ P)
    (hr : 625 * ((planeCells U a.val s).rows.card:ℝ) * T ≤ H^2) :
    ∃ E : Finset Segment, ((c.pick E).card:ℝ) ≤ N ∧
      (planeCells U a.val s).Cover P 625 T E (B^2*5) (128*C*P.card^3*Real.log H) := by
  obtain ⟨E,J,he,hj,h⟩ := hl.witness
  obtain ⟨F,hF,hf⟩ := end_cost (P:=P) hC hc hH
  let S := comparisons (U.offDiag \ E) lengthOf \ F
  have hs : S ⊆ all P := sdiff_subset.trans
    (comparisons_mono (sdiff_subset.trans (offDiag_mono hu)) _)
  have hd : ∀ p ∈ U.offDiag \ E, bin (length a.val p) ∈ J := by
    intro p hp
    exact h p (mem_sdiff.mpr ⟨offDiag_mono hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
  refine ⟨E,he,Cells.Cover.by_index hF (indices_card hj)
    (fun i => grid (target a.val s i)) (fun g => bin ‖a.slope g‖) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (mem_sdiff.mp hx).1
    exact Coordinate.index_mem (a:=a) (hs hx) (hd _ hx₁) (hd _ hx₂)
  intro i _
  let A := S.filter fun x => bin ‖a.slope (ofPair x)‖ = i
  have ha : A ⊆ all U := (filter_subset _ _).trans (sdiff_subset.trans
    (comparisons_mono sdiff_subset _))
  rw [← plane_count]
  change (Axes.plane.data U (scaleBy s a.val) (target a.val s i)).Qualified P (gridCount Bool 12) T A
  apply Axes.grid_qualified (m:=12) (K:=4) (P:=P) (T:=T) (z:=scaleBy s a.val) (w:=target a.val s i) ha
    (fun g => times (scaledSlope (a.slope g) i)) _ Axes.plane (by norm_num)
  · intro x hx g hg
    rw [plane_count]
    have hm := hf _ (hs (mem_filter.mp hx).1) (mem_sdiff.mp (mem_filter.mp hx).1).2
    rcases mem_insert.mp hg with rfl|hg
    · exact hr.trans hm.1.2.1
    rw [mem_singleton] at hg
    exact hg.symm ▸ hr.trans hm.2.2.1
  intro x hx
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  exact ⟨a.acts hu _ (a.nonzero (hs hx')) hi,a.opposite_acts hu _ (hs hx') hi⟩

variable {T R s v B N t : ℝ}

structure CrossBudget (c : CrossData P) (z : ℂ → ℂ) (H T R : ℝ) : Prop where
  unequal : ∀ s : ℝ, ((c.pick ((planeCells P z s).unequalPairs P H T)).card:ℝ) ≤ R
  poor : ∀ (s : ℝ), ∀ U ⊆ P, 625*((planeCells U z s).rows.card:ℝ)*T ≤ H^2 →
    ((c.pick ((planeCells U z s).poor P T)).card:ℝ) ≤ R

set_option maxHeartbeats 2000000 in
theorem Coordinate.bi_to_budget {c : CrossData P} {a : Coordinate P} (hl : BiListed c a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (ht : 1 ≤ T) (hn : 0 < P.card) :
    CrossBudget c a.val H T (budget P.card c.bill C H T B N) := by
  have hv := Real.log_nonneg (show 1 ≤ H by linarith)
  have hh := log_scale_nonneg P.card
  constructor
  · intro s
    obtain ⟨E,he,h⟩ := Coordinate.bi_cover (a:=a) (T:=0) s hl hC hc hH
      (Subset.rfl : P ⊆ P) (by rw [mul_zero]; exact sq_nonneg _)
    apply (h.bi_unequal c hC hc ht (by norm_num) hn Subset.rfl hH).trans
    unfold budget
    apply add_le_add (add_le_add le_rfl he)
    apply Real.sqrt_monotone
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply add_le_add
    · exact le_of_eq (by ring)
    gcongr <;> norm_num
  intro s U hu hr
  obtain ⟨E,he,h⟩ := Coordinate.bi_cover (a:=a) s hl hC hc hH hu hr
  apply (h.bi_poor_le c hC hc ht (by norm_num) hn hu).trans
  unfold budget
  apply add_le_add (add_le_add le_rfl he)
  apply Real.sqrt_monotone
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  gcongr
  norm_num

structure BiBudget (P : Finset ℂ) (z : ℂ → ℂ) (H T R : ℝ) : Prop where
  unequal : ∀ s : ℝ, (((planeCells P z s).unequalPairs P H T).card:ℝ) ≤ R
  poor : ∀ (s : ℝ), ∀ U ⊆ P, 3*P.card ≤ 4*U.card → 625*((planeCells U z s).rows.card:ℝ)*T ≤ H^2 →
    (((planeCells U z s).poor P T).card:ℝ) ≤ R

set_option maxHeartbeats 2000000 in
theorem CrossBudget.lift {c : CrossData P} (h : CrossBudget c z H t R)
    (hn : 0 < P.card) (ht : 4 ≤ t) (hT : t^16 ≤ T) :
    BiBudget P z H T (2 * ((P.card:ℝ)^2/t) + 65 * R) := by
  have ht' : 1 ≤ t := by linarith
  have ht'' : 0 < t := by linarith
  have hle := (le_self_pow₀ ht' (by decide : 16 ≠ 0)).trans hT
  constructor
  · intro s
    have he := Cells.liftUnequal (d:=planeCells P z s) (H:=H) c Subset.rfl hn
      (show 3*P.card ≤ 4*P.card by omega) ht' hT
    have hr := h.unequal s
    have hr' : 0 ≤ R := (Nat.cast_nonneg _).trans hr
    linarith [show 0 ≤ (P.card:ℝ)^2/t by positivity]
  intro s U hu hq hr
  have ha := h.poor s U hu ((mul_le_mul_of_nonneg_left hle (by positivity)).trans hr)
  apply (Cells.liftPoor (d:=planeCells U z s) c hu hn hq ht hT).trans
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ha (by norm_num))

set_option maxHeartbeats 2000000 in
theorem BiBudget.cut (h : BiBudget P z H T R) (ht : 1 ≤ T)
    (hv : P.card * T^5 ≤ H^2 * v)
    (hc : (P.card:ℝ)/4 ≤ (high P z s v).card) :
    ((P \ high P z s (v/T^8)).card:ℝ) * P.card ≤ 4 * R := by
  let A := high P z s v
  let B := P \ high P z s (v/T^8)
  have hs : A ×ˢ B ⊆ (planeCells P z s).unequalPairs P H T := by
    intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨hx',hh⟩ := mem_filter.mp hx
    obtain ⟨hy',he⟩ := mem_sdiff.mp hy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,hv.trans
      (mul_le_mul_of_nonneg_left hh (sq_nonneg _)),?_⟩
    have hl : freq P (coarse z s) (coarse z s p.2) < v/T^8 :=
      lt_of_not_ge fun e => he (mem_filter.mpr ⟨hy',e⟩)
    have ht' : 0 < T := by linarith
    rw [lt_div_iff₀ (by positivity),mul_comm] at hl
    exact hl.trans_le hh
  have he := (Nat.cast_le.mpr (card_le_card hs)).trans (h.unequal s)
  rw [card_product,Nat.cast_mul] at he
  change _ ≤ (A.card:ℝ) at hc
  change (B.card:ℝ) * P.card ≤ _
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg B.card)]

set_option maxHeartbeats 2000000 in
theorem BiBudget.extract (h : BiBudget P z H T R) (hi : Set.InjOn z (P : Set ℂ))
    (hn : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2) :
    ∃ s E, Extraction P z ρ R T s E := by
  obtain ⟨s,hs,ha,hb⟩ := median hi hn hr hr' hv
  let v := ρ*P.card/2048
  let U := high P z s (v/T^8)
  let d := planeCells U z s
  let E := d.retain P T
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hu : U ⊆ P := high_sub
  have hcut : ((P \ U).card:ℝ) * P.card ≤ 4*R := by
    apply h.cut ht _ ha
    have h₁ : T^5 ≤ T^9 := pow_le_pow_right₀ ht (by decide)
    linarith [mul_le_mul_of_nonneg_right hd hp.le,mul_le_mul_of_nonneg_left h₁ hp.le,
      mul_nonneg hp.le (pow_nonneg ht'.le 9)]
  have hr₀ : 0 ≤ R := (Nat.cast_nonneg _).trans (h.unequal s)
  have hul := small_loss hu hp hcut (by linarith)
  have h₁ : P.card ≤ 2 * U.card := by omega
  have h₂ : (d.rows.card:ℝ)*ρ ≤ 2048*T^8 := by
    have hc : (d.rows.card:ℝ) * (ρ*P.card/2048/T^8) ≤ P.card := high_count
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
    apply le_of_mul_le_mul_right _ hp
    linarith
  have h₃ : 625 * (d.rows.card:ℝ)*T ≤ H^2 := by
    apply le_of_mul_le_mul_right _ hr
    linarith [mul_le_mul_of_nonneg_right h₂ ht'.le,pow_nonneg ht'.le 9]
  have h₄ := h.poor s _ hu hul h₃
  have h₅ : ((U \ E).card:ℝ) * U.card ≤ 4*R := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 4))
    exact_mod_cast d.retention_loss P T
  have h₆ : E ⊆ U := d.retain_sub P T
  have h₇ : E ⊆ P := h₆.trans hu
  have h₈ : ((P \ E).card:ℝ)*P.card ≤ 12*R := by
    have h₉ : ((P \ E).card:ℝ) = ((P \ U).card:ℝ) + (U \ E).card := by
      linarith [loss_card hu,loss_card h₆,loss_card h₇]
    rw [h₉,add_mul]
    have h₁' : (P.card:ℝ) ≤ 2 * U.card := by exact_mod_cast h₁
    linarith [mul_le_mul_of_nonneg_left h₁' (Nat.cast_nonneg (U \ E).card)]
  have h₉ := small_loss h₇ hp h₈ (by linarith)
  refine ⟨s,E,hs,h₇,h₈,?_,?_,Cells.small_doubling (d:=d) hu h₁ hn (show P.card ≤ 4*E.card by omega),?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono (coarse z s) h₆))) hr.le) h₂
  · let D := low P z s (2*ρ*P.card)
    have hc : (P.card:ℝ) ≤ 4 * (D ∩ E).card := by
      have hu' : D ∪ E ⊆ P := union_subset low_sub h₇
      have ht₁ := card_inter_add_card_union D E
      have ht₂ := card_le_card hu'
      have ht₃ : P.card ≤ 2 * D.card := by
        have ht₄ : (P.card:ℝ) ≤ 2 * D.card := by unfold D; linarith
        exact_mod_cast ht₄
      exact_mod_cast (show P.card ≤ 4 * (D ∩ E).card by omega)
    apply le_of_mul_le_mul_right _ hp
    linarith [low_count (z:=z) (s:=s) (v:=2*ρ*P.card) (by positivity) h₇]
  intro x hx
  have hh := Cells.retained_upper (d:=d) hu hx
  have hh' := d.retain_fiber P T _ (mem_image_of_mem d.X hx)
  change d.width P T * ((E.filter fun y => d.X y = d.X x).card:ℝ) ≤ _
  unfold E
  rw [hh']
  exact hh

open Erdos89.Additive
variable {a : Coordinate P} {k M : ℕ}

set_option maxHeartbeats 2000000 in
theorem BiBudget.slopes (h : BiBudget P a.val H T R)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H)
    (hp : 0 < P.card) (hr : 0 < ρ) (hr' : ρ ≤ 1) (hv : 1 < ρ*P.card)
    (ht : 1 ≤ T) (hd : 2048000*T^9 ≤ H^2 * ρ) (he : 100*R ≤ (P.card:ℝ)^2)
    (hk : 64*T^80 ≤ exp k) (hk' : 0 < k) (hm : 1 ≤ M)
    (hM : 8 * ρ * exp (Additive.loss k) * (4*(M:ℝ)+1)^(rankBound k) < 1) :
    ∃ s E, Extraction P a.val ρ R T s E ∧
      ∀ n : ℕ, 1 ≤ n → 4*n ≤ M →
      ∀ δ : ℝ, 0 < δ → 50000*δ ≤ 1 → 361*exp (10*k)*T^16 ≤ δ^2*n →
      100352*T^8 ≤ δ*H*ρ → SlopeBound a E H n (3200000*δ*C*L P.card) := by
  obtain ⟨s,E,hE⟩ := h.extract a.inj hp hr hr' hv ht hd he
  obtain ⟨t,ht',hr₁,hs⟩ := hE.spread hr hk hk' hm hM
  obtain ⟨b,hb,hb'⟩ := a.scale ht'
  rw [← hb] at hs hr₁
  refine ⟨s,E,hE,?_⟩
  intro n hn hn' δ hδ hδ' hh hR
  have hu := hs.slope hE.sub hC hc hH hn hn' hδ hδ' hh
    (le_of_mul_le_mul_right (hr₁.trans hR) hr)
  simpa only [SlopeBound,Close,hb'] using hu

end Erdos89.Scale
end
