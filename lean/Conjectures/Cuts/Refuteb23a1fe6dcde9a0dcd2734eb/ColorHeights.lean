import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorGrid
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorField
import Conjectures.Erdos.P89.Chart

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include uniformity on the retained cells and propagation.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real Erdos89.Additive

variable {P S U : Finset ℂ} {q C v v' u u' : ℝ} {G G' : Motion → Prop}

variable {R : Finset Comparison} {T M b : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiRegime.rare (h : BiRegime P q C) (hr : R ⊆ all P)
    (hh : ∀ z ∈ R, right z ∈ S ×ˢ S ∧ ¬Visible P S q (ofPair z)) :
    (R.card:ℝ) ≤ (P.card:ℝ)^3 := by
  have hx := image_scale hr
  have hb := h.incidences.second h.const.nonneg (fun g hg => (hx g hg).1)
    (fun g hg => (hx g hg).2)
  have hf : 0 < factor q := exp_pos _
  have he := motion_fibers hr (G:=R.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => S ×ˢ S)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hr hz))).1) (fun _ hz => (hh _ hz).1)
  simp_rw [pop_full] at he
  apply le_of_mul_le_mul_left _ hf
  apply (mul_le_mul_of_nonneg_left he hf.le).trans
  rw [mul_sum]
  apply le_trans _ (hb.trans ?_)
  · apply sum_le_sum
    intro g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    rw [sq,mul_left_comm]
    have hj : factor q * mass S (ofPair z) ≤ mass P (ofPair z) :=
      le_of_not_ge (hh _ hz).2
    exact mul_le_mul_of_nonneg_left hj (by unfold mass; positivity)
  rw [mul_right_comm,h.log]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold factor
  have hc := h.const
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_visible (h : Supply S G u v) (hr : BiRegime P q C) (hs : S ⊆ P) :
    Supply S (fun g => G g ∧ Visible P S q g) u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  apply hr.rare (hR.trans (comparisons_mono (offDiag_mono hs) _))
  exact fun z hz => ⟨(mem_matchesOf.mp (right_mem (hR hz))).1,
    fun t => (hh z hz).2 ⟨(hh z hz).1,t⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_screen {α β : Type*} [DecidableEq α] [DecidableEq β]
    {d : Cells α β} (h : Supply S G u v) (hr : BiRegime P q C)
    (hs : S ⊆ d.U) (hd : d.U ⊆ P) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hm : 0 < M) (he : 2*M*(96*b*C*L P.card) ≤ T)
    (hrd : ∀ z ∈ all S, G (ofPair z) → d.Ready P b T (ofPair z)) :
    Supply S (fun g => G g ∧ 2*M*(d.rejects P T g).card ≤ mass P g)
       u (v+P.card^3) := by
  apply h.prune
  intro R hR hh
  have hR' := hR.trans (comparisons_mono (offDiag_mono (hs.trans hd)) _)
  have hg (g) (hg : g ∈ R.image ofPair) : ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g := by
    have he := image_scale hR' g hg
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact ⟨he.1,he.2,hrd _ (hR hz) (hh z hz).1⟩
  have h₁ := Cells.reject_cost hr.incidences hr.const.nonneg ht hb hr.pos hd hg
  have ht' : 0 < T := by linarith
  apply (count_motions hR').trans
  apply le_of_mul_le_mul_right _ ht'
  rw [sum_mul]
  apply le_trans (b := 2*M*(∑ g ∈ R.image ofPair,
    ((d.rejects P T g).card:ℝ)*mass P g*T))
  · rw [mul_sum]
    apply sum_le_sum
    intro g hg'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg'
    have hh' : mass P (ofPair z) ≤ 2*M*(d.rejects P T (ofPair z)).card :=
      le_of_not_ge (fun h => (hh z hz).2 ⟨(hh z hz).1,h⟩)
    rw [sq,← mul_assoc,← mul_assoc]
    gcongr
    · unfold mass; positivity
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le,
    mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ (P.card:ℝ)^3 by positivity)]

section
open scoped Pointwise
variable {α β : Type*} [AddCommGroup α] [DecidableEq α] [DecidableEq β]
    {d : Cells α β}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_uniform_cost (h : Large P.card q C) (hb : Cap b (level q 3)) :
    Limit P q (1*(304*b^3*C*L P.card*P.card^3)/exp (level q 4)) := by
  have hn := h.num
  have hc := h.const
  rw [h.log,Limit,toll]
  conv_rhs => rw [h.card,← Real.exp_nat_mul,← Real.exp_add]
  ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
  linarith [h.ge,h.size,h.level_ge (show (1:ℝ) ≤ 3 by norm_num),
    h.step (show (3:ℝ)+1 ≤ 4 by norm_num)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_poor (h : Supply d.U G (expense q P) v) (hr : BiRegime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G)) (hu : 3*P.card ≤ 4*d.U.card) :
    ((d.poor P (growth q)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  let t := exp (level q 4)
  have ht : 4 ≤ t := by
    unfold t
    linarith [Real.add_one_le_exp (level q 4),hr.level_ge (show (1:ℝ) ≤ 4 by norm_num),hr.ge]
  have hT : t^16 ≤ growth q := by
    unfold t growth
    rw [← Real.exp_nat_mul,exp_le_exp]
    push_cast
    linarith [hr.step (show (4:ℝ)+1 ≤ 5 by norm_num),level_pos q 4]
  have hl : t ≤ growth q := (le_self_pow₀ (by linarith : 1 ≤ t) (by decide : 16 ≠ 0)).trans hT
  have he' : d.Qualified P b t (regularSet d.U G) := by
    have aux (g : Motion) (hh : d.Ready P b (growth q) g) : d.Ready P b t g :=
      ⟨hh.1,(mul_le_mul_of_nonneg_left hl (by positivity)).trans hh.2⟩
    exact ⟨he.subset,fun z hz => aux _ (he.ready z hz),fun z hz => aux _ (he.rev z hz),he.lists⟩
  obtain ⟨A,ha,hcov⟩ := h.cover he'
  have hA : ((hr.ratio_le.data.pick A).card:ℝ) ≤ 2*expense q P :=
    (Nat.cast_le.mpr (card_le_card (hr.ratio_le.data.pick_sub A))).trans ha
  have hp : ((hr.ratio_le.data.pick (d.poor P t)).card:ℝ) ≤ exp (-11*q)*P.card^2/256 := by
    apply (hcov.bi_poor_le hr.ratio_le.data hr.incidences hr.const.nonneg
      (by linarith) hb' hr.pos hd).trans
    exact (add_le_add (add_le_add le_rfl hA) le_rfl).trans
      (hr.bi_supply_small hr.ratio_le hv (hr.bi_uniform_cost hb))
  have hsmall : 4/t ≤ exp (-11*q) := by
    unfold t
    rw [div_le_iff₀ (exp_pos _),← exp_add]
    linarith [add_one_le_exp (-11*q+level q 4),hr.level_ge (show (1:ℝ) ≤ 4 by norm_num),hr.ge]
  apply (Cells.liftPoor hr.ratio_le.data hd hr.pos hu ht hT).trans
  have hscaled := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (P.card:ℝ))
  rw [div_mul_eq_mul_div,mul_div_assoc] at hscaled
  linarith only [hp,hscaled,
    mul_nonneg (exp_pos (-11*q)).le (sq_nonneg (P.card:ℝ))]


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_retain (h : Supply d.U G (expense q P) v) (hr : BiRegime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hU : 3*P.card ≤ 4*d.U.card) :
    ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card ∧
    Uniform P (d.retain P (growth q)) d.X (growth q) := by
  have hu : P.card ≤ 2*d.U.card := by omega
  have hp := h.bi_poor hr hd hv hb hb' he hU
  have hl := Nat.cast_le (α:=ℝ) |>.mpr (d.retention_loss P (growth q))
  push_cast at hl
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr hr.pos
  have hu' : (P.card:ℝ) ≤ 2*d.U.card := by exact_mod_cast hu
  have ht : ((d.U \ d.retain P (growth q)).card:ℝ) ≤ exp (-10*q)*P.card := by
    have hh : 8*exp (-11*q) ≤ exp (-10*q) := by ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [hr.size]
    apply le_of_mul_le_mul_right _ hn
    linarith only [mul_le_mul_of_nonneg_left hu'
      (Nat.cast_nonneg (d.U \ d.retain P (growth q)).card : (0:ℝ) ≤ _),
      hl,hp,mul_le_mul_of_nonneg_right hh (sq_nonneg (P.card:ℝ))]
  refine ⟨ht,uniform_of_retain hd hu hr.pos ?_⟩
  have hh : 4*exp (-10*q) ≤ 1 := by
    rw [← exp_zero];((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [hr.size]
  rw [card_sdiff_of_subset (d.retain_sub _ _),
    Nat.cast_sub (card_le_card (d.retain_sub _ _))] at ht
  have ht' : (P.card:ℝ) ≤ 4*(d.retain P (growth q)).card := by
    linarith [mul_le_mul_of_nonneg_right hh hn.le]
  exact_mod_cast ht'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Supply.bi_uniform (h : Supply d.U G (expense q P) v) (hr : BiRegime P q C)
    (hd : d.U ⊆ P) (hv : Limit P q v) (hb : Cap b (level q 3)) (hb' : 1 ≤ b)
    (he : d.Qualified P b (growth q) (regularSet d.U G))
    (hu : 3*P.card ≤ 4*d.U.card)
    (hready : ∀ z ∈ all d.U, G (ofPair z) → d.Ready P b (growth q) (ofPair z)) :
    ∃ E ⊆ d.U, ((d.U \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E d.X (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E d.X q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  obtain ⟨hl,hm⟩ := h.bi_retain hr hd hv hb hb' he hu
  have ht : 2 ≤ growth q := hr.two_factor.trans hr.growth_ge
  have hm' : b ≤ growth q := hb.out (hr.level_mono (by norm_num))
  have hx := ((h.bi_screen hr Subset.rfl hd (by linarith) hb' (exp_pos _)
    (hr.prune_cost hb) hready).occurs.mono (d.retain_sub P (growth q)) (fun _ hg => hg)
      le_rfl le_rfl).bi_visible hr ((d.retain_sub _ _).trans hd)
  rw [show v+P.card^3+P.card^3 = v+2*toll P by unfold toll;ring] at hx
  refine ⟨_,d.retain_sub P (growth q),hl,hm,_,?_,hx⟩
  rintro g ⟨⟨⟨hg,he⟩,z,hz,rfl⟩,hh⟩
  have hk := k_ge_two (comparisons_mono (offDiag_mono hd) _ hz)
  exact ⟨hg,covers_of_retain ht hm' hr.growth_ge hd hr.pos (Nat.cast_pos.mpr (by omega))
    (hready z hz hg).1 he,hh⟩

end

variable {ι : Type*} [Fintype ι] {a : ι → Coordinate P} {f : ι → ℂ}
    {I : Finset ι} {i : ι} {g : Motion}
variable {w : ι → ι → ℂ} {D B : ℝ}
variable {E : Finset ℂ} {A : Finset Motion}
variable {α : Type*} [DecidableEq α] {F : ℂ → α}
variable {z : ℂ → ℂ} {N : ℕ} {y : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Frame.bi_uniform (hf : Frame a S I G (actionBound q) (mesh q) w)
    (h : BiRegime P q C) (hs : Size q ι) (ha : Family P q a S G)
    (hu : 3*P.card ≤ 4*S.card) (hv : Limit P q v) (hg : Supply S G (expense q P) v) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ Uniform P E (labelsOf a w) (growth q) ∧
      ∃ G' : Motion → Prop, (∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧
        Visible P E q g) ∧ Supply E G' (expense q P) (v+2*toll P) := by
  let d := (complexAxes ι).data S (samples a w) (samples a w)
  let m := ⌈exp (level q (3/2))⌉₊
  let b := gridCount (ι × Bool) m
  let J := exp (level q 1)
  have hb : Cap b (level q 3) :=
    (hs.grid_count h.toLarge (show (1:ℝ) ≤ 3/2 by norm_num)).mono
      (h.level_mono (by norm_num))
  have he := hf.count h.toLarge hs
  have hk : b*d.rows.card*growth q ≤ middle q ^ 2 := by
    unfold middle growth
    rw [← Real.exp_nat_mul]
    change Cap (d.rows.card:ℝ) (level q (24+3/2)) at he
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    have h₁ : level q (24+3/2) * 100 ≤ exp (8*q) := by
      unfold level
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast);linarith [h.size]
    linarith [h.level_mono (show (3:ℝ) ≤ 24+3/2 by norm_num),
      h.level_mono (show (5:ℝ) ≤ 24+3/2 by norm_num),level_pos q 3]
  have hh (g) (hg : G g) (i) : ‖(a i).slope g‖ ≤ J ∧ 1 ≤ ‖(a i).slope g‖ * J := by
    have hj : exp (1000*firstLevel q) ≤ J := by
      apply exp_le_exp.mpr
      linarith [h.first_small,large_level h.size (le_refl (firstLevel q)),h.ge]
    exact ⟨(ha.band _ hg i).1.trans hj,(ha.band _ hg i).2.trans
      (mul_le_mul_of_nonneg_left hj (norm_nonneg _))⟩
  have hj : 1 ≤ J := one_le_exp_iff.mpr (level_pos ..).le
  obtain ⟨F,hF⟩ := hf.actions ha.sub (exp_pos _) hj hh (h.frame_error hs _)
  have hm : 2*(2*J)+4 ≤ m := h.frame_radius.trans (Nat.le_ceil _)
  have h₀ (g) (hg : G g) := hk.trans (ha.mid g hg).2.1
  have hr (z) (hz : z ∈ all S) (hgz : G (ofPair z)) :
      d.Ready P b (growth q) (ofPair z) :=
    ⟨(hF z hz hgz).1.valence (m:=m) (complexAxes ι) (by linarith only [hm]),h₀ _ hgz⟩
  have hq : d.Qualified P b (growth q) (regularSet S G) := by
    refine Axes.grid_qualified (S:=regularSet S G) (z:=samples a w) (w:=samples a w)
      (filter_subset _ _) F
      (fun z hz => hF z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1) (complexAxes ι) hm ?_
    intro z hz g hg
    obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hz
    rcases mem_insert.mp hg with rfl|ht
    · exact h₀ _ h₁
    rw [mem_singleton.mp ht]
    exact h₀ _ h₂
  exact hg.bi_uniform (d:=d) h ha.sub hv hb (gridCount_one _ _) hq hu hr

namespace CrossData
variable (c : CrossData P) {V : Finset ℂ} {R F : Finset Segment}

theorem octaves (hu : U ⊆ P) (hh : 5*P.card ≤ 8*U.card) :
    P.card ≤ 8*(U ∩ c.A).card ∧ P.card ≤ 8*(U ∩ c.B).card := by
  have h₁ := c.card_split hu
  have h₂ := c.countP
  have h₃ := c.balance
  have h₄ : (U ∩ c.A).card ≤ c.A.card := card_le_card inter_subset_right
  have h₅ : (U ∩ c.B).card ≤ c.B.card := card_le_card inter_subset_right
  omega

set_option maxHeartbeats 2000000 in
theorem viaOppositeWide {S : Finset ℂ} (hs : S ⊆ P) (hr : R ⊆ S ×ˢ S)
    (hu : U ⊆ S) (hv : V ⊆ S) (ha : U ×ˢ V ⊆ c.edges) (hb : V ×ˢ U ⊆ c.edges)
    (hp : 0 < P.card) (hv' : P.card ≤ 8 * V.card)
    (hh : ∀ p ∈ R, ∀ z ∈ S, (p.1,z) ∈ F ∨ (z,p.2) ∈ F) :
    (R ∩ (U ×ˢ U)).card ≤ 16 * (c.pick F).card := by
  have hh' : ∀ p ∈ R ∩ (U ×ˢ U), ∀ z ∈ V,
      (p.1,z) ∈ c.pick F ∨ (z,p.2) ∈ c.pick F := by
    intro p hp z hz
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp h₂
    rcases hh p h₁ z (hv hz) with hl | hr
    · exact Or.inl (mem_inter.mpr ⟨hl,ha (mem_product.mpr ⟨hx,hz⟩)⟩)
    exact Or.inr (mem_inter.mpr ⟨hr,hb (mem_product.mpr ⟨hz,hy⟩)⟩)
  have he := viaMiddle (inter_subset_left.trans
    (hr.trans (product_subset_product hs hs))) hh'
  apply Nat.le_of_mul_le_mul_right _ hp
  apply (Nat.mul_le_mul_left _ hv').trans
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left 8 he).trans_eq (by ring)

set_option maxHeartbeats 2000000 in
theorem transfer_wide (hs : U ⊆ P) (hr : R ⊆ U ×ˢ U)
    (hp : 0 < P.card) (hu : 5 * P.card ≤ 8 * U.card)
    (hsub : R ⊆ F) (hh : ∀ p ∈ R, ∀ z ∈ U, (p.1,z) ∈ F ∨ (z,p.2) ∈ F) :
    R.card ≤ 33 * (c.pick F).card := by
  obtain ⟨ha,hb⟩ := c.octaves hs hu
  have h₁ := c.viaOppositeWide hs hr inter_subset_left inter_subset_left
    (c.ab U) (c.ba U) hp hb hh
  have h₂ := c.viaOppositeWide hs hr inter_subset_left inter_subset_left
    (c.ba U) (c.ab U) hp ha hh
  have h₃ := card_le_card (c.pick_mono hsub)
  have h₄ := c.split_pairs hs hr
  omega

end CrossData

set_option maxHeartbeats 2000000 in
theorem CrossData.long_transfer (c : CrossData P) (hs : U ⊆ P)
    (hp : 0 < P.card) (hu : 5*P.card ≤ 8*U.card) {d r : ℝ}
    (hd : 0 ≤ d) (hr : 2*d ≤ r) :
    ((longEdges U z r).card:ℝ) ≤ 33 * (c.pick (longEdges U z d)).card := by
  let R := longEdges U z r
  let F := longEdges U z d
  have hm : ∀ p ∈ R, ∀ y ∈ U, (p.1,y) ∈ F ∨ (y,p.2) ∈ F := by
    intro p h y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hx,hz⟩ := mem_product.mp h₁
    have he : d ≤ ‖z p.1-z y‖ ∨ d ≤ ‖z y-z p.2‖ := by
      change r ≤ ‖z p.1-z p.2‖ at h₂
      by_contra! he
      linarith [norm_sub_le_norm_sub_add_norm_sub (z p.1) (z y) (z p.2)]
    exact he.imp (fun h' => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,h'⟩)
      (fun h' => mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,h'⟩)
  have h₀ : R ⊆ F := by
    intro p h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(show d ≤ r by linarith).trans (mem_filter.mp h).2⟩
  have h := c.transfer_wide hs (filter_subset _ _) hp hu h₀ hm
  exact_mod_cast h

set_option maxHeartbeats 2000000 in
theorem Large.halfGap (h : Large N q C) {j : ℝ} (hj : 1 ≤ j) :
    2 * exp (900 * level q j) ≤ exp (1000 * level q j) := by
  rw [show (1000:ℝ)*level q j = 100*level q j + 900*level q j by ring,exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith [add_one_le_exp (100*level q j),h.level_ge hj,h.ge]

set_option maxHeartbeats 2000000 in
theorem Large.dense_after (h : Large N q C) {E : Finset ℂ} (hu : U ⊆ E)
    (he : 3*N ≤ 4*E.card) (hl : ((E \ U).card:ℝ) ≤ exp (-4*q)*N) :
    5*N ≤ 8*U.card := by
  have ht : 8*exp (-4*q) ≤ 1 := by
    rw [show -(4:ℝ)*q = -(4*q) by ring,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (4*q),h.size]
  have hh : 3*(N:ℝ) ≤ 4*E.card := by exact_mod_cast he
  have hu' : 5*(N:ℝ) ≤ 8*U.card := by
    linarith [loss_card hu,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N : (0:ℝ) ≤ _)]
  exact_mod_cast hu'


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Large.bi_compare_scale (h : Large N q C) (hy : Range q y) (ht : level q 1 ≤ y) (hd : 1 ≤ D) :
    32*(precision y:ℝ)*exp (level q 1) *
      (D+2*exp y+D+exp (level q 1)*(2*exp y)) ≤ exp (900*y)*D := by
  · have hu : 1 ≤ y := by linarith [h.size,large_level h.size hy.1]
    have he := prec_high hu
    let R := exp (level q 1)
    have h₀ : 32*(precision y:ℝ)*R*(1+2*exp y+1+R*(2*exp y)) ≤ exp (900*y) := by
      unfold R
      ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
      simp only [max_def]
      split_ifs <;> linarith [h.size,large_level h.size hy.1]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₀ (by linarith))
    rw [mul_assoc (32*_ * R),add_mul,add_mul,add_mul,one_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (add_le_add (add_le_add le_rfl
      (le_mul_of_one_le_right (by positivity) hd)) le_rfl)
      (le_mul_of_one_le_right (by positivity) hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bi_gapFactor (q : ℝ) := exp (900*level q 10)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_long_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : bi_gapFactor q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 10)) (hy : ‖y-y'‖ ≤ 2*exp (level q 10))
    (h₃ : Band q z₂) :
    32*(precision (level q 10):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.bi_compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_long_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 10))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, bi_gapFactor q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 10
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (9:ℝ) ≤ 10 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),bi_long_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (delta_close ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (delta_close ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_long_edges (ha : Family P q a S G) (h : BiRegime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 9))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 10))
    (hu : U ⊆ S) (hwide : 5*P.card ≤ 8*U.card) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (gapFactor q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  have hgap : 2*(bi_gapFactor q*D) ≤ gapFactor q*D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.halfGap (by norm_num)) (by linarith)
  have h₀ : 0 ≤ bi_gapFactor q*D := mul_nonneg (exp_pos _).le (by linarith)
  apply (h.ratio_le.data.long_transfer (hu.trans ha.sub) h.pos hwide h₀ hgap).trans
  apply le_trans (b:=33 * (exp (-11*q)*P.card^2/256))
  swap
  · linarith [mul_nonneg (exp_pos (-11*q)).le (sq_nonneg (P.card:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 33)
  apply hs.bi_small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.bi_long_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_propagate (ha : Family P q a E G) (h : BiRegime P q C)
    (hsize : Size q ι) (hdense : 3*P.card ≤ 4*E.card)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 9))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 10)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ diameterCost q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := diameterCost q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (diameter_ge ..)
    have hm' : D ≤ exp (level q 10) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(gapFactor q*d)) f := by
      have hp : 0 < gapFactor q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      have hw := h.dense_after hu hdense (hU.trans (hsize.crop_cost h.toLarge I))
      apply ha.bi_long_edges h hs hv hc _ hu hw hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < gapFactor q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(gapFactor q*d)) =
      diameterCost q ι * diameterCost q ι ^ I.card by unfold d diameterCost;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def bi_terminalGap (q : ℝ) := exp (900*level q 160)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_terminal_close (h : Large N q C) {x x' y y' z₁ z₂ : ℂ}
    (hd : 1 ≤ D) (hl : bi_terminalGap q * D ≤ ‖x‖)
    (h₁ : ‖y-z₁*x‖ ≤ D) (h₂ : ‖y'-z₂*x'‖ ≤ D)
    (hx : ‖x-x'‖ ≤ 2*exp (level q 160)) (hy : ‖y-y'‖ ≤ 2*exp (level q 160))
    (h₃ : Band q z₂) :
    32*(precision (level q 160):ℝ) * ‖z₁/z₂ - 1‖ ≤ 1 :=
  close_ratios (mul_pos (exp_pos _) (by linarith)) hl (by positivity)
    h₁ h₂ hx hy (h₃.relax h).1 (h₃.relax h).2
    (h.bi_compare_scale (h.level_range (by norm_num) (by norm_num)) (h.level_mono (by norm_num)) hd)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_terminal_count (ha : Family P q a S G) (h : Large P.card q C)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖z x-z y‖ ≤ exp (level q 160))
    (hd : 1 ≤ D) (hr : R ⊆ all S) (hg : ∀ t ∈ R, G (ofPair t))
    (hl : ∀ t ∈ R, bi_terminalGap q * D ≤ ‖delta z t.1‖)
    (hm : ∀ t ∈ R, ‖delta z t.2 - (a i).slope (ofPair t) * delta z t.1‖ ≤ D) :
    (R.card:ℝ) ≤ toll P := by
  let y := level q 160
  let B := R.image (code F)
  have hb : (B.card:ℝ) ≤ exp (4*y) := by
    apply (Nat.cast_le.mpr (code_count hr F)).trans
    rw [Nat.cast_pow]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    unfold y;linarith [h.level_mono (show (159:ℝ) ≤ 160 by norm_num)]
  have hx (p) (hp : p ∈ B) :
      ((R.filter fun t => code F t = p).card:ℝ) ≤ exp (-100*y)*P.card^3 := by
    obtain ⟨r,hr',rfl⟩ := mem_image.mp hp
    let c := (a i).slope (ofPair r)
    have he := ha.band _ (hg _ hr') i
    have hs := ha.slopes i y (h.level_range (by norm_num) (by norm_num)) c he.ne
    apply (count_motions ((filter_subset _ _).trans hr)).trans
    apply hs
    intro g hg'
    obtain ⟨t,ht',rfl⟩ := mem_image.mp hg'
    obtain ⟨ht',h₁⟩ := mem_filter.mp ht'
    have hx := mem_comparisons.mp (hr ht')
    have hy := mem_comparisons.mp (hr hr')
    refine ⟨ha.mid _ (hg _ ht'),bi_terminal_close h hd (hl _ ht') (hm _ ht') (hm _ hr')
      (terminal_delta ht hx.1 hy.1 (Prod.mk.inj h₁).1)
      (terminal_delta ht hx.2.1 hy.2.1 (Prod.mk.inj h₁).2) he⟩
  apply (fibers (f:=code F) (fun _ hz => mem_image_of_mem _ hz) hx).trans
  rw [← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans
  rw [← exp_add,exp_le_one_iff]
  linarith [show 0 < y from level_pos ..]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_terminal_edges (ha : Family P q a S G) (h : BiRegime P q C)
    (hs : Supply S G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (S.image F).card (level q 159))
    (ht : ∀ x ∈ S, ∀ y ∈ S, F x = F y → ‖along a f x-along a f y‖ ≤ exp (level q 160))
    (hu : U ⊆ S) (hwide : 5*P.card ≤ 8*U.card) (hd : 1 ≤ D) (hm : ∀ g, G g → osc a U (residual a g i f) ≤ D) :
    ((longEdges U (along a f) (terminalGap q*D)).card:ℝ) ≤ exp (-11*q)*P.card^2 := by
  have hgap : 2*(bi_terminalGap q*D) ≤ terminalGap q*D := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.halfGap (by norm_num)) (by linarith)
  have h₀ : 0 ≤ bi_terminalGap q*D := mul_nonneg (exp_pos _).le (by linarith)
  apply (h.ratio_le.data.long_transfer (hu.trans ha.sub) h.pos hwide h₀ hgap).trans
  apply le_trans (b:=33 * (exp (-11*q)*P.card^2/256))
  swap
  · linarith [mul_nonneg (exp_pos (-11*q)).le (sq_nonneg (P.card:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 33)
  apply hs.bi_small h ha.sub hv h.limit_toll ((filter_subset _ _).trans
    (product_subset_product hu hu))
  intro R hr hh
  apply ha.bi_terminal_count h.toLarge hc ht hd hr (fun _ hz => (hh _ hz).2.2)
    (fun _ hz => (mem_filter.mp (hh _ hz).1).2) (i:=i)
  intro t ht
  have hz := comparisons_mono (offDiag_mono ha.sub) _ (hr ht)
  have h₁ := mem_product.mp (mem_filter.mp (hh _ ht).1).1
  change ‖(along a f (left t).2 - along a f (right t).2) -
    (a i).slope (ofPair t) * (along a f (left t).1 - along a f (right t).1)‖ ≤ _
  rw [← along_residual (left_mem hz) (right_mem hz)]
  exact (le_osc _ _ h₁.1 h₁.2).trans (hm _ (hh _ ht).2.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Family.bi_terminal_propagate (ha : Family P q a E G) (h : BiRegime P q C)
    (hsize : Size q ι) (hdense : 3*P.card ≤ 4*E.card)
    (hs : Supply E G (expense q P) v) (hv : Limit P q v)
    (hc : Cap (E.image F).card (level q 159))
    (hh : ∀ g, G g → g ∈ A)
    (hd : 0 ≤ D) (hm : multiplierCost q ^ I.card * D ≤ exp (level q 160)) :
    ∃ U ⊆ E, ((E \ U).card:ℝ) ≤ I.card*(Fintype.card ι * (exp (-5*q)*P.card)) ∧
      ∀ f ∈ rows I, Tracks a E A F f I.card D → osc a U f ≤ terminalDiameter q ι ^ I.card := by
  induction I using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨E,Subset.rfl,by simp,?_⟩
    intro f hf _
    rw [rows_empty hf];simp [osc]
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi] at hm ⊢
    rw [pow_succ,mul_assoc] at hm
    have hb : 1 ≤ multiplierCost q := le_add_of_nonneg_right (exp_pos _).le
    obtain ⟨U,hu,hU,hu'⟩ := ih (mul_nonneg (by linarith) hd) hm
    let Good := fun f => f ∈ rows (insert i I) ∧ Tracks a E A F f (I.card+1) D
    let d := terminalDiameter q ι ^ I.card
    have hd' : 1 ≤ d := one_le_pow₀ (terminal_diam_ge ..)
    have hm' : D ≤ exp (level q 160) := by
      apply le_trans _ hm
      rw [← mul_assoc,← pow_succ]
      exact le_mul_of_one_le_left hd (one_le_pow₀ hb)
    have hrow (f) (hf : Good f) :
        f ∈ rows (insert i I) ∧ Nearly a U (exp (-5*q)*P.card) (2*(terminalGap q*d)) f := by
      have hp : 0 < terminalGap q := exp_pos _
      have hdp : 0 < d := by linarith
      refine ⟨hf.1,crop (by positivity) (by positivity) ?_⟩
      apply le_trans _ (cropCost q P h.posq.le)
      have hw := h.dense_after hu hdense (hU.trans (hsize.crop_cost h.toLarge I))
      apply ha.bi_terminal_edges h hs hv hc _ hu hw hd' (i:=i)
      · intro g hg
        exact hu' _ (rows_residual hf.1)
          (hf.2.residual (hh _ hg) ((ha.band _ hg i).relax h.toLarge).1)
      intro x hx y hy he
      exact (hf.2 _ (word_self ..) x hx y hy he).trans hm'
    have hgp : 0 < terminalGap q := exp_pos _
    have hd'' : 0 < d := by linarith
    obtain ⟨V,hv,hV,ht⟩ := combine Good (by positivity) (by positivity) hrow
    refine ⟨V,hv.trans hu,?_,?_⟩
    · apply (loss_trans hu hv hU hV).trans
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_univ _)) (by positivity))
    intro f hf hf'
    apply (ht _ ⟨hf,hf'⟩).trans
    rw [pow_succ']
    apply le_trans _ (le_of_eq (show (3:ℝ)^(Fintype.card ι)*(2*(terminalGap q*d)) =
      terminalDiameter q ι * terminalDiameter q ι ^ I.card by unfold d terminalDiameter;ring))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_le_univ _))
      (by positivity)

structure BiCalibrated (a : ι → Coordinate P) (I : Finset ι) (q C : ℝ)
    (S E : Finset ℂ) (G G' : Motion → Prop) (v : ℝ) (w : ι → ι → ℂ) : Prop where
  reg : BiRegime P q C
  dim : Size q ι
  fam : Family P q a S G
  frame : Frame a S I G (actionBound q) (mesh q) w
  act : Action a S I G (actionBound q)
  sub : E ⊆ S
  ne : E.Nonempty
  uniform : Uniform P E (labelsOf a w) (growth q)
  nice : ∀ g, G' g → G g ∧ Covers P E (labelsOf a w) q (growth q) g ∧ Visible P E q g
  occurs : ∀ g, G' g → Occurs E g
  supply : Supply E G' (expense q P) v
  lim : Limit P q v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem BiCalibrated.nearly (h : BiCalibrated a I q C S E G G' v w) (hdense : 3*P.card ≤ 4*E.card) (hf : f ∈ rows I)
    (h₁ : osc a S f ≤ exp (level q 19))
    (ht : U ⊆ E) (hu : Probe P E G' q U) (h₂ : osc a U f ≤ 1) :
    Nearly a E (exp (-4*q)*P.card) (exp (level q 12)) f := by
  have hr := h.reg.toLarge
  have he := h.frame.accurate hr h.dim hf
    (h₁.trans (exp_le_exp.mpr (hr.level_mono (by norm_num))))
  have hh := hu.initial h.uniform h.ne (by linarith [hr.two_factor,hr.growth_ge])
    hr.pos he (fun _ hg => (h.nice _ hg).2.1) ht
    (fun _ hx _ hy => (le_osc a f hx hy).trans (h₂.trans (by norm_num)))
  let A := ((all E).image ofPair).filter G'
  have ha : ∀ g, G' g → g ∈ A := by
    intro g hg
    obtain ⟨z,hz,he⟩ := h.occurs _ hg
    exact mem_filter.mpr ⟨mem_image.mpr ⟨z,hz,he⟩,hg⟩
  obtain ⟨B,F,hF,hb⟩ := h.frame.tracked h.act hr h.dim h.fam h.ne h.sub h.uniform
    (A:=A) (fun _ hg => h.nice _ (mem_filter.mp hg).2) hf h₁ (hh.trans hr.growth_cost)
  have hfam := h.fam.mono h.sub (fun g hg => (h.nice g hg).1)
  obtain ⟨V,hv,hl,hh⟩ := hfam.bi_propagate h.reg h.dim hdense h.supply h.lim hF ha (by positivity)
    (h.dim.tracking_cost hr I)
  exact ⟨V,hv,hl.trans (h.dim.crop_cost hr I),(hh f hf hb).trans (h.dim.diameter_cost hr I)⟩

end Erdos89.Scale
end
