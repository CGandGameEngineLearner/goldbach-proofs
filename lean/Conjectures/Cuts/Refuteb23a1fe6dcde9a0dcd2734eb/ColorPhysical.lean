import Mathlib
import Conjectures.Cuts.Refuteb23a1fe6dcde9a0dcd2734eb.ColorDegree
import Conjectures.Erdos.P89.LastScale

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, Goldbach edition
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes for pairs of opposite colours include physical charts and the initial spread in a direct image.
-/

noncomputable section
open Finset
open scoped Classical

open Real
open scoped ComplexConjugate

namespace Erdos89.Scale.Physical
open Motion Spatial

variable {P S E U : Finset ℂ} {q C T v : ℝ} {n : ℕ} {G : Motion → Prop}
    {a : Coordinate P} {f : Bool → ℂ} {x y : ℂ} {g : Motion} {A : Finset Motion}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_get_data (h : BiRegime P q C) : ∃ S a G, Data P S a q G := by
  obtain ⟨b,S,hb,he,r,hr,c,hv⟩ := h.bi_normalize h.ratio_le h.incidences (natural P)
  change b.slope = Motion.u at he
  let G := fun g : Motion => Middle P (middle q) g ∧ g.u ≠ conj g.u
  have hG : Supply S G (expense q P) (exp (24*q)*toll P) := by
    have h₁ : 0 ≤ expense q P := by unfold expense; positivity
    have hs := (h.outside h.incidences).mono hb.sub (fun _ h => h) h₁ le_rfl
    have hs' := hs.prune (G':=G) (fun _ => discard_real h.toLarge hb he)
    apply hs'.mono Subset.rfl (fun _ h => h) le_rfl
    unfold toll
    rw [← add_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 10*q)]
    linarith [h.size]
  have hl := hb.loss.trans (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by linarith [h.size] : -6*q ≤ -5*q)) (Nat.cast_nonneg _))
  have hd := pair_size h.toLarge
  obtain ⟨U,-,hu,H,-,hH⟩ := h.flag hd (pair_family h.toLarge hb he (G:=G) fun _ t => t)
    hl hG univ
  rw [card_univ] at hH
  refine ⟨U,b,H,⟨(r:ℂ)⁻¹,-c/r,by exact inv_ne_zero (by exact_mod_cast hr.ne'),?_⟩,
    he,hu.trans (mul_le_mul_of_nonneg_right (h.point_loss hd _) (Nat.cast_nonneg _)),hH⟩
  intro x
  rw [hv]
  change (x-c)/↑r = _
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_limit (_d : Data P S a q G) (h : BiRegime P q C) :
    Limit P q (totalCost P q (Fintype.card Bool) + 2*toll P) := by
  have h₀ := h.total_cost (pair_size h.toLarge) univ
  rw [card_univ] at h₀
  apply le_trans _ h₀
  gcongr
  · unfold toll; positivity
  · norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_retained (d : Data P S a q G) (h : BiRegime P q C) :
    15*P.card ≤ 16*S.card := h.retained d.state.family.sub d.loss

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_spin (d : Data P S a q G) (h : BiRegime P q C) :
    ∃ g, G g ∧ exp (-804*level q 1) < ‖g.u-conj g.u‖ := by
  have hs : Limit P q (totalCost P q (Fintype.card Bool)) :=
    le_trans (le_add_of_nonneg_right (by unfold toll; positivity)) (d.bi_limit h)
  obtain ⟨R,hr,hg,hb⟩ := d.state.supply.bi_rich h hs d.state.family.sub
    (by have := d.bi_retained h; omega)
  obtain ⟨g,hg,ht⟩ := d.state.family.gaps h.toLarge (pair_size h.toLarge)
    (h.level_range (j:=1) (by norm_num) (by norm_num)) hr hg hb
  refine ⟨g,hg,?_⟩
  have h₁ : exp (-804*level q 1) < ‖a.slope g^2-1‖ := ht true
  rwa [d.slope,sq_gap (d.state.family.mid _ hg).1] at h₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_far (d : Data P S a q G) (h : BiRegime P q C) :
    ∃ x ∈ S, ∃ y ∈ S, 1 < exp (400*level q 1)*‖a.val x - a.val y‖ := by
  have hs := d.bi_retained h
  have hp := h.pos
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < S.card by omega)
  have hx : (P.card:ℝ) ≤ 2*S.card := by exact_mod_cast (by omega : P.card ≤ 2*S.card)
  have he : 2*exp (-level q 1) ≤ 1 := by
    conv_rhs => rw [← exp_zero]
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.level_ge (le_refl (1:ℝ)),h.size]
  have hd := d.state.family.disk true _ (h.level_range (j:=1) (by norm_num) (by norm_num))
    (a.val y)
  by_contra! h'
  simp only [pair,if_true] at hd
  rw [filter_true_of_mem (fun x hm => h' x hm y hy)] at hd
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) P.card)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_residual_size (d : Data P S a q G) (h : BiRegime P q C)
    (hg : G g) (hx : x ∈ S) (hy : y ∈ S) (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ‖g.u-conj g.u‖ * ‖a.val x-a.val y‖ ≤
      4 * (actionBound q * osc (pair a) S (coeff l.toLinearMap)) := by
  let f := coeff l.toLinearMap
  let r := Scale.residual (pair a) g false f
  have hc := (le_osc (pair a) r hx hy).trans
    (d.state.action h.toLarge g hg f (full_row f) false)
  have he (z : ℂ) : along (pair a) r z =
      readCoef l.toLinearMap * (g.u-conj g.u) * a.val z := by
    simp [along,dotProduct,r,Scale.residual,moved,pair,reflect,f,coeff,d.slope]
    ring
  rw [he,he,← mul_sub,norm_mul,norm_mul] at hc
  apply le_trans (le_mul_of_one_le_left (by positivity) (read_big hl))
  linarith only [hc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_thick (d : Data P S a q G) (h : BiRegime P q C)
    (l : Board →L[ℝ] ℝ) (hl : ‖l‖ = 1) :
    ∃ x ∈ S, ∃ y ∈ S, exp (-level q 170) ≤ |l (planeZ a x - planeZ a y)| := by
  obtain ⟨g,hg,h₁⟩ := d.bi_spin h
  obtain ⟨x,hx,y,hy,h₂⟩ := d.bi_far h
  have hc := bi_residual_size d h hg hx hy l hl
  by_contra! h₀
  have ho : osc (pair a) S (coeff l.toLinearMap) ≤ exp (-level q 170) := by
    apply osc_le (exp_pos _).le
    intro x hx y hy
    rw [← (encoding _ d.slope G).along (full_row _),read_formula,Complex.norm_real,Real.norm_eq_abs]
    exact (h₀ x hx y hy).le
  have hd : exp (400*level q 1)*(4*(actionBound q*exp (-level q 170))) ≤
      exp (-804*level q 1) := by
    unfold actionBound; ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (16:ℝ)+1 ≤ 170 by norm_num),
      h.level_mono (show (1:ℝ) ≤ 16 by norm_num),h.level_ge (le_refl (1:ℝ)),h.size]
  have hh := hc.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho
    (show 0 ≤ actionBound q from (exp_pos _).le)) (by norm_num))
  have h₃ := (mul_le_mul_of_nonneg_left hh (exp_pos (400*level q 1)).le).trans hd
  linarith only [h₁,h₃,mul_lt_mul_of_pos_left h₂ ((exp_pos _).trans h₁)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_chart (d : Data P S a q G) (h : BiRegime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    Chart (pair a) univ (planeZ a) action projector G q T S where
  toEncoding := encoding _ d.slope G
  size := pair_size h.toLarge
  index := univ_nonempty
  low := ht
  high := ht'
  bound x hx y hy := by
    have hd (z) (hz : z ∈ S) : ‖planeZ a z‖ ≤ exp (400*firstLevel q) :=
      (pack_le _).trans (d.state.family.bounded true z hz)
    apply ((norm_sub_le ..).trans (add_le_add (hd x hx) (hd y hy))).trans
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_self,le_div_iff₀ (level_pos ..)]
    have hh : 400*firstLevel q+1 ≤ level q 1 := by
      linarith [h.first_small,h.tall (le_refl (1:ℝ))]
    refine le_trans (mul_le_mul_of_nonneg_right hh (level_pos ..).le) ?_
    rw [← level_add]
    exact (h.level_mono (by norm_num)).trans ht
  thick := d.bi_thick h
  upper g hg x := by
    apply (turn_le _ x).trans
    rw [(d.state.family.mid _ hg).1]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  lower g hg x := by
    have h₁ := unpack_le (action g x)
    rw [action,unpack_turn,norm_mul,(d.state.family.mid _ hg).1,one_mul] at h₁
    apply ((via_unpack x).trans h₁).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold distortion
    linarith [one_le_exp (level_pos q 1).le]
  close g _ k _ ht x := by
    have h₀ : ‖g.u-k.u‖ ≤ exp (-level q 90) := by
      simpa [pair,d.slope] using ht true (mem_univ _)
    rw [action,action,turn_sub]
    apply (turn_le _ x).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0:ℝ) ≤ 2))
    ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    linarith [h.step (show (89:ℝ)+1 ≤ 90 by norm_num),h.level_ge (show (1:ℝ) ≤ 89 by norm_num),h.size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_pop (d : Data P S a q G) (h : BiRegime P q C)
    (ht : level q 400 ≤ T) (ht' : T ≤ level q 9000) :
    ∃ E ⊆ S, ((S \ E).card:ℝ) ≤ exp (-10*q)*P.card ∧ ∀ t : Label,
      ((E.filter fun x => label (exp T)⁻¹ (a.val x) = t).card:ℝ) ≤ exp (-1.9*T)*P.card := by
  have c := d.bi_chart h ht ht'
  obtain ⟨E,A,he⟩ := c.bi_grid h d.state.family (by have := d.bi_retained h; omega)
    d.state.supply (d.bi_limit h)
  refine ⟨E,he.sub,he.loss,fun t => ?_⟩
  have hh := c.bi_population he h d.state.family (pair_size h.toLarge) d.state.detect t
  have hs (x) : stamps (planeZ a) T x = label (exp T)⁻¹ (a.val x) := stamp_plane T _
  simp only [hs,Fintype.card_bool,Nat.cast_ofNat] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp]
  have h₂ : T/level q 60 ≤ T/20 := div_le_div_of_nonneg_left ((level_pos ..).le.trans ht)
    (by norm_num) (by linarith [h.tall (show (1:ℝ) ≤ 60 by norm_num)])
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Data.bi_collect (d : Data P S a q G) (h : BiRegime P q C) :
    ∃ E ⊆ S, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧ Test a q E := by
  let J := (range (⌊level q 8000⌋₊ + 1)).filter fun j : ℕ => level q 400 ≤ j
  have hJ (j : ℕ) : j ∈ J ↔ level q 400 ≤ j ∧ (j:ℝ) ≤ level q 8000 := by
    simp only [J,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff (level_pos ..).le,and_comm]
  have h₀ : (J.card:ℝ) ≤ exp (2*q) := by
    apply le_trans (Nat.cast_le.mpr (card_filter_le ..))
    rw [card_range,Nat.cast_add,Nat.cast_one]
    apply le_trans (add_le_add (Nat.floor_le (level_pos q 8000).le) le_rfl)
    unfold level; ((first | apply Cap.mono | apply Cap.out | apply Cap.lt); (focus (repeat' first | assumption | exact Cap.one | apply Cap.unit | apply Cap.neg | apply Cap.div | apply Cap.div_pow | apply Cap.pow | apply Cap.mul | apply Cap.sqrt | apply Cap.add | solve | apply Cap.small <;> norm_num)); try push_cast)
    rw [max_eq_left (by linarith [h.size] : 0 ≤ 8000*q/10000)]
    linarith [h.size]
  choose! B hb hl hc using fun j (hj : j ∈ J) => d.bi_pop h ((hJ j).mp hj).1
    (((hJ j).mp hj).2.trans (h.level_mono (by norm_num)))
  let D := J.biUnion (fun j => S \ B j)
  let E := S \ D
  have he : E ⊆ S := sdiff_subset
  refine ⟨E,he,?_,?_⟩
  · have h₁ : (D.card:ℝ) ≤ exp (-q)*P.card := by
      apply (Nat.cast_le.mpr card_biUnion_le).trans
      rw [Nat.cast_sum]
      apply (sum_le_sum hl).trans
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
      rw [← exp_add,exp_le_exp]; linarith [h.size]
    have h₂ : S \ E ⊆ D := fun x hx => by
      obtain ⟨h₃,h₄⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => h₄ (mem_sdiff.mpr ⟨h₃,h'⟩)
    have hs := d.state.family.sub
    linarith [loss_card hs,loss_card he,loss_card (he.trans hs),d.loss,
      (Nat.cast_le.mpr (card_le_card h₂)).trans h₁]
  · intro j hj hj' t
    have hJ' := (hJ j).mpr ⟨hj,hj'⟩
    have h₂ : E ⊆ B j := by
      intro x hx
      obtain ⟨hx,hd⟩ := mem_sdiff.mp hx
      exact Classical.byContradiction fun h' => hd (mem_biUnion.mpr
        ⟨j,hJ',mem_sdiff.mpr ⟨hx,h'⟩⟩)
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ h₂))).trans (hc j hJ' t)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Test.bi_spread (hE : Test a q E) (h : BiRegime P q C) (hs : E ⊆ P)
    {f : ℂ → ℂ} (hf : ∀ x, a.val x = (exp (sh q)) • f x) :
    Spatial.Spread (E.image f) (P.card * spreadF q) (exp (-level q 8000)) 1.75 := by
  intro x r hr
  have hp := (exp_pos _).trans_le hr
  by_cases h₀ : exp (-level q 410) ≤ r
  · have hh : 1 ≤ spreadF q*r^(1.75:ℝ) := by
      rw [spreadF,Real.rpow_def_of_pos hp,← Real.exp_add,Real.one_le_exp_iff]
      linarith [(le_log_iff_exp_le hp).mpr h₀,h.step (show (410:ℝ)+1 ≤ 450 by norm_num),
        level_pos q 410]
    rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr ((card_filter_le ..).trans
      (card_image_le.trans (card_le_card hs)))) (le_mul_of_one_le_right (by positivity) hh)
  obtain ⟨j,hj,hj',hjr,hk⟩ := select_index h.toLarge hr (not_le.mp h₀)
  let D := E.filter fun y => ‖f y - x‖ ≤ r
  have hd : disk (E.image f) x r ⊆ D.image f := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hz'⟩)
  let v := (exp j)⁻¹
  have ht : ((D.image (fun z => label v (a.val z))).card:ℝ) ≤ 49 := by
    apply le_trans (cells_few a.val (m:=2) (by unfold v; positivity) ?_) (by norm_num)
    intro y hy z hz
    rw [hf,hf,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    have h₁ := (mem_filter.mp hy).2
    have h₂ := (mem_filter.mp hz).2
    have h₃ : ‖f y - f z‖ ≤ 2*r := by
      linarith [norm_sub_le_norm_sub_add_norm_sub (f y) x (f z),norm_sub_rev x (f z)]
    push_cast
    unfold v
    linarith [mul_le_mul_of_nonneg_left h₃ (exp_pos (sh q)).le]
  have h₁ : (D.card:ℝ) ≤ 49*(exp (-1.9*j)*P.card) := by
    refine occupancy ht (by positivity) (fun y _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _
        (show D ⊆ E from filter_subset ..)))).trans (hE j hj hj' _))
  apply (Nat.cast_le.mpr ((card_le_card hd).trans card_image_le)).trans
  apply h₁.trans
  have h₂ : 1 ≤ spreadF q := Real.one_le_exp (level_pos ..).le
  rw [← mul_assoc,mul_comm _ (P.card:ℝ)]
  exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h₂) (by positivity))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem bi_initial (h : BiRegime P q C) :
    ∃ E ⊆ P, ((P \ E).card:ℝ) ≤ 2*exp (-q)*P.card ∧
      ∃ d c : ℂ, d ≠ 0 ∧ (∀ x ∈ E.image (direct d c), ‖x‖ ≤ 1) ∧
        Spatial.Spread (E.image (direct d c)) (P.card * spreadF q)
          (exp (-level q 8000)) 1.75 := by
  obtain ⟨S,a,G,hS⟩ := bi_get_data h
  obtain ⟨E,he,hl,hE⟩ := hS.bi_collect h
  obtain ⟨d,c,hd,ha⟩ := hS.affine
  let v : ℂ := exp (sh q)
  have hv : v ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hf (x) : a.val x = exp (sh q) • direct (d/v) (c/v) x := by
    rw [ha,Complex.real_smul,direct]
    change _ = v * _
    field_simp
  have he' := he.trans hS.state.family.sub
  refine ⟨E,he',hl,d/v,c/v,div_ne_zero hd hv,?_,hE.bi_spread h he' hf⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have hb : ‖a.val y‖ ≤ exp (sh q) := hS.state.family.bounded true y (he hy)
  rw [hf,norm_smul,Real.norm_of_nonneg (exp_pos _).le] at hb
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (exp_pos (sh q))

end Erdos89.Scale.Physical
end
