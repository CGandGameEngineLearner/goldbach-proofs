import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.P01bModGeoBasic

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pillar 6 of `p617` / `L-bsd-sha-star-grow-step-v1`: complete standalone proof
of `Conjectures.Bsd.ShaStarGrowV1.SgGrowStepStitchProp` (`L-bsd-sg-grow-step-stitch-v1`).

Zero shadow definitions, zero custom options, zero placeholders, zero custom tactics.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/EllipticRank/Star/Capacity/Sample.lean (`hit_pull`)
- OAI/NumberTheory/EllipticRank/Star/Growth/Fire.lean (`duo_*`, `Rich.ahead`, `flats_inner`, `Flats.mul`, `Rich.fire`)
- OAI/NumberTheory/EllipticRank/Star/Growth/Step.lean (`flats_tripod`, `down`, `ready`, `fill`, `grow`, `Rich.step`)
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.GrowStepStitch

open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.EllipticRank.Star
open Conjectures.Bsd.ShaStarEuclidGoalV1
open Conjectures.Bsd.ShaStarGrowV1
open Conjectures.Bsd.ShaStarGrowStepV1.ModGeo

private abbrev Duo (P Q : Type) := StarDuo P Q

private def duo {P Q : Type} (x : P) (y : Q) : Duo P Q := WithLp.toLp 2 (x, y)

private lemma duo_dist {P Q : Type} [MetricSpace P] [MetricSpace Q] (x y : Duo P Q) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have h : dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2) := by
    rw [WithLp.prod_dist_eq_add (by simp), Real.sqrt_eq_rpow]
    norm_num
  rw [h, Real.sq_sqrt (by positivity)]

private lemma duo_sq {P Q : Type} [MetricSpace P] [MetricSpace Q]
    (x x' : P) (y y' : Q) :
    dist (duo x y) (duo x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 :=
  duo_dist ..

@[simp] private lemma duo_const_left {P Q : Type} [MetricSpace P] [MetricSpace Q]
    (x : P) (y y' : Q) :
    dist (duo x y) (duo x y') = dist y y' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [duo_sq])

@[simp] private lemma duo_const_right {P Q : Type} [MetricSpace P] [MetricSpace Q]
    (x x' : P) (y : Q) :
    dist (duo x y) (duo x' y) = dist x x' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by simp [duo_sq])

private lemma sgHit_pull {S T I : Type} [Fintype I] [Nonempty I]
    {W : Finset S → ℝ} {p : SgRate W} {D : ℝ} {N : ℕ}
    (g : T → S) (f : I → T) (t : T) :
    SgHit (pricePull p g) f t D N ↔ SgHit p (g ∘ f) (g t) D N := by
  simp only [SgHit, pricePull_val, SgCvLay, Layout.map_prod, Layout.map_atom,
    Layout.shared, Layout.map_pi, Function.comp_apply]

private lemma rich_ahead {P E : Type} [MetricSpace P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : StarRich P) : StarRich (Duo P E) := by
  intro F _ _ _
  obtain ⟨p, hp⟩ := h (Duo E F)
  refine ⟨mpricePull p (fun x => duo x.fst.fst (duo x.fst.snd x.snd)), fun x y => ?_⟩
  rw [mpricePull_d, hp]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [duo_sq, duo_sq, duo_dist x, duo_dist x.fst, add_assoc]

private lemma flats_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StarFlats E 0 :=
  fun _ _ => ⟨E, inferInstance, inferInstance, id, fun _ _ => rfl, rfl, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

private lemma flats_mul {P Q : Type} [MetricSpace P] [MetricSpace Q] {o : P} {i : Q}
    (h : StarFlats P o) (k : StarFlats Q i) : StarFlats (Duo P Q) (duo o i) := by
  intro x y
  obtain ⟨V, _, _, e, de, e0, ⟨u, eu⟩, v, ev⟩ := h x.fst y.fst
  obtain ⟨V', _, _, e', de', e0', ⟨u', eu'⟩, v', ev'⟩ := k x.snd y.snd
  refine ⟨Duo V V', inferInstance, inferInstance, fun z => duo (e z.fst) (e' z.snd), ?_,
    congrArg₂ duo e0 e0', ⟨duo u u', congrArg₂ duo eu eu'⟩, duo v v', congrArg₂ duo ev ev'⟩
  exact fun a b => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [duo_sq, de, de', duo_dist a])

private lemma flats_tripod : StarFlats Tripod 0 := by
  intro x y
  obtain ⟨r, s, h, g, g'⟩ := Hub.pair_line x y
  exact ⟨ℝ, inferInstance, inferInstance, Hub.line r s, (Hub.isometry_line h).dist_eq,
    Hub.line_zero r s, g, g'⟩

private lemma rich_fire (hG : SgPriceGeometry) (hCap : SgCapacityScreenProp)
    {P I : Type} [MetricSpace P] {o : P} [Fintype I] [Nonempty I]
    (rich : StarRich P) (fl : StarFlats P o)
    (w : I → P) (t z : P) {A D : ℝ} (hA : 0 < A)
    (hw : ∀ i, dist z (w i) ∈ Set.Ioc 0 A) (far : D + A < dist t z) :
    ∃ p : MPrice P, (∀ x y, p.d x y = dist x y) ∧ ∀ N, SgHit p.price w t D N := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_between ((one_lt_div hA).mpr (show A < dist t z - D by linarith))
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (Fintype.card I : ℝ) hρ
  obtain ⟨q, hq⟩ := rich (SgLoft (Fin n))
  let lift (x : P) : Duo P (SgLoft (Fin n)) := duo x 0
  refine ⟨mpricePull q lift, fun x y => by simp [hq, lift], fun N =>
    (sgHit_pull (p := q.price) lift w t).mpr
      (hCap hG q.price hρ ?_ (duo z) ?_ hA.le ?_ ?_ N)⟩
  · rw [Fintype.card_fin]
    exact hn.le.trans (pow_le_pow_right₀ hρ.le (Nat.le_succ n))
  · exact fun x y => (hq ..).trans (duo_const_left ..)
  · intro i
    obtain ⟨V, _, _, g, dg, -, ⟨a, ga⟩, b, gb⟩ := fl z (w i)
    refine ⟨_, hw i, fun x r => duo (g (AffineMap.lineMap a b r)) x,
      by simp [ga], by simp [gb, lift], ?_⟩
    intro x r y s
    change q.d _ _ ^ 2 = _
    rw [hq, duo_sq, dg, dist_lineMap_lineMap, Real.dist_eq, mul_pow, sq_abs,
      ← dg a b, ga, gb, add_comm]
  · change _ < q.d (duo t 0) (duo z 0)
    rw [hq, duo_const_right]
    rw [lt_div_iff₀ hA] at hρ'
    linarith

private lemma down (hG : SgPriceGeometry) (hCap : SgCapacityScreenProp)
    {P I : Type} [MetricSpace P] {o : P} [Fintype I] [Nonempty I]
    (rich : StarRich P) (fl : StarFlats P o)
    (w : I → Duo P ℝ) (hw : ∀ i, (w i).snd ≤ 0)
    {D : ℝ} (hD : D < 1) :
    ∃ p : MPrice (Duo P ℝ), (∀ x y, p.d x y = dist x y) ∧
      ∀ N, SgHit p.price w (duo o 1) D N := by
  let δ := (1 - D) / 2
  have d : 0 < δ := by unfold δ; linarith
  let q (i : I) := (dist o (w i).fst ^ 2 + (w i).snd ^ 2) / (2 * δ)
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => max (q i) (-(w i).snd)).bddAbove
  obtain ⟨H, hH⟩ := exists_gt (max 0 B)
  obtain ⟨h0, hB'⟩ := max_lt_iff.mp hH
  refine rich_fire hG hCap (rich_ahead rich) (flats_mul fl flats_inner) w _ (duo o (-H))
    (add_pos h0 d) (fun i => ?_) ?_
  · obtain ⟨qi, wi⟩ := max_lt_iff.mp ((hB (Set.mem_range_self i)).trans_lt hB')
    unfold q at qi
    rw [div_lt_iff₀ (by positivity)] at qi
    refine ⟨dist_pos.mpr (fun e => ?_), le_of_sq_le_sq ?_ (add_pos h0 d).le⟩
    · have := congrArg WithLp.snd e
      change -H = _ at this
      linarith only [this, wi]
    · rw [duo_dist, Real.dist_eq, sq_abs]
      change dist o _ ^ 2 + (-H - (w i).snd) ^ 2 ≤ _
      linear_combination qi + 2 * H * hw i + sq_nonneg δ
  · rw [duo_const_left, Real.dist_eq, abs_of_pos (by linarith)]
    unfold δ; linarith

private abbrev Stage (P : Type) := Duo P Tripod

private def cut {P : Type} (o : P) : SgCut (Stage P) where
  left := {x | x.snd.dir = 1}
  right := {x | x.snd.dir = 2}
  disjoint := Set.disjoint_left.mpr (fun x h g =>
    (by decide : (1 : Ray) ≠ 2) ((show x.snd.dir = 1 from h).symm.trans g))
  root := duo o 0
  left_out := (by decide : (0 : Ray) ≠ 1)
  right_out := (by decide : (0 : Ray) ≠ 2)

private def alt (x : Tripod) : ℝ := if x.dir = 0 then -x.radius else x.radius
private def fold {P : Type} (x : Stage P) := duo x.fst (alt x.snd)
private def tipT {P : Type} (o : P) (r : Ray) := duo o (Hub.ray r 1)

private lemma fold_tip {P : Type} (o : P) (r : Ray) :
    fold (tipT o r) = duo o (if r = 0 then -1 else 1) := by
  change duo o (alt (Hub.ray r 1)) = _
  rw [alt, Hub.dir_ray _ zero_lt_one, Hub.radius_ray _ zero_le_one]

private lemma unit_tip {P : Type} [MetricSpace P] (o : P) (r : Ray) :
    dist (fold (tipT o r)) (fold (cut o).root) = 1 := by
  have e : alt 0 = 0 := by simp [alt]
  rw [fold_tip, show fold (cut o).root = duo o 0 from congrArg (duo o) e, duo_const_left]
  split <;> norm_num

private lemma unfold_dist {P : Type} [MetricSpace P] {o : P} {x y : Stage P}
    (h : SgTogether (cut o) x y) :
    dist (fold x) (fold y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  change (x.snd.dir ≠ 2 ∧ y.snd.dir ≠ 2) ∨ (x.snd.dir ≠ 1 ∧ y.snd.dir ≠ 1) at h
  have g : x.snd.dir ≠ 0 → y.snd.dir ≠ 0 → x.snd.dir = y.snd.dir := by
    revert h
    exact (by decide : ∀ a b : Ray, ((a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 1 ∧ b ≠ 1)) →
      a ≠ 0 → b ≠ 0 → a = b) _ _
  rw [fold, fold, duo_sq, duo_dist x, Real.dist_eq, sq_abs, alt, alt, Hub.dist_eq]
  apply congrArg (_ + ·)
  split_ifs with a b e e b e e
  · rw [sq_abs]; ring
  · exact (e (a.trans b.symm)).elim
  · exact (b (e.symm.trans a)).elim
  · ring
  · exact (a (e.trans b)).elim
  · ring
  · rw [sq_abs]
  · exact (e (g a b)).elim

private lemma ready (hG : SgPriceGeometry) (hCap : SgCapacityScreenProp)
    {P : Type} [MetricSpace P] {o : P} (rich : StarRich P) (fl : StarFlats P o) :
    SgReady (cut o) (fun x y => dist (fold x) (fold y)) (tipT o 1) (tipT o 2) (tipT o 0) := by
  have dir r : (tipT o r).snd.dir = r := Hub.dir_ray r zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, unit_tip o _, unit_tip o _, unit_tip o _, ?_⟩
  · change (tipT o 1).snd.dir ≠ 2
    rw [dir]; decide
  · change (tipT o 2).snd.dir ≠ 1
    rw [dir]; decide
  · change ¬ ((tipT o 0).snd.dir = 1 ∨ (tipT o 0).snd.dir = 2)
    rw [dir]; decide
  · rw [fold_tip, fold_tip, ite_eq_right (by decide), ite_eq_right (by decide), dist_self]
  · intro I _ _ f hf D hD
    have nonpos (i) : (fold (f i)).snd ≤ 0 := by
      have g := (by decide : ∀ r : Ray, ¬ (r = 1 ∨ r = 2) → r = 0) (f i).snd.dir (hf i)
      change alt _ ≤ _
      rw [alt, ite_eq_left g]
      exact neg_nonpos.mpr (f i).snd.radius_nonneg
    obtain ⟨p, pd, hit⟩ := down hG hCap rich fl (fold ∘ f) nonpos hD
    refine ⟨mpricePull p fold, fun x y => by simp [pd],
      fun N => (sgHit_pull (p := p.price) ..).mpr ?_⟩
    rw [fold_tip, ite_eq_right (by decide)]
    exact hit N

private lemma avoid {r s : Ray} (h : r ≠ s) (z : (0 : Ray) ≠ s) {t : ℝ} (ht : 0 ≤ t) :
    (Hub.line r s t).dir ≠ s := by
  rcases ht.eq_or_lt with e | g
  · rw [← e, Hub.line_zero]; exact z
  rw [Hub.line_nonneg _ _ ht, Hub.dir_ray _ g]; exact h

private lemma fill (hG : SgPriceGeometry) (hRig : SgGrowthRigidProp)
    {P : Type} [MetricSpace P] {o : P} (fl : StarFlats P o) (p : MPrice (Stage P))
    (iso : ∀ x y, SgTogether (cut o) x y → p.d x y = dist x y)
    (tips : p.d (tipT o 1) (tipT o 2) = 2)
    (x y : Stage P) (hx : x.snd.dir = 1) (hy : y.snd.dir = 2) :
    p.d x y = dist x y := by
  obtain ⟨V, _, _, j, dj, j0, ⟨a, ja⟩, b, jb⟩ := fl x.fst y.fst
  let L := Hub.line (1 : Ray) 2
  let f (z : Duo V ℝ) : Stage P := duo (j z.fst) (L z.snd)
  have fe u v : dist (f u) (f v) = dist u v := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    unfold f L
    rw [duo_sq, dj, (Hub.isometry_line (by decide : (1 : Ray) ≠ 2)).dist_eq, duo_dist u]
  have a1 (t : ℝ) (h : 0 ≤ t) : (L t).dir ≠ 2 := avoid (by decide) (by decide) h
  have a2 (t : ℝ) (h : t ≤ 0) : (L t).dir ≠ 1 := by
    rw [← neg_neg t, show L = Hub.line 1 2 from rfl, Hub.line_neg]
    exact avoid (by decide) (by decide) (neg_nonneg.mpr h)
  have fmk z t : f (duo z t) = duo (j z) (Hub.line 1 2 t) := rfl
  have fx : f (duo a x.snd.radius) = x := by
    rw [fmk, ja, Hub.line_nonneg _ _ x.snd.radius_nonneg, ← hx, Hub.ray_radius]; rfl
  have fy : f (duo b (-y.snd.radius)) = y := by
    rw [fmk, jb, Hub.line_neg, Hub.line_nonneg _ _ y.snd.radius_nonneg, ← hy, Hub.ray_radius]; rfl
  rw [← fx, ← fy, fe]
  refine hRig hG (k := fun z => z.snd) (a := duo 0 1) (b := duo 0 (-1))
    (by fun_prop) ?_ ?_ zero_lt_one (neg_lt_zero.mpr zero_lt_one)
    ?_ _ _ x.snd.radius_nonneg (neg_nonpos.mpr y.snd.radius_nonneg)
  · exact fun u v hu hv => (iso _ _ (.inl ⟨a1 _ hu, a1 _ hv⟩)).trans (fe u v)
  · exact fun u v hu hv => (iso _ _ (.inr ⟨a2 _ hu, a2 _ hv⟩)).trans (fe u v)
  · rw [fmk, fmk, Hub.line_neg, Hub.line_nonneg _ _ zero_le_one,
      Hub.line_nonneg _ _ zero_le_one, j0, duo_const_left]
    exact tips.trans (by norm_num [Real.dist_eq])

private lemma grow (hG : SgPriceGeometry) (hCap : SgCapacityScreenProp)
    (hRig : SgGrowthRigidProp) (hCl : SgCloneCompactProp)
    {P : Type} [MetricSpace P] {o : P} (rich : StarRich P) (fl : StarFlats P o) :
    ∃ p : MPrice (Stage P), ∀ x y, p.d x y = dist x y := by
  obtain ⟨p, his, tips⟩ := hCl (ready hG hCap rich fl)
  have iso x y h := (his x y h).trans (unfold_dist h)
  refine ⟨p, fun x y => ?_⟩
  have cases : ∀ a b : Ray,
      ((a ≠ 2 ∧ b ≠ 2) ∨ (a ≠ 1 ∧ b ≠ 1)) ∨ (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) := by decide
  rcases cases x.snd.dir y.snd.dir with h | h | h
  · exact iso x y h
  · exact fill hG hRig fl p iso tips x y h.1 h.2
  · rw [mprice_d_comm p, dist_comm]
    exact fill hG hRig fl p iso tips y x h.1 h.2

theorem prove_sgGrowStepStitch : SgGrowStepStitchProp := by
  intro hG hCap hRig hCl P _ o rich fl E _ _ _
  obtain ⟨p, hp⟩ := grow hG hCap hRig hCl (rich_ahead rich) (flats_mul fl (flats_inner (E := E)))
  let e (x : Duo (Duo P Tripod) E) := duo (duo x.fst.fst x.snd) x.fst.snd
  refine ⟨mpricePull p e, fun x y => ?_⟩
  rw [mpricePull_d, hp]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  unfold e
  rw [duo_sq, duo_sq, duo_dist x, duo_dist x.fst]
  ring

end Conjectures.Bsd.ShaStarGrowStepV1.GrowStepStitch
