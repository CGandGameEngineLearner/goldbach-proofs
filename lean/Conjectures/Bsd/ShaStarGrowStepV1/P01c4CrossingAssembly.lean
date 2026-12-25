import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_Transcendence_Tensor_WireGeometry_Comparison
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedSpectralBooks2
import Conjectures.Bsd.ShaStarGrowStepV1.P01c2MinorantInsert
import Conjectures.Bsd.ShaStarGrowStepV1.P01c3GridSpliceLandscape

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Part 1c-4 of `p617` / `L-bsd-sha-star-grow-step-v1`: verbatim `PriceGeometry/{Crossing,Assembly}`
reusing `ShaAvInitP269ErhDedekindZeta.SharedSpectralBooks2` and
`ClosureOaiPort04` (`WireGeometry.Family.cat`), closing
`Conjectures.Bsd.ShaStarGrowV1.SgPriceGeometryProp` (`L-bsd-sg-price-geometry-v1`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/PriceGeometry/{Crossing,Assembly}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.PriceGeoAssembly

open Filter Topology Real Set
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaStarGrowV1
open Conjectures.Bsd.ShaStarGrowStepV1.PriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.ModGeo
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore.QPrice
open Conjectures.Bsd.ShaStarGrowStepV1.Insert
open Conjectures.Bsd.ShaStarGrowStepV1.Geo
open Conjectures.Bsd.ShaStarGrowStepV1.Geo.Knot
open ErhDzBsd.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion
open scoped Classical

/-! ## 1. `PriceGeometry/Crossing.lean` -/

private lemma finite_cross {S K X Y R R' : Type} [Field K] {v : AbsoluteValue K ℝ}
    {na : Bool} {k : ℝ} (p : QPrice S v na k)
    [Fintype X] [Fintype Y] [Fintype R] [Fintype R']
    (f : Cut v X Y R) (g : Cut v X Y R')
    (he : f.eval + g.eval ∘ flipY = tmul (wire X K) (wire Y K))
    (x y z w a b c d : S) {N t u r s : ℝ} (hN : 0 < N)
    (ht : 0 < t) (hu : 0 < u) (hr : 0 < r) (hs : 0 < s)
    (hX : t = vol X / N) (hY : u = vol Y / N)
    (hR : r = vol R / N) (hR' : s = vol R' / N) :
    p.dist x y * t + p.dist z w * u ≤
      max (charge p.dist x y z w a b t u r)
          (charge p.dist x y w z c d t u s) + p.width {x, y, z, w} * log 2 / N := by
  subst t u r s
  have aux {A : Type} (h : 0 < vol A / N) : Nonempty A := by
    by_contra! he'
    simp [vol] at h
  have := aux ht
  have := aux hu
  have := aux hr
  have := aux hs
  have h := le_trans
    (p.val_add_le (s := {x, y, z, w}) (by simp) ?_ f.eval (g.eval ∘ flipY))
    (add_le_add_left (max_le_max (estimate p f x y z w a b) (estimate_flip p g x y z w c d)) _)
  rw [he, p.val_tmul, p.val_wire, p.val_wire, ← WithBot.coe_max] at h
  · rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at h
    simpa only [charge, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div,
      max_div_div_right hN.le] using div_le_div_of_nonneg_right h hN.le
  · refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    all_goals exact (Layout.supp_atom ..).trans (by simp)

private theorem crossing {S K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {na : Bool} {k : ℝ} (p : QPrice S v na k) (int : ∀ n : ℤ, v n ≤ 1)
    (x y z w : S) (t u δ : ℝ) (ht : 0 < t) (hu : 0 < u)
    (hl : -(t ^ 2 + u ^ 2) < δ) (hr : δ < t ^ 2 + u ^ 2)
    (a b c d : S) :
    t * p.dist x y + u * p.dist z w ≤
      max (charge p.dist x y z w a b t u √(t ^ 2 + u ^ 2 + δ))
          (charge p.dist x y w z c d t u √(t ^ 2 + u ^ 2 - δ)) := by
  obtain ⟨H, E, s, _, hx, hy, hp, hm⟩ := exists_scaled_dimensions t u δ ht hu hl hr
  have hN := tendsto_natCast_atTop_atTop (R := ℝ) |>.const_mul_atTop
    (log_pos (by norm_num : (1 : ℝ) < 2))
  rw [mul_comm t, mul_comm u, ← add_zero (max _ _)]
  unfold charge
  apply le_of_tendsto_of_tendsto ((hx.const_mul _).add (hy.const_mul _))
    (((((hx.mul_const _).add (hy.mul_const _)).add (hp.mul_const _)).max
      (((hx.mul_const _).add (hy.mul_const _)).add (hm.mul_const _))).add
        (tendsto_const_nhds.div_atTop (a := p.width {x, y, z, w} * log 2) hN))
  filter_upwards [hx.eventually_const_lt ht, hy.eventually_const_lt hu,
    hp.eventually_const_lt (sqrt_pos.mpr (by linarith only [hl])),
    hm.eventually_const_lt (sqrt_pos.mpr (by linarith only [hr])),
    hN.eventually (eventually_gt_atTop 0)] with n hx hy hp hm hn
  obtain ⟨B, hB⟩ := pairing_left_inverse (H n)
  have h := coefficientIdentity_of_truncated
    (truncatedIdentity_of_laurent laurentCrossingIdentity)
  obtain ⟨F, hF⟩ := exists_integral_factors h
    (fun i j hij => by simp [pairing, stateMinor, Ne.symm hij]) (H n) (E n) (s n) B hB
  refine finite_cross p
    (⟨fun i a k => F.plusLeft i a k, fun j b k => F.plusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩ : Cut v _ _ _)
    (⟨fun i a k => F.minusLeft i a k, fun j b k => F.minusRight j b k,
      fun _ _ _ => int _, fun _ _ _ => int _⟩ : Cut v _ _ _) ?_
    x y z w a b c d hn hx hy hp hm ?_ ?_ ?_ ?_
  · funext ⟨⟨i, j⟩, r, s⟩
    by_cases he : r = s <;> by_cases he' : i = j <;>
      simpa [wire, Cut.eval, flipY, Factors.entry, he, he'] using
        congrArg (Int.cast : ℤ → K) (hF i j r s)
  all_goals rw [logb, div_div, vol, Nat.card_eq_fintype_card]
  · rw [Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]
  · rw [card_channel, Fintype.card_coe]

/-! ## 2. `PriceGeometry/Assembly.lean` -/

private def raw (S : Type) : Set (Distance S) :=
  {d | ∃ (K : Type) (_ : Field K) (v : AbsoluteValue K ℝ) (W : Finset S → ℝ)
    (p : Price W v), p.d = d}

private lemma mem_raw {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) : p.d ∈ raw S := ⟨K, inferInstance, v, W, p, rfl⟩

private lemma eval_tendsto {S : Type} {ι : Type*} {l : Filter ι} {d : Distance S}
    {g : ι → Distance S} (hg : Tendsto g l (𝓝 d)) (x y : S) :
    Tendsto (fun i => g i x y) l (𝓝 (d x y)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg x) y

private lemma tendsto_d {S : Type} (d : Distance S) (x y : S) :
    Tendsto (fun e => e x y) (𝓝[raw S] d) (𝓝 (d x y)) :=
  eval_tendsto (tendsto_id'.mpr nhdsWithin_le_nhds) _ _

private lemma raw_pseudo {S : Type} {d : Distance S} (he : d ∈ raw S) : IsPseudo d := by
  obtain ⟨_, _, _, _, p, rfl⟩ := he
  exact price_isPseudo p

private lemma pseudo {S : Type} {d : Distance S} (hd : d ∈ closure (raw S)) : IsPseudo d := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  have ev : ∀ᶠ e in 𝓝[raw S] d, IsPseudo e :=
    mem_of_superset self_mem_nhdsWithin fun _ => raw_pseudo
  exact ⟨fun x => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x x)
    tendsto_const_nhds (ev.mono (fun _ h => h.self x)),
    fun x y => tendsto_nhds_unique_of_eventuallyEq (tendsto_d d x y)
      (tendsto_d d y x) (ev.mono (fun _ h => h.comm x y)),
    fun x y z => le_of_tendsto_of_tendsto (tendsto_d d x z)
      ((tendsto_d d x y).add (tendsto_d d y z)) (ev.mono (fun _ h => h.triangle ..))⟩

private def kd {S : Type} (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) : ℝ :=
  d (site false (z false)) (site true (z true)) * log 2

private lemma kd_tendsto {S : Type} (site : Bool → Knot → S) (d : Distance S) (z : Grid Bool) :
    Tendsto (fun e => kd site e z) (𝓝[raw S] d) (𝓝 (kd site d z)) :=
  (tendsto_d d _ _).mul_const _

private lemma knot_convex {S : Type} {d : Distance S} (hd : d ∈ closure (raw S))
    (site : Bool → Knot → S) (length : Bool → ℝ) (hl : ∀ j, 0 ≤ length j)
    {t : ℝ} (ht : t ∈ Ioo 0 1)
    (hs : ∀ j i k, d (site j i) (site j k) = |coord t i - coord t k| * length j) :
    kd site d (fun _ => M) ≤
    (1 - t) * kd site d (fun _ => L) + t * kd site d (fun _ => R) := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hd
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let f (z) := kd site d z + ε / 2
  let b := (1 - t) * kd site d (fun _ => L) + t * kd site d (fun _ => R) + ε
  have hf : (1 - t) * f (fun _ => L) + t * f (fun _ => R) < b := by
    dsimp only [f, b]; linarith only [hε]
  let N := Layout.wire false true (Fin 2)
  let a := site false L
  obtain ⟨c, hc⟩ := (finite_range (fun jk : Bool × Knot =>
    max (vol (N.Leg jk.1)) (d a (site jk.1 jk.2)))).bddAbove
  obtain ⟨C, h0, hC⟩ := (exists_gt (max 0 c)).imp (fun _ h => max_lt_iff.mp h)
  have hb (j k) : vol (N.Leg j) < C ∧ d a (site j k) < C :=
    max_lt_iff.mp (lt_of_le_of_lt (hc ⟨(j, k), rfl⟩) hC)
  obtain ⟨η, hη, h⟩ := landscape ht hl hf h0.le
  have h₁ : ∀ᶠ e in 𝓝[raw S] d, ∀ j k, e a (site j k) ≤ C :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      (tendsto_d d ..).eventually (ge_mem_nhds (hb j k).2)
  have h₂ : ∀ᶠ e in 𝓝[raw S] d, ∀ z, kd site e z ≤ f z :=
    eventually_all.mpr fun z => (kd_tendsto site d z).eventually
      (ge_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  have h₃ : ∀ᶠ e in 𝓝[raw S] d, ∀ j, Near e (site j) t (length j) 0 η := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => eventually_all.mpr fun k => ?_
    refine (((tendsto_d d (site j i) (site j k)).sub_const _).abs.mul_const _).eventually
      (ge_mem_nhds ?_)
    simpa [hs]
  apply le_of_tendsto (kd_tendsto site d _)
  filter_upwards [self_mem_nhdsWithin, h₁, h₂, h₃] with e he he₁ he₂ he₃
  obtain ⟨K, _, v, W, P, rfl⟩ := he
  let p := ofUnitPrice P
  have eq (z) : p.val (N.map (place site z)) (wire _ K) = ↑(kd site P.d z) := by
    simp only [N, Layout.wire, Layout.map_prod, Layout.map_atom]
    rw [p.val_wire]
    simp [place, p, ofUnitPrice_dist, kd]
  have fin := h p site a
    (by rw [ofUnitPrice_dist]; exact he₁ false L) (by rwa [ofUnitPrice_dist]) 0 (by rwa [ofUnitPrice_dist])
    0 (Drift.zero _ _) N (wire _ K)
    (fun j => by simpa using (hb j L).1.le)
    (fun z => by simpa only [eq, WithBot.coe_le_coe, Pi.zero_apply, zero_add] using he₂ z)
  simpa only [eq, WithBot.coe_le_coe, Pi.zero_apply, zero_add] using fin

private lemma convex {S : Type} {d : Distance S} (hd : d ∈ closure (raw S))
    (x y z X Y Z : S) (t : ℝ) (ht : t ∈ Icc 0 1)
    (hx : Between d x y z t) (hX : Between d X Y Z t) :
    d z Z ≤ (1 - t) * d x X + t * d y Y := by
  have hp := pseudo hd
  rcases ht.1.eq_or_lt with rfl | ht₀
  · linarith only [hp.triangle z x Z, hp.triangle x X Z, hx.1, hX.1, hp.comm z x]
  rcases ht.2.eq_or_lt with rfl | ht₁
  · linarith only [hp.triangle z y Z, hp.triangle y Y Z, hx.2, hX.2, hp.comm Y Z]
  let site : Bool → Knot → S
    | false, L => x | false, R => y | false, M => z
    | true, L => X | true, R => Y | true, M => Z
  have hs (j) : Between d (site j L) (site j R) (site j M) t := by
    cases j
    · exact hx
    · exact hX
  let len (j) := d (site j L) (site j R)
  have hl (j) : 0 ≤ len j := by
    let := hp.space
    exact dist_nonneg (x := site j L)
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1 : ℝ) < 2))
  rw [add_mul, mul_assoc, mul_assoc t]
  refine knot_convex hd site len hl ⟨ht₀, ht₁⟩ ?_
  intro j i k
  unfold len
  cases i <;> cases k
  all_goals simp only [coord, sub_zero, zero_sub, sub_self, abs_neg, abs_one, abs_zero,
    zero_mul, one_mul, hp.self, abs_of_pos ht₀, abs_of_pos (sub_pos.mpr ht₁)]
  · exact (hs j).1
  · exact hp.comm ..
  · rw [hp.comm, (hs j).2]
  · rw [hp.comm, (hs j).1]
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁), (hs j).2]

private lemma ultra_intCast_le_one {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hu : IsNonarchimedean v) (n : ℤ) : v (n : K) ≤ 1 := by
  have nat_le (m : ℕ) : v (m : K) ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (hu (m : K) 1).trans (max_le ih (by simp))
  cases n with
  | ofNat m => simpa [Int.cast_ofNat] using nat_le m
  | negSucc m =>
    rw [Int.cast_negSucc, v.map_neg]
    exact nat_le (m + 1)

private lemma laws {S : Type} {d : Distance S} (hd : d ∈ closure (raw S)) : WireLaws d where
  toIsPseudo := pseudo hd
  convex := convex hd
  crossing x y z w t u δ ht hu hl hr a b a' b' := by
    have := mem_closure_iff_nhdsWithin_neBot.mp hd
    have conv (z w a b : S) (r : ℝ) :
        Tendsto (fun e => charge e x y z w a b t u r) (𝓝[raw S] d)
          (𝓝 (charge d x y z w a b t u r)) :=
      ((((tendsto_d d ..).add (tendsto_d d ..)).const_mul _).add
        (((tendsto_d d ..).add (tendsto_d d ..)).const_mul _)).add
          ((tendsto_d d ..).const_mul _)
    apply le_of_tendsto_of_tendsto
      (((tendsto_d d ..).const_mul _).add ((tendsto_d d ..).const_mul _))
      ((conv ..).max (conv ..))
    filter_upwards [self_mem_nhdsWithin] with e he
    obtain ⟨_, _, _, _, p, rfl⟩ := he
    rw [← ofUnitPrice_dist p]
    exact crossing _ (ultra_intCast_le_one p.ultra)
      x y z w t u δ ht hu hl hr a b a' b'

private lemma insert_raw {S : Type} {d : Distance S} (hd : d ∈ raw S)
    (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ raw (Option S), e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨_, _, _, _, p, rfl⟩ := hd
  obtain ⟨_, q, hq, be⟩ :=
    insert_many p (fun _ : Unit => a) (fun _ => b) (fun _ => t) (fun _ => ht)
  refine ⟨_, mem_raw (pricePull q (fun x => x.elim (.inr ()) Sum.inl)), ?_, ?_⟩
  · funext x y
    unfold Distance.pull
    rw [pricePull_d]
    have hd_eq := hq (Layout.wire x y (Fin 2)) (wire (Fin 2) _)
    rw [show (Layout.wire x y (Fin 2)).map Sum.inl = Layout.wire (.inl x) (.inl y) (Fin 2) by
      simp [Layout.wire, Layout.map_prod, Layout.map_atom]] at hd_eq
    rw [val_wire q, val_wire p, WithBot.coe_eq_coe] at hd_eq
    exact mul_right_cancel₀ (Real.log_pos (by simp)).ne' hd_eq
  · simp only [Between, pricePull_d]
    exact be ()

private lemma insert_cl {S : Type} {d : Distance S} (hd : d ∈ closure (raw S))
    (a b : S) (t : ℝ) (ht : t ∈ Icc 0 1) :
    ∃ e ∈ closure (raw (Option S)),
      e.pull some = d ∧ Between e (some a) (some b) none t := by
  obtain ⟨u, hu, hd⟩ := mem_closure_iff_ultrafilter.mp hd
  have h : ∀ᶠ e in (u : Filter (Distance S)),
      ∃ g ∈ raw (Option S), g.pull some = e ∧ Between g (some a) (some b) none t :=
    mem_of_superset hu fun _ he => insert_raw he a b t ht
  obtain ⟨g, hg⟩ := h.choice
  have hd' (x y) : Tendsto (fun e => g e (some x) (some y)) u.toFilter (𝓝 (d x y)) :=
    (eval_tendsto (tendsto_id'.mpr hd) x y).congr'
      (hg.mono fun _ h => congrFun (congrFun h.2.1.symm x) y)
  have ha (x : Option S) :
      ∃ r, Tendsto (fun e => g e (some a) x) u.toFilter (𝓝 r) := by
    cases x with
    | some x => exact ⟨_, hd' a x⟩
    | none =>
      exact ⟨_, ((hd' a b).const_mul t).congr' (hg.mono fun _ h => h.2.2.1.symm)⟩
  have lim (x y) : ∃ r, Tendsto (fun e => g e x y) u.toFilter (𝓝 r) := by
    obtain ⟨rx, hx⟩ := ha x
    obtain ⟨ry, hy⟩ := ha y
    obtain ⟨C, hC⟩ := exists_gt (rx + ry)
    let f (e) := g e x y
    have hb : ∀ᶠ e in u.toFilter, f e ∈ Icc 0 C := by
      filter_upwards [hg, (hx.add hy).eventually (ge_mem_nhds hC)] with e he hb
      have hp := raw_pseudo he.1
      let := hp.space
      exact ⟨dist_nonneg (x := x) (y := y), (hp.triangle x (some a) y).trans (by rwa [hp.comm x])⟩
    obtain ⟨r, _, hr⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map f)
      (le_principal_iff.mpr (show Icc 0 C ∈ u.map f from hb))
    exact ⟨r, hr⟩
  choose D hD using lim
  have hlim := tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (hD x)
  exact ⟨D, isClosed_closure.mem_of_tendsto hlim (hg.mono fun _ h => subset_closure h.1),
    funext fun x => funext fun y => tendsto_nhds_unique (hD _ _) (hd' x y),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.1),
    tendsto_nhds_unique_of_eventuallyEq (hD _ _) ((hD _ _).const_mul _)
      (hg.mono fun _ h => h.2.2.2)⟩

private def portFamily : OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Family where
  good d := d ∈ closure (raw _)
  closed _ := isClosed_closure
  pull {I J} _ _ _ _ _ hd f := by
    refine MapsTo.closure (s := raw J) (t := raw I) (f := fun e => e.pull f) ?_ ?_ hd
    · rintro _ ⟨K, _, v, W, p, rfl⟩
      exact ⟨K, inferInstance, v, _, pricePull p f, funext fun _ => funext fun _ => pricePull_d ..⟩
    · exact continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply (f j)).comp (continuous_apply (f i))
  smul {I} _ _ _ hd s hs := by
    refine MapsTo.closure (s := raw I) (t := raw I) (f := (s • ·)) ?_ ?_ hd
    · rintro _ ⟨K, _, v, W, p, rfl⟩
      obtain ⟨v', h⟩ := exists_powAV p hs
      exact ⟨K, inferInstance, v', _, scalePow p hs h, rfl⟩
    · fun_prop
  insert hd a b t ht := insert_cl hd a b t ht
  laws hd := by
    have hL := laws hd
    exact {
      self := hL.self
      comm := hL.comm
      triangle := hL.triangle
      convex := hL.convex
      crossing := hL.crossing
    }

theorem prove_sgPriceGeometry : SgPriceGeometryProp where
  laws p := laws (subset_closure (mem_raw p))
  cat {S} _ _ _ _ p t ht a b m h z := by
    let f : Fin 4 → S := ![a, b, m, z]
    have hd : portFamily.good ((pricePull p f).d) := subset_closure (mem_raw (pricePull p f))
    have he : OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Between ((pricePull p f).d) 0 1 2 t := by
      simp only [OAI.NumberTheory.Transcendence.Tensor.WireGeometry.Between, pricePull_d]
      exact h
    have hc := portFamily.cat hd ht he 3
    simp only [pricePull_d] at hc
    exact hc
  insert_many p := insert_many p

end Conjectures.Bsd.ShaStarGrowStepV1.PriceGeoAssembly
