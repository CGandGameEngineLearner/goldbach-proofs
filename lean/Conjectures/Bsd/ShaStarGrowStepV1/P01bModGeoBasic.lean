import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaStarGrowStepV1.P01aPriceCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pillar 1b of `L-bsd-sha-star-grow-step-v1`: verbatim port of
`RankCircuits/PriceGeometry/{Basic,Compact}.lean` and
`RankCircuits/ModGeo/Basic.lean` directly onto
`Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.{ExtendedRiemannHypothesis, RankCircuits.Modular}`.

Zero shadow definitions, zero custom options, zero placeholders, zero custom tactics.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.ModGeo

open Filter Topology
open scoped Classical
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.ShaStarGrowStepV1.PriceCore

variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}

/-! ## 1. `Price` distance, pullback, scaling (`PriceGeometry/Basic.lean`) -/

lemma price_d_nonneg (p : Price W v) (a b : S) : 0 ≤ p.d a b :=
  p.width_nonneg _ (by simp)

@[simp] lemma price_d_self (p : Price W v) (a : S) : p.d a a = 0 := by
  simp [Price.d, p.width_singleton]

lemma price_d_comm (p : Price W v) (a b : S) : p.d a b = p.d b a := by
  unfold Price.d
  rw [Finset.pair_comm]

lemma price_real_pair (p : Price W v) (a b : S) (A : Type) [Finite A] [Nonempty A] :
    p.real ((Layout.atom a A).prod (Layout.atom b A)) (wire A K) =
      p.d a b * Real.log (Nat.card A) :=
  congrArg (WithBot.unbotD 0) (val_wire p a b A)

lemma price_d_triangle (p : Price W v) (a b c : S) :
    p.d a c ≤ p.d a b + p.d b c := by
  have h := le_of_abs_le (move_leg_left p (Layout.atom c (Fin 2)) (wire (Fin 2) K) a b)
  rw [price_real_pair, price_real_pair, ← sub_mul] at h
  exact sub_le_iff_le_add.mp <|
    le_of_mul_le_mul_right h (Real.log_pos (by simp))

lemma price_isPseudo (p : Price W v) : IsPseudo p.d :=
  ⟨price_d_self p, price_d_comm p, price_d_triangle p⟩

def pricePull (p : Price W v) (f : T → S) : Price (fun s => W (s.image f)) v where
  val L t := p.val (L.map f) t
  ultra := p.ultra
  val_eq_bot := p.val_eq_bot
  val_tmul L M t u := by rw [Layout.map_prod, p.val_tmul]
  val_smul L c t := p.val_smul _ c t
  mono_kernel hf := p.mono_kernel (by rw [← Layout.map_prod]; exact hf.map f)
  width_nonneg _ hs := p.width_nonneg _ (hs.image f)
  width_singleton a := by simp [p.width_singleton]
  direct := by
    intro _ _ _ _ s L t hs hL ht
    refine p.direct (hs.image f) ?_ ?_
    · rw [Layout.supp_map, Finset.coe_image]
      exact Set.image_mono hL
    intro b hb i j x y h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ht a ha i j x y (h a rfl)

@[simp] lemma pricePull_val (p : Price W v) (f : T → S) [Finite X]
    (L : Layout T X) (t : X → K) :
    (pricePull p f).val L t = p.val (L.map f) t := rfl

@[simp] lemma pricePull_d (p : Price W v) (f : T → S) (a b : T) :
    (pricePull p f).d a b = p.d (f a) (f b) := by
  simp [Price.d]

def priceScale_triv (p : Price W (trivAV K)) {r : ℝ} (hr : 0 < r) :
    Price (r • W) (trivAV K) where
  val L t := scaleBot r (p.val L t)
  ultra := p.ultra
  val_eq_bot := scaleBot_eq_bot.trans p.val_eq_bot
  val_tmul _ _ _ _ := by rw [p.val_tmul, scaleBot_add]
  val_smul L c t := by
    rw [p.val_smul, scaleBot_add]
    congr 1
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simp [logBot, trivAV_eq_one hc, scaleBot]
  mono_kernel hf hi h := scaleBot_mono hr.le (p.mono_kernel hf hi h)
  width_nonneg _ hs := mul_nonneg hr.le (p.width_nonneg _ hs)
  width_singleton a := by simp [p.width_singleton]
  direct hs hL ht := by rw [p.direct hs hL ht, scale_soft hr]; rfl

/-! ## 2. `Price.compact` (`PriceGeometry/Compact.lean`) -/

variable {I : Type*}

lemma width_move (p : Price W v) [Fintype T] [Nonempty T]
    (f g : T → S) {D : ℝ} (h : ∀ i, p.d (f i) (g i) ≤ D) :
    |W (Finset.univ.image f) - W (Finset.univ.image g)| ≤ Fintype.card T * D := by
  let L := Layout.shared (@id T) (Fin 2)
  let t := shared T (Fin 2) K
  have eqn (hmap : T → S) :
      p.real (L.map hmap) t = W (Finset.univ.image hmap) * Real.log 2 := by
    have hh := val_shared (pricePull p hmap) (@id T) (Fin 2)
    simpa [FlexPrice.real, pricePull_val, L, t] using congrArg (WithBot.unbotD 0) hh
  have hh := move_le p L t f g (fun i _ => h i)
  rw [eqn, eqn, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hh
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, Nat.card_eq_fintype_card,
    ← mul_assoc, mul_comm D] at hh
  exact le_of_mul_le_mul_right (by simpa using hh) (Real.log_pos (by norm_num : (1 : ℝ) < 2))

lemma width_le (p : Price W v) (a : S) {s : Finset S} (hs : s.Nonempty)
    {D : ℝ} (h : ∀ i ∈ s, p.d i a ≤ D) :
    W s ≤ s.card * D := by
  have := hs.to_subtype
  have hh := le_of_abs_le (width_move p ((↑) : s → S) (fun _ => a) (fun i => h i i.2))
  rw [show Finset.univ.image ((↑) : s → S) = s by ext; simp] at hh
  rw [show Finset.univ.image (fun _ : s => a) = {a} by ext; simp [eq_comm]] at hh
  simpa [p.width_singleton] using hh

lemma eventually_width_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    {s : Finset S} (hs : s.Nonempty) :
    ∃ C, ∀ᶠ i in l, Ws i s ≤ C := by
  let a := hs.choose
  choose C hC using fun x => hb x a
  refine ⟨s.card * s.sup' hs C, ?_⟩
  filter_upwards [eventually_all.mpr (fun x : s => hC x)] with i hi
  exact width_le (ps i) a hs (fun x hx => (hi ⟨x, hx⟩).trans (Finset.le_sup' _ hx))

lemma eventually_val_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, (ps i).d a b ≤ C)
    [Finite X] (L : Layout S X) (t : X → K) :
    ∃ C, ∀ᶠ i in l, (ps i).val L t ≤ C := by
  cases isEmpty_or_nonempty X
  · have : t = 0 := funext isEmptyElim
    exact ⟨⊥, Eventually.of_forall fun i => by simp [this, fp_val_zero]⟩
  cases isEmpty_or_nonempty S
  · let x := Classical.arbitrary X
    have : t = (fun _ => t x) := funext fun _ => congrArg t (L.separate isEmptyElim)
    rw [this]
    exact ⟨_, Eventually.of_forall fun i => (fp_val_const (ps i).toFlexPrice L _).le⟩
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨b, hb'⟩ := (Set.finite_range (fun x => logBot (v (t x)))).bddAbove
  obtain ⟨C, hC⟩ := eventually_width_le l ps hb hs
  refine ⟨b + ↑(C * Real.log (Nat.card X)), ?_⟩
  filter_upwards [hC] with i hi
  exact (val_le_of_entry_le (ps i) hs (by simp [s]) (fun x => hb' ⟨x, rfl⟩)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
      (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))

private lemma hasLim {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {s : Set Y} (hs : IsCompact s) {u : Ultrafilter I} {f : I → Y}
    (h : ∀ᶠ i in u, f i ∈ s) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨a, _, ha⟩ := hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem price_compact {Ws : I → Finset S → ℝ} (u : Ultrafilter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
        Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t))) ∧
      (∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b))) ∧
      (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by
  let w s := limUnder u (fun i => Ws i s)
  have hw (s : Finset S) (hs : s.Nonempty) :
      Tendsto (fun i => Ws i s) u (𝓝 (w s)) := by
    obtain ⟨_, hh⟩ := eventually_width_le u ps hb hs
    exact hasLim isCompact_Icc (hh.mono fun i hi => ⟨(ps i).width_nonneg _ hs, hi⟩)
  have hn (s : Finset S) (hs : s.Nonempty) : 0 ≤ w s :=
    ge_of_tendsto (hw s hs) (.of_forall fun i => (ps i).width_nonneg _ hs)
  let f {X : Type} [Finite X] (L : Layout S X) (t : X → K) :=
    limUnder u (fun i => (ps i).val L t)
  have hf {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
      Tendsto (fun i => (ps i).val L t) u (𝓝 (f L t)) := by
    obtain ⟨_, hh⟩ := eventually_val_le u ps hb L t
    exact hasLim isCompact_Icc (hh.mono fun _ hi => ⟨bot_le, hi⟩)
  refine ⟨w, {
    toFlexPrice := flexPriceLim (fun i => (ps i).toFlexPrice) f hf
    width_nonneg := hn
    width_singleton := fun a => tendsto_nhds_unique_of_eventuallyEq (hw _ (by simp))
      tendsto_const_nhds (.of_forall fun i => (ps i).width_singleton a)
    direct := ?_
  }, hf, fun a b => hw _ (by simp), hw⟩
  intro X J _ _ s L t hs hL ht
  exact tendsto_nhds_unique_of_eventuallyEq (hf L _)
    (tendsto_soft (hn s hs) (hw s hs)
      (.of_forall fun i => (ps i).width_nonneg s hs) (fun j => hf L (t j)))
    (.of_forall fun i => (ps i).direct hs hL ht)

/-! ## 3. `MPrice` operations & compactness (`ModGeo/Basic.lean`) -/

lemma preserves_pull {w : Finset S → ℝ} {p : Price w (trivAV ℚ)}
    (h : Preserves p) (f : T → S) : Preserves (pricePull p f) := by
  intro J _ g X Y _ _ L t M u hc
  change p.val ((L.map g).map f) t ≤ p.val ((M.map g).map f) u
  rw [← Layout.map_comp, ← Layout.map_comp]
  exact h (f ∘ g) hc

def mpricePull (p : MPrice S) (f : T → S) : MPrice T :=
  ⟨_, pricePull p.price f, preserves_pull p.preserves f⟩

@[simp] lemma mpricePull_d (p : MPrice S) (f : T → S) (a b : T) :
    (mpricePull p f).d a b = p.d (f a) (f b) := by
  simp [mpricePull, MPrice.d, Price.d]

lemma mprice_d_nonneg (p : MPrice S) (a b : S) : 0 ≤ p.d a b :=
  price_d_nonneg p.price a b

@[simp] lemma mprice_d_self (p : MPrice S) (a : S) : p.d a a = 0 :=
  price_d_self p.price a

lemma mprice_d_comm (p : MPrice S) (a b : S) : p.d a b = p.d b a :=
  price_d_comm p.price a b

lemma mprice_d_triangle (p : MPrice S) (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  price_d_triangle p.price a b c

lemma mprice_isPseudo (p : MPrice S) : IsPseudo p.d :=
  price_isPseudo p.price

structure MPriceConverges (l : Filter I) (ps : I → MPrice S) (p : MPrice S) : Prop where
  val {X : Type} [Finite X] (L : Layout S X) (t : X → ℚ) :
    Tendsto (fun i => (ps i).price.val L t) l (𝓝 (p.price.val L t))
  d (a b : S) : Tendsto (fun i => (ps i).d a b) l (𝓝 (p.d a b))
  width (s : Finset S) : s.Nonempty → Tendsto (fun i => (ps i).W s) l (𝓝 (p.W s))

theorem mprice_compact (u : Ultrafilter I) (ps : I → MPrice S)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ p, MPriceConverges u ps p := by
  obtain ⟨W, p, hv, hd, hw⟩ := price_compact u (fun i => (ps i).price) hb
  refine ⟨⟨W, p, ?_⟩, hv, hd, hw⟩
  intro J _ g X Y _ _ L t M v h
  exact le_of_tendsto_of_tendsto' (hv _ _) (hv _ _) (fun i => (ps i).preserves g h)

end Conjectures.Bsd.ShaStarGrowStepV1.ModGeo
