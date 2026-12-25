import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Envelope_Extract
import Conjectures.Bsd.ClosureOaiPort04.OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Envelope_Hull
import Conjectures.Bsd.ShaStarGrowStepV1.P01bModGeoBasic
import Conjectures.Bsd.ShaStarGrowStepV1.P01c1bQPriceOps

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Part 1c-2 of `p617` / `L-bsd-sha-star-grow-step-v1`: verbatim `ERH/Price/Envelope/Minorant`
and `PriceGeometry/Insert` reusing `ClosureOaiPort02` (`OrbitCone.extract`) and
`ClosureOaiPort04` (`Envelope.hull`).

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Envelope/Minorant.lean
- OAI/NumberTheory/RankCircuits/PriceGeometry/Insert.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.Insert

open Filter Topology
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor.WireGeometry
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
open Conjectures.Bsd.ShaStarGrowStepV1.PriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.ModGeo
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore
open Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore.QPrice
open scoped Classical

/-! ## 1. `ERH/Price/Envelope/Minorant.lean` -/

private lemma logBot_mul (a b : ℝ) : logBot (a * b) = logBot a + logBot b := by
  by_cases ha : a = 0
  · subst ha; simp [logBot]
  by_cases hb : b = 0
  · subst hb; simp [logBot]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [logBot, ha, hb, hab, ↓reduceIte, ← WithBot.coe_add]
  exact congrArg _ (Real.log_mul ha hb)

private lemma logBot_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    logBot a ≤ logBot b := by
  by_cases h0 : a = 0
  · subst h0; simp [logBot]
  · have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h0)
    have hb : b ≠ 0 := (lt_of_lt_of_le hp hab).ne'
    simp only [logBot, h0, hb, ↓reduceIte, WithBot.coe_le_coe]
    exact Real.log_le_log hp hab

private lemma logBot_expBot (x : WithBot ℝ) : logBot (expBot x) = x := by
  cases x with
  | bot => simp [logBot, expBot]
  | coe r => simp [logBot, expBot, (Real.exp_pos r).ne', Real.log_exp]

private lemma tmul_ne_zero {K X Y : Type} [Field K] {T : X → K} {U : Y → K}
    (hT : T ≠ 0) (hU : U ≠ 0) : tmul T U ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hT
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hU
  intro h
  exact mul_ne_zero hx hy (congrFun h (x, y))

private lemma fp_val_tpi {K S I : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q : FlexPrice S v) [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T : ∀ i, A i → K) :
    q.val (Layout.pi L) (tpi T) = ∑ i, q.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact fp_val_one q _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← fp_val_tpi q (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← q.val_tmul]
  refine fp_val_equiv q (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

private lemma fp_val_tpow {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) (n : ℕ) :
    q.val (L.pow n) (tpow T n) = n • q.val L T := by
  simp [Layout.pow, tpow, fp_val_tpi]

private def expW (w : ℝ) (x : WithBot ℝ) : ℝ := expBot (scaleBot w⁻¹ x)

private lemma expW_add (w : ℝ) (x y : WithBot ℝ) :
    expW w (x + y) = expW w x * expW w y := by
  simp only [expW, scaleBot_add, expBot_add]

private lemma expW_zero (w : ℝ) : expW w 0 = 1 := by
  simp [expW, scaleBot]

private lemma expW_bot (w : ℝ) : expW w ⊥ = 0 := by
  simp [expW]

private lemma expW_nsmul (w : ℝ) (n : ℕ) (x : WithBot ℝ) : expW w (n • x) = expW w x ^ n := by
  induction n with
  | zero => rw [zero_smul, expW_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, expW_add, ih, pow_succ]

private lemma expW_soft {w : ℝ} (hw : 0 < w) {I : Type} [Fintype I] (f : I → WithBot ℝ) :
    expW w (soft w f) = ∑ i, expW w (f i) :=
  expBot_soft hw.ne' _

private lemma expW_nonneg (w : ℝ) (x : WithBot ℝ) : 0 ≤ expW w x :=
  expBot_nonneg _

private lemma expW_strictMono {w : ℝ} (hw : 0 < w) : StrictMono (expW w) :=
  expBot_strictMono.comp (scaleBot_strictMono (inv_pos.mpr hw))

private abbrev chip {K S X : Type} [Field K] [Finite X] (L : Layout S X) (T : X → K) : Obj K S :=
  (Raw.of L T).obj

private lemma mul_chip {K S X Y : Type} [Field K] [Finite X] [Finite Y]
    (L : Layout S X) (M : Layout S Y) (T : X → K) (U : Y → K) :
    chip L T * chip M U = chip (L.prod M) (tmul T U) := rfl

private lemma obj_zero_iff {K S X : Type} [Field K] [Finite X] (L : Layout S X) (T : X → K) :
    chip L T = 0 ↔ T = 0 := by
  change (Raw.of L T).obj = (Raw.of (.subsingle S Unit) (0 : Unit → K)).obj ↔ T = 0
  rw [Raw.obj_eq]
  constructor
  · rintro (⟨e, _, hv⟩ | ⟨hT, _⟩)
    · funext x
      exact (hv x).trans rfl
    · exact hT
  · intro hT
    exact .inr ⟨hT, rfl⟩

private lemma chip_zero {K S X : Type} [Field K] [Finite X] (L : Layout S X) :
    chip L (0 : X → K) = 0 :=
  (obj_zero_iff L 0).mpr rfl

private lemma fp_val_pull_le {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} (T : X → K) {f : Y → X} (hf : M.Local L f) :
    p.val M (T ∘ f) ≤ p.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact p.mono_kernel (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))
    (fun i => by by_cases h : i.1 = f i.2 <;> simp [h])
    (fun y => by simp)

private lemma fp_entry_le_val_local {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ p.val L T :=
  fp_entry_le_val p L T x

private lemma fp_val_one_local {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) [Finite X] (L : Layout S X) [Nonempty X] :
    p.val L (fun _ => 1) = 0 :=
  fp_val_one p L

private lemma ultra_finset_max {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hu : IsNonarchimedean v) {I : Type} (f : I → K) {s : Finset I} (hs : s.Nonempty) :
    ∃ i ∈ s, v (∑ j ∈ s, f j) ≤ v (f i) := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, by simp, by simp⟩
    obtain ⟨i, hi, hle⟩ := ih hne
    rw [Finset.sum_insert ha]
    rcases le_max_iff.mp (hu (f a) (∑ j ∈ s, f j)) with h | h
    · exact ⟨a, Finset.mem_insert_self .., h⟩
    · exact ⟨i, Finset.mem_insert_of_mem hi, h.trans hle⟩

private def rate {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) (w : ℝ) [Finite X] (L : Layout S X) : (X → K) → ℝ :=
  hull (fun T => expW w (p.val L T))

private lemma rate_nonneg {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) (w : ℝ) [Finite X] (L : Layout S X) (T : X → K) :
    0 ≤ rate p w L T :=
  hull_nonneg (fun _ => expW_nonneg ..) _

private lemma rate_zero {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) (w : ℝ) [Finite X] (L : Layout S X) :
    rate p w L 0 = 0 :=
  hull_zero (fun _ => expW_nonneg ..)

private lemma rate_map {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y}
    (e : (X → K) →+ (Y → K)) (h : ∀ T, p.val M (e T) ≤ p.val L T) (T : X → K) :
    rate p w M (e T) ≤ rate p w L T :=
  hull_map_le (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e
    (fun _ => (expW_strictMono hw).monotone (h _)) T

private lemma rate_map_mul {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y}
    (e : (X → K) →+ (Y → K)) {a : WithBot ℝ}
    (h : ∀ T, p.val M (e T) ≤ a + p.val L T) (T : X → K) :
    rate p w M (e T) ≤ expW w a * rate p w L T :=
  hull_map_le_mul (fun _ => expW_nonneg ..) (fun _ => expW_nonneg ..) e (expW_nonneg ..)
    (fun _ => ((expW_strictMono hw).monotone (h _)).trans_eq (expW_add ..)) T

private lemma rate_pull {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} {f : Y → X} (hf : M.Local L f) (T : X → K) :
    rate p w M (T ∘ f) ≤ rate p w L T :=
  rate_map p hw ⟨⟨fun T => T ∘ f, rfl⟩, fun _ _ => rfl⟩
    (fun T => fp_val_pull_le p T hf) T

private lemma rate_tmul {K S X Y : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] [Finite Y]
    (L : Layout S X) (M : Layout S Y) (T : X → K) (U : Y → K) :
    rate p w (L.prod M) (tmul T U) ≤ expW w (p.val L T) * rate p w M U :=
  rate_map_mul p hw
    ⟨⟨tmul T, funext fun _ => mul_zero _⟩, fun _ _ => funext fun _ => mul_add ..⟩
    (fun U => (p.val_tmul L M T U).le) U

private lemma rate_smul {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X]
    (L : Layout S X) (c : K) (T : X → K) :
    rate p w L (c • T) = expW w (logBot (v c)) * rate p w L T := by
  have h (d : K) (U : X → K) :
      rate p w L (d • U) ≤ expW w (logBot (v d)) * rate p w L U :=
    rate_map_mul p hw ⟨⟨(d • ·), smul_zero _⟩, smul_add _⟩
      (fun U => (p.val_smul L d U).le) U
  by_cases hc : c = 0
  · simp [hc, rate_zero, expW_bot]
  apply le_antisymm (h ..)
  have hh := mul_le_mul_of_nonneg_left (h c⁻¹ (c • T)) (expW_nonneg w (logBot (v c)))
  rwa [inv_smul_smul₀ hc, ← mul_assoc, ← expW_add, ← logBot_mul, ← map_mul,
    mul_inv_cancel₀ hc, map_one, logBot_one, expW_zero, one_mul] at hh

private lemma rate_le_rel {K S : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) {r s : Raw K S} (h : r.Rel s) :
    rate p w r.lay r.val ≤ rate p w s.lay s.val := by
  rcases h with ⟨e, he, h⟩ | ⟨hr, -⟩
  · rw [funext h]
    exact rate_pull p hw he _
  · rw [hr, rate_zero]
    exact rate_nonneg ..

private def envelope {K S : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) : Obj K S → ℝ :=
  Quotient.lift (fun r => rate p w r.lay r.val) fun _ _ h =>
    le_antisymm (rate_le_rel p hw h) (rate_le_rel p hw (Raw.Rel.symm h))

private lemma envelope_chip {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] (L : Layout S X) (T : X → K) :
    envelope p hw (chip L T) = rate p w L T := rfl

private lemma envelope_nonneg {K S : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) (x : Obj K S) : 0 ≤ envelope p hw x := by
  induction x using Obj.induct
  exact rate_nonneg ..

private lemma envelope_one {K S : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) : envelope p hw 1 = 1 := by
  let L := Layout.subsingle S Unit
  let T : Unit → K := fun _ => 1
  change hull (fun U => expW w (p.val L U)) T = 1
  apply le_antisymm
  · exact (hull_le (fun _ => expW_nonneg ..) _).trans_eq (by rw [fp_val_one_local p L, expW_zero])
  apply (hull_glb (fun _ => expW_nonneg ..) _).2
  rintro _ ⟨I, _, U, h, rfl⟩
  have he := congrFun h ()
  rw [Finset.sum_apply] at he
  rcases isEmpty_or_nonempty I with he' | hn
  · simp [T] at he
  obtain ⟨i, -, hi⟩ := ultra_finset_max p.ultra (fun i => U i ()) Finset.univ_nonempty
  rw [he, show T () = 1 from rfl, map_one] at hi
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => expW_nonneg ..) (Finset.mem_univ i))
  rw [← expW_zero w]
  exact (expW_strictMono hw).monotone
    ((logBot_one.symm.trans_le (logBot_mono zero_le_one hi)).trans (fp_entry_le_val_local p ..))

private lemma envelope_bound {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] (L : Layout S X) (T : X → K)
    (t : Obj K S) :
    envelope p hw (chip L T * t) ≤ expW w (p.val L T) * envelope p hw t := by
  induction t using Obj.induct
  exact rate_tmul p hw ..

theorem exists_minorant {K S X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (p : FlexPrice S v) {w : ℝ} (hw : 0 < w) [Finite X] (L : Layout S X) (T : X → K) :
    ∃ m : FlexPrice S v,
      (∀ {Y : Type} [Finite Y] (M : Layout S Y) (U), m.val M U ≤ p.val M U) ∧
      (∀ {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K),
        m.val M (∑ i, U i) ≤ soft w (fun i => m.val M (U i))) ∧
      ∀ b : WithBot ℝ, m.val L T < b → ∀ᶠ n : ℕ in atTop,
        ∃ (I : Type) (_ : Fintype I) (U : I → (Fin n → X) → K),
          ∑ i, U i = tpow T n ∧ soft w (fun i => p.val (L.pow n) (U i)) < n • b := by
  have hbound : ∀ x, ∃ C, ∀ t, envelope p hw (x * t) ≤ C * envelope p hw t := by
    intro x
    induction x using Obj.induct with
    | mk r => exact ⟨_, envelope_bound p hw r.lay r.val⟩
  obtain ⟨q, hq, hg⟩ := OrbitCone.extract (envelope_nonneg p hw) (envelope_one p hw)
    hbound (chip L T)
  have q_nonneg (x : Obj K S) : 0 ≤ q x := hq.nonneg (envelope_nonneg p hw) _
  have q_upper {Y : Type} [Finite Y] (M : Layout S Y) (U : Y → K) :
      q (chip M U) ≤ expW w (p.val M U) :=
    hq.bound (map_one q) (envelope_bound p hw M U)
  have q_eq_zero {Y : Type} [Finite Y] (M : Layout S Y) (U : Y → K) :
      q (chip M U) = 0 ↔ U = 0 := by
    constructor
    · intro h
      funext y
      have lower : expW w (logBot (v (U y))) * q 1 ≤ 1 * q (chip M U) := by
        apply hq.coeff_le
        rintro t
        obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
        rw [one_mul, one_mul]
        change _ * rate p w N V ≤ rate p w (M.prod N) (tmul U V)
        rw [← rate_smul p hw]
        exact rate_pull p hw ((N.local_const M y).prod N.local_id) (tmul U V)
      rw [map_one, mul_one, h, one_mul, ← expW_bot w, (expW_strictMono hw).le_iff_le,
        le_bot_iff, logBot_eq_bot, v.eq_zero] at lower
      exact lower
    · rintro rfl
      exact le_antisymm (by simpa [expW_bot] using q_upper M 0) (q_nonneg _)
  have q_smul {Y : Type} [Finite Y] (M : Layout S Y) (c : K) (U : Y → K) :
      q (chip M (c • U)) = expW w (logBot (v c)) * q (chip M U) := by
    have he (t) : envelope p hw (chip M (c • U) * t) =
        expW w (logBot (v c)) * envelope p hw (chip M U * t) := by
      obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
      change rate p w (M.prod N) (tmul (c • U) V) = _ * rate p w (M.prod N) (tmul U V)
      rw [show tmul (c • U) V = c • tmul U V from funext fun _ => mul_assoc .., rate_smul p hw]
    apply le_antisymm (hq.le_mul fun t => (he t).le)
    rw [← one_mul (q (chip M (c • U)))]
    exact hq.coeff_le fun t => by rw [one_mul, he]
  have q_sum {Y I : Type} [Finite Y] [Fintype I] (M : Layout S Y) (U : I → Y → K) :
      q (chip M (∑ i, U i)) ≤ ∑ i, q (chip M (U i)) := by
    apply hq.le_sum
    intro t
    obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
    change rate p w (M.prod N) (tmul (∑ i, U i) V) ≤ ∑ i, rate p w (M.prod N) (tmul (U i) V)
    rw [show tmul (∑ i, U i) V = ∑ i, tmul (U i) V by ext; simp [Finset.sum_mul]]
    exact hull_sum_le (fun _ => expW_nonneg ..) ..
  have q_mono {A B : Type} [Fintype A] [Finite B] {LA : Layout S A} {MB : Layout S B}
      {TA : A → K} {UB : B → K} {f : A × B → K}
      (hf : (LA.prod MB).Pure f) (hi : ∀ i, v (f i) ≤ 1)
      (h : ∀ y, UB y = ∑ x, TA x * f (x, y)) :
      q (chip MB UB) ≤ q (chip LA TA) := by
    apply hq.le
    intro t
    obtain ⟨@⟨Z, _, N, V⟩, rfl⟩ := t.exists_rep
    change rate p w (MB.prod N) (tmul UB V) ≤ rate p w (LA.prod N) (tmul TA V)
    let e : (A × Z → K) →+ (B × Z → K) := {
      toFun M yz := ∑ x, M (x, yz.2) * f (x, yz.1)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [add_mul, Finset.sum_add_distrib]
    }
    rw [show tmul UB V = e (tmul TA V) from funext fun (y, z) => by
      rw [tmul_apply, h, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..]
    apply rate_map p hw e
    intro M
    let := Fintype.ofFinite B
    let := Fintype.ofFinite Z
    refine p.mono_kernel
      ((hf.pull (M := (LA.prod N).prod (MB.prod N)) (f := fun q => (q.1.1, q.2.1))
        (fun s p₁ p₂ hp => ⟨hp.1.1, hp.2.1⟩)).mul
        (Layout.pure_eq (L := (LA.prod N).prod (MB.prod N)) (M := N)
          (f := fun q => q.1.2) (g := fun q => q.2.2)
          (fun s p₁ p₂ hp => hp.1.2) (fun s p₁ p₂ hp => hp.2.2)))
      ?_ ?_
    · intro i
      have hsub : v (f (i.1.1, i.2.1)) ≤ 1 := hi (i.1.1, i.2.1)
      by_cases he : i.1.2 = i.2.2 <;> simp [he, hsub]
    · intro yz
      rw [Fintype.sum_prod_type]
      simp [e]
  let m : FlexPrice S v := {
    val M U := scaleBot w (logBot (q (chip M U)))
    ultra := p.ultra
    val_eq_bot := by intros; rw [scaleBot_eq_bot, logBot_eq_bot, q_eq_zero]
    val_tmul M N U V := by rw [← mul_chip, map_mul, logBot_mul, scaleBot_add]
    val_smul M c U := by
      rw [q_smul, logBot_mul, scaleBot_add, expW, logBot_expBot,
        scaleBot_scaleBot, mul_inv_cancel₀ hw.ne', scaleBot_one]
    mono_kernel hf hi h := scaleBot_mono hw.le (logBot_mono (q_nonneg _) (q_mono hf hi h))
  }
  have expW_m {Y : Type} [Finite Y] (M : Layout S Y) (U : Y → K) :
      expW w (m.val M U) = q (chip M U) := by
    simp only [m, expW, scaleBot_scaleBot, inv_mul_cancel₀ hw.ne',
      scaleBot_one, expBot_logBot (q_nonneg _)]
  refine ⟨m, fun M U => ?_, fun M U => ?_, fun b hb => ?_⟩
  · rw [← (expW_strictMono hw).le_iff_le, expW_m]
    exact q_upper ..
  · rw [← (expW_strictMono hw).le_iff_le, expW_soft hw]
    simp only [expW_m]
    exact q_sum ..
  rw [← (expW_strictMono hw).lt_iff_lt, expW_m] at hb
  filter_upwards [hg _ hb] with n hn
  have he : chip (L.pow n) (tpow T n) = chip L T ^ n := (Raw.of L T).power_obj n
  rw [← expW_nsmul, ← he, envelope_chip, rate, hull] at hn
  obtain ⟨_, ⟨I, _, U, hU, rfl⟩, h⟩ := exists_lt_of_csInf_lt (offers_nonempty ..) hn
  refine ⟨I, inferInstance, U, hU, ?_⟩
  rwa [← (expW_strictMono hw).lt_iff_lt, expW_soft hw]

/-! ## 2. `PriceGeometry/Insert.lean` -/

private lemma minorant {T K X : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q : FlexPrice T v) [Finite X] (L : Layout T X) (t : X → K) {w : ℝ} (hw : 0 < w)
    (hsoft : ∀ (n : ℕ) (I : Type) (_ : Fintype I) (f : I → (Fin n → X) → K),
      q.val (L.pow n) (∑ i, f i) ≤ soft w (fun i => q.val (L.pow n) (f i))) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      (∀ {Y : Type} [Finite Y] (M : Layout T Y) u, r.val M u ≤ q.val M u) ∧
      r.val L t = q.val L t := by
  obtain ⟨m, hle, hfold, hpin⟩ := exists_minorant q hw L t
  let r : QPrice T v true 1 := {
    val := m.val
    val_eq_bot := m.val_eq_bot
    val_tmul := m.val_tmul
    val_smul := by simp [m.val_smul]
    mono_kernel hf hi := m.mono_kernel hf (fun ⟨x, y⟩ => ColumnBound.true_iff.mp (hi x) y)
    binary _ _ := by
      refine ⟨w * Real.log (Fintype.card Bool), ?_⟩
      intro Y _ L _ t u
      let f (b : Bool) := if b then t else u
      rw [show t + u = ∑ b, f b by simp [f]]
      exact (hfold L f).trans (soft_le_add_log_card hw.le (by rintro (_ | _) <;> simp [f]))
  }
  refine ⟨_, r.toUnitPrice m.ultra, hle, (hle _ _).antisymm ?_⟩
  by_contra! hlt
  obtain ⟨n, I, _, f, hf, hh⟩ := (hpin _ hlt).exists
  have h := hsoft n I inferInstance f
  rw [hf, fp_val_tpow q] at h
  exact h.not_gt hh

private structure Pin (S K : Type) [Field K] where
  X : Type
  [fin : Finite X]
  lay : Layout S X
  t : X → K
  nz : t ≠ 0

private local instance {S K : Type} [Field K] (i : Pin S K) : Finite i.X := i.fin

private def Pin.holds {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (a : S → T) (r : FlexPrice T v) (i : Pin S K) : Prop :=
  r.val (i.lay.map a) i.t = p.val i.lay i.t

private def Minor {T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q r : FlexPrice T v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout T X) t, r.val L t ≤ q.val L t

private lemma minor_one {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    [Nonempty S] (p : Price W v) (q : FlexPrice T v) (a : S → T)
    (he : ∀ {X : Type} [Finite X] (L : Layout S X) t, q.val (L.map a) t = p.val L t)
    (i : Pin S K) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ i.holds p a r.toFlexPrice := by
  let s := insert (Classical.arbitrary S) i.lay.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  let w := if W s = 0 then 1 else W s
  have hw : 0 < w := by
    unfold w
    split
    · exact zero_lt_one
    · exact lt_of_le_of_ne (p.width_nonneg _ hs) (Ne.symm ‹_›)
  obtain ⟨W', r, h1, h2⟩ := minorant q (i.lay.map a) i.t hw (by
    intro n I _ f
    rw [show (i.lay.map a).pow n = (i.lay.pow n).map a from (Layout.map_pi ..).symm]
    simp only [he]
    refine (val_sum_le_soft p hs ((i.lay.supp_pow n).trans (by simp [s])) f).trans ?_
    unfold w
    split
    · rename_i h
      rw [h, soft_zero]
      exact Finset.sup_le fun j _ => le_soft zero_le_one (fun k => p.val _ (f k)) j
    · exact le_rfl)
  exact ⟨W', r, h1, h2.trans (he _ _)⟩

private lemma minor_finite {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    [Nonempty S] (p : Price W v) (q : FlexPrice T v) (a : S → T)
    (he : ∀ {X : Type} [Finite X] (L : Layout S X) t, q.val (L.map a) t = p.val L t)
    (s : Finset (Pin S K)) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v,
      Minor q r.toFlexPrice ∧ ∀ i ∈ s, i.holds p a r.toFlexPrice := by
  have claim : ∃ i : Pin S K, ∀ r : FlexPrice T v, Minor q r → i.holds p a r →
      ∀ j ∈ s, j.holds p a r := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨⟨Unit, Layout.atom (Classical.arbitrary S) Unit, 1, one_ne_zero⟩, by simp⟩
    | @insert j s _ ih =>
      obtain ⟨i, ih⟩ := ih
      refine ⟨⟨_, i.lay.prod j.lay, _, tmul_ne_zero i.nz j.nz⟩, ?_⟩
      intro r hr h
      simp only [Pin.holds, Layout.map_prod, r.val_tmul, p.val_tmul] at h
      have hi := (hr _ _).trans_eq (he i.lay i.t)
      have hj := (hr _ _).trans_eq (he j.lay j.t)
      rcases hi.eq_or_lt with hi' | hi'
      · rcases hj.eq_or_lt with hj' | hj'
        · intro k hk
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact hj'
          · exact ih r hr hi' _ hk
        · exact False.elim ((WithBot.add_lt_add_of_le_of_lt
            (mt r.val_eq_bot.mp i.nz) hi hj').ne h)
      · exact False.elim ((WithBot.add_lt_add_of_lt_of_le
          (mt r.val_eq_bot.mp j.nz) hi' hj).ne h)
  obtain ⟨i, hi⟩ := claim
  obtain ⟨_, r, hr, h⟩ := minor_one p q a he i
  exact ⟨_, r, hr, hi _ hr h⟩

private abbrev PriceExtends {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ}
    (q : Price W' v) (f : S → T) (p : Price W v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
    q.val (L.map f) t = p.val L t

private lemma priceExtends_d {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} {W' : Finset T → ℝ}
    {q : Price W' v} {f : S → T} {p : Price W v} (h : PriceExtends q f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := by
  have he := h (Layout.wire a b (Fin 2)) (wire (Fin 2) K)
  rw [show (Layout.wire a b (Fin 2)).map f = Layout.wire (f a) (f b) (Fin 2) by
    simp [Layout.wire, Layout.map_prod, Layout.map_atom]] at he
  rw [val_wire q, val_wire p, WithBot.coe_eq_coe] at he
  exact mul_right_cancel₀ (Real.log_pos (by simp)).ne' he

private lemma fp_val_le_real {T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q : FlexPrice T v) {X : Type} [Finite X] (L : Layout T X) (u : X → K) :
    q.val L u ≤ ↑(q.real L u) := by
  rcases eq_or_ne u 0 with rfl | h
  · simp
  rw [fp_val_eq_real q L h]

private lemma price_d_self {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (a : S) : p.d a a = 0 :=
  (price_isPseudo p).self a

private lemma minor_ext {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    [Nonempty S] (p : Price W v) (q : FlexPrice T v) (a : S → T)
    (he : ∀ {X : Type} [Finite X] (L : Layout S X) t, q.val (L.map a) t = p.val L t) :
    ∃ W' : Finset T → ℝ, ∃ r : Price W' v, Minor q r.toFlexPrice ∧ PriceExtends r a p := by
  choose Ws ps hps hi using minor_finite p q a he
  let u : Ultrafilter (Finset (Pin S K)) := Ultrafilter.of atTop
  obtain ⟨_, r, hr, _⟩ := price_compact u ps (by
    intro x y
    refine ⟨q.real (Layout.wire x y (Fin 2)) (wire _ K) / Real.log 2, .of_forall fun s => ?_⟩
    rw [le_div_iff₀ (Real.log_pos (by norm_num)), ← WithBot.coe_le_coe]
    have hh := (hps s (Layout.wire x y (Fin 2)) (wire _ K)).trans (fp_val_le_real q _ _)
    rw [val_wire (ps s), WithBot.coe_le_coe] at hh
    rw [WithBot.coe_le_coe]
    simpa [Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.d] using hh)
  refine ⟨_, r, fun M u => le_of_tendsto (hr M u) (.of_forall fun s => hps s M u), ?_⟩
  intro X _ L t
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  let i : Pin S K := ⟨X, L, t, ht⟩
  refine tendsto_nhds_unique_of_eventuallyEq (hr _ _) tendsto_const_nhds ?_
  filter_upwards [show ∀ᶠ s : Finset (Pin S K) in u, {i} ≤ s from
    Ultrafilter.of_le _ (eventually_ge_atTop ({i} : Finset (Pin S K)))] with s hs
  exact hi s i (hs (Finset.mem_singleton_self i))

private def mix (c : ℝ) (x y : WithBot ℝ) : WithBot ℝ := scaleBot (1 - c) x + scaleBot c y

private lemma mix_self (c : ℝ) (x : WithBot ℝ) : mix c x x = x := by
  induction x <;> simp [-WithBot.coe_mul, mix, scaleBot_coe, ← WithBot.coe_add, ← add_mul]

private lemma mix_add (c : ℝ) (x y x' y' : WithBot ℝ) :
    mix c (x + x') (y + y') = mix c x y + mix c x' y' := by
  simp only [mix, scaleBot_add]
  exact add_add_add_comm ..

private def blend {T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (q r : FlexPrice T v) {c : ℝ} (hc : c ∈ Set.Icc 0 1) : FlexPrice T v where
  val M u := mix c (q.val M u) (r.val M u)
  ultra := q.ultra
  val_eq_bot := by simp [mix, q.val_eq_bot, r.val_eq_bot]
  val_tmul := by intros; rw [q.val_tmul, r.val_tmul, mix_add]
  val_smul := by intros; rw [q.val_smul, r.val_smul, mix_add, mix_self]
  mono_kernel hf hi h := by
    exact add_le_add (scaleBot_mono (sub_nonneg.mpr hc.2) (q.mono_kernel hf hi h))
      (scaleBot_mono hc.1 (r.mono_kernel hf hi h))

private lemma insert_convex_aux {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} [Nonempty S] (p : Price W v) (a : S → T)
    {W₁ W₂ : Finset T → ℝ} {q : Price W₁ v} {r : Price W₂ v}
    (hq : PriceExtends q a p) (hr : PriceExtends r a p) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    ∃ W' : Finset T → ℝ, ∃ p' : Price W' v, PriceExtends p' a p ∧
      ∀ x y, p'.d x y ≤ (1 - c) * q.d x y + c * r.d x y := by
  obtain ⟨_, p', hp, h⟩ := minor_ext p (blend q.toFlexPrice r.toFlexPrice hc) a (by
    intros
    change mix c _ _ = _
    rw [hq _ _, hr _ _, mix_self])
  refine ⟨_, p', h, fun x y => ?_⟩
  have hh := hp (Layout.wire x y (Fin 2)) (wire _ K)
  change p'.val _ _ ≤ mix c _ _ at hh
  rw [val_wire p', val_wire q, val_wire r, mix, scaleBot_coe, scaleBot_coe,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← mul_assoc, ← mul_assoc c, ← add_mul] at hh
  exact le_of_mul_le_mul_right hh (Real.log_pos (by simp))

private lemma insert_finite {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} [Nonempty S] (p : Price W v)
    (l r : T → S) (t : T → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) (s : Finset T) :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, PriceExtends q Sum.inl p ∧
      ∀ i ∈ s, ∀ x, q.d (.inl x) (.inr i) ≤
        (1 - t i) * p.d x (l i) + t i * p.d x (r i) := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, pricePull p (Sum.elim id l),
      fun L u => by simp [pricePull_val, ← Layout.map_comp], by simp⟩
  | @insert i s hi ih =>
    obtain ⟨_, q, hq, hd⟩ := ih
    let f (x : S) : S ⊕ T → S ⊕ T := Sum.elim Sum.inl
      (fun j => if j = i then .inl x else .inr j)
    have hh (x : S) : PriceExtends (pricePull q (f x)) Sum.inl p :=
      fun L u => by simpa [pricePull_val, ← Layout.map_comp, f] using hq L u
    obtain ⟨_, q', hq', hd'⟩ := insert_convex_aux p Sum.inl (hh (l i)) (hh (r i)) (ht i)
    refine ⟨_, q', hq', fun j hj x => (hd' _ _).trans ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · simp [f, pricePull_d, priceExtends_d hq]
    · simpa [f, pricePull_d, ne_of_mem_of_not_mem hj hi, ← add_mul] using hd j hj x

private lemma insert_full {S T K : Type} [Field K] {v : AbsoluteValue K ℝ}
    {W : Finset S → ℝ} [Nonempty S] (p : Price W v)
    (l r : T → S) (t : T → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, PriceExtends q Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  choose Ws qs hq hd using insert_finite p l r t ht
  let u : Ultrafilter (Finset T) := Ultrafilter.of atTop
  have hh (i : T) : ∀ᶠ s : Finset T in u, i ∈ s :=
    ((eventually_ge_atTop ({i} : Finset T)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ h => h (Finset.mem_singleton_self i)
  obtain ⟨_, q, hv, hqd, _⟩ := price_compact u qs (by
    let x := Classical.arbitrary S
    have hb (y) : ∃ C, ∀ᶠ s in u, (qs s).d (.inl x) y ≤ C := by
      cases y with
      | inl y => exact ⟨_, .of_forall fun s => (priceExtends_d (hq s) x y).le⟩
      | inr i => exact ⟨_, (hh i).mono fun s hi => hd s _ hi _⟩
    intro y z
    obtain ⟨_, hy⟩ := hb y
    obtain ⟨_, hz⟩ := hb z
    exact ⟨_, (hy.and hz).mono fun s h =>
      (price_d_triangle (qs s) ..).trans
        (add_le_add (price_d_comm (qs s) .. ▸ h.1) h.2)⟩)
  have he : PriceExtends q Sum.inl p :=
    fun L u => tendsto_nhds_unique_of_eventuallyEq (hv _ _) tendsto_const_nhds
      (.of_forall fun s => hq s L u)
  refine ⟨_, q, he, fun i => ?_⟩
  have h (x) := le_of_tendsto (hqd _ _) ((hh i).mono fun s hi => hd s _ hi x)
  have tri := price_d_triangle q (.inl (l i)) (.inr i) (.inl (r i))
  have h₁ := h (l i)
  have h₂ := h (r i)
  rw [price_d_comm q, price_d_comm p] at h₂
  rw [price_d_self p] at h₁ h₂
  rw [Between, priceExtends_d he]
  rw [priceExtends_d he] at tri
  constructor <;> linarith only [tri, h₁, h₂]

theorem insert_many {S T K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) (l r : T → S) (t : T → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    ∃ W' : Finset (S ⊕ T) → ℝ, ∃ q : Price W' v, PriceExtends q Sum.inl p ∧
      ∀ i, Between q.d (.inl (l i)) (.inl (r i)) (.inr i) (t i) := by
  cases isEmpty_or_nonempty T
  · exact ⟨_, pricePull p (Sum.elim id l),
      fun L u => by simp [pricePull_val, ← Layout.map_comp], isEmptyElim⟩
  · have : Nonempty S := Nonempty.map l inferInstance
    exact insert_full p l r t ht

end Conjectures.Bsd.ShaStarGrowStepV1.Insert
