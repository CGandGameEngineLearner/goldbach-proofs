import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Pillar 1a of `L-bsd-sha-star-grow-step-v1`: verbatim port of
`ERH/Price/{Soft,Basic,Sum,Movement,Limit}.lean` directly onto
`Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis`.

Zero shadow definitions, zero custom options, zero placeholders, zero custom tactics.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.PriceCore

open Function Filter Topology
open scoped Classical
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## 1. `expBot`, `logBot`, `scaleBot`, `soft` (`ERH/Price/Soft.lean`) -/

@[simp] lemma expBot_bot : expBot ⊥ = 0 := rfl

@[simp] lemma expBot_coe (x : ℝ) : expBot x = Real.exp x := rfl

@[simp] lemma expBot_zero : expBot 0 = 1 := Real.exp_zero

lemma expBot_add (x y : WithBot ℝ) : expBot (x + y) = expBot x * expBot y := by
  induction x <;> induction y <;> simp [← WithBot.coe_add, Real.exp_add]

lemma expBot_strictMono : StrictMono expBot := by
  intro x y
  induction x <;> induction y <;> simp [Real.exp_pos]

lemma expBot_injective : Injective expBot := expBot_strictMono.injective

variable {x y : WithBot ℝ}

@[simp] lemma expBot_le_expBot : expBot x ≤ expBot y ↔ x ≤ y := expBot_strictMono.le_iff_le

@[simp] lemma expBot_lt_expBot : expBot x < expBot y ↔ x < y := expBot_strictMono.lt_iff_lt

@[simp] lemma expBot_eq_expBot : expBot x = expBot y ↔ x = y := expBot_injective.eq_iff

@[simp] lemma expBot_nonneg (x) : 0 ≤ expBot x := expBot_le_expBot.mpr bot_le

@[simp] lemma logBot_zero : logBot 0 = ⊥ := by simp [logBot]

lemma logBot_of_ne_zero {a : ℝ} (ha : a ≠ 0) : logBot a = Real.log a := ite_eq_right ha

@[simp] lemma logBot_eq_bot {a : ℝ} : logBot a = ⊥ ↔ a = 0 := by simp [logBot]

@[simp] lemma logBot_one : logBot 1 = 0 := by simp [logBot]

@[simp] lemma logBot_exp (a : ℝ) : logBot (Real.exp a) = a := by simp [logBot]

@[simp] lemma logBot_expBot (x) : logBot (expBot x) = x := by induction x <;> simp

lemma expBot_logBot {a : ℝ} (ha : 0 ≤ a) : expBot (logBot a) = a := by
  rcases ha.eq_or_lt with h | h
  · simp [← h]
  rw [logBot_of_ne_zero h.ne', expBot_coe, Real.exp_log h]

@[simp] lemma scaleBot_bot (a : ℝ) : scaleBot a ⊥ = ⊥ := rfl

lemma scaleBot_coe (a b : ℝ) : scaleBot a b = ↑(a * b) := rfl

@[simp] lemma scaleBot_eq_bot {a : ℝ} : scaleBot a x = ⊥ ↔ x = ⊥ := by
  induction x <;> simp [scaleBot_coe, -WithBot.coe_mul]

@[simp] lemma scaleBot_one (x : WithBot ℝ) : scaleBot 1 x = x := by
  induction x <;> simp [scaleBot_coe]

lemma scaleBot_add (a : ℝ) (x y : WithBot ℝ) :
    scaleBot a (x + y) = scaleBot a x + scaleBot a y := by
  induction x <;> induction y <;> simp [scaleBot_coe, ← WithBot.coe_add, -WithBot.coe_mul, mul_add]

lemma scaleBot_scaleBot (a b : ℝ) (x : WithBot ℝ) :
    scaleBot a (scaleBot b x) = scaleBot (a * b) x := by
  induction x <;> simp [scaleBot_coe, -WithBot.coe_mul, mul_assoc]

lemma scaleBot_injective {a : ℝ} (ha : a ≠ 0) : Injective (scaleBot a) :=
  WithBot.map_injective (mul_right_injective₀ ha)

lemma scaleBot_mono {a : ℝ} (ha : 0 ≤ a) : Monotone (scaleBot a) := by
  intro x y
  induction x <;> induction y <;> simp [scaleBot_coe, -WithBot.coe_mul]
  exact fun h => mul_le_mul_of_nonneg_left h ha

lemma scaleBot_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (scaleBot a) :=
  (scaleBot_mono ha.le).strictMono_of_injective (scaleBot_injective ha.ne')

lemma scaleBot_le_scaleBot {a : ℝ} (ha : 0 < a) : scaleBot a x ≤ scaleBot a y ↔ x ≤ y :=
  (scaleBot_strictMono ha).le_iff_le

variable {I : Type*} [Fintype I] {w : ℝ}

lemma soft_zero (c : I → WithBot ℝ) : soft 0 c = Finset.univ.sup c := ite_eq_left rfl

lemma expBot_soft (hw : w ≠ 0) (c : I → WithBot ℝ) :
    expBot (scaleBot w⁻¹ (soft w c)) = ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
  rw [soft, ite_eq_right hw, scaleBot_scaleBot, inv_mul_cancel₀ hw, scaleBot_one, expBot_logBot]
  exact Finset.sum_nonneg (fun _ _ => expBot_nonneg _)

@[simp] lemma expBot_eq_zero : expBot x = 0 ↔ x = ⊥ := by rw [← expBot_bot, expBot_eq_expBot]

@[simp] lemma soft_eq_bot {c : I → WithBot ℝ} : soft w c = ⊥ ↔ ∀ i, c i = ⊥ := by
  by_cases h : w = 0
  · simp [h, soft_zero, Finset.sup_eq_bot_iff]
  rw [soft, ite_eq_right h, scaleBot_eq_bot, logBot_eq_bot,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => expBot_nonneg _)]
  simp

@[simp] lemma soft_empty [IsEmpty I] (w : ℝ) (c : I → WithBot ℝ) : soft w c = ⊥ := by simp

lemma soft_const [Nonempty I] (w : ℝ) (x : WithBot ℝ) :
    soft w (fun _ : I => x) = x + ↑(w * Real.log (Fintype.card I)) := by
  by_cases h : w = 0
  · rw [h, soft_zero, Finset.sup_const Finset.univ_nonempty, zero_mul, WithBot.coe_zero, add_zero]
  apply scaleBot_injective (inv_ne_zero h)
  apply expBot_injective
  rw [expBot_soft h, Finset.sum_const, Finset.card_univ, scaleBot_add, expBot_add,
      scaleBot_coe, inv_mul_cancel_left₀ h, expBot_coe, Real.exp_log (by positivity),
      nsmul_eq_mul, mul_comm]

lemma soft_mono (hw : 0 ≤ w) {c d : I → WithBot ℝ} (h : ∀ i, c i ≤ d i) :
    soft w c ≤ soft w d := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero, soft_zero]
    exact Finset.sup_mono_fun (fun i _ => h i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
      expBot_soft hp.ne']
  exact Finset.sum_le_sum (fun i _ =>
    expBot_le_expBot.mpr (scaleBot_mono (inv_nonneg.mpr hw) (h i)))

lemma le_soft (hw : 0 ≤ w) (c : I → WithBot ℝ) (i : I) : c i ≤ soft w c := by
  rcases hw.eq_or_lt with hz | hp
  · rw [← hz, soft_zero]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne']
  exact Finset.single_le_sum (f := fun j => expBot (scaleBot w⁻¹ (c j)))
    (fun j _ => expBot_nonneg _) (Finset.mem_univ i)

lemma soft_le_add_log_card (hw : 0 ≤ w) {c : I → WithBot ℝ} (h : ∀ i, c i ≤ x) :
    soft w c ≤ x + ↑(w * Real.log (Fintype.card I)) := by
  cases isEmpty_or_nonempty I
  · simp
  rw [← soft_const]
  exact soft_mono hw h

lemma scale_soft {r : ℝ} (hr : 0 < r) (w : ℝ) (c : I → WithBot ℝ) :
    scaleBot r (soft w c) = soft (r * w) (fun i => scaleBot r (c i)) := by
  by_cases hw : w = 0
  · subst w
    rw [mul_zero, soft_zero, soft_zero]
    exact Finset.apply_sup_eq_sup_comp_of_linearOrder _ (scaleBot_mono hr.le) rfl
  simp only [soft, ite_eq_right hw, ite_eq_right (mul_ne_zero hr.ne' hw), scaleBot_scaleBot]
  rw [show (r * w)⁻¹ * r = w⁻¹ by field_simp]

private noncomputable def expIso : WithBot ℝ ≃o NNReal where
  toFun x := ⟨expBot x, expBot_nonneg x⟩
  invFun a := logBot a
  left_inv x := logBot_expBot x
  right_inv a := NNReal.eq (expBot_logBot a.2)
  map_rel_iff' := expBot_le_expBot

lemma continuous_expBot : Continuous expBot :=
  NNReal.continuous_coe.comp expIso.continuous

lemma continuous_logBot : Continuous logBot := by
  have habs : Continuous (fun x : ℝ => (⟨|x|, abs_nonneg _⟩ : NNReal)) :=
    continuous_id.abs.subtype_mk _
  refine (expIso.symm.continuous.comp habs).congr (fun x => ?_)
  change logBot |x| = logBot x
  simp [logBot]

lemma continuous_scaleBot {a : ℝ} (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := fun x => by rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := fun x => by rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

lemma scaleBot_eq_pow {r : ℝ} (hr : r ≠ 0) (x : WithBot ℝ) :
    scaleBot r x = logBot (expBot x ^ r) := by
  induction x with
  | bot => simp [hr]
  | coe x => simp [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm, scaleBot_coe]

lemma tendsto_scaleBot {J : Type*} {l : Filter J} {r : ℝ} {x : WithBot ℝ}
    {s : J → ℝ} {y : J → WithBot ℝ}
    (hr : 0 < r) (hs : Tendsto s l (𝓝 r)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => scaleBot (s i) (y i)) l (𝓝 (scaleBot r x)) := by
  rw [scaleBot_eq_pow hr.ne']
  refine Tendsto.congr' ?_ ((continuous_logBot.tendsto _).comp
    (((continuous_expBot.tendsto _).comp hy).rpow hs (.inr hr)))
  filter_upwards [hs.eventually (eventually_gt_nhds hr)] with i hi
  exact (scaleBot_eq_pow hi.ne' _).symm

lemma tendsto_soft {J : Type*} {l : Filter J} {r : ℝ}
    {x : I → WithBot ℝ} {s : J → ℝ} {y : J → I → WithBot ℝ}
    (hr : 0 ≤ r) (hs : Tendsto s l (𝓝 r)) (hn : ∀ᶠ i in l, 0 ≤ s i)
    (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (x j))) :
    Tendsto (fun i => soft (s i) (y i)) l (𝓝 (soft r x)) := by
  rcases eq_or_lt_of_le hr with rfl | hp
  · have h0 : Tendsto (fun i => soft 0 (y i)) l (𝓝 (soft 0 x)) :=
      ((continuous_soft hr).tendsto _).comp (tendsto_pi_nhds.mpr hy)
    have h1 : Tendsto (fun i => soft 0 (y i) + ↑(s i * Real.log (Fintype.card I))) l
        (𝓝 (soft 0 x)) := by
      haveI : ContinuousAdd (WithBot ℝ) := ⟨by
        have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) :=
          continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul
            (continuous_expBot.comp continuous_snd))
        simpa [← expBot_add] using h⟩
      simpa [Function.comp_def] using h0.add ((WithBot.isEmbedding_coe.continuous.tendsto _).comp
        (hs.mul_const (Real.log (Fintype.card I))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [hn] with i hi
      rw [soft_zero]
      exact Finset.sup_le fun j _ => le_soft hi _ j
    · filter_upwards [hn] with i hi
      exact soft_le_add_log_card hi (fun j => le_soft hr _ j)
  · simp only [soft, ite_eq_right hp.ne']
    refine Tendsto.congr' ?_ (tendsto_scaleBot hp hs ((continuous_logBot.tendsto _).comp
      (tendsto_finsetSum _ fun j _ => (continuous_expBot.tendsto _).comp
        (tendsto_scaleBot (inv_pos.mpr hp) (hs.inv₀ hp.ne') (hy j)))))
    filter_upwards [hs.eventually (eventually_gt_nhds hp)] with i hi
    rw [ite_eq_right hi.ne']
    rfl

/-! ## 2. `trivAV` and `FlexPrice` operations (`ERH/Price/Basic.lean`) -/

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ}

lemma trivAV_apply (x : K) : trivAV K x = if x = 0 then 0 else 1 := rfl

lemma trivAV_eq_one {x : K} (hx : x ≠ 0) : trivAV K x = 1 := ite_eq_right hx

@[simp] lemma fp_val_zero (P : FlexPrice S v) [Finite X] (L : Layout S X) :
    P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp] lemma fp_real_zero (P : FlexPrice S v) [Finite X] (L : Layout S X) :
    P.real L 0 = 0 := by simp [FlexPrice.real]

lemma fp_val_eq_real (P : FlexPrice S v) [Finite X] (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold FlexPrice.real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma fp_val_le_of_pull_mul (P : FlexPrice S v) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  letI := Fintype.ofFinite X
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro ⟨x, y⟩
    by_cases hxy : x = f y <;> simp [hxy, hi]
  · intro y
    simp [h]

lemma fp_val_le_of_pull (P : FlexPrice S v) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} (hf : M.Local L f) (h : ∀ y, U y = T (f y)) :
    P.val M U ≤ P.val L T :=
  fp_val_le_of_pull_mul P hf (M.pure_const 1) (by simp) (by simpa)

lemma fp_val_equiv (P : FlexPrice S v) [Finite X] [Finite Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (fp_val_le_of_pull P he h)
    (fp_val_le_of_pull P he.symm fun y => by rw [h, e.apply_symm_apply])

lemma fp_val_comap (P : FlexPrice S v) [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  fp_val_equiv P e (L.local_comap e) (fun _ => rfl)

lemma fp_real_comap (P : FlexPrice S v) [Finite X] [Finite Y]
    (L : Layout S X) (T : X → K) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by
  rw [FlexPrice.real, fp_val_comap]; rfl

lemma fp_val_le_of_push (P : FlexPrice S v) [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T :=
  P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro; split <;> simp) (by simp [h])

lemma fp_val_contract_le (P : FlexPrice S v) [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x, y)) ≤ P.val (L.prod M) T := by
  letI := Fintype.ofFinite X
  refine fp_val_le_of_push P (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := X))]
  simp

lemma fp_val_le_of_pull_contract (P : FlexPrice S v) [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y, z)) * g (y, z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (fp_val_contract_le P M N (fun i => T (f i) * g i)).trans
    (fp_val_le_of_pull_mul P hf hg hi fun _ => rfl)

lemma fp_val_one (P : FlexPrice S v) [Finite X] (L : Layout S X) [Nonempty X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (fp_val_le_of_pull P (L.local_fst L) fun _ => mul_one _)
      (fp_val_le_of_pull P (L.local_id.prod L.local_id) fun _ => (mul_one _).symm)
  rw [P.val_tmul, fp_val_eq_real P L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [fp_val_eq_real P L hT, add_eq_left.mp h]
  rfl

lemma fp_val_const (P : FlexPrice S v) [Finite X] (L : Layout S X) (c : K) [Nonempty X] :
    P.val L (fun _ => c) = logBot (v c) := by
  rw [show (fun _ : X => c) = c • fun _ => (1 : K) from funext fun _ => (mul_one _).symm,
    P.val_smul, fp_val_one, add_zero]

lemma fp_entry_le_val (P : FlexPrice S v) [Finite X] (L : Layout S X) (T : X → K) (x : X) :
    logBot (v (T x)) ≤ P.val L T := by
  haveI : Nonempty X := ⟨x⟩
  rw [← fp_val_const P L]
  exact fp_val_le_of_pull P (L.local_const L x) fun _ => rfl

lemma fp_val_pure (P : FlexPrice S v) [Finite X] {L : Layout S X} {T : X → K}
    (hT : L.Pure T) (x : X) (hx : ∀ y, v (T y) ≤ v (T x)) :
    P.val L T = logBot (v (T x)) := by
  refine le_antisymm ?_ (fp_entry_le_val P L T x)
  haveI : Nonempty X := ⟨x⟩
  by_cases hz : T x = 0
  · have he : T = 0 := funext fun y =>
      v.eq_zero.mp (le_antisymm (by simpa [hz] using hx y) (v.nonneg _))
    exact (P.val_eq_bot.mpr he).le.trans bot_le
  rw [← fp_val_const P L]
  refine fp_val_le_of_pull_mul P L.local_id ((L.pure_const (T x)⁻¹).mul hT) ?_ ?_
  · intro y
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_iff₀ (v.pos hz)).mpr (by simpa using hx y)
  · intro y
    exact (mul_inv_cancel_left₀ hz _).symm

lemma fp_val_delta (P : FlexPrice S v) [Finite X] [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  refine (fp_val_pure P (Layout.pure_eq L.local_id (L.local_const L x)) x ?_).trans ?_
  · intro y; by_cases h : y = x <;> simp [h]
  · simp [logBot]

/-! ## 3. Sum rules, shared/wire values, movement (`ERH/Price/{Sum,Movement}.lean`) -/

lemma direct_tags {W : Finset S → ℝ} (P : Price W v) {I : Type} [Finite X] [Finite Y] [Fintype I]
    {s : Finset S} {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {M : Layout S Y} (hM : M.supp ⊆ s)
    {f : I → Y} (hf : ∀ a ∈ s, ∀ i j, M.rel a (f i) (f j) → i = j)
    (T : I → X → K) :
    P.val (L.prod M) (∑ i, tmul (T i) (fun y => if y = f i then 1 else 0)) =
      soft (W s) (fun i => P.val L (T i)) := by
  rw [P.direct hs ((L.supp_prod M).trans (Set.union_subset hL hM))]
  · simp [P.val_tmul, fp_val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rw [← hx.1, ← hy.1]
    exact h.2

lemma val_sum_le_soft {W : Finset S → ℝ} (P : Price W v) {I : Type} [Finite X] [Fintype I]
    {s : Finset S} {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (W s) (fun i => P.val L (T i)) := by
  let M := Layout.shared (Subtype.val : s → S) I
  let f (i : I) : s → I := fun _ => i
  have hM : M.supp ⊆ s :=
    (Layout.supp_pi _).trans (Set.iUnion_subset fun a =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr a.property))
  rw [← direct_tags P hs hL hM (f := f) (fun a ha i j h => h ⟨a, ha⟩ rfl) T]
  refine (fp_val_contract_le P.toFlexPrice L M _).trans_eq' ?_
  congr 1
  funext x
  simp only [Finset.sum_apply, tmul_apply]
  rw [Finset.sum_comm]
  simp

lemma val_sum_le {W : Finset S → ℝ} (P : Price W v) {I : Type} [Finite X] [Fintype I]
    {s : Finset S} {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : I → X → K} {b : WithBot ℝ} (h : ∀ i, P.val L (T i) ≤ b) :
    P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I)) :=
  (val_sum_le_soft P hs hL T).trans (soft_le_add_log_card (P.width_nonneg _ hs) h)

lemma val_label_soft {W : Finset S → ℝ} (P : Price W v) {I : Type} [Finite X] [Fintype I]
    {s : Finset S} {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {f : I → X} (hf : ∀ a ∈ s, ∀ i j, L.rel a (f i) (f j) → i = j) :
    P.val L (∑ i, fun x => if x = f i then 1 else 0) =
      soft (W s) (fun _ : I => 0) := by
  rw [P.direct hs hL]
  · simp [fp_val_delta]
  · intro a ha i j x y h hx hy
    simp at hx hy
    apply hf a ha
    rwa [← hx, ← hy]

lemma val_shared {W : Finset S → ℝ} (P : Price W v) {I : Type} [Fintype I] [Nonempty I]
    (f : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared f X) (shared I X K) =
      ↑(W (Finset.univ.image f) * Real.log (Nat.card X)) := by
  letI := Fintype.ofFinite X
  let g (x : X) : I → X := fun _ => x
  have hd : shared I X K = ∑ x, fun y => @ite K (y = g x) (Classical.propDecidable _) 1 0 := by
    funext y
    rw [Finset.sum_apply]
    let i : I := Classical.arbitrary I
    rw [Finset.sum_eq_single (y i)]
    · unfold shared
      have : (∀ i j, y i = y j) ↔ y = g (y i) :=
        ⟨fun h => funext (fun _ => h ..),
         fun h i j => (congrFun h i).trans (congrFun h j).symm⟩
      simp only [this]
      by_cases hy : y = g (y i)
      · rw [if_pos hy, if_pos hy]
      · rw [if_neg hy, if_neg hy]
    · exact fun x _ hx => ite_eq_right (fun h => hx (congrFun h i).symm)
    · simp
  rw [hd]
  refine (val_label_soft (I := X) P (s := Finset.univ.image f) (L := Layout.shared f X)
    (Finset.univ_nonempty.image f)
    ((Layout.supp_pi _).trans (Set.iUnion_subset fun i =>
      (Layout.supp_atom _ _).trans (Set.singleton_subset_iff.mpr (by simp))))
    (f := g)
    (fun a ha => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact fun _ _ h => h i rfl)).trans ?_
  rw [soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_wire {W : Finset S → ℝ} (P : Price W v) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.wire a b X) (wire X K) =
      ↑(W {a, b} * Real.log (Nat.card X)) := by
  letI := Fintype.ofFinite X
  have hd : wire X K = ∑ x, fun y => @ite K (y = (x, x)) (Classical.propDecidable _) 1 0 := by
    funext ⟨y, z⟩
    simp [wire, ite_and, eq_comm]
  rw [hd]
  refine (val_label_soft (I := X) P (s := {a, b}) (L := Layout.wire a b X) (by simp)
    ((Layout.supp_prod _ _).trans (Set.union_subset
      ((Layout.supp_atom _ _).trans (by simp))
      ((Layout.supp_atom _ _).trans (by simp))))
    (f := fun x : X => (x, x))
    (fun c hc x y h => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      exact hc.elim h.1 h.2)).trans ?_
  rw [soft_const, zero_add, Nat.card_eq_fintype_card]

lemma val_le_of_entry_le {W : Finset S → ℝ} (P : Price W v) [Finite X]
    {s : Finset S} {L : Layout S X} (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {T : X → K} {b : WithBot ℝ} (h : ∀ x, logBot (v (T x)) ≤ b) :
    P.val L T ≤ b + ↑(W s * Real.log (Nat.card X)) := by
  letI := Fintype.ofFinite X
  let E (x : X) := T x • fun y => if y = x then (1 : K) else 0
  have hsum : T = ∑ x, E x := funext fun y => by simp [E]
  rw [hsum, Nat.card_eq_fintype_card]
  refine val_sum_le P hs hL (fun x => ?_)
  simpa [E, P.val_smul, fp_val_delta] using h x

lemma layout_exists_split [Finite X] [Nonempty X] (L : Layout S X) (i : S) :
    ∃ (A Y : Type) (_ : Finite A) (_ : Finite Y) (_ : Nonempty A)
      (R : Layout S Y) (e : X ≃ A × Y), Nat.card (L.Leg i) = Nat.card A ∧ i ∉ R.supp ∧
      L = ((Layout.atom i A).prod R).comap e := by
  let R := Layout.pi fun j : {j // j ≠ i} => Layout.atom j.val (L.Leg j)
  let e := L.legEquiv.trans (Equiv.piSplitAt i _)
  refine ⟨_, _, inferInstance, ?_, inferInstance, R, e, rfl, ?_, ?_⟩
  · exact Finite.of_surjective (Prod.snd ∘ e) (Prod.snd_surjective.comp e.surjective)
  · rintro ⟨x, y, h⟩
    exact h fun j hij => (j.property hij.symm).elim
  · apply (Layout.local_equiv_iff _).mp
    exact Layout.Local.prod (L.at_coord i).local_atom
      (Layout.local_pi fun j => (L.at_coord j).local_atom)

lemma sum_log_card_leg [Finite X] (L : Layout S X) :
    ∑ i ∈ L.finite_supp.toFinset, Real.log (Nat.card (L.Leg i)) = Real.log (Nat.card X) := by
  cases isEmpty_or_nonempty X with
  | inl _ =>
    have : L.finite_supp.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi =>
      let ⟨x, _⟩ := L.finite_supp.mem_toFinset.mp hi; isEmptyElim x
    simp [this]
  | inr _ =>
    let e := L.legEquivOn L.finite_supp.toFinset (by simp)
    rw [← Finset.sum_attach, Finset.attach_eq_univ, Nat.card_congr e,
      Nat.card_pi, Nat.cast_prod, Real.log_prod]
    · rfl
    intro i _
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

private lemma via_wire {W : Finset S → ℝ} (p : Price W v) [Finite X] [Finite Y]
    (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((Layout.atom b X).prod L) T ≤
      p.val ((Layout.atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  letI := Fintype.ofFinite X
  rw [← p.val_tmul]
  exact fp_val_le_of_pull_contract p.toFlexPrice (Layout.atom a X)
    (fun q => ((q.2, q.1.2), (q.2, q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2, h.1.2⟩, h.2, h.1.1⟩) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma move_leg_left {W : Finset S → ℝ} (p : Price W v) [Finite X] [Finite Y]
    (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((Layout.atom a X).prod L) T - p.real ((Layout.atom b X).prod L) T| ≤
      W {a, b} * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, fp_real_zero, fp_real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  haveI : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((Layout.atom d X).prod L) T - p.real ((Layout.atom c X).prod L) T ≤
      W {c, d} * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← fp_val_eq_real p.toFlexPrice _ hT,
      ← fp_val_eq_real p.toFlexPrice _ hT, ← val_wire p c d X]
    exact via_wire p L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [Finset.pair_comm]; exact h .., h ..⟩

lemma move_one {W : Finset S → ℝ} (p : Price W v) {I : Type} [Finite X]
    (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      W {f i, g i} * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl _ =>
    rw [show T = 0 from funext fun x => isEmptyElim x, fp_real_zero, fp_real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.width_nonneg _ (by simp)) (log_card_nonneg _)
  | inr _ =>
    obtain ⟨A, Y, _, _, _, R, e, hA, hR, hL⟩ := layout_exists_split L i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    have hrc (h : I → S) :
        p.real ((((Layout.atom i A).prod R).comap e).map h) T =
          p.real ((Layout.atom (h i) A).prod (R.map h)) (T ∘ e.symm) := by
      rw [Layout.map_comap, Layout.map_prod, Layout.map_atom]
      simpa [Function.comp_def] using fp_real_comap p.toFlexPrice _ (T ∘ e.symm) e
    rw [hrc f, hrc g, hfg]
    exact move_leg_left p ..

lemma move_on {W : Finset S → ℝ} (p : Price W v) {I : Type} [Finite X]
    (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, W {f i, g i} * Real.log (Nat.card (L.Leg i)) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl | hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact move_one p L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

lemma move_le {W : Finset S → ℝ} (p : Price W v) {I : Type} [Finite X]
    (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, W {f i, g i} ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← sum_log_card_leg L, Finset.mul_sum]
  refine (move_on p L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim).trans <|
      Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

/-! ## 4. Ultraproduct / pointwise limit (`ERH/Price/Limit.lean`) -/

def flexPriceLim {J : Type*} {l : Filter J} [l.NeBot]
    (P : J → FlexPrice S v)
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → K) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      Tendsto (fun i => (P i).val L T) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra := (P (l.neBot_iff.mp inferInstance |> fun _ =>
    Classical.choose (Filter.Eventually.exists (l.eventually_true)))).ultra
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T :=
        ge_of_tendsto (hp L T) (.of_forall fun i => fp_entry_le_val (P i) L T x)
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        (.of_forall fun i => (P i).val_eq_bot.mpr rfl)
  val_tmul := by
    intro X Y _ _ L M T U
    haveI : ContinuousAdd (WithBot ℝ) := ⟨by
      have h : Continuous (fun q : WithBot ℝ × WithBot ℝ => logBot (expBot q.1 * expBot q.2)) :=
        continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul
          (continuous_expBot.comp continuous_snd))
      simpa [← expBot_add] using h⟩
    exact tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U))
      (.of_forall fun i => (P i).val_tmul L M T U)
  val_smul L c T := by
    haveI : ContinuousAdd (WithBot ℝ) := ⟨by
      have h : Continuous (fun q : WithBot ℝ × WithBot ℝ => logBot (expBot q.1 * expBot q.2)) :=
        continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul
          (continuous_expBot.comp continuous_snd))
      simpa [← expBot_add] using h⟩
    exact tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _)
      (.of_forall fun i => (P i).val_smul L c T)
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    exact le_of_tendsto_of_tendsto (hp M U) (hp L T)
      (.of_forall fun i => (P i).mono_kernel hf hv h)

end Conjectures.Bsd.ShaStarGrowStepV1.PriceCore
