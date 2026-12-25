import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ScC06aPriceOps

noncomputable section

namespace Conjectures.Bsd.SgCapacityScreenV1.P

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.Modular
open Conjectures.Bsd.SgCapacityScreenV1
open Filter Topology
open scoped Classical

private def expIso : WithBot ℝ ≃o NNReal where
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
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

local instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    have h : Continuous (fun p : WithBot ℝ × WithBot ℝ => logBot (expBot p.1 * expBot p.2)) := by
      exact continuous_logBot.comp ((continuous_expBot.comp continuous_fst).mul (continuous_expBot.comp continuous_snd))
    simpa [← expBot_add] using h

lemma continuous_soft {I : Type*} [Fintype I] {w : ℝ} (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

-- === Price.Limit ===





variable {A : Type} [Field A] {I : Type*} {F : I → Type} [∀ i, Field (F i)]

structure Model (l : Filter I) (φ : ∀ i, A → F i) : Prop where
  zero : ∀ᶠ i in l, φ i 0 = 0
  one : ∀ᶠ i in l, φ i 1 = 1
  add (x y : A) : ∀ᶠ i in l, φ i (x + y) = φ i x + φ i y
  mul (x y : A) : ∀ᶠ i in l, φ i (x * y) = φ i x * φ i y

variable {l : Filter I} {φ : ∀ i, A → F i}
variable {S X Y : Type} {W : Finset S → ℝ}

namespace Model

variable (m : Model l φ)
include m

lemma sum {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∑ j ∈ s, f j) = ∑ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.zero
  | insert a s ha ih =>
    filter_upwards [ih, m.add (f a) (∑ j ∈ s, f j)] with i hi h
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h, hi]

lemma prod {J : Type*} (s : Finset J) (f : J → A) :
    ∀ᶠ i in l, φ i (∏ j ∈ s, f j) = ∏ j ∈ s, φ i (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.one
  | insert a s ha ih =>
    filter_upwards [ih, m.mul (f a) (∏ j ∈ s, f j)] with i hi h
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h, hi]

lemma eq_zero (x : A) : ∀ᶠ i in l, φ i x = 0 ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using m.zero
  filter_upwards [m.mul x x⁻¹, m.one] with i h h1
  rw [mul_inv_cancel₀ hx, h1] at h
  exact iff_of_false (left_ne_zero_of_mul_eq_one h.symm) hx

lemma comp_zero : ∀ᶠ i in l, φ i ∘ (0 : X → A) = 0 :=
  m.zero.mono fun _ h => funext fun _ => h

lemma pure [Finite X] {L : Layout S X} {T : X → A} (h : L.Pure T) :
    ∀ᶠ i in l, L.Pure (φ i ∘ T) := by
  obtain ⟨s, c, f, hf, h⟩ := h
  have eqn (x : X) : ∀ᶠ i in l, φ i (T x) = φ i c * ∏ a ∈ s, φ i (f a x) := by
    filter_upwards [m.mul c (∏ a ∈ s, f a x), Model.prod m s (fun a => f a x)] with i h₁ h₂
    rw [h, h₁, h₂]
  filter_upwards [eventually_all.mpr eqn] with i hi
  exact ⟨s, φ i c, fun a x => φ i (f a x),
    fun a x y e => congrArg (φ i) (hf a x y e), hi⟩

lemma transfer [Fintype X] [Finite Y] {T : X → A} {U : Y → A} {f : X × Y → A}
    (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    ∀ᶠ i in l, ∀ y, φ i (U y) = ∑ x, φ i (T x) * φ i (f (x, y)) := by
  rw [eventually_all]
  intro y
  filter_upwards [Model.sum m Finset.univ (fun x => T x * f (x, y)),
    eventually_all.mpr fun x => m.mul (T x) (f (x, y))] with i h₁ h₂
  simp only [h, h₁, h₂]

end Model

def Tracks (l : Filter I) (φ : ∀ i, A → F i)
    (w : ∀ i, AbsoluteValue (F i) ℝ) (v : AbsoluteValue A ℝ) : Prop :=
  ∀ x, ∀ᶠ i in l, w i (φ i x) = v x

variable {v : AbsoluteValue A ℝ} {w : ∀ i, AbsoluteValue (F i) ℝ}

lemma Tracks.all (h : Tracks l φ w v) [Finite X] (T : X → A) :
    ∀ᶠ i in l, ∀ x, w i (φ i (T x)) = v (T x) :=
  eventually_all.mpr fun x => h (T x)

namespace Model

lemma tracks_triv (m : Model l φ) :
    Tracks l φ (fun _ => trivAV _) (trivAV A) := by
  intro x
  filter_upwards [Model.eq_zero m x] with i h
  rw [trivAV_apply, trivAV_apply]
  classical
  exact if_congr h rfl rfl

lemma track_of_stable [l.NeBot] (m : Model l φ)
    (h : ∀ x, ∃ a, ∀ᶠ i in l, w i (φ i x) = a) :
    ∃ v, Tracks l φ w v := by
  choose f hf using h
  refine ⟨⟨⟨f, ?_⟩, ?_, ?_, ?_⟩, hf⟩
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x*y)).and (m.mul x y)))).exists
    rw [← hxy, ← hx, ← hy, e, map_mul]
  · intro x
    obtain ⟨i, hi⟩ := (hf x).exists
    change 0 ≤ f x
    rw [← hi]
    exact (w i).nonneg _
  · intro x
    obtain ⟨i, hi, e⟩ := ((hf x).and (Model.eq_zero m x)).exists
    change f x = 0 ↔ _
    rw [← hi, (w i).eq_zero, e]
  · intro x y
    obtain ⟨i, hx, hy, hxy, e⟩ := ((hf x).and ((hf y).and ((hf (x+y)).and (m.add x y)))).exists
    change f (x + y) ≤ f x + f y
    rw [← hxy, ← hx, ← hy, e]
    exact (w i).add_le _ _

def flexPrice [l.NeBot] (m : Model l φ) (tr : Tracks l φ w v)
    (P : ∀ i, FlexPrice S (w i))
    (p : ∀ {X : Type} [Finite X], Layout S X → (X → A) → WithBot ℝ)
    (hp : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
      Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (p L T))) :
    FlexPrice S v where
  val := p
  ultra x y := by
    obtain ⟨i, hx, hy, hxy, e⟩ := ((tr x).and ((tr y).and ((tr (x+y)).and (m.add x y)))).exists
    rw [← hxy, ← hx, ← hy, e]
    exact (P i).ultra _ _
  val_eq_bot := by
    intro X _ L T
    constructor
    · intro hb
      funext x
      have h : logBot (v (T x)) ≤ p L T := by
        refine ge_of_tendsto (hp L T) ?_
        filter_upwards [tr (T x)] with i hi
        rw [← hi]
        exact fp_entry_le_val (P i) L (φ i ∘ T) x
      simpa [hb, logBot] using h
    · rintro rfl
      exact tendsto_nhds_unique_of_eventuallyEq (hp L 0) tendsto_const_nhds
        ((Model.comp_zero m).mono fun i hi => (P i).val_eq_bot.mpr hi)
  val_tmul := by
    intro X Y _ _ L M T U
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).add (hp M U)) ?_
    filter_upwards [eventually_all.mpr fun z : X × Y => m.mul (T z.1) (U z.2)] with i hi
    have he : φ i ∘ tmul T U = tmul (φ i ∘ T) (φ i ∘ U) := funext hi
    rw [he, (P i).val_tmul]
  val_smul L c T := by
    refine tendsto_nhds_unique_of_eventuallyEq (hp _ _) ((hp L T).const_add _) ?_
    filter_upwards [tr c, eventually_all.mpr fun x => m.mul c (T x)] with i hi h
    have he : φ i ∘ (c • T) = φ i c • (φ i ∘ T) := funext h
    rw [he, (P i).val_smul, hi]
  mono_kernel := by
    intro X Y _ _ L M T U f hf hv h
    refine le_of_tendsto_of_tendsto (hp M U) (hp L T) ?_
    filter_upwards [Model.pure m hf, Tracks.all tr f, Model.transfer m h] with i hi htr h'
    exact (P i).mono_kernel hi (fun z => (htr z).le.trans (hv z)) h'

end Model

def Converges (l : Filter I) (φ : ∀ i, A → F i)
    (P : ∀ i, FlexPrice S (w i)) (Q : FlexPrice S v) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → A),
    Tendsto (fun i => (P i).val L (φ i ∘ T)) l (𝓝 (Q.val L T))

lemma Converges.real {P : ∀ i, FlexPrice S (w i)} {Q : FlexPrice S v}
    (h : Converges l φ P Q) (m : Model l φ)
    [Finite X] (L : Layout S X) (T : X → A) :
    Tendsto (fun i => (P i).real L (φ i ∘ T)) l (𝓝 (Q.real L T)) := by
  rcases eq_or_ne T 0 with rfl | hn
  · refine tendsto_const_nhds.congr' ((Model.comp_zero m (X := X)).mono fun i hi => ?_)
    simp [hi]
  rw [WithBot.isEmbedding_coe.tendsto_nhds_iff, ← fp_val_eq_real Q _ hn]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hn
  refine (h L T).congr' ((Model.eq_zero m (T x)).mono fun i hi => fp_val_eq_real (P i) _ ?_)
  exact Function.ne_iff.mpr ⟨x, hi.not.mpr hx⟩

namespace Model

theorem price_limit [Nonempty S] {u : Ultrafilter I} (m : Model u φ)
    (tr : Tracks u φ w v) (P : ∀ i, Price W (w i)) :
    ∃ Q : Price W v, Converges u φ (fun i => (P i).toFlexPrice) Q.toFlexPrice := by
  classical
  let p {X : Type} [Finite X] (L : Layout S X) (T : X → A) :=
    limUnder u fun i => (P i).val L (φ i ∘ T)
  have hp {X : Type} [Finite X] (L : Layout S X) (T : X → A) :
      Tendsto (fun i => (P i).val L (φ i ∘ T)) u (𝓝 (p L T)) := by
    apply tendsto_nhds_limUnder
    let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
    have hs : s.Nonempty := Finset.insert_nonempty ..
    have hL : L.supp ⊆ s := by simp [s]
    obtain ⟨b, hb⟩ := (Set.finite_range (fun x => logBot (v (T x)))).bddAbove
    let B := b + ↑(W s * Real.log (Nat.card X))
    let g i := (P i).val L (φ i ∘ T)
    have he : ∀ᶠ i in u, g i ∈ Set.Icc ⊥ B := by
      filter_upwards [Tracks.all tr T] with i hi
      exact ⟨bot_le, pr_val_le_of_entry_le (P i) hs hL (fun x =>
        hb ⟨x, congrArg logBot (hi x).symm⟩)⟩
    obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (u.map g)
      (le_principal_iff.mpr he)
    exact ⟨a, ha⟩
  obtain ⟨i₀, _⟩ := (u : Filter I).eventually_true.exists
  refine ⟨{
    toFlexPrice := Model.flexPrice m tr (fun i => (P i).toFlexPrice) p hp
    width_nonneg := (P i₀).width_nonneg
    width_singleton := (P i₀).width_singleton
    direct := ?_
  }, hp⟩
  intro X J _ _ s L T hs hL hT
  have hc := continuous_soft (I := J) ((P i₀).width_nonneg _ hs)
  refine tendsto_nhds_unique_of_eventuallyEq (hp L (∑ j, T j))
    ((hc.tendsto _).comp (tendsto_pi_nhds.mpr fun j => hp L (T j))) ?_
  filter_upwards [m.zero, eventually_all.mpr fun x => Model.sum m Finset.univ (fun j => T j x)]
    with i hi hsum
  have he : φ i ∘ (∑ j, T j) = ∑ j, φ i ∘ T j := funext fun x => by simp [hsum]
  rw [he]
  exact (P i).direct hs hL (fun a ha j k x y h hx hy =>
    hT a ha j k x y h (fun e => hx (by simp [e, hi])) (fun e => hy (by simp [e, hi])))


end Model

-- === PriceGeometry.Compact ===





open Filter Topology
open scoped Classical


variable {S T U K X : Type} [Field K] {v : AbsoluteValue K ℝ}
  {W : Finset S → ℝ}

variable {I : Type*}

lemma scaleBot_eq_pow {r : ℝ} (hr : r ≠ 0) (x : WithBot ℝ) :
    scaleBot r x = logBot (expBot x ^ r) := by
  induction x with
  | bot => simp [hr]
  | coe x =>
    simp [Real.rpow_def_of_pos (Real.exp_pos _), mul_comm,scaleBot_coe]

lemma tendsto_scaleBot {l : Filter I} {r : ℝ} {x : WithBot ℝ}
    {s : I → ℝ} {y : I → WithBot ℝ}
    (hr : 0 < r) (hs : Tendsto s l (𝓝 r)) (hy : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => scaleBot (s i) (y i)) l (𝓝 (scaleBot r x)) := by
  rw [scaleBot_eq_pow hr.ne']
  refine Tendsto.congr' ?_ ((continuous_logBot.tendsto _).comp
    (((continuous_expBot.tendsto _).comp hy).rpow hs (.inr hr)))
  filter_upwards [hs.eventually (eventually_gt_nhds hr)] with i hi
  exact (scaleBot_eq_pow hi.ne' _).symm

lemma tendsto_soft {J : Type*} [Fintype J] {l : Filter I} {r : ℝ}
    {x : J → WithBot ℝ} {s : I → ℝ} {y : I → J → WithBot ℝ}
    (hr : 0 ≤ r) (hs : Tendsto s l (𝓝 r)) (hn : ∀ᶠ i in l, 0 ≤ s i)
    (hy : ∀ j, Tendsto (fun i => y i j) l (𝓝 (x j))) :
    Tendsto (fun i => soft (s i) (y i)) l (𝓝 (soft r x)) := by
  rcases eq_or_lt_of_le hr with rfl|hp

  · have h0 : Tendsto (fun i => soft 0 (y i)) l (𝓝 (soft 0 x)) :=
      ((continuous_soft hr).tendsto _).comp (tendsto_pi_nhds.mpr hy)
    have h1 : Tendsto (fun i => soft 0 (y i) + ↑(s i * Real.log (Fintype.card J))) l
        (𝓝 (soft 0 x)) := by
      simpa [Function.comp_def] using h0.add ((WithBot.isEmbedding_coe.continuous.tendsto _).comp
        (hs.mul_const (Real.log (Fintype.card J))))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 h1 ?_ ?_
    · filter_upwards [hn] with i hi
      rw [soft_zero]
      exact Finset.sup_le fun j _ => le_soft hi _ j
    · filter_upwards [hn] with i hi
      exact soft_le_add_log_card hi (fun j => le_soft hr _ j)
  · simp only [soft,ite_eq_right hp.ne']
    refine Tendsto.congr' ?_ (tendsto_scaleBot hp hs ((continuous_logBot.tendsto _).comp
      (tendsto_finsetSum _ fun j _ => (continuous_expBot.tendsto _).comp
        (tendsto_scaleBot (inv_pos.mpr hp) (hs.inv₀ hp.ne') (hy j)))))
    filter_upwards [hs.eventually (eventually_gt_nhds hp)] with i hi
    rw [ite_eq_right hi.ne']
    rfl


lemma width_move (p : Price W v) [Fintype T] [Nonempty T]
    (f g : T → S) {D : ℝ} (h : ∀ i, p.d (f i) (g i) ≤ D) :
    |W (Finset.univ.image f) - W (Finset.univ.image g)| ≤ Fintype.card T * D := by
  let L := Layout.shared (@id T) (Fin 2)
  let t := shared T (Fin 2) K
  have eqn (f : T → S) :
      p.real (L.map f) t = W (Finset.univ.image f) * Real.log 2 := by
    have hh := pr_val_shared (pr_pull p f) (@id T) (Fin 2)
    simpa [FlexPrice.real,pr_pull_val,L,t] using congrArg (WithBot.unbotD 0) hh
  have hh := pr_move_le p L t f g (fun i _ => h i)
  rw [eqn,eqn, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos (by norm_num : (1:ℝ)<2))]
    at hh
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow, Nat.card_eq_fintype_card,
      ← mul_assoc, mul_comm D] at hh
  exact le_of_mul_le_mul_right (by simpa using hh) (Real.log_pos (by norm_num : (1:ℝ)<2))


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
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, pr_d (ps i) a b ≤ C)
    {s : Finset S} (hs : s.Nonempty) :
    ∃ C, ∀ᶠ i in l, Ws i s ≤ C := by
  let a := hs.choose
  choose C hC using fun x => hb x a
  refine ⟨s.card * s.sup' hs C, ?_⟩
  filter_upwards [eventually_all.mpr (fun x : s => hC x)] with i hi
  exact width_le (ps i) a hs (fun x hx => (hi ⟨x,hx⟩).trans (Finset.le_sup' _ hx))


lemma eventually_val_le {Ws : I → Finset S → ℝ} (l : Filter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in l, pr_d (ps i) a b ≤ C)
    [Finite X] (L : Layout S X) (t : X → K) :
    ∃ C, ∀ᶠ i in l, (ps i).val L t ≤ C := by
  cases isEmpty_or_nonempty X
  · have : t = 0 := funext isEmptyElim
    exact ⟨⊥, Eventually.of_forall fun i => by simp [this]⟩
  cases isEmpty_or_nonempty S
  · let x := Classical.arbitrary X
    have : t = (fun _ => t x) := funext fun _ => congrArg t (L.separate isEmptyElim)
    rw [this]
    exact ⟨_, Eventually.of_forall fun i => (fp_val_const (ps i).toFlexPrice L _).le⟩
  let s := insert (Classical.arbitrary S) L.finite_supp.toFinset
  have hs : s.Nonempty := Finset.insert_nonempty ..
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun x => logBot (v (t x)))).bddAbove
  obtain ⟨C,hC⟩ := eventually_width_le l ps hb hs
  refine ⟨b + ↑(C * Real.log (Nat.card X)), ?_⟩
  filter_upwards [hC] with i hi
  exact (pr_val_le_of_entry_le (ps i) hs (by simp [s]) (fun x => hb' ⟨x,rfl⟩)).trans
    (add_le_add le_rfl (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_right hi
      (Real.log_nonneg (by exact_mod_cast Nat.card_pos)))))

private lemma hasLim {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {s : Set Y} (hs : IsCompact s)
    {u : Ultrafilter I} {f : I → Y} (h : ∀ᶠ i in u, f i ∈ s) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨a, _, ha⟩ := hs.ultrafilter_le_nhds (u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨a,ha⟩

theorem compact {Ws : I → Finset S → ℝ} (u : Ultrafilter I)
    (ps : ∀ i, Price (Ws i) v)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, pr_d (ps i) a b ≤ C) :
    ∃ W, ∃ p : Price W v,
      (∀ {X : Type} [Finite X] (L : Layout S X) (t : X → K),
        Tendsto (fun i => (ps i).val L t) u (𝓝 (p.val L t))) ∧
      (∀ a b, Tendsto (fun i => pr_d (ps i) a b) u (𝓝 (p.d a b))) ∧
      (∀ s : Finset S, s.Nonempty → Tendsto (fun i => Ws i s) u (𝓝 (W s))) := by

  let w s := limUnder u (fun i => Ws i s)
  have hw (s : Finset S) (hs : s.Nonempty) :
      Tendsto (fun i => Ws i s) u (𝓝 (w s)) := by
    obtain ⟨_,hh⟩ := eventually_width_le u ps hb hs
    exact hasLim isCompact_Icc (hh.mono fun i hi => ⟨(ps i).width_nonneg _ hs,hi⟩)
  have hn (s : Finset S) (hs : s.Nonempty) : 0 ≤ w s :=
    ge_of_tendsto (hw s hs) (.of_forall fun i => (ps i).width_nonneg _ hs)
  let f {X : Type} [Finite X] (L : Layout S X) (t : X → K) :=
    limUnder u (fun i => (ps i).val L t)
  have hf {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
      Tendsto (fun i => (ps i).val L t) u (𝓝 (f L t)) := by
    obtain ⟨_,hh⟩ := eventually_val_le u ps hb L t
    exact hasLim isCompact_Icc (hh.mono fun _ hi => ⟨bot_le,hi⟩)
  have m : Model (F := fun _ : I => K) u (fun _ => id) := by constructor <;> simp
  refine ⟨w,{
    toFlexPrice := Model.flexPrice m (w := fun _ => v) (fun _ => .of_forall fun _ => rfl)
      (fun i => (ps i).toFlexPrice) f hf
    width_nonneg := hn
    width_singleton a := tendsto_nhds_unique_of_eventuallyEq (hw _ (by simp))
      tendsto_const_nhds (.of_forall fun i => (ps i).width_singleton a)
    direct := ?_
  },hf,fun a b => hw _ (by simp),hw⟩
  intro X J _ _ s L t hs hL ht
  exact tendsto_nhds_unique_of_eventuallyEq (hf L _)
    (tendsto_soft (hn s hs) (hw s hs)
      (.of_forall fun i => (ps i).width_nonneg s hs) (fun j => hf L (t j)))
    (.of_forall fun i => (ps i).direct hs hL ht)


-- === MPrice basic helpers & compact ===

section MPriceHelpers
variable {S T : Type}

def mpriceD (p : MPrice S) (a b : S) : ℝ := pr_d p.price a b
lemma mprice_d_nonneg (p : MPrice S) (a b : S) : 0 ≤ p.d a b := p.price.width_nonneg _ (by simp)
lemma mprice_d_comm (p : MPrice S) (a b : S) : p.d a b = p.d b a := by
  unfold MPrice.d
  exact pr_d_comm p.price a b
lemma mprice_d_triangle (p : MPrice S) (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  pr_d_triangle p.price a b c
lemma mprice_real_pair (p : MPrice S) (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.price.real (Layout.wire a b X) (wire X ℚ) = p.d a b * Real.log (Nat.card X) :=
  pr_real_pair p.price a b X
def mpricePull (p : MPrice S) (f : T → S) : MPrice T where
  W s := p.W (s.image f)
  price := pr_pull p.price f
  preserves := by
    intro I _ g X Y _ _ L t M u hc
    simpa only [pr_pull_val, Layout.map_comp] using p.preserves (f ∘ g) hc
lemma mpricePull_d (p : MPrice S) (f : T → S) (a b : T) : (mpricePull p f).d a b = p.d (f a) (f b) := by
  change pr_d (pr_pull p.price f) a b = pr_d p.price (f a) (f b)
  exact pr_pull_d p.price f a b
def mpriceScale (p : MPrice S) (r : ℝ) (hr : 0 < r) : MPrice S where
  W := r • p.W
  price := pr_scale_triv p.price hr
  preserves := fun f _ _ _ _ _ _ _ _ hc => scaleBot_mono hr.le (p.preserves f hc)
lemma mpriceScale_d (p : MPrice S) (r : ℝ) (hr : 0 < r) (a b : S) :
    (mpriceScale p r hr).d a b = r * p.d a b := rfl

lemma mprice_compact {I : Type*} (u : Ultrafilter I) (ps : I → MPrice S)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ p : MPrice S, ∀ a b, Tendsto (fun i => (ps i).d a b) u (𝓝 (p.d a b)) := by
  obtain ⟨W, p, hv, hd, _⟩ := compact u (fun i => (ps i).price) hb
  refine ⟨⟨W, p, ?_⟩, hd⟩
  intro J _ g X Y _ _ L t M v h
  exact le_of_tendsto_of_tendsto' (hv _ _) (hv _ _) (fun i => (ps i).preserves g h)

end MPriceHelpers

-- === ModGeo.Detector (Token) ===



open scoped Classical



variable {S X : Type}

structure Token (S : Type) where
  label : Type
  [fin : Finite label]
  lay : Layout S label
  tensor : label → ℚ
  ne : tensor ≠ 0

instance tokenFinInst {S : Type} (A : Token S) : Finite A.label := A.fin

namespace Token



variable (A B : Token S)

theorem label_nonempty : Nonempty A.label := by
  by_contra! h
  exact A.ne (funext fun i => isEmptyElim i)

def cost (p : MPrice S) : ℝ := p.price.real A.lay A.tensor

lemma val (p : MPrice S) : p.price.val A.lay A.tensor = ↑(A.cost p) :=
  fp_val_eq_real p.price.toFlexPrice _ A.ne

def mul : Token S :=
  ⟨_, A.lay.prod B.lay, tmul A.tensor B.tensor, tmul_ne_zero A.ne B.ne⟩

lemma cost_mul (p : MPrice S) : (A.mul B).cost p = A.cost p + B.cost p :=
  fp_real_tmul p.price.toFlexPrice _ _ A.ne B.ne

def base (S : Type) : Token S :=
  ⟨Unit, Layout.subsingle S Unit, fun _ => 1, fun h => one_ne_zero (congrFun h ())⟩

lemma cost_base (p : MPrice S) : (base S).cost p = 0 := by
  unfold cost base FlexPrice.real
  rw [fp_val_one p.price.toFlexPrice]
  rfl

lemma cost_scale (p : MPrice S) (r : ℝ) (hr : 0 < r) :
    A.cost (mpriceScale p r hr) = r * A.cost p := by
  apply WithBot.coe_injective
  rw [← A.val]
  change scaleBot r (p.price.val A.lay A.tensor) = _
  rw [A.val]; rfl

lemma exists_stack [Fintype S] [Nonempty S] :
    ∃ D : Token S, ∀ p : MPrice S,
      max (A.cost p) (B.cost p) ≤ D.cost p ∧
      D.cost p ≤ max (A.cost p) (B.cost p) + p.W Finset.univ * Real.log 2 := by
  let a := Classical.arbitrary S
  let L := (Layout.atom a Bool).prod (A.lay.prod B.lay)
  let g (b : Bool) (i : Bool × A.label × B.label) : ℚ := if i.1 = b then 1 else 0
  let T (i : Bool × A.label × B.label) := A.tensor i.2.1 * g false i
  let U (i : Bool × A.label × B.label) := B.tensor i.2.2 * g true i
  obtain ⟨x⟩ := A.label_nonempty
  obtain ⟨y⟩ := B.label_nonempty
  have hx (x) : A.tensor x = (T + U) (false,x,y) := by simp [T,U,g]
  have hy (y) : B.tensor y = (T + U) (true,x,y) := by simp [T,U,g]
  have ne : T + U ≠ 0 := fun h => A.ne (funext fun x =>
    (hx x).trans (congrFun h (false,x,y)))
  let D : Token S := ⟨_, L, T+U, ne⟩
  refine ⟨D, fun p => ?_⟩
  rw [← WithBot.coe_le_coe, ← WithBot.coe_le_coe (a := D.cost p), WithBot.coe_add,
    WithBot.coe_max, ← D.val, ← A.val, ← B.val]
  constructor
  · refine max_le (fp_val_le_of_pull p.price.toFlexPrice (f := fun x => (false,x,y)) ?_ hx)
      (fp_val_le_of_pull p.price.toFlexPrice (f := fun y => (true,x,y)) ?_ hy)
    · exact fun _ _ _ h => ⟨fun _ => rfl, h, B.lay.refl ..⟩
    · exact fun _ _ _ h => ⟨fun _ => rfl, A.lay.refl .., h⟩
  · have hg (b) : L.Pure (g b) := Layout.At.pure (s := a) (by
      intro i j h; unfold g; rw [h.1 rfl])
    refine (pr_val_add_le p.price (L := L) Finset.univ_nonempty (by simp) T U).trans
      (add_le_add (max_le_max ?_ ?_) le_rfl)
    · exact fp_val_le_of_pull_mul p.price.toFlexPrice (f := fun i => i.2.1) (fun _ _ _ h => h.2.1)
        (hg false) (fun _ => trivAV_le_one _) (fun _ => rfl)
    · exact fp_val_le_of_pull_mul p.price.toFlexPrice (f := fun i => i.2.2) (fun _ _ _ h => h.2.2)
        (hg true) (fun _ => trivAV_le_one _) (fun _ => rfl)



end Token

end Conjectures.Bsd.SgCapacityScreenV1.P
