import Mathlib
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B11
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Tariff

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- HW.T.Basic.Score -/
noncomputable section FromHWTBasicScore

noncomputable section

namespace ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.Score

open scoped Classical

variable {S X Y : Type}
variable {V : View S X} {f g : X → ℝ}

lemma zero : V.Score 0 := .const 0

lemma plus (hf : V.Score f) (hg : V.Score g) : V.Score (f + g) := .add hf hg

lemma smul (hf : V.Score f) (a : ℝ) : V.Score (a • f) := by
  induction hf with
  | const => exact .const _
  | site t h => exact .site t fun _ _ e => congrArg (a * ·) (h e)
  | @add u v _ _ i j =>
      change V.Score (a • (u + v))
      rw [smul_add]
      exact i.plus j

lemma neg (hf : V.Score f) : V.Score (-f) := by simpa using hf.smul (-1)

lemma sub (hf : V.Score f) (hg : V.Score g) : V.Score (f - g) := by
  rw [sub_eq_add_neg]; exact hf.plus hg.neg

lemma sum {I : Type*} (s : Finset I) {u : I → X → ℝ} (h : ∀ i ∈ s, V.Score (u i)) :
    V.Score (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact .add (h i (by simp)) (ih fun j hj => h _ (by simp [hj]))

lemma mono (hf : V.Score f) {W : View S X} (h : V ≤ W) : W.Score f := hf.comap id h

lemma prod (hf : V.Score f) {W : View S Y} {w : Y → ℝ} (hw : W.Score w) :
    (V.prod W).Score (fun x => f x.1 + w x.2) :=
  .add (hf.comap Prod.fst (fun _ _ _ e => e.1)) (hw.comap Prod.snd (fun _ _ _ e => e.2))

lemma pi {I : Type} [Fintype I] {A : I → Type} {V : ∀ i, View S (A i)}
    {f : ∀ i, A i → ℝ} (hf : ∀ i, (V i).Score (f i)) :
    (View.pi V).Score (fun x => ∑ i, f i (x i)) :=
  sum (V := View.pi V) (u := fun i x => f i (x i)) _ fun i _ =>
    (hf i).comap (W := View.pi V) (· i) (fun _ _ _ e => e i)

lemma pow (hf : V.Score f) (n : ℕ) :
    (V.pow n).Score (fun x => ∑ i, f (x i)) := pi (fun _ => hf)

lemma extend (hf : V.Score f) {W : View S Y} (e : X → Y) (h : V ≤ W.comap e) :
    ∃ u, W.Score u ∧ u ∘ e = f := by
  induction hf with
  | const c => exact ⟨_, .const c, rfl⟩
  | @site a f ha =>
      let p (y : Y) (x : X) := W.rel a y (e x)
      let u (y : Y) := if hy : ∃ x, p y x then f hy.choose else 0
      have eqn (y x) (he : p y x) : u y = f x := by
        have hy : ∃ x, p y x := ⟨_, he⟩
        exact (dite_eq_left hy).trans (ha (h (W.trans (W.symm hy.choose_spec) he)))
      refine ⟨u, .site a ?_, funext fun x => eqn _ _ (W.refl _ _)⟩
      intro y z he
      by_cases hy : ∃ x, p y x
      · obtain ⟨x, hx⟩ := hy
        exact (eqn y x hx).trans (eqn z x (W.trans (W.symm he) hx)).symm
      · have hz : ¬∃ x, p z x := fun ⟨_, hx⟩ => hy ⟨_, W.trans he hx⟩
        simp [u, hy, hz]
  | add _ _ i j =>
      obtain ⟨u, hu, rfl⟩ := i; obtain ⟨v, hv, rfl⟩ := j
      exact ⟨_, .add hu hv, rfl⟩

lemma extend_layout [Finite X] (hf : V.Score f) :
    ∃ u, V.layout.view.Score u ∧ u ∘ V.encode = f :=
  hf.extend _ (fun _ _ _ e => Quotient.exact e)

lemma split (hf : V.Score f) {s : Finset S} (hs : s.Nonempty) (h : V.supp ⊆ (s : Set S)) :
    ∃ u : S → X → ℝ, (∀ a, V.Has a (u a)) ∧ ∀ x, ∑ a ∈ s, u a x = f x := by
  have one (f : X → ℝ) (a : S) (ha : a ∈ s) (hf : V.Has a f) :
      ∃ u : S → X → ℝ, (∀ a, V.Has a (u a)) ∧ ∀ x, ∑ a ∈ s, u a x = f x := by
    refine ⟨fun b x => if b = a then f x else 0, ?_, by simp [ha]⟩
    intro b x y e
    by_cases he : b = a
    · subst b; simp [hf e]
    · simp [he]
  obtain ⟨a, ha⟩ := hs
  induction hf with
  | const c => exact one _ _ ha (fun _ _ _ => rfl)
  | site b hb =>
      by_cases hs : b ∈ s
      · exact one _ _ hs hb
      · exact one _ _ ha (fun x y _ => hb (V.rel_of_notMem (mt (@h b) hs) x y))
  | add _ _ i j =>
      obtain ⟨u, hu, eu⟩ := i; obtain ⟨v, hv, ev⟩ := j
      exact ⟨fun a x => u a x + v a x,
        fun a _ _ e => congrArg₂ (· + ·) (hu a e) (hv a e),
        fun x => by rw [Finset.sum_add_distrib, eu, ev]⟩

end ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.Score

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

lemma Gen.exists_extends {K R : Type} (g : Gen K R) : ∃ s, g.Extends s := g.hs.extend_layout

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTBasicScore

/- HW.T.Score.Base -/
noncomputable section FromHWTScoreBase

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

def tsumScore {X : Type} (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ :=
  fun x => ∑ i, s (x i)

def Mono {X K : Type} [Zero K] (s : X → ℝ) (T : X → K) (b : ℝ) : Prop :=
  ∀ x, T x ≠ 0 → s x = b

@[simp] lemma mono_indicator {X K : Type} [Zero K] {s : X → ℝ} {T : X → K} {b : ℝ}
    {B : Set X} :
    Mono s (B.indicator T) b ↔ ∀ x ∈ B, T x ≠ 0 → s x = b := by
  simp [Mono, Set.indicator]

lemma nsmul_le {n : ℕ} (hn : 0 < n) {x y : WithBot ℝ} : n • x ≤ n • y ↔ x ≤ y := by
  simp only [nsmul_eq_scaleBot hn, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot (by positivity : (0 : ℝ) < n)]

lemma scale_inv_le {n : ℕ} (hn : 0 < n) {x y : WithBot ℝ} :
    scaleBot (n : ℝ)⁻¹ x ≤ y ↔ x ≤ n • y := by
  rw [nsmul_eq_scaleBot hn]
  cases x <;> cases y <;>
    simp [-WithBot.coe_mul, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n)]

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}
variable {T : X → K} {n : ℕ}

lemma sc_le {r} (h : ∀ n : ℕ, 0 < n → ∀ B, Box (V.pow n) B → ∀ b,
    Mono (tsumScore s n) (B.indicator (tpow T n)) b →
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • r) :
    P.score V s T ≤ r := by
  rw [score]
  apply csSup_le'
  rintro _ ⟨n, hn, B, hB, b, e, rfl⟩
  exact (scale_inv_le hn).mpr (h n hn B hB b (mono_indicator.mpr e))

lemma sc_cap_pow {c : ℝ} (hc : ∀ x, T x ≠ 0 → s x ≤ c)
    {B} (hB : Box (V.pow n) B) {b}
    (hm : Mono (tsumScore s n) (B.indicator (tpow T n)) b) :
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • (P.book.vval V T + ↑c) := by
  by_cases hz : B.indicator (tpow T n) = 0
  · simp [hz, P.rules.vval_zero]
  rw [nsmul_add, ← P.rules.vval_pow]
  refine add_le_add (P.rules.vproject hB _) ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hz
  rw [← WithBot.coe_nsmul, WithBot.coe_le_coe, ← hm x hx]
  simp [Set.indicator, tpow] at hx
  simpa [tsumScore] using Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hc (x i) ((Finset.prod_ne_zero_iff.mp hx.2) i (Finset.mem_univ _)))

lemma sc_cap {c : ℝ} (hc : ∀ x, T x ≠ 0 → s x ≤ c) :
    P.score V s T ≤ P.book.vval V T + ↑c :=
  P.sc_le fun _ _ _ hB _ hm => P.sc_cap_pow hc hB hm

lemma sector (hn : 0 < n) {B} (hB : Box (V.pow n) B) {b}
    (hm : Mono (tsumScore s n) (B.indicator (tpow T n)) b) :
    P.book.vval (V.pow n) (B.indicator (tpow T n)) + ↑b ≤ n • P.score V s T := by
  rw [← scale_inv_le hn, score]
  refine le_csSup ?_ ⟨n, hn, B, hB, b, mono_indicator.mp hm, rfl⟩
  obtain ⟨c, hc⟩ := (Set.finite_range s).bddAbove
  refine ⟨P.book.vval V T + ↑c, ?_⟩
  rintro _ ⟨m, hpos, D, hD, d, e, rfl⟩
  exact (scale_inv_le hpos).mpr (P.sc_cap_pow (fun x _ => hc (Set.mem_range_self x))
    hD (mono_indicator.mpr e))

lemma sc_mono {c} (h : Mono s T c) : P.score V s T = P.book.vval V T + ↑c := by
  refine le_antisymm (P.sc_cap fun x hx => (h x hx).le) ?_
  simpa [P.rules.vval_pow] using P.sector (s := s) (T := T) (V := V) (b := c) Nat.one_pos
    (box_univ _) (by
      rw [mono_indicator]
      intro x _ hx
      simpa [tsumScore] using h (x 0) (by simpa using hx))

lemma sc_const (V : View E X) (c : ℝ) (T : X → K) :
    P.score V (fun _ => c) T = P.book.vval V T + ↑c := P.sc_mono fun _ _ => rfl

lemma sc_zero (V : View E X) (s : X → ℝ) : P.score V s 0 = ⊥ := by
  rw [P.sc_mono (c := 0) (by simp [Mono]), P.rules.vval_zero, WithBot.bot_add]

lemma sc_single [DecidableEq X] (V : View E X) (s : X → ℝ) (x : X) (a : K) :
    P.score V s (Pi.single x a) = C.scalar a + ↑(s x) := by
  rw [P.sc_mono (c := s x), P.rules.vval_single]
  intro y h; by_cases e : y = x
  · rw [e]
  · simp [e] at h

lemma sc_box {B} (hB : Box V B) (s : X → ℝ) (T : X → K) :
    P.score V s (B.indicator T) ≤ P.score V s T := by
  refine P.sc_le fun n hn D hD b hm => ?_
  let F : Set (Fin n → X) := {x | ∀ i, x i ∈ B}
  have hF : Box (V.pow n) F := by
    intro x h i
    refine hB _ fun a => ?_
    obtain ⟨y, hy, r⟩ := h a
    exact ⟨_, hy i, r i⟩
  have e : D.indicator (tpow (B.indicator T) n) = (D ∩ F).indicator (tpow T n) := by
    ext; simp [Set.indicator, tpow, Finset.prod_ite_zero, F, ite_and]
  rw [e] at hm ⊢
  exact P.sector hn (hD.inter hF) hm

lemma sc_entry (hv : V.Separates) (s : X → ℝ) (T : X → K) (x : X) :
    C.scalar (T x) + ↑(s x) ≤ P.score V s T := by
  have h := P.sc_box (box_singleton hv x) s T
  rw [show ({x} : Set X).indicator T = Pi.single x (T x) by
    ext y; by_cases e : y = x <;> simp [e], P.sc_single] at h
  exact h

lemma sc_eq_bot (hv : V.Separates) : P.score V s T = ⊥ ↔ T = 0 := by
  constructor
  · intro h
    ext x
    have g := P.sc_entry hv s T x
    rw [h] at g
    simpa using g
  · rintro rfl; exact P.sc_zero ..

lemma coe_sc (hv : V.Separates) (s : X → ℝ) (hn : T ≠ 0) :
    ↑(P.scoreReal V s T) = P.score V s T := by
  rw [scoreReal]
  cases h : P.score V s T with
  | bot => exact (hn ((P.sc_eq_bot hv).mp h)).elim
  | coe => rfl

lemma scoreReal_zero (V : View E X) (s : X → ℝ) :
    P.scoreReal V s 0 = 0 := by rw [scoreReal, P.sc_zero]; rfl

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreBase

/- HW.T.Score.Power -/
noncomputable section FromHWTScorePower

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft scaleBot)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X] [Fintype I]
variable {V : View E X} {s : X → ℝ}
variable {n : ℕ}

omit [Finite X] in
lemma tpi_ne {U : I → X → K} {x} : tpi U x ≠ 0 ↔ ∀ i, U i (x i) ≠ 0 := by
  rw [tpi, Finset.prod_ne_zero_iff]; simp

lemma sc_nsmul_le (V : View E X) (s : X → ℝ) (T : X → K) (hn : 0 < n) :
    n • P.score V s T ≤ P.score (V.pow n) (tsumScore s n) (tpow T n) := by
  let z := P.score (V.pow n) (tsumScore s n) (tpow T n)
  have : n • scaleBot (n : ℝ)⁻¹ z = z := by
    rw [nsmul_eq_scaleBot hn]
    cases z with
    | bot => rfl
    | coe => rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, mul_inv_cancel_left₀ (by positivity)]
  change _ ≤ z
  rw [← this, nsmul_le hn]
  refine P.sc_le fun m hm B hB b hb => ?_
  let D : Set (Fin m → Fin n → X) := {x | ∀ i, Function.swap x i ∈ B}
  have hD : Box ((V.pow n).pow m) D := by
    intro x h i
    refine hB _ fun a => ?_
    obtain ⟨y, hy, r⟩ := h a
    exact ⟨_, hy i, fun j => r j i⟩
  let R := D.indicator (tpow (tpow T n) m)
  have e (x) : R x = tpow (B.indicator (tpow T m)) n (Function.swap x) := by
    simp only [R, D, Set.indicator, tpi_apply, tpow, Finset.prod_ite_zero,
      Function.swap, Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
    rw [Finset.prod_comm]
    split_ifs <;> rfl
  rw [← nsmul_le hn, smul_comm n m, this, nsmul_add, ← WithBot.coe_nsmul, ← P.rules.vval_pow,
    ← P.rules.vval_iso (V := (V.pow n).pow m) (W := (V.pow m).pow n) (Equiv.piComm (fun _ _ => X))
      (fun _ _ _ => forall_comm) e]
  refine P.sector hm hD fun x hx => ?_
  have he := (e x).symm.trans_ne hx
  simp only [tsumScore]
  rw [Finset.sum_comm]
  have g (i : Fin n) : ∑ j, s (x j i) = b := hb _ (tpi_ne.mp he i)
  simp [g]

variable {u : Finset E} {w : ℝ}

omit [Finite X] in
lemma ind_sum (B : Set X) (U : I → X → K) : B.indicator (∑ i, U i) = ∑ i, B.indicator (U i) := by
  ext x; by_cases e : x ∈ B <;> simp [e]

lemma sc_cover (h : Fold P.book u w) (hv : V.supp ⊆ u)
    (U : I → X → K) (b : I → ℝ) (hu : ∀ i, Mono s (U i) (b i)) :
    P.score V s (∑ i, U i) ≤ soft w (fun i => P.book.vval V (U i) + ↑(b i)) := by
  refine P.sc_le fun n hn B hB c mc => ?_
  let D : Set (Fin n → X) := {x | x ∈ B ∧ tsumScore s n x = c}
  have eq : B.indicator (tpow (∑ i, U i) n) = D.indicator (tpow (∑ i, U i) n) := by
    ext x; by_cases hx : tpow (∑ i, U i) n x = 0
    · simp only [Set.indicator, hx, ite_self]
    · by_cases e : x ∈ B
      · simp [D, e, mono_indicator.mp mc x e hx]
      · simp [D, e]
  rw [eq, sum_word, ind_sum]
  refine (add_le_add (h.vbound ((V.supp_pow n).trans hv) _) le_rfl).trans ?_
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono h.nonneg fun f => ?_
  have m : Mono (tsumScore s n) (word U f) (∑ i, b (f i)) :=
    fun x hx => Finset.sum_congr rfl fun i _ => hu _ _ (tpi_ne.mp hx i)
  by_cases z : D.indicator (word U f) = 0
  · simp [z, P.rules.vval_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp z
  replace hx : x ∈ B ∧ tsumScore s n x = c ∧ word U f x ≠ 0 := by
    simpa [Set.indicator, D] using hx
  have mc' : ∑ i, b (f i) = c := (m x hx.2.2).symm.trans hx.2.1
  have e : D.indicator (word U f) = B.indicator (word U f) := by
    ext y; by_cases hy : word U f y = 0
    · simp only [Set.indicator, hy, ite_self]
    · simp [Set.indicator, D, m y hy, mc']
  rw [e, Finset.sum_add_distrib, ← WithBot.coe_sum, mc']
  refine add_le_add ((P.rules.vproject hB _).trans ?_) le_rfl
  exact le_of_eq (P.rules.vval_pi _ _)

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScorePower

/- HW.T.Score.Margin -/
noncomputable section FromHWTScoreMargin

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

def Light (I : Type*) [Fintype I] (w : ℝ) (d : ℝ) : Prop :=
  w * Real.log (Fintype.card I) ≤ d

lemma Light.bound {I : Type*} [Fintype I] {w d : ℝ} (h : Light I w d) (hw : 0 ≤ w)
    {f : I → WithBot ℝ} {c} (hf : ∀ i, f i ≤ c) :
    soft w f ≤ c + ↑d :=
  (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw hf).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr h))

lemma Light.prod {I J : Type} [Fintype I] [Fintype J] {w c d : ℝ}
    (h : Light I w c) (k : Light J w d) (hw : 0 ≤ w) :
    Light (I × J) w (c + d) := by
  unfold Light at *
  refine le_trans ?_ (add_le_add h k)
  rw [← mul_add, Fintype.card_prod, Nat.cast_mul]
  refine mul_le_mul_of_nonneg_left ?_ hw
  wlog hn : (Fintype.card I : ℝ) ≠ 0 ∧ (Fintype.card J : ℝ) ≠ 0
  · push Not at hn
    by_cases hi : (Fintype.card I : ℝ) = 0
    · simpa [hi, Nat.card_eq_fintype_card] using log_natCard_nonneg J
    · simpa [hn hi, Nat.card_eq_fintype_card] using log_natCard_nonneg I
  · exact (Real.log_mul hn.1 hn.2).le

lemma le_of_thin {x y : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    n • x ≤ n • y + ↑(n * ε)) : x ≤ y :=
  le_of_dilute fun ε he => ((eventually_gt_atTop 0).and (h ε he)).exists

section
variable {S X : Type} {V : View S X} {n : ℕ}

lemma marginal_light [Finite X] (V : View S X) {w ε : ℝ} (hw : 0 ≤ w) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Light (Marginal V n) w (n * ε) := by
  filter_upwards [slowCounts X w he] with n hn
  exact (mul_le_mul_of_nonneg_left (Marginal.log_le V n) hw).trans hn

def Marginal.mark (m : Marginal V n) (s : X → ℝ) := tsumScore s n m.rep

lemma Marginal.on {m : Marginal V n} {s} (hs : V.Score s) {x} (hx : x ∈ m.cell) :
    tsumScore s n x = m.mark s :=
  (m.same hx).score hs

variable {K : Type} [Field K]

lemma Marginal.mono (m : Marginal V n) {s} (hs : V.Score s) (T : (Fin n → X) → K) :
    Mono (tsumScore s n) (m.cell.indicator T) (m.mark s) :=
  mono_indicator.mpr fun _ hx _ => Marginal.on hs hx

def Marginal.cut (m : Marginal V n) (T : X → K) := m.cell.indicator (tpow T n)

lemma sum_cut [Finite X] (V : View S X) (T : X → K) :
    ∑ m : Marginal V n, m.cut T = tpow T n :=
  sum_bucket (marginal V) _
end

lemma finite_cover {S : Type} [Nonempty S] {u : Set S} (h : u.Finite) :
    ∃ r : Finset S, r.Nonempty ∧ u ⊆ r :=
  ⟨insert Classical.ofNonempty h.toFinset, Finset.insert_nonempty .., by simp⟩

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X : Type} [Finite X]
variable {V : View E X} {s : X → ℝ}
variable {T : X → K} {n : ℕ}
variable {u : Finset E} {w : ℝ}

lemma cut_le (hn : 0 < n) (hs : V.Score s) (m : Marginal V n) (T : X → K) :
    P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s) ≤ n • P.score V s T :=
  P.sector hn m.box (m.mono hs _)

lemma cut_soft (h : Fold P.book u w) (hv : V.supp ⊆ u) (hn : 0 < n)
    (hs : V.Score s) (T : X → K) :
    n • P.score V s T ≤ soft w (fun m : Marginal V n =>
      P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s)) := by
  refine (P.sc_nsmul_le _ _ _ hn).trans ?_
  rw [← sum_cut V]
  exact P.sc_cover h ((V.supp_pow n).trans hv) _ _ (fun m => m.mono hs _)

lemma le_of_cuts (hs : V.Score s) {r}
    (h : ∀ n : ℕ, 0 < n → ∀ m : Marginal V n,
      P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s) ≤ n • r) :
    P.score V s T ≤ r := by
  obtain ⟨u, hu, hv⟩ := finite_cover V.fin
  apply le_of_thin
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V (P.fold hu).nonneg he] with n hn hn'
  exact (P.cut_soft (P.fold hu) hv hn hs T).trans (hn'.bound (P.fold hu).nonneg (h n hn))

lemma sc_shift_le (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    {c : ℝ} (h : ∀ x, T x ≠ 0 → s x ≤ t x + c) :
    P.score V s T ≤ P.score V t T + ↑c := by
  refine P.le_of_cuts hs fun n hn m => ?_
  by_cases z : m.cut T = 0
  · simp [z, P.rules.vval_zero]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp z
  rw [nsmul_add]
  refine le_trans ?_ (add_le_add (P.cut_le hn ht m T) le_rfl)
  rw [add_assoc, ← WithBot.coe_nsmul, ← WithBot.coe_add]
  refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
  rw [← m.mono hs _ x hx, ← m.mono ht _ x hx]
  have hz : tpow T n x ≠ 0 := fun e =>
    hx (by simp only [Marginal.cut, Set.indicator, e, ite_self, Pi.zero_apply])
  simpa [tsumScore, Finset.sum_add_distrib] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (tpi_ne.mp hz i))

lemma sc_shift (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    {c : ℝ} (h : ∀ x, T x ≠ 0 → s x = t x + c) :
    P.score V s T = P.score V t T + ↑c := by
  refine le_antisymm (P.sc_shift_le hs ht _ fun x hx => (h x hx).le) ?_
  refine (add_le_add (P.sc_shift_le ht hs _ (c := -c) fun x hx => by simp [h x hx]) le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add]; simp

lemma sc_order (hs : V.Score s) {t} (ht : V.Score t) (T : X → K)
    (h : ∀ x, T x ≠ 0 → s x ≤ t x) :
    P.score V s T ≤ P.score V t T := by
  simpa using P.sc_shift_le hs ht T (c := 0) (by simpa)

lemma sc_face (hs : V.Score s) {w} (hw : V.Score w) (nn : ∀ x, T x ≠ 0 → 0 ≤ w x)
    {U : X → K} (hf : ∀ x, U x = if w x = 0 then T x else 0) :
    P.score V s U ≤ P.score V s T := by
  refine P.le_of_cuts hs fun n hn m => ?_
  have e : m.cut U = if m.mark w = 0 then m.cut T else 0 := by
    ext x
    have e : tpow U n x = if ∀ i, w (x i) = 0 then tpow T n x else 0 := by
      simp [hf, Finset.prod_ite_zero]
    simp only [Marginal.cut, Set.indicator,
      apply_ite (fun f : (Fin n → X) → K => f x), Pi.zero_apply, e]
    by_cases hx : x ∈ m.cell
    · rw [ite_eq_left hx, ite_eq_left hx, ← Marginal.on hw hx]
      by_cases hz : tpow T n x = 0
      · rw [hz]; simp
      · simp only [tsumScore, Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => nn _ (tpi_ne.mp hz i)), Finset.mem_univ, true_implies]
    · rw [ite_eq_right hx, ite_eq_right hx]; simp
  rw [e]
  split
  · exact P.cut_le hn hs m T
  · simp [P.rules.vval_zero]

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreMargin

/- HW.T.Score.Reindex -/
noncomputable section FromHWTScoreReindex

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y : Type} [Finite X] [Finite Y]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {U : Y → K}

private lemma sc_reindex (f : X → Y) (h : W.Score t ∨ Function.Injective f)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x)) :
    P.score V s T = P.score W t (View.push f T) := by
  let F (n : ℕ) (x : Fin n → X) := f ∘ x
  have powV (n) : V.pow n = (W.pow n).comap (F n) := by refine View.ext fun _ _ _ => ?_; simp [r, F]
  have powT (n) : tpow (View.push f T) n = View.push (F n) (tpow T n) :=
    (View.push_tpi _ _).symm
  have score (n) (x : Fin n → X) (hx : tpow T n x ≠ 0) :
      tsumScore s n x = tsumScore t n (F n x) :=
    Finset.sum_congr rfl fun i _ => e _ (tpi_ne.mp hx i)
  have val (n) (B : Set (Fin n → Y)) :
      P.book.vval (W.pow n) (B.indicator (tpow (View.push f T) n)) =
        P.book.vval (V.pow n) (((F n) ⁻¹' B).indicator (tpow T n)) := by
    rw [powT, powV, P.rules.vval_comap, push_indicator]
  apply le_antisymm
  · refine P.sc_le fun n hn D hD b hm => ?_
    obtain ⟨B, hB, rfl⟩ := hD.extend (powV n).le
    rw [← val]
    refine P.sector hn hB (mono_indicator.mpr fun y hy hne => ?_)
    rw [powT] at hne
    obtain ⟨x, rfl, hx⟩ := View.push_apply_ne_zero hne
    rw [← score _ x hx]
    exact mono_indicator.mp hm x hy hx
  rcases h with ht | hf
  · refine P.le_of_cuts ht fun n hn m => ?_
    rw [Marginal.cut, val]
    refine P.sector hn (m.box.pull (powV n).ge) (mono_indicator.mpr fun x hx hne => ?_)
    rw [score _ x hne]
    exact Marginal.on ht hx
  · refine P.sc_le fun n hn B hB b hm => ?_
    rw [val]
    refine P.sector hn (hB.pull (powV n).ge) (mono_indicator.mpr fun x hx hne => ?_)
    rw [score _ x hne]
    refine mono_indicator.mp hm _ hx ?_
    rw [powT, View.push_injective]
    · exact hne
    · exact fun _ _ h => funext fun i => hf (congrFun h i)

lemma sc_comap (ht : W.Score t) (f : X → Y) (T : X → K) :
    P.score (W.comap f) (t ∘ f) T = P.score W t (View.push f T) :=
  P.sc_reindex f (.inl ht) (fun _ _ _ => Iff.rfl) (fun _ _ => rfl)

lemma sc_embed (f : X → Y) (hf : Function.Injective f)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x))
    (m : ∀ x, T x = U (f x)) (cov : ∀ y, U y ≠ 0 → ∃ x, f x = y) :
    P.score V s T = P.score W t U := by
  rw [P.sc_reindex f (.inr hf) r e]
  congr 1; ext y
  by_cases h : y ∈ Set.range f
  · obtain ⟨x, rfl⟩ := h
    rw [View.push_injective _ hf, m]
  · rw [View.push_of_notMem _ _ h]
    by_contra hz; exact h (cov y (Ne.symm hz))

lemma sc_iso (f : X ≃ Y)
    (r : ∀ a x y, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, s x = t (f x)) (m : ∀ x, T x = U (f x)) :
    P.score V s T = P.score W t U :=
  P.sc_embed f f.injective r (fun x _ => e x) m (fun y _ => f.surjective y)

lemma sc_match {Z : Sort*} (x : Z → X) (y : Z → Y)
    (inj : ∀ i j, x i = x j ↔ y i = y j)
    (r : ∀ i, T (x i) ≠ 0 → ∀ j, T (x j) ≠ 0 → ∀ a,
      V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (e : ∀ i, T (x i) ≠ 0 → s (x i) = t (y i))
    (m : ∀ i, T (x i) = U (y i))
    (l : ∀ i, T i ≠ 0 → ∃ z, x z = i) (u : ∀ i, U i ≠ 0 → ∃ z, y z = i) :
    P.score V s T = P.score W t U := by
  let D := Function.support T
  choose z hz using (show ∀ i : D, ∃ z, x z = i.val from fun i => l _ i.property)
  let f : D → X := x ∘ z
  have hf : Function.Injective f := fun i j h =>
    Subtype.ext ((hz i).symm.trans (h.trans (hz j)))
  have hn (i : D) : T (x (z i)) ≠ 0 := (hz i).symm ▸ i.property
  trans P.score (V.comap f) (s ∘ f) (T ∘ f)
  · exact (P.sc_embed f hf (fun _ _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i hi => ⟨⟨i, hi⟩, hz _⟩)).symm
  refine P.sc_embed (y ∘ z) (fun i j h => hf ((inj _ _).mpr h))
    (fun a i j => r _ (hn i) _ (hn j) a) (fun i _ => e _ (hn i)) (fun _ => m _) fun i hi => ?_
  obtain ⟨j, rfl⟩ := u i hi
  exact ⟨⟨x j, (m j).trans_ne hi⟩, (inj _ _).mp (hz _)⟩

lemma sc_match_sep (hv : V.Separates) (hw : W.Separates)
    {Z : Sort*} (x : Z → X) (y : Z → Y)
    (r : ∀ a i j, V.rel a (x i) (x j) ↔ W.rel a (y i) (y j))
    (l : ∀ i, T i ≠ 0 → ∃ z, x z = i) (u : ∀ i, U i ≠ 0 → ∃ z, y z = i)
    (e : ∀ i, s (x i) = t (y i)) (m : ∀ i, T (x i) = U (y i)) :
    P.score V s T = P.score W t U :=
  P.sc_match x y (fun i j => ⟨fun h => hw fun a => by rw [← r, h]; exact V.refl ..,
    fun h => hv fun a => by rw [r, h]; exact W.refl ..⟩)
    (fun _ _ _ _ _ => r ..) (fun _ _ => e _) m l u

lemma sc_congr {W : View E X} {t}
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a x y)
    (e : ∀ x, T x ≠ 0 → s x = t x) :
    P.score V s T = P.score W t T :=
  P.sc_match id id (fun _ _ => Iff.rfl) r e (fun _ => rfl)
    (fun x _ => ⟨x, rfl⟩) (fun x _ => ⟨x, rfl⟩)

lemma sc_push (ht : W.Score t) (f : X → Y)
    (r : ∀ x, T x ≠ 0 → ∀ y, T y ≠ 0 → ∀ a, V.rel a x y ↔ W.rel a (f x) (f y))
    (e : ∀ x, T x ≠ 0 → s x = t (f x)) :
    P.score V s T = P.score W t (View.push f T) := by
  rw [← P.sc_comap ht]
  exact P.sc_congr r e

lemma sc_expand {s} (hs : V.layout.view.Score s) (T : X → K) :
    P.score V.layout.view s (V.expand T) = P.score V (s ∘ V.encode) T :=
  (P.sc_push hs V.encode (by simp) (fun _ _ => rfl)).symm

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreReindex

/- HW.T.Score.Product -/
noncomputable section FromHWTScoreProduct

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

structure Band (x y : WithBot ℝ) (c : ℝ) : Prop where
  le : x ≤ y
  ge : y ≤ x + ↑c

lemma Band.add {x y x' y' : WithBot ℝ} {c c' : ℝ} (h : Band x y c) (h' : Band x' y' c') :
    Band (x + x') (y + y') (c + c') :=
  ⟨add_le_add h.le h'.le, by rw [WithBot.coe_add, add_add_add_comm]; exact add_le_add h.ge h'.ge⟩

lemma eq_of_band {x y : WithBot ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∃ z, Band (n • x) z (n * ε) ∧ Band (n • y) z (n * ε)) : x = y :=
  le_antisymm (le_of_thin fun ε he => (h ε he).mono fun _ ⟨_, p, q⟩ => p.le.trans q.ge)
    (le_of_thin fun ε he => (h ε he).mono fun _ ⟨_, p, q⟩ => q.le.trans p.ge)

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X Y I : Type} [Finite X] [Finite Y] [Fintype I]
variable {V : View E X} {W : View E Y} {s : X → ℝ} {t : Y → ℝ}
variable {T : X → K} {n : ℕ}

variable {u : Finset E} {w c : ℝ}

noncomputable def bid (T : X → K) (s : X → ℝ) (m : Marginal V n) :=
  P.book.vval (V.pow n) (m.cut T) + ↑(m.mark s)

lemma bid_band (h : Fold P.book u w) (hv : V.supp ⊆ u) (hn : 0 < n)
    (hs : V.Score s) (T : X → K) (l : Light (Marginal V n) w c) :
    Band (n • P.score V s T) (soft w (P.bid (V := V) (n := n) T s)) c :=
  ⟨P.cut_soft h hv hn hs T, l.bound h.nonneg fun m => P.cut_le hn hs m T⟩

lemma partition_band (h : Fold P.book u w) (hv : V.supp ⊆ u) (hn : 0 < n)
    (l : Light I w c) (f : (Fin n → X) → I)
    (box : ∀ i, Box (V.pow n) {x | f x = i}) (b : I → ℝ)
    (mono : ∀ i, Mono (tsumScore s n) ({x | f x = i}.indicator (tpow T n)) (b i)) :
    Band (n • P.score V s T) (soft w (fun i =>
      P.book.vval (V.pow n) ({x | f x = i}.indicator (tpow T n)) + ↑(b i))) c := by
  refine ⟨(P.sc_nsmul_le V s T hn).trans ?_, l.bound h.nonneg
    fun i => P.sector hn (box i) (mono i)⟩
  nth_rw 1 [← sum_bucket f (tpow T n)]
  exact P.sc_cover h ((V.supp_pow n).trans hv) _ b mono

lemma sc_prod (hs : V.Score s) (ht : W.Score t) (T : X → K) (U : Y → K) :
    P.score (V.prod W) (fun i => s i.1 + t i.2) (tmul T U) =
      P.score V s T + P.score W t U := by
  obtain ⟨u, hu, hv⟩ := finite_cover (V.fin.union W.fin)
  have h := P.fold hu
  apply eq_of_band
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V h.nonneg (half_pos he),
    marginal_light W h.nonneg (half_pos he)] with n hn l k
  rw [show n * ε = n * (ε / 2) + n * (ε / 2) by ring, nsmul_add]
  refine ⟨_, ?_, (P.bid_band h (Set.subset_union_left.trans hv) hn hs T l).add
    (P.bid_band h (Set.subset_union_right.trans hv) hn ht U k)⟩
  let x (z : Fin n → X × Y) i := (z i).1
  let y (z : Fin n → X × Y) i := (z i).2
  let f (z) := (marginal V (x z), marginal W (y z))
  let b (i : Marginal V n × Marginal W n) := i.1.mark s + i.2.mark t
  have box (i) : Box ((V.prod W).pow n) {z | f z = i} := by
    intro z hz
    apply Prod.ext
    · apply i.1.box (x z)
      intro a; obtain ⟨v, e, r⟩ := hz a
      exact ⟨_, congrArg Prod.fst (show f v = i from e), fun j => (r j).1⟩
    · apply i.2.box (y z)
      intro a; obtain ⟨v, e, r⟩ := hz a
      exact ⟨_, congrArg Prod.snd (show f v = i from e), fun j => (r j).2⟩
  have mono (i) : Mono (tsumScore (fun j : X × Y => s j.1 + t j.2) n)
      ({z | f z = i}.indicator (tpow (tmul T U) n)) (b i) := by
    refine mono_indicator.mpr ?_
    rintro z (e : f z = i) _
    rw [tsumScore, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·)
      (Marginal.on hs (show x z ∈ i.1.cell from congrArg Prod.fst e))
      (Marginal.on ht (show y z ∈ i.2.cell from congrArg Prod.snd e))
  convert! P.partition_band h ((V.supp_prod W).trans hv) hn (l.prod k h.nonneg) f box b mono using 1
  rw [soft_prod, ← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine soft_congr fun p => ?_
  rw [← soft_const_add]
  refine soft_congr fun q => ?_
  simp only [bid, b, WithBot.coe_add]
  rw [add_add_add_comm, ← P.rules.vval_tmul]
  congr 1
  symm
  refine P.rules.vval_iso (Equiv.arrowProdEquivProdArrow ..) ?_ ?_
  · exact fun _ _ _ => forall_and
  · intro z
    simp [Marginal.cut, Set.indicator, f, x, y, Marginal.cell, Finset.prod_mul_distrib, ite_and]
    split_ifs <;> rfl

lemma sc_pi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    {V : ∀ i, View E (A i)} {s : ∀ i, A i → ℝ} (hs : ∀ i, (V i).Score (s i)) (T) :
    P.score (View.pi V) (fun x => ∑ i, s i (x i)) (tpi T) = ∑ i, P.score (V i) (s i) (T i) := by
  rcases isEmpty_or_nonempty I with hem | ⟨⟨i⟩⟩
  · simp only [Fintype.sum_empty, P.sc_const, P.rules.vval_subsingleton]
    simp
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun i => P.score (V i) (s i) (T i)) i,
    ← sc_pi (fun j : {j // j ≠ i} => hs j) (fun j => T j),
    ← P.sc_prod (hs i) (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.Score.pi (fun _ => hs _))]
  refine P.sc_iso (Equiv.piSplitAt i A) ?_
    (fun _ => Fintype.sum_eq_add_sum_subtype_ne _ _)
    (fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ _)
  refine fun a x y => ⟨fun r => ⟨r i, fun j => r j⟩, fun r j => ?_⟩
  by_cases e : j = i
  · subst j; exact r.1
  · exact r.2 ⟨j, e⟩
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma sc_power (hs : V.Score s) (T : X → K) (n : ℕ) :
    P.score (V.pow n) (tsumScore s n) (tpow T n) = n • P.score V s T := by
  simpa [View.pow, tpow] using! P.sc_pi (fun _ : Fin n => hs) (fun _ => T)

lemma sc_smul (hs : V.Score s) (a : K) (T : X → K) :
    P.score V s (a • T) = C.scalar a + P.score V s T := by
  let W : View E Unit := ⊥
  have p : P.score W 0 (fun _ => a) = C.scalar a := by
    simpa [P.rules.vval_subsingleton] using! P.sc_const W 0 (fun _ => a)
  rw [← p, ← P.sc_prod .zero hs]
  symm
  exact P.sc_iso (Equiv.uniqueProd _ _) (by simp [W]) (by simp) (fun _ => rfl)

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreProduct

/- HW.T.Score.Direct -/
noncomputable section FromHWTScoreDirect

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}

namespace Price

variable (P : Price E C)
variable {X I : Type} [Finite X] [Fintype I]
variable {V : View E X} {s : X → ℝ}
variable {n : ℕ}

variable {u : Finset E} {w : ℝ}

omit [Fintype I] in
lemma sc_word (hs : V.Score s) (A : I → X → K) (f : Fin n → I) :
    P.score (V.pow n) (tsumScore s n) (word A f) = ∑ i, P.score V s (A (f i)) :=
  P.sc_pi (fun _ => hs) _

private lemma sum_upper (hs : V.Score s) (A : I → X → K) (hw : 0 ≤ w)
    (fold : ∀ n (m : Marginal V n),
      let p := P.book.vval (V.pow n)
      let F (f : Fin n → I) := m.cell.indicator (word A f)
      p (∑ f, F f) ≤ soft w (fun f => p (F f))) :
    P.score V s (∑ i, A i) ≤ soft w (fun i => P.score V s (A i)) := by
  refine P.le_of_cuts hs fun n _ m => ?_
  rw [Marginal.cut, sum_word, ind_sum, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft]
  refine (add_le_add (fold n m) le_rfl).trans ?_
  rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun f => ?_
  rw [← P.sc_word hs, ← P.sc_mono (m.mono hs _)]
  exact P.sc_box m.box _ _

lemma sc_fold (h : Fold P.book u w) (hv : V.supp ⊆ u) (hs : V.Score s)
    (A : I → X → K) :
    P.score V s (∑ i, A i) ≤ soft w (fun i => P.score V s (A i)) :=
  P.sum_upper hs A h.nonneg fun n _ => h.vbound ((V.supp_pow n).trans hv) _

include P in
lemma rate_nonneg (hu : u.Nonempty) : 0 ≤ width u + C.c :=
  (P.split hu).rate P.rules ▸ P.rules.rate_nonneg hu

lemma sc_sum_le (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    (A : I → X → K) :
    P.score V s (∑ i, A i) ≤ soft (width u + C.c) (fun i => P.score V s (A i)) +
      ↑(u.card * C.c * Real.log (Nat.card I)) := by
  refine (P.sc_fold (P.fold hu) hv hs A).trans ?_
  have hh : 0 ≤ (u.card : ℝ) * C.c := mul_nonneg (by positivity) C.c_nonneg
  have e := soft_subadditive (P.rate_nonneg hu) hh (fun i => P.score V s (A i)) (fun _ => 0)
  simp only [add_zero] at e
  refine e.trans (add_le_add le_rfl ?_)
  rw [Nat.card_eq_fintype_card, ← zero_add (↑(_ * Real.log _) : WithBot ℝ)]
  exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hh fun _ => le_rfl

lemma sc_direct (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    {A : I → X → K} (hd : DisjointFamily u V A) :
    P.score V s (∑ i, A i) = soft (width u + C.c) (fun i => P.score V s (A i)) := by
  have hw := P.rate_nonneg hu
  have direct (n) (m : Marginal V n) :
      P.book.vval (V.pow n) (∑ f, m.cell.indicator (word A f)) =
        soft (width u + C.c) (fun f => P.book.vval (V.pow n) (m.cell.indicator (word A f))) := by
    refine (P.split hu).vdirect ((V.supp_pow n).trans hv) ?_
    intro a ha i j x y r hx hy
    exact hd.word_pow n a ha i j x y r
      (fun e => hx (by simp only [Set.indicator, e, ite_self]))
      (fun e => hy (by simp only [Set.indicator, e, ite_self]))
  refine le_antisymm (P.sum_upper hs A hw fun n m => (direct n m).le) ?_
  apply le_of_thin
  intro ε he
  filter_upwards [eventually_gt_atTop 0, marginal_light V (P.fold hu).nonneg he] with n hn l
  let F (f : Fin n → I) (m : Marginal V n) :=
    P.book.vval (V.pow n) (m.cell.indicator (word A f)) + ↑(m.mark s)
  have word_le (f : Fin n → I) :
      ∑ i, P.score V s (A (f i)) ≤ soft (width u + C.c) (F f) +
        ↑(u.card * C.c * Real.log (Fintype.card (Marginal V n))) := by
    rw [← P.sc_word hs, ← sum_bucket (marginal V) (word A f)]
    refine (P.sc_sum_le hu ((V.supp_pow n).trans hv) (hs.pow n) _).trans ?_
    rw [Nat.card_eq_fintype_card]
    exact add_le_add (le_of_eq (soft_congr (fun m => P.sc_mono (m.mono hs _)))) le_rfl
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.nsmul_soft]
  refine (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw word_le).trans ?_
  rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, soft_comm]
  have cut (m) : soft (width u + C.c) (fun f => F f m) ≤ n • P.score V s (∑ i, A i) := by
    unfold F
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_add_const, ← direct, ← ind_sum, ← sum_word]
    exact P.cut_le hn hs m _
  refine (add_le_add (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card hw cut) le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, ← add_mul]
  exact add_le_add le_rfl (WithBot.coe_le_coe.mpr l)

lemma sc_fiber (hu : u.Nonempty) (hv : V.supp ⊆ u) (hs : V.Score s)
    {f : X → I} (hf : ∀ a ∈ u, V.Has a f) (T : X → K) :
    P.score V s T = soft (width u + C.c) (fun i => P.score V s ({x | f x = i}.indicator T)) := by
  rw [← P.sc_direct hu hv hs, sum_bucket]
  intro a ha i j x y r hx hy
  replace hx : f x = i ∧ T x ≠ 0 := by simpa [Set.indicator] using hx
  replace hy : f y = j ∧ T y ≠ 0 := by simpa [Set.indicator] using hy
  exact hx.1.symm.trans ((hf a ha r).trans hy.1)

lemma ghz_score (hu : u.Nonempty) (s : I → ℝ) (T : I → K) :
    P.score (ghzView u I) s T = soft (width u + C.c) (fun x => C.scalar (T x) + ↑(s x)) := by
  obtain ⟨a, ha⟩ := hu
  rw [P.sc_fiber (V := ghzView u I) (s := s) ⟨a, ha⟩ (View.supp_copies u id)
    (.site a (fun _ _ r => congrArg s (r ha)))
    (f := id) (fun _ h => View.has_copies h _)]
  refine soft_congr fun i => ?_
  rw [← P.sc_single (ghzView u I)]
  congr 1; ext x; by_cases h : x = i <;> simp [h]

lemma sc_atom (e : E) (s : X → ℝ) (T : X → K) :
    P.score (View.atom e X) s T = C.marks s T := by
  let := Fintype.ofFinite X
  rw [show View.atom e X = ghzView {e} X by refine View.ext fun _ _ _ => ?_; simp [ghzView],
    P.ghz_score (Finset.singleton_nonempty e), width_singleton, zero_add, C.marks_eq]

end Price

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

end
end FromHWTScoreDirect
