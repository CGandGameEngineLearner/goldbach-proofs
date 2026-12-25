import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithPlace
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.PeriodRelationsScoreBasic
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.PriceView
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCAT
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorLayout
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B01
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B02
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B04
import Conjectures.Bsd.ClosurePatchUpperFaithfulV3.EViewPaidV3

/-!
Coarse module `B05` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.HeckeWeil.T.Core.Continuous
  OAI.NumberTheory.HeckeWeil.T.Core.Shift
  OAI.NumberTheory.HeckeWeil.T.Core
  OAI.NumberTheory.HeckeWeil.Flats.Barrier.Bit
  OAI.NumberTheory.HeckeWeil.Flats.Barrier.Sound
  OAI.NumberTheory.HeckeWeil.Flats.Barrier.Rail
  OAI.NumberTheory.HeckeWeil.Flats.Barrier.Adeled
  OAI.NumberTheory.HeckeWeil.Flats.Barrier.Obstruction
  OAI.NumberTheory.HeckeWeil.T.Exact.Anchor
  OAI.NumberTheory.HeckeWeil.T.Cube.Spec
  OAI.NumberTheory.HeckeWeil.T.Cube.Base
  OAI.NumberTheory.Transcendence.TensorRate.Basic
  OAI.NumberTheory.Transcendence.TensorRate.PriceLaws
  OAI.NumberTheory.Transcendence.TensorRate.ExactProfile
  OAI.NumberTheory.Transcendence.TensorRate.Patch
  OAI.NumberTheory.Transcendence.TensorRate.CopyLaw
  OAI.NumberTheory.Transcendence.TensorRate.Layout
  OAI.NumberTheory.Transcendence.TensorRate.Semiring
  OAI.NumberTheory.Transcendence.TensorRate.Modular
  OAI.NumberTheory.Transcendence.TensorRate.Space
-/


/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Continuous -/
/-!
# Power seminorm continuity

A soft triangle inequality amounts to subadditivity after a suitable
power-exponential. An upper bound then gives continuity.
Apply to operator costs and prices of tensors under entry variation.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open Filter Topology
open scoped Classical ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis

/-- Exponential at temperature w. -/
def normOut (w : ℝ) (x : WithBot ℝ) : ℝ :=
  expBot (scaleBot w⁻¹ x)

lemma normOut_add (w : ℝ) (x y : WithBot ℝ) :
    normOut w (x + y) = normOut w x * normOut w y := by
  simp [normOut, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_add]

lemma normOut_nonneg (w) (x) : 0 ≤ normOut w x := ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg _

lemma normOut_pos (w) (x) : 0 < normOut w x ↔ x ≠ ⊥ := by simp [normOut]

lemma normOut_strictMono {w} (h : 0 < w) : StrictMono (normOut w) :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_strictMono.comp (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_strictMono (inv_pos.mpr h))

lemma normOut_soft {w} (h : 0 < w) {I : Type*} [Fintype I] (f : I → WithBot ℝ) :
    normOut w (soft w f) = ∑ i, normOut w (f i) :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft h.ne' _

lemma continuous_normOut {w} (h : 0 < w) : Continuous (normOut w) :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_expBot.comp (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot (inv_pos.mpr h))

lemma log_normOut {w} (h : w ≠ 0) (x) :
    scaleBot w (logBot (normOut w x)) = x := by
  rw [normOut, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_expBot, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_scaleBot, mul_inv_cancel₀ h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_one]

lemma continuous_of_soft {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A]
    {f g : A → WithBot ℝ} {w} (hw : 0 ≤ w)
    (hf : ∀ x : Bool → A, f (∑ i, x i) ≤ soft w (fun i => f (x i)))
    (hg : Continuous g) (hg0 : g 0 = ⊥) (h : ∀ x, f x ≤ g x) :
    Continuous f := by
  obtain ⟨v, hv⟩ := exists_gt w
  have hv0 := hw.trans_lt hv
  suffices hc : Continuous (fun x => normOut v (f x)) from
    ((ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot hv0).comp (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot.comp hc)).congr
      (fun x => log_normOut hv0.ne' _)
  have hsub (x y) : normOut v (f x) - normOut v (f y) ≤ normOut v (g (x - y)) := by
    let b : Bool → A := fun i => if i then x - y else y
    have H := (normOut_strictMono hv0).monotone ((hf b).trans (soft_mono_width hw hv.le _))
    rw [normOut_soft hv0] at H
    refine le_trans (sub_le_iff_le_add.mpr ?_) ((normOut_strictMono hv0).monotone (h _))
    simpa [b] using H
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have e (u : A → A) (hu : Continuous u) (he : u x = 0) :
      Tendsto (fun y => normOut v (g (u y))) (𝓝 x) (𝓝 0) := by
    change Tendsto ((normOut v ∘ g) ∘ u) _ _
    simpa [Function.comp, he, hg0, show normOut v ⊥ = 0 from rfl] using
      (((continuous_normOut hv0).comp hg).comp hu).tendsto x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hmax := (e (· - x) (by fun_prop) (sub_self x)).max
    (e (x - ·) (by fun_prop) (sub_self x))
  rw [max_self] at hmax
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hmax
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨le_max_of_le_left (hsub ..), le_max_of_le_right (hsub ..)⟩

variable {K X Y : Type} [Field K]

lemma Tariff.continuous_charge (C : Tariff K) : Continuous C.charge :=
  (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_scaleBot C.pos).comp ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_logBot

variable [Finite X] [Finite Y]

lemma Tariff.feeOp_sum {I : Type} [Fintype I] (C : Tariff K) (A : I → Matrix Y X K) :
    C.feeOp (∑ i, A i) ≤ soft (C.c + C.c) (fun i => C.feeOp (A i)) := by
  let := Fintype.ofFinite X
  refine (C.feeOp_le ..).mpr fun T => ?_
  have e : mv (∑ i, A i) T = ∑ i, mv (A i) T := by
    ext
    simp only [mv_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [e, ← soft_const_add]
  exact (C.mass_sum _).trans (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono (add_nonneg C.c_nonneg C.c_nonneg)
    fun i => C.mass_mv ..)

variable [TopologicalSpace K]

variable {C : Tariff K}

lemma Tariff.continuous_mass (hc : Continuous C.scalar) :
    Continuous (C.mass (X := X)) := by
  let := Fintype.ofFinite X
  rw [funext (C.mass_eq (X := X))]
  exact (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_soft C.c_nonneg).comp (continuous_pi fun x =>
    hc.comp (continuous_apply x))

variable [IsTopologicalAddGroup K]

lemma Tariff.continuous_feeOp (hc : Continuous C.scalar) :
    Continuous (C.feeOp (X := X) (Y := Y)) := by
  apply continuous_of_soft (add_nonneg C.c_nonneg C.c_nonneg) C.feeOp_sum _ _ C.feeOp_bound
  · exact (Tariff.continuous_mass hc).comp (by fun_prop)
  · exact C.mass_zero

lemma continuous_of_sum_rule {f : (X → K) → WithBot ℝ}
    (hc : Continuous C.scalar) {w} (hw : 0 ≤ w)
    (hf : ∀ {I : Type} [Fintype I] (x : I → X → K),
      f (∑ i, x i) ≤ soft w (fun i => f (x i)))
    (hs : ∀ a T, f (a • T) ≤ C.scalar a + f T) : Continuous f := by
  let := Fintype.ofFinite X
  let e (x : X) : X → K := Pi.single x 1
  apply continuous_of_soft (g := fun T => soft w (fun x => C.scalar (T x) + f (e x)))
    hw hf
  · exact (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.continuous_soft hw).comp (continuous_pi fun x =>
      (hc.comp (continuous_apply x)).add continuous_const)
  · simp
  · intro T
    have h1 : ∑ x, T x • e x = T := by
      ext; simp [Finset.sum_apply, e, Pi.single_apply]
    exact (congrArg f h1).symm.le.trans
      ((hf _).trans (ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_mono hw fun x => hs ..))

lemma Price.continuous_tensor {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (P : Price E C) (hc : Continuous C.scalar) (L : Layout E X) :
    Continuous (P.val L) := by
  have hv : L.supp ⊆ insert (0 : E) L.finite_supp.toFinset :=
    fun x hx => Or.inr (L.finite_supp.mem_toFinset.mpr hx)
  have h := P.fold (Finset.insert_nonempty 0 L.finite_supp.toFinset)
  exact continuous_of_sum_rule hc h.nonneg
    (fun _ => h.bound (by rw [Finset.coe_insert]; exact hv) _) fun a T => (P.val_smul ..).le

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Core.Shift -/
/-!
# Transport and uniform costs

Isometries for pullback, translations; uniform spectator costs,
including free local operations in exact prices and stability under shift.
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open scoped Classical

variable {E K X Y Z : Type} [NormedAddCommGroup E] [Field K]
variable {C : Tariff K} {p : Book E K}
variable [Finite X] [Finite Y] [Finite Z]

variable {F : Type}

omit [Finite X] [NormedAddCommGroup E] in
lemma map_supp [DecidableEq E] {L : Layout F X} {s : Finset F}
    (hl : L.supp ⊆ s) (f : F → E) :
    (L.map f).supp ⊆ ↑(s.image f) := by
  rw [Layout.supp_map, Finset.coe_image]
  exact Set.image_mono hl

omit [NormedAddCommGroup E] in
lemma Fold.map [DecidableEq E] {s : Finset F} {w : ℝ} {f : F → E}
    (h : Fold p (s.image f) w) :
    Fold (p.map f) s w :=
  ⟨h.nonneg, fun hl T => h.bound (map_supp hl f) T⟩

section Price
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

lemma Direct.map (d : Direct C p) {f : F → E} (hf : Isometry f) :
    Direct C (p.map f) where
  rule {X I} _ _ {s L T} hs hl ht := by
    rw [← width_isometry hf]
    refine d.rule (hs.image _) (map_supp hl f) ?_
    intro a ha i j x y hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ht b hb i j x y (hr b rfl)

/-- Pullback by isometry. -/
def Price.pull (P : Price E C) {f : F → E} (hf : Isometry f) : Price F C :=
  (P.rules.map fun x y => (hf.dist_eq x y).le).price (P.direct_book.map hf)

lemma Price.continuous_pull (C : Tariff K) {f : F → E} (hf : Isometry f) :
    Continuous (fun P : Price E C => P.pull hf) :=
  continuous_of_book C ((Book.continuous_map _).comp (continuous_book C))

end Price

/-- Look at prices with sites shifted by e. -/
def Book.shift (p : Book E K) (e : E) := p.map (· + e)

omit [Field K] in
lemma Book.continuous_shift (e : E) : Continuous (fun p : Book E K => p.shift e) :=
  continuous_map _

omit [Field K] in
lemma Book.shift_zero (p : Book E K) : p.shift 0 = p := by
  apply Book.ext
  intro X _ L T
  change p.val (L.map (· + 0)) T = _
  rw [show (· + 0) = (id : E → E) from funext add_zero, L.map_id]

omit [Field K] in
lemma Book.shift_add (p : Book E K) (e f : E) : p.shift (e + f) = (p.shift f).shift e := by
  apply Book.ext
  intro X _ L T
  change p.val (L.map (· + (e + f))) T = p.val ((L.map (· + e)).map (· + f)) T
  rw [← Layout.map_comp]
  simp [Function.comp_def, add_assoc]

lemma Rules.shift (h : Rules C p) (e : E) : Rules C (p.shift e) :=
  h.map (f := (· + e)) fun x y => (dist_add_right x y e).le

open scoped Kronecker

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Shifted price. -/
def Price.shift (P : Price E C) (e : E) := P.pull (isometry_add_right e)

lemma Price.continuous_shift (C : Tariff K) (e : E) :
    Continuous (fun P : Price E C => P.shift e) :=
  continuous_pull _ _

namespace Price

variable {P : Price E C} {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K}
variable {c : WithBot ℝ}

lemma Cost.bound (h : P.Cost L M A c) (T) :
    P.val M (mv A T) ≤ P.val L T + c := by
  let N := Layout.subsingle E Unit
  have h1 : P.val (L.prod N) (fun i => T i.1) = P.val L T :=
    P.rules.val_iso (Equiv.prodUnique X Unit) (by simp [N]) (fun _ => rfl)
  have h2 : P.val (M.prod N) (fun i => mv A T i.1) = P.val M (mv A T) :=
    P.rules.val_iso (Equiv.prodUnique Y Unit) (by simp [N]) (fun _ => rfl)
  rw [← h1, ← h2]
  exact h N (fun i => T i.1)

lemma Cost.mono (h : P.Cost L M A c) {d} (le : c ≤ d) : P.Cost L M A d :=
  fun N T => (h N T).trans (add_le_add le_rfl le)

lemma Cost.kron_one (h : P.Cost L M A c) [DecidableEq Z] (N : Layout E Z) :
    P.Cost (L.prod N) (M.prod N) (A ⊗ₖ (1 : Matrix Z Z K)) c := by
  intro R _ O T
  simp_rw [mv_kron_one]
  let T' : X × (Z × R) → K := fun i => T ((i.1, i.2.1), i.2.2)
  have h1 : P.val ((L.prod N).prod O) T = P.val (L.prod (N.prod O)) T' :=
    P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)
  rw [h1]
  apply le_trans _ (h (N.prod O) T')
  apply le_of_eq
  exact P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)

lemma cost_local (P : Price E C) (ha : IsLocal L M A) :
    P.Cost L M A (C.feeOp A) := by
  intro Z _ N T
  rw [← mv_kron_one]
  exact (P.rules.val_mv (ha.kron (.one N)) T).trans
    (add_le_add le_rfl (C.feeOp_kron_one A))

lemma cost_move (P : Price E C) (N : Layout E Y) (a b : E) [DecidableEq (X × Y)] :
    P.Cost ((Layout.atom a X).prod N) ((Layout.atom b X).prod N) 1
      ↑(dist a b * Real.log (Nat.card X)) := by
  intro Z _ O T
  have e d : P.val (((Layout.atom d X).prod N).prod O) T =
      P.val ((Layout.atom d X).prod (N.prod O)) (T ∘ (Equiv.prodAssoc ..).symm) :=
    P.rules.val_iso (Equiv.prodAssoc ..) (by simp [and_assoc]) (fun _ => rfl)
  simpa only [one_mv, Prod.mk.eta, ← e] using
    P.move (N.prod O) a b (T ∘ (Equiv.prodAssoc ..).symm)

end Price

lemma ExactPrice.cost_free (H : ExactPrice E K) {L : Layout E X} {M : Layout E Y}
    {A} (ha : IsLocal L M A) : H.Cost L M A 0 :=
  Price.Cost.mono (H.cost_local ha) (Tariff.cold_feeOp_nonpos _)

lemma ExactPrice.cost_shift (H : ExactPrice E K)
    {L : Layout E X} {M : Layout E Y} {A c}
    (h : H.Cost L M A c) (e : E) :
    H.Cost (L.map (· + e)) (M.map (· + e)) A c := by
  intro Z _ N T
  let N' := N.map (· - e)
  have hn : N = N'.map (· + e) := by
    rw [← Layout.map_comp, show (· + e) ∘ (· - e) = id by ext; simp, Layout.map_id]
  rw [hn, ← Layout.map_prod, ← Layout.map_prod, H.transl, H.transl]
  exact h N' T

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Core -/
/-!
# Core price utilities

Internal development module, not one of the application APIs.
-/
/-! ### OAI.NumberTheory.HeckeWeil.Flats.Barrier.Bit -/
/-!
# Conversions between bits and nats
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

open ErhDzBsd.NumberTheory.Transcendence Tensor Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View scaleBot)
open scoped Classical

variable {k : ℕ}
variable {X : Type} [Finite X]

/-- nats = bits times log 2. -/
def bit (x : ℝ) : WithBot ℝ := ↑(x * Real.log 2)

lemma logTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)

@[simp] lemma bit_le_bit {x y} : bit x ≤ bit y ↔ x ≤ y := by
  simp [bit, logTwo]

lemma bit_zero : bit 0 = 0 := by simp [bit]

lemma bit_add (x y) : bit (x + y) = bit x + bit y := by
  rw [bit, add_mul, WithBot.coe_add]; rfl

lemma bit_mul (x y) : bit (x * y) = scaleBot x (bit y) := by
  rw [bit, mul_assoc]; rfl

lemma bit_sum {I} [Fintype I] (f : I → ℝ) : bit (∑ i, f i) = ∑ i, bit (f i) := by
  simp [bit, Finset.sum_mul]

lemma clog {n : ℕ} : Real.log n ≤ Nat.clog 2 n * Real.log 2 := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n

variable {K : Type} [Field K] {C : Tariff K}
variable (P : Price (Point k) C)

lemma wire (p q : Point k) [Nonempty X] :
    P.book.vval (joint p q X) 1 = ↑((dist p q + C.c) * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  have e : joint p q X = ghzView {p, q} X := by
    refine View.ext fun _ _ _ => ?_; simp [joint, ghzView]; grind
  rw [e, (P.split (Finset.insert_nonempty ..)).ghz P.rules, Width.pair]
  simp [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_const, Nat.card_eq_fintype_card]

lemma wire_le (p q : Point k) (hc : C.c = 0) :
    P.book.vval (joint p q X) 1 ≤ bit (dist p q * Nat.clog 2 (Nat.card X)) := by
  cases isEmpty_or_nonempty X
  · rw [Subsingleton.elim (1 : X → K) 0, P.rules.vval_zero]; exact bot_le
  · rw [wire, bit, hc, add_zero, mul_assoc, WithBot.coe_le_coe]
    exact mul_le_mul_of_nonneg_left clog dist_nonneg

lemma pi_one {I} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (U : ∀ i, View (Point k) (A i)) :
    P.book.vval (View.pi U) 1 = ∑ i, P.book.vval (U i) 1 := by
  rw [← P.rules.vval_pi U]; congr 1; ext; simp

lemma sum_le {I : Type} [Fintype I] {L : Layout (Point k) X} {s : Finset (Point k)}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {w} (hw : C.pad s ≤ w) (T : I → X → K) {a} (h : ∀ i, P.val L (T i) ≤ bit a) :
    P.val L (∑ i, T i) ≤ bit (a + w * Nat.clog 2 (Nat.card I)) := by
  have hf := (P.fold hs).mono hw
  refine (hf.crude.bound hL T h).trans ?_
  rw [bit_add]
  refine add_le_add le_rfl ?_
  rw [bit, WithBot.coe_le_coe, mul_assoc]
  exact mul_le_mul_of_nonneg_left clog hf.nonneg

lemma add_le {L : Layout (Point k) X} {s : Finset (Point k)}
    (hs : s.Nonempty) (hL : L.supp ⊆ s)
    {w} (hw : C.pad s ≤ w) {T U : X → K} {a}
    (h : P.val L T ≤ bit a) (j : P.val L U ≤ bit a) :
    P.val L (T + U) ≤ bit (a + w) := by
  have H := sum_le P hs hL hw (fun b : Bool => if b then T else U) (a := a)
    (by intro; split <;> assumption)
  simpa [Nat.card_eq_fintype_card, show Nat.clog 2 2 = 1 by decide] using H

lemma width_ball {s : Finset (Point k)} {p : Point k} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ q ∈ s, dist q p ≤ r) :
    width s ≤ 2 * k * r := by
  rw [← Width.isometry (isometry_add_right (-p))]
  simpa [Point] using Width.ball (s := s.image (· + -p)) hr
    (by
      intro _ hx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      simpa [dist_eq_norm_sub, sub_eq_add_neg] using h x hx')

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier
/-! ### OAI.NumberTheory.HeckeWeil.Flats.Barrier.Sound -/
/-!
# Soundness of cold payments
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

open ErhDzBsd.NumberTheory.Transcendence Tensor Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {k : ℕ}
variable {X Y : Type}
variable {V : View (Point k) X} {W : View (Point k) Y}

variable {H : ExactPrice (Point k) ℚ}

/-- Realization by a pure-operation kernel applied to a cheap input. -/
def Trace (H : ExactPrice (Point k) ℚ) (V : View (Point k) X) (f : X → ℚ) (a : ℝ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (U : View (Point k) Z) (T : Z → ℚ) (F : X × Z → ℚ),
    H.book.vval U T ≤ bit a ∧ (V.prod U).Pure F ∧
    ∀ x, (∑ z, T z * F (x, z)) = f x

namespace Trace
variable {f g : X → ℚ} {a b : ℝ}

lemma mono (h : Trace H V f a) (hab : a ≤ b) : Trace H V f b :=
  let ⟨Z, ft, U, T, F, c, p, e⟩ := h
  ⟨Z, ft, U, T, F, c.trans (bit_le_bit.mpr hab), p, e⟩

lemma zero : Trace H V (fun _ => 0) a :=
  ⟨Unit, inferInstance, ⊥, 0, (fun _ => 0), by rw [H.rules.vval_zero]; exact bot_le,
    View.pure_const .., by simp⟩

lemma pure (p : V.Pure f) : Trace H V f 0 :=
  ⟨Unit, inferInstance, ⊥, 1, (fun x => f x.1),
    by rw [H.rules.vval_subsingleton, bit_zero]; simp,
    p.pull (f := Prod.fst) le_sup_left, by simp⟩

lemma mul (h : Trace H V f a) (j : Trace H V g b) :
    Trace H V (fun x => f x * g x) (a + b) := by
  obtain ⟨Z, ft, U, T, F, c, p, e⟩ := h
  obtain ⟨Z', ft', U', T', F', c', p', e'⟩ := j
  refine ⟨Z × Z', inferInstance, U.prod U', tmul T T',
    fun i => F (i.1, i.2.1) * F' (i.1, i.2.2), ?_, ?_, ?_⟩
  · rw [H.rules.vval_tmul, bit_add]; exact add_le_add c c'
  · refine (p.tmul p').pull (f := fun i : X × Z × Z' => ((i.1, i.2.1), (i.1, i.2.2))) ?_
    exact fun _ _ _ r => ⟨⟨r.1, r.2.1⟩, r.1, r.2.2⟩
  · intro x
    simp only [Fintype.sum_prod_type, ← e, ← e', Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun z' _ =>
      mul_mul_mul_comm (T z) (T' z') _ _

lemma pull (h : Trace H V f a) (s : Y → X) (r : V.comap s ≤ W) :
    Trace H W (fun y => f (s y)) a :=
  let ⟨Z, ft, U, T, F, c, p, e⟩ := h
  ⟨Z, ft, U, T, (fun i => F (s i.1, i.2)), c,
    p.pull (f := Prod.map s id) (fun _ _ _ j => ⟨r j.1, j.2⟩), fun y => e (s y)⟩

lemma place (h : Trace H V f a) (p : Point k) (r : ℝ) (hr : 0 < r) :
    Trace H (V.map (fun x => r • x + p)) f (r * a) := by
  obtain ⟨Z, ft, U, T, F, c, j, e⟩ := h
  refine ⟨Z, ft, U.map (fun x => r • x + p), T, F, ?_, ?_, e⟩
  · rw [H.rules.vval_map]
    change H.val (U.layout.map ((· + p) ∘ (r • ·))) _ ≤ _
    rw [Layout.map_comp, H.transl, H.hom _ _ hr, bit_mul]
    exact ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono hr.le c
  · rw [← View.map_prod]; exact j.map _

lemma extend [Finite Y] (h : Trace H V f a) (L : Layout (Point k) Y)
    (s : X → Y) (r : V ≤ L.view.comap s) :
    ∃ g, H.val L g ≤ bit a ∧ ∀ x, g (s x) = f x := by
  obtain ⟨Z, ft, U, T, F, c, j, e⟩ := h
  have p : ((L.prod U.layout).view.comap (Prod.map s U.encode)).Pure F :=
    j.mono fun _ _ _ h => ⟨r h.1, (U.rel_layout_encode ..).mp h.2⟩
  obtain ⟨G, pG, eg⟩ := p.exists_extend
  let A : Matrix Y U.Space ℚ := .of fun y z => G (y, z)
  let := Fintype.ofFinite U.Space
  refine ⟨mv A (U.expand T), ?_, ?_⟩
  · exact (H.rules.mono_mv (L := U.layout) (M := L) (A := A)
      pG (Tariff.cold_feeOp_nonpos A) _).trans c
  · intro x
    rw [mv_apply, Finset.sum_congr rfl (fun _ _ => mul_comm (A (s x) _) _),
      View.expand, View.sum_push_mul, ← e]
    exact Finset.sum_congr rfl fun z _ => congrArg _ (eg (x, z))

lemma realize [Finite Y] (L : Layout (Point k) Y)
    (s : X → Y) (r : L.view.comap s ≤ V)
    (g) (c : H.val L g ≤ bit a) (e : ∀ x, g (s x) = f x) :
    Trace H V f a := by
  let := Fintype.ofFinite Y
  refine ⟨Y, inferInstance, L.view, g, fun i => if i.2 = s i.1 then 1 else 0, ?_, ?_, ?_⟩
  · rw [H.rules.vval_view]; exact c
  · exact View.pure_eq L.separates_view le_sup_right (fun _ _ _ h => r h.1)
  · simp [e]

lemma mix [Finite X] {I : Type} [Fintype I] (g : I → X → ℚ)
    (h : ∀ i, Trace H V (g i) a) (p) (r : ℝ) (nn : 0 ≤ r)
    (rad : ∀ q ∈ V.supp, dist q p ≤ r) :
    Trace H V (fun x => ∑ i, g i x) (a + 8 * k * r * Nat.clog 2 (Nat.card I)) := by
  choose t c e using fun i => (h i).extend V.layout V.encode
    (fun _ _ _ r => (V.rel_layout_encode ..).mp r)
  refine realize V.layout V.encode (fun _ _ _ r => (V.rel_layout_encode ..).mpr r)
    (∑ i, t i) ?_ (by simp [e])
  let s := insert p V.finite_supp.toFinset
  apply sum_le _ (s := s) (Finset.insert_nonempty ..) _ _ t c
  · rw [V.supp_layout]
    exact fun q h => Finset.mem_insert_of_mem (by simpa)
  · have wb := width_ball (s := s) (p := p) nn (by simpa [s, nn])
    suffices width s ≤ 8 * k * r by simpa [Tariff.pad]
    refine wb.trans ?_
    gcongr; norm_num

lemma erase {Z : Type} [Fintype Z] {U : View (Point k) Z} {f : X × Z → ℚ}
    (h : Trace H (V.prod U) f a) (w : H.book.vval U 1 ≤ bit b) :
    Trace H V (fun x => ∑ z, f (x, z)) (a + b) := by
  obtain ⟨Y', ft, W, T, F, c, p, e⟩ := h
  refine ⟨Z × Y', inferInstance, U.prod W, tmul 1 T, F ∘ (Equiv.prodAssoc ..).symm, ?_, ?_, ?_⟩
  · rw [H.rules.vval_tmul, add_comm a, bit_add]; exact add_le_add w c
  · exact p.pull (f := (Equiv.prodAssoc ..).symm) (fun _ _ _ r => ⟨⟨r.1, r.2.1⟩, r.2.2⟩)
  · simp [Fintype.sum_prod_type, ← e]

lemma sound [Finite X] (h : Paid V f a) : Trace H V f a := by
  induction h with
  | mono _ le ih => exact ih.mono le
  | zero => exact zero
  | here _ r => exact pure r.pure
  | mul _ _ i j => exact i.mul j
  | pull _ _ r i => exact i.pull _ r
  | wires _ _ _ ih =>
    apply ih.erase
    rw [pi_one, bit_sum]
    exact Finset.sum_le_sum fun _ _ => wire_le _ _ _ (by simp)
  | mix _ _ _ _ nn rad ih => exact mix _ ih _ _ nn rad
  | place _ _ _ pos ih => exact ih.place _ _ pos

end Trace

/-- A cold payment upper bounds the exact price. -/
lemma bound [Finite X] {L : Layout (Point k) X} {f : X → ℚ} {a : ℝ}
    (h : Paid L.view f a) : H.val L f ≤ bit a :=
  let ⟨_g, c, e⟩ := (Trace.sound (H := H) h).extend L id le_rfl
  funext e ▸ c

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats
abbrev Tip (k : ℕ) := Conjectures.Bsd.PatchUpperFaithfulV3.V3.TipV3 k
def pole {k : ℕ} (t : Tip k) : Point k := Conjectures.Bsd.PatchUpperFaithfulV3.V3.poleV3 t
def railView (k : ℕ) (A : Type) : ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View (Point k) (Tip k → A) :=
  -- bridged via direct definition matching V3.railViewV3
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.pi fun t =>
    ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.View.atom (pole t) A
def returnRail {k : ℕ} {A : Type} (x : Tip k → A) : ℚ :=
  Conjectures.Bsd.PatchUpperFaithfulV3.V3.returnRailV3 x
end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats
/-! ### OAI.NumberTheory.HeckeWeil.Flats.Barrier.Rail -/
/-!
# Price to return rail
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

open ErhDzBsd.NumberTheory.Transcendence Tensor Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (View)
open scoped Classical

variable {A : Type} [Finite A] {n k : ℕ}
variable (hn : Nat.card A = 2 ^ n)

lemma tip_card : Nat.card (Tip k) = 2 * k := by
  simp [Nat.card_eq_fintype_card, Tip]

omit [Finite A] in
include hn in
lemma grid_card : Nat.card ((Tip k → A)) = 2 ^ (2 * k * n) := by
  rw [Nat.card_fun, tip_card, hn, ← pow_mul, mul_comm n]

lemma norm_pole (t : Tip k) : ‖pole t‖ = 1 := by
  simp [pole, Conjectures.Bsd.PatchUpperFaithfulV3.V3.poleV3]
  split <;> simp

lemma dist_pole (i : Fin k) : dist (pole (false, i)) (pole (true, i)) = 2 := by
  norm_num [pole, Conjectures.Bsd.PatchUpperFaithfulV3.V3.poleV3, Real.dist_eq]

/-- Tips at the poles, independent alphabet at each. -/
def deck (k : ℕ) (A : Type) : Layout (Point k) (Tip k → A) :=
  Layout.pi fun t => Layout.atom (pole t) A

lemma view : (deck k A).view = railView k A := rfl

/-- All poles together with the center. -/
def arena (k : ℕ) : Finset (Point k) := insert 0 (Finset.univ.image pole)

lemma arena_ne : (arena k).Nonempty := Finset.insert_nonempty ..

omit [Finite A] in
lemma supp : (deck k A).supp ⊆ arena k := by
  intro p hp
  by_contra h
  obtain ⟨x, y, hxy⟩ := hp
  exact hxy fun t e =>
    (h (e ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem pole (Finset.mem_univ t)))).elim

variable {K : Type} [Field K] {C : Tariff K}
variable (P : Price (Point k) C)

lemma pad (hc : C.c ≤ 1) : C.pad (arena k) ≤ 4 * k + 2 := by
  have card : (arena k).card ≤ 2 * k + 1 := by
    refine (Finset.card_insert_le ..).trans ?_
    exact add_le_add (Finset.card_image_le.trans (by rw [Finset.card_univ,
      ← Nat.card_eq_fintype_card, tip_card])) le_rfl
  have w := Width.ball (s := arena k) (R := 1) (by norm_num) (by
    simp only [arena, Finset.mem_insert, Finset.mem_image]
    rintro _ (rfl | ⟨_, _, rfl⟩)
    · simp
    · exact (norm_pole _).le)
  simp only [Point, finrank_euclideanSpace_fin, mul_one] at w
  unfold Tariff.pad
  have card' : ((arena k).card : ℝ) ≤ 2 * k + 1 := by exact_mod_cast card
  linarith [mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ (arena k).card)]

lemma join (hc : C.c ≤ 1) {a : ℝ} {T U : ((Tip k → A)) → K}
    (hT : P.val (deck k A) T ≤ bit a) (hU : P.val (deck k A) U ≤ bit a) :
    P.val (deck k A) (T + U) ≤ bit (a + (4 * k + 2)) := add_le _ arena_ne supp (pad hc) hT hU

include hn
lemma upper (T : ((Tip k → A)) → K) :
    P.val (deck k A) T ≤ C.mass T + bit (2 * k * n) := by
  have h := (Change.finset_sup Finset.univ _ _ _
    (fun t _ => P.rules.change_copy 0 (pole t) (fun x : (Tip k → A) => x t))).bound T
  have e : Finset.univ.sup (fun t => View.copy (0 : Point k) (fun x : (Tip k → A) => x t)) =
      (Layout.atom 0 ((Tip k → A))).view := by
    refine View.ext fun a x y => ?_; by_cases h : a = 0 <;> simp [h, funext_iff]
  have e' : Finset.univ.sup (fun t => View.copy (pole t) (fun x : (Tip k → A) => x t)) =
      (deck k A).view := by
    refine View.ext fun a x y => ?_; simp [deck]
  rw [e, e', P.rules.vval_view, P.rules.vval_view] at h
  refine h.trans (add_le_add (P.rules.atom_upper ..) ?_)
  rw [bit, WithBot.coe_le_coe]
  simp [norm_pole, hn, Real.log_pow, mul_assoc]

/-- A return rail is a product of diametral wires annotated by the poles. -/
lemma rail (hc : C.c = 0) (φ : ℚ →+* K) :
    P.val (deck k A) (φ ∘ returnRail) = bit (2 * k * n) := by
  have : Nonempty A := (Nat.card_pos_iff.mp (hn ▸ pow_pos (by decide : 0 < 2) n)).1
  let U (i : Fin k) := joint (pole (false, i)) (pole (true, i)) A
  let s (x : Fin k → A) (t : Tip k) := x t.2
  have e : P.book.vval (View.pi U) 1 = P.book.vval (deck k A).view (φ ∘ returnRail) := by
    refine P.rules.vval_embed s
      (fun _ _ h => funext fun i => congrFun h (false, i)) ?_ ?_ ?_
    · intro x _ y _ p; simp [deck, s, U, joint, forall_and]
    · simp [returnRail, Conjectures.Bsd.PatchUpperFaithfulV3.V3.returnRailV3, s]
    · intro y hy
      have rel : ∀ i, y (false, i) = y (true, i) := by
        simpa [returnRail, Conjectures.Bsd.PatchUpperFaithfulV3.V3.returnRailV3] using hy
      refine ⟨fun i => y (false, i), ?_⟩
      ext ⟨b, i⟩
      cases b
      · rfl
      · exact rel i
  rw [P.rules.vval_view, pi_one] at e
  exact e.symm.trans (by
    simp only [U, wire, dist_pole, hc, hn, add_zero, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow, ← WithBot.coe_sum, bit, WithBot.coe_eq_coe]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring)

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier
/-! ### OAI.NumberTheory.HeckeWeil.Flats.Barrier.Adeled -/
/-!
# Adelic obstruction on integral tensors
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open MeasureTheory Filter
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {φ : ∀ v : Place ℚ, Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff v} {t : ℝ} {ht : 0 < t}

variable {v : Place ℚ} {P : Price (Point k) ((φ v).tariff ht)}
variable {X : Type} [Finite X] {L : Layout (Point k) X} {T : X → ℚ}

lemma cost (h : Compatible H (φ v) ht P) :
    P.val L ((φ v).emb ∘ T) ≤ H.val L T + ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).mass ((φ v).emb ∘ T) := by
  rw [Tariff.mass]; exact h.upper ..

lemma mass {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).mass ((φ v).emb ∘ T) ≤ bit (t * z) + ↑(((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).c * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite X
  rw [Tariff.mass_eq, Nat.card_eq_fintype_card]
  apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_le_add_log_card ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).c_nonneg
  intro x
  change ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).charge ‖(φ v).emb (T x)‖ ≤ _
  rw [Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.isom]
  refine (((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).charge_mono (v.abv.nonneg _) (h _)).trans ?_
  rw [Tariff.charge_of_ne _ (by positivity), Real.log_zpow, bit, mul_assoc]
  exact le_rfl

lemma mass_fin (hv : ¬v.IsInf) {z : ℤ} (h : ∀ x, v.abv (T x) ≤ 2 ^ z) :
    ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).mass ((φ v).emb ∘ T) ≤ bit (t * z) := by
  exact (mass h).trans (by rw [((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).c_nonarch hv, zero_mul, WithBot.coe_zero, add_zero])

lemma mass_inf (hv : v.IsInf) {d : ℕ} (hd : Nat.card X = 2 ^ (2 * d)) {z : ℤ}
    (h : ∀ x, |T x| ≤ 2 ^ z) :
    ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).mass ((φ v).emb ∘ T) ≤ bit (t * (z + d)) := by
  have arch (x : ℚ) : v.abv x = (↑|x| : ℝ) := by
    cases v with
    | inf v => change v x = _; simp
    | fin => simp at hv
  refine (mass (z := z) (fun x => by
    rw [arch]
    simpa only [Rat.cast_zpow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr (h x))).trans ?_
  have c : ((Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Coeff.tariff (φ v) ht)).c = t / 2 := ite_eq_left hv
  rw [hd, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, c, bit, bit, ← WithBot.coe_add,
    WithBot.coe_le_coe, Nat.cast_mul, Nat.cast_ofNat]
  exact le_of_eq (by ring)

lemma integral_fin (hv : ¬v.IsInf) (h : Compatible H (φ v) ht P)
    (hi : ∀ x, ∃ n : ℤ, T x = n) :
    P.val L ((φ v).emb ∘ T) ≤ H.val L T := by
  have hm x : v.abv (T x) ≤ 2 ^ (0 : ℤ) := by
    obtain ⟨n, e⟩ := hi x
    rw [e, zpow_zero]
    exact (IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
      (map_neg_eq_map v.abv) (v.isNonarchimedean hv))
  refine (cost h).trans (add_le_of_nonpos_right ?_)
  simpa [bit_zero] using mass_fin (φ := φ) (ht := ht) hv hm

variable (D : Thermal H φ ht)
include D

lemma exists_good (v : Place ℚ) : ∃ P, Compatible H (φ v) ht P :=
  let ⟨P, h⟩ := Filter.nonempty_of_mem (support_ae (D.μ v))
  ⟨P, D.compatible v P h⟩

lemma integral_inf (hi : ∀ x, ∃ n : ℤ, T x = n) {a : ℝ}
    (h : ∀ v : Place ℚ, v.IsInf → ∀ P, Compatible H (φ v) ht P →
      P.val L ((φ v).emb ∘ T) ≤ bit a) :
    H.val L T ≤ bit a := by
  by_contra! bad
  have ne := mt H.val_eq_bot.mpr (ne_bot_of_gt bad)
  have he : ↑(H.real L T) = H.val L T := H.rules.coe_real L ne
  rw [← he, bit, WithBot.coe_lt_coe] at bad
  obtain ⟨_, nn, s⟩ := D.arithmetic L ne
  let f (v) := ∫ P, P.real L ((φ v).emb ∘ T) ∂(D.μ v)
  have le (v) (b : ℝ) (hb : ∀ P, Compatible H (φ v) ht P →
      P.val L ((φ v).emb ∘ T) ≤ ↑b) : f v ≤ b := by
    have nz : (φ v).emb ∘ T ≠ 0 := by
      intro e; apply ne; ext x; apply (φ v).emb.injective; simpa using congrFun e x
    refine (integral_mono_ae (D.integrable v L _) (integrable_const b) ?_).trans (by simp)
    filter_upwards [support_ae (D.μ v)] with P hP
    apply WithBot.coe_le_coe.mp
    exact (P.rules.coe_real L nz).le.trans (hb P (D.compatible v P hP))
  have lt (v : Place ℚ) (hv : v.IsInf) : v.weight * (f v - H.real L T) < 0 :=
    mul_neg_of_pos_of_neg v.weight_pos (sub_neg.mpr ((le v _ (h v hv)).trans_lt bad))
  apply (hasSum_lt _ (lt (.inf (Classical.ofNonempty)) rfl) s hasSum_zero).not_ge nn
  intro v
  by_cases hv : v.IsInf
  · exact (lt v hv).le
  · exact mul_nonpos_of_nonneg_of_nonpos v.weight_pos.le (sub_nonpos.mpr
      (le v _ fun _ hp => (integral_fin hv hp hi).trans he.ge))

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier
/-! ### OAI.NumberTheory.HeckeWeil.Flats.Barrier.Obstruction -/
/-!
# Two-place obstruction
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier

open ErhDzBsd.NumberTheory.Transcendence Arith Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open scoped Classical

variable {k : ℕ} {H : ExactPrice (Point k) ℚ}
variable {φ : ∀ v : Place ℚ, T.Coeff v} {t : ℝ} {ht : 0 < t}
variable {A : Type} [Finite A] {n : ℕ}
variable (hn : Nat.card A = 2 ^ n)


include hn

/--
A cheap trip, even modulo small and divisible errors, is impossible.
Use thermal prices with parameter tuned to the available error bound.
-/
theorem obstruction (D : Thermal H φ ht) {z m : ℕ} {a : ℝ}
    (f : ((Tip k → A)) → ℚ)
    (hnear : ∀ x, Conjectures.Bsd.PatchUpperFaithfulV3.V3.NearV3 z ((returnRail (k := k) (A := A)) x) (f x))
    (hf : ∀ x, |f x| ≤ 2 ^ m)
    (ha : Paid (railView k A) f a)
    (small : t ≤ 1)
    (save : a + t * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2))
    (acc : 3 * (4 * k + 2) ≤ t * (z - k * n)) :
    False := by
  choose d h using hnear
  let g (x : (Tip k → A)) := (2 : ℚ) ^ z * d x
  let u := (returnRail (k := k) (A := A)) - g
  have low (x) : |(u - f) x| ≤ 2 ^ (-(z : ℤ)) := by
    simpa only [Pi.sub_apply, u, g, sub_right_comm ((returnRail (k := k) (A := A)) x)] using h x
  have hi (x) : ∃ n : ℤ, u x = n := by
    have : ∃ n : ℤ, (returnRail (k := k) (A := A)) x = n := by
      unfold returnRail Conjectures.Bsd.PatchUpperFaithfulV3.V3.returnRailV3
      split
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    obtain ⟨n, e⟩ := this
    exact ⟨n - 2 ^ z * d x, by simp [u, g, e]⟩
  let b : ℝ := 2 * k * n - 3 * (4 * k + 2)
  -- At archimedean places, the integral tensor is cheap.
  -- Hence also cheap at the exact price by arithmetic.
  have hx : H.val (deck k A) u ≤ bit (b + (4 * k + 2)) := by
    apply integral_inf D hi
    intro v hv P hp
    have hc : ((T.Coeff.tariff (φ v) ht)).c ≤ 1 := by
      have : ((T.Coeff.tariff (φ v) ht)).c = t / 2 := ite_eq_left hv
      linarith
    have card : Nat.card ((Tip k → A)) = 2 ^ (2 * (k * n)) := by rw [grid_card hn, mul_assoc]
    have eq : (φ v).emb ∘ u = (φ v).emb ∘ f + (φ v).emb ∘ (u - f) := by ext; simp
    rw [eq]
    apply join P hc
    · rw [← view] at ha
      refine (cost hp).trans ((add_le_add (bound ha)
        (mass_inf hv card (z := (m : ℤ)) (by simpa))).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_natCast, Nat.cast_mul]
      exact save
    · refine (upper hn P _).trans ((add_le_add (mass_inf hv card low) le_rfl).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast, Nat.cast_mul]
      unfold b
      linarith
  -- Contradicts full wire price at 2.
  let w : PPlace ℚ 2 := Classical.ofNonempty
  let v := w.place
  have hv : ¬v.IsInf := w.not_isInf
  have hv' : v.abv 2 = 2⁻¹ := by simpa [v] using w.abv_p
  obtain ⟨P, hp⟩ := exists_good D v
  have hc := ((T.Coeff.tariff (φ v) ht)).c_nonarch hv
  have high (x) : v.abv (g x) ≤ 2 ^ (-(z : ℤ)) := by
    rw [show g x = (2 : ℚ) ^ z * d x by rfl, map_mul, map_pow, hv', zpow_neg,
      zpow_natCast, ← inv_pow]
    exact mul_le_of_le_one_right (by positivity)
      (IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v.abv)
      (map_neg_eq_map v.abv) (v.isNonarchimedean hv))
  have cheap : bit (2 * k * n) ≤ bit ((b + (4 * k + 2)) + (4 * k + 2)) := by
    have eq : (φ v).emb ∘ (returnRail (k := k) (A := A)) = (φ v).emb ∘ u + (φ v).emb ∘ g := by ext; simp [u]
    rw [← rail hn P hc (φ v).emb, eq]
    apply join P (by simp [hc])
    · exact (integral_fin hv hp hi).trans hx
    · refine (upper hn P _).trans ((add_le_add (mass_fin hv high) le_rfl).trans ?_)
      rw [← bit_add, bit_le_bit, Int.cast_neg, Int.cast_natCast]
      unfold b
      linarith [show (0 : ℝ) ≤ t * (k * n) by positivity]
  linarith [bit_le_bit.mp cheap]

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.Flats.Barrier
/-! ### OAI.NumberTheory.HeckeWeil.T.Exact.Anchor -/
/-!
# Exact price with height obstruction
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor Arith
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K] [NumberField K]

/-- What we'll need of our exact price: subadditivity in placement and
the height obstruction. The latter: if, given an integral tensor, its
powers are approximated on finitely many places (including archimedean)
by tensors saving a fixed positive price per copy, the approximation
errors can't have negative log-height rate. -/
structure Anchor (H : ExactPrice E K) : Prop where
  subadd {I X : Type} [Finite X] (L : Layout I X) (T : X → K) (f g : I → E) :
    H.real (L.map (f + g)) T ≤ H.real (L.map f) T + H.real (L.map g) T
  height (k : ∀ v : Place K, Coeff v) {t : ℝ} (ht : 0 < t)
    {X : Type} [Finite X] (L : Layout E X) {T : X → K}
    (nz : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (b : Place K → ℝ) {δ : ℝ} (pos : 0 < δ)
    (h : ∃ᶠ n : ℕ in atTop, ∀ v ∈ s, ∃ Z,
      H.val (L.pow n) Z ≤ ↑(n * (H.real L T - δ)) ∧
      ((k v).tariff ht).mass ((k v).emb ∘ (tpow T n - Z)) ≤ ↑(n * b v)) :
    0 ≤ ∑ v ∈ s, v.weight * b v

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Spec -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E]

open TensorPrice
open Topology
open scoped Classical BigOperators

variable {K S : Type} [Field K]

/--
Coarse data for amplification. Boundary sites mapped to the flat,
and a neighborhood for prices on them; β the reference scaffold
expense and C a budget for scaffold size.
-/
structure Outline (H : Price K E) where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → E
  unit : ∃ i j, dist (b i) (b j) = 1
  U : Set (Price K B)
  nhds : U ∈ 𝓝 (H.pull b)
  β : ℝ
  nonneg : 0 ≤ β
  C : ℕ

instance {H : Price K E} (o : Outline H) : Fintype o.B := o.fintype
instance {H : Price K E} (o : Outline H) : Nonempty o.B := o.nonempty

/--
Behavior contracts:
* Sparse scaffold.
* Lower price over T (plus scaffold) on all extensions;
* Matching (up to small costs) upper price over a finite menu L on
  some extension; even with extra boundary sites and reindexing B.
  The error allowances are local, per-tile, and their average is at most 1.
* Rough upper price away from U.
-/
structure Good {H : Price K E} (w : Outline H) (s : S → E) (T : Obj K S)
    (L : Finset (Obj K S)) (d : Device K S w.B) : Prop where
  sparse : (Function.support d.scaffold.val).ncard ≤ 2 ^ (w.C * d.J)
  lower (q : Price K (w.B ⊕ d.X)) : q.pull Sum.inl ∈ w.U →
    d.J * (w.β + H.pull s T - 1) ≤
      q d.scaffold.obj + ∑ i, q (d.place i T)
  upper {B' : Type} [Finite B'] (f : w.B → B') (p : Price K B') : p.pull f ∈ w.U →
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ d.J * (w.β + 1) ∧
      ∃ e : d.Tile → ℝ, (∀ i, 0 ≤ e i) ∧ (∑ i, e i) ≤ (d.N : ℝ) * d.J ∧
        ∀ i, ∀ W ∈ L, d.N * q (d.place i W) ≤ H.pull s W + e i
  rough {B' : Type} (f : w.B → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ d.X), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q d.scaffold.obj ≤ (w.C : ℝ) * d.J * p.width f ∧
        ∀ i W, q (d.place i W) = 0

/--
Square-style amplification ability for a price on the flat.
For any testing placement, object and menu, obtain a boundary
then arbitrarily fine good devices.
-/
def Square (H : Price K E) : Prop :=
  ∀ {S : Type} [Finite S] [Nonempty S] (s : S → E)
    (T : Obj K S) (L : Finset (Obj K S)),
    ∃ w : Outline H, ∀ t : ℕ, ∃ d : Device K S w.B, t ≤ d.N ∧ Good w s T L d

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Base -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E]

open Tensor TensorPrice Set Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K S : Type} [Field K]

/-- Flat and minimal among such. -/
structure Base (H : Price K E) : Prop where
  dist : H.d = dist
  minimal (p : Price K E) : p.d = Dist.dist → (∀ x, p x ≤ H x) → p = H

/-- Positive homogeneity. -/
def Homog [InnerProductSpace ℝ E] (p : Price K E) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ x, p.pull (t • ·) x = t * p x

private lemma minimal {D : Set (Price K S)} (h : IsCompact D) (hne : D.Nonempty) :
    ∃ p ∈ D, ∀ q ∈ D, (∀ x, q x ≤ p x) → q = p := by
  let : PartialOrder (Price K S) :=
    PartialOrder.lift (fun p => OrderDual.toDual p.1) Subtype.val_injective
  obtain ⟨p₀, hp₀⟩ := hne
  refine (zorn_le_nonempty₀ D ?_ p₀ hp₀).elim fun p ⟨_, m⟩ =>
    ⟨p, m.prop, fun _ g k => (m.eq_of_le g k).symm⟩
  intro c hc hc' y hy
  have : Nonempty c := ⟨⟨y, hy⟩⟩
  have := hc'.directedOn.isDirectedOrder
  obtain ⟨p, hp, hp'⟩ := h.exists_mapClusterPt (f := atTop) (u := Subtype.val)
    (le_principal_iff.mpr (mem_map.mpr <| Eventually.of_forall fun x : c => hc x.2))
  refine ⟨p, hp, fun z hz x => ?_⟩
  exact (isClosed_le (Price.continuous_eval x) (continuous_const (y := z x))).mem_of_mapClusterPt
    hp'
    ((eventually_ge_atTop (⟨z, hz⟩ : c)).mono fun _ g => g x)

lemma compact_plane [Geometry K] : IsCompact {p : Price K E | p.d = dist} :=
  Geodesic.proper.isCompact_preimage (isCompact_singleton (x := dist))

lemma base [Geometry K] (seed : ∃ p : Price K E, p.d = dist) : ∃ H : Price K E, Base H :=
  let ⟨H, h, m⟩ := minimal compact_plane seed
  ⟨H, h, m⟩

section
variable [InnerProductSpace ℝ E]

lemma Homog.place {p : Price K E} (h : Homog p) {t : ℝ} (ht : 0 ≤ t)
    (v : S → E) (x) : p.pull (fun i => t • v i) x = t * p.pull v x := by
  rw [show (fun i => t • v i) = (t • ·) ∘ v from rfl, Price.pull_comp]
  exact h _ ht (Obj.map v x)

private def zoom (p : Price K E) {t : ℝ} (ht : 0 < t) :=
  (p.pull (t • ·)).scale t⁻¹ (by positivity)

private lemma zoom_d {p : Price K E} (h : p.d = dist) {t : ℝ} (ht : 0 < t) :
    (zoom p ht).d = dist := by
  funext x y
  rw [zoom, Price.d_scale, Price.d_pull, h, dist_smul₀, Real.norm_of_nonneg ht.le,
    inv_mul_cancel_left₀ ht.ne']

section
variable [Laws] [Geometry K] {p : Price K E}

private lemma convex (h : p.d = dist) (f g : S → E)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x) :
    p.pull (fun i => (1 - t) • f i + t • g i) x ≤
      (1 - t) * p.pull f x + t * p.pull g x := by
  refine Geodesic.joint p f g _ ht (fun i => ?_) x
  rw [h, ← AffineMap.lineMap_apply_module]
  constructor
  · rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  · rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

private lemma zoom_le (h : p.d = dist) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1)
    (x) : zoom p ht x ≤ p x := by
  rw [zoom, Price.scale_apply, inv_mul_le_iff₀ ht]
  have g := convex h (fun _ => 0) id ⟨ht.le, hle⟩ x
  rw [Geodesic.pull_id, show p.pull (fun _ => 0) x = 0 from Laws.colocate ..] at g
  simpa only [mul_zero, smul_zero, zero_add, id_eq] using g

omit [Geometry K] in
private lemma homogeneous (h : ∀ {t : ℝ} (ht : 0 < t), t ≤ 1 → zoom p ht = p) : Homog p := by
  have small (t : ℝ) (ht : 0 < t) (hle : t ≤ 1) (x) :
      p.pull (t • ·) x = t * p x := by
    rw [← inv_mul_eq_iff_eq_mul₀ ht.ne']
    exact congrArg (fun q : Price K E => q x) (h ht hle)
  intro t ht x
  rcases ht.eq_or_lt with rfl | ht
  · simp only [zero_smul, zero_mul]; exact Laws.colocate ..
  rcases le_total t 1 with le | le
  · exact small t ht le x
  have g := small t⁻¹ (by positivity) (inv_le_one_of_one_le₀ le) (Obj.map (t • ·) x)
  rw [Price.pull_apply, Obj.map_map, show ((t⁻¹ • ·) ∘ (t • ·)) = id from
    funext fun _ => inv_smul_smul₀ ht.ne' _, Obj.map_id] at g
  exact (inv_mul_eq_iff_eq_mul₀ ht.ne').mp g.symm

lemma Base.homog (h : Base p) : Homog p :=
  homogeneous fun ht hle => h.minimal _ (zoom_d h.dist ht) (zoom_le h.dist ht hle)

end
end

/-! ### Finite test for minimality -/

/-- Placement already large enough to certify the needed lower bound,
using a finite test list. -/
def Certified (H : Price K E) (v : S → E) (T : Obj K S)
    (L : Finset (Obj K S)) (η : ℝ) : Prop :=
  ∀ q : Price K S,
    (∀ i j, |q.d i j - dist (v i) (v j)| ≤ η) →
    (∀ x ∈ L, q x ≤ H.pull v x + η) →
    H.pull v T - 1 / 8 ≤ q T

private lemma compactness [Geometry K] {H : Price K E} (h : Base H)
    (tgt : Obj K E) :
    ∃ (A : Finset E) (B : Finset (Obj K E)) (η : ℝ), 0 < η ∧ η ≤ 1 / 4 ∧
      ∀ p : Price K E,
        (∀ a ∈ A, ∀ b ∈ A, |p.d a b - dist a b| ≤ η) →
        (∀ x ∈ B, p x ≤ H x + η) → H tgt - 1 / 8 ≤ p tgt := by
  by_contra! bad
  -- Take a sufficiently fine net of counterexamples.
  let J := Finset E × Finset (Obj K E) × ℕ
  let F : Ultrafilter J := Ultrafilter.of (atTop ×ˢ (atTop ×ˢ atTop))
  have f : (F : Filter J) ≤ atTop ×ˢ (atTop ×ˢ atTop) := Ultrafilter.of_le _
  have ta : Tendsto (fun i : J => i.1) F atTop := tendsto_fst.mono_left f
  have tb : Tendsto (fun i : J => i.2.1) F atTop :=
    (tendsto_fst.comp tendsto_snd).mono_left f
  have tn : Tendsto (fun i : J => i.2.2) F atTop :=
    (tendsto_snd.comp tendsto_snd).mono_left f
  let η (i : J) : ℝ := min (1 / (i.2.2 + 1 : ℝ)) (1 / 4)
  choose p hd hb hlo using fun i : J =>
    bad i.1 i.2.1 (η i) (by unfold η; positivity) (min_le_right ..)
  have lim : Tendsto η F (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat.comp tn).min
      (tendsto_const_nhds (x := (1 : ℝ) / 4))
    rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 4)] at this
  -- Compactness via distance projection being proper.
  have limd : Tendsto Price.d (F.map p : Filter (Price K E)) (𝓝 dist) := by
    refine tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b =>
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
        dist_nonneg) ?_ lim))
    filter_upwards [ta.eventually (eventually_finset_mem_atTop a),
      ta.eventually (eventually_finset_mem_atTop b)] with i ha hb'
    exact hd i a ha b hb'
  obtain ⟨q, hq, lq⟩ := Geodesic.proper.ultrafilter_le_nhds_of_tendsto limd
  have l (x) := ((Price.continuous_eval x).tendsto q).comp (show Tendsto p F (𝓝 q) from lq)
  have eq : q = H := by
    refine h.minimal q hq fun x => ?_
    rw [← add_zero (H x)]
    refine le_of_tendsto_of_tendsto (l x) (tendsto_const_nhds.add lim) ?_
    filter_upwards [tb.eventually (eventually_finset_mem_atTop x)] with i hi
    exact hb i x hi
  have low := le_of_tendsto' (l tgt) fun i => (hlo i).le
  rw [eq] at low
  linarith only [low]

lemma Base.certified [Geometry K] {H : Price K E} (h : Base H) [Finite S]
    (s : S → E) (T : Obj K S) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (v : ι → E) (k : S → ι),
      v ∘ k = s ∧ ∃ L η, 0 < η ∧ η ≤ 1 / 4 ∧ Certified H v (Obj.map k T) L η := by
  obtain ⟨A, B, η, hη, le, g⟩ := compactness h (Obj.map s T)
  let D := insert (0 : E) (range s ∪ A ∪ ⋃ x ∈ B, x.supp)
  have hd : D.Finite :=
    (((finite_range s).union A.finite_toSet).union (B.finite_toSet.biUnion
      fun x _ => x.finite_supp)).insert _
  have : Nonempty D := ⟨⟨0, mem_insert ..⟩⟩
  let v : D → E := Subtype.val
  let f := Function.invFun v
  have e {a} (ha : a ∈ D) : v (f a) = a := Function.invFun_eq ⟨⟨_, ha⟩, rfl⟩
  have vk : v ∘ (f ∘ s) = s :=
    funext fun i => e (.inr (.inl (.inl (mem_range_self i))))
  refine ⟨D, hd.fintype, this, v, f ∘ s, vk, B.image (Obj.map f), η, hη, le, ?_⟩
  intro q dq test
  rw [Price.pull_apply, Obj.map_map, vk, ← Obj.map_map]
  refine g (q.pull f) ?_ ?_
  · intro a ha b hb
    specialize dq (f a) (f b)
    rw [e (.inr (.inl (.inr ha))), e (.inr (.inl (.inr hb)))] at dq
    rwa [Price.d_pull]
  · intro x hx
    specialize test _ (Finset.mem_image_of_mem _ hx)
    have eq : EqOn (v ∘ f) id x.supp :=
      fun _ hi => e (.inr (.inr (mem_iUnion₂_of_mem hx hi)))
    rw [Price.pull_apply, Obj.map_map, Obj.map_congr eq, Obj.map_id] at test
    exact test

/-! ### Reduction to certified placement -/

variable {ι B : Type}

lemma Good.reindex {H : Price K E} {w : Outline H}
    {v : ι → E} {k : S → ι} {T : Obj K S} {L : Finset (Obj K S)}
    {L' : Finset (Obj K ι)} {d : Device K ι w.B}
    (g : Good w v (Obj.map k T) L' d)
    (h : ∀ x ∈ L, Obj.map k x ∈ L') :
    Good w (v ∘ k) T L (d.reindex k) where
  sparse := g.sparse
  lower q hq := by
    have := g.lower q hq
    simp_rw [Device.place_map] at this
    rw [Price.pull_comp]
    exact this
  upper f p hp := by
    obtain ⟨q, eq, bound, e, nn, le, tile⟩ := g.upper f p hp
    refine ⟨q, eq, bound, e, nn, le, fun i x hx => ?_⟩
    specialize tile i _ (h x hx)
    rw [Device.place_map] at tile
    rw [Price.pull_comp]
    exact tile
  rough f p := by
    obtain ⟨q, eq, bound, tile⟩ := g.rough f p
    refine ⟨q, eq, bound, fun i x => ?_⟩
    rw [← Device.place_map]
    exact tile ..

/-- Data after enlarging placement. -/
structure Challenge (K ι : Type) [Field K] where
  H : Price K E
  base : Base H
  v : ι → E
  T : Obj K ι
  L : Finset (Obj K ι)
  target : T ∈ L
  η : ℝ
  pos : 0 < η
  le : η ≤ 1 / 4
  cert : Certified H v T L η

/-- Arbitrarily fine devices in reply. -/
def Challenge.Won (c : Challenge (E := E) K ι) : Prop :=
  ∃ w : Outline c.H, ∀ t : ℕ, ∃ d : Device K ι w.B, t ≤ d.N ∧ Good w c.v c.T c.L d

lemma reduction [Geometry K]
    (win : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (c : Challenge (E := E) K ι), c.Won)
    {H : Price K E} (h : Base H) : Square H := by
  intro S _ _ s T L
  obtain ⟨ι, _, _, v, k, rfl, B, η, pos, le, cert⟩ := h.certified s T
  let M := insert (Obj.map k T) (B ∪ L.image (Obj.map k))
  let c : Challenge (E := E) K ι :=
    ⟨H, h, v, Obj.map k T, M, Finset.mem_insert_self .., η, pos, le,
      fun q g e => cert q g (fun x hx => e x
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)))⟩
  obtain ⟨w, p⟩ := win c
  refine ⟨w, fun t => ?_⟩
  obtain ⟨d, large, good⟩ := p t
  exact ⟨d.reindex k, large, good.reindex fun x hx => Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Basic -/
/-!
# Tensor spectra and spectral spaces

A tensor layout records coordinate equality at each site. Tensor objects are taken up to local
reindexing and all zero tensors are identified. Logarithmic prices use a dummy value at zero.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S X : Type} [Field K]

/-- Site s can read the label j of a piece of ∑ tⱼ: the pieces
are locally disjoint. (As in Tensor.Flat.Profile.Block.) -/
def Reads {J : Type} (L : Layout S X) (t : J → X → K) (s : S) : Prop :=
  ∀ j k x y, t j x ≠ 0 → t k y ≠ 0 → L.rel s x y → j = k

/-- Append label legs at the sites b(i). -/
abbrev stamp {J I : Type} [Finite X] [Fintype J] [Finite I]
    (L : Layout S X) (t : J → X → K) (b : I → S) : Raw K S :=
  Raw.of (L.prod (Layout.shared b J)) (∑ j,
    tmul (t j) (fun y => if y = fun _ => j then 1 else 0))

/-- Spectral point. For finite nonempty S. Direct sums via any choice
of separated blocks in coordinates. -/
structure IsPoint (f : Obj K S → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  zero : f 0 = 0
  one : f 1 = 1
  res {x y} : x.Res y → f y ≤ f x
  mul (x y) : f (x*y) = f x * f y
  direct {J X : Type} [Fintype J] [Finite X] (L : Layout S X)
    (t : J → X → K) (h : ∀ s, Reads L t s) :
    f (Raw.of L (∑ j, t j)).obj = ∑ j, f (Raw.of L (t j)).obj

def Point (K S : Type) [Field K] := {f : Obj K S → ℝ // IsPoint f}

instance : TopologicalSpace (Point K S) := by unfold Point; infer_instance
instance : CoeFun (Point K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

/-- Scaled price on finite sites (logs in bits). -/
def Scaled (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

/-- Sys on arbitrary site set S: compatible scaled prices on
finite subsets. Using one price on placed tensors is convenient:
no change upon insertion/removal of trivial factors. -/
def IsRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, Scaled (fun x => p (Obj.map (Subtype.val : s → S) x))

/-- A spectral space is a metric space with such rates, d = dist. -/
def Rates (K S : Type) [Field K] := {p : Obj K S → ℝ // IsRates p}

instance : TopologicalSpace (Rates K S) := by unfold Rates; infer_instance
instance : CoeFun (Rates K S) (fun _ => Obj K S → ℝ) := ⟨Subtype.val⟩

def Rates.d (p : Rates K S) (a b : S) : ℝ :=
  p (Raw.edge K a b (Fin 2)).obj

def Rates.width (p : Rates K S) {I : Type} [Finite I] (g : I → S) : ℝ :=
  p (Raw.label K g (Fin 2)).obj

/-- Positive homogeneity under dilation. -/
def ConeRates [SMul ℝ S] (p : Obj K S → ℝ) : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ x, p (Obj.map (r • ·) x) = r * p x

/-- Soft max law for a function on tensors, expressed in exponential
coordinates (e.g., ρ = exp(price) if using nats). Scale 0 includes empty max = 0. -/
def SoftEq {J : Type} [Fintype J] (w y : ℝ) (x : J → ℝ) : Prop :=
  if 0 < w then y ^ w⁻¹ = ∑ j, x j ^ w⁻¹
  else ∀ b : ℝ, y ≤ b ↔ 0 ≤ b ∧ ∀ j, x j ≤ b

/-- Plane price minimality and homogeneity. On a modular
price in bits. The minimality test does *not* require homogeneity
of the dominated price. -/
structure MinimalPrice (p : Price K Plane) : Prop where
  d : p.d = dist
  cone : ConeRates (p : Obj K Plane → ℝ)
  least (q : Price K Plane) (hq : q.d = dist) (h : ∀ x, q x ≤ p x) : q = p

def expPrice (p : Obj K S → ℝ) (x : Obj K S) : ℝ := if x = 0 then 0 else Real.exp (p x)

/-- The four profile conditions on H. Nonzero scalar
invariance already follows from restriction-monotonicity. -/
structure Exact (p : Obj K Plane → ℝ) : Prop where
  zero : p 0 = 0
  res {x y} : x.Res y → y ≠ 0 → p y ≤ p x
  cone : ConeRates p
  mul {x y} : x ≠ 0 → y ≠ 0 → p (x*y) = p x + p y
  direct {J X : Type} [Fintype J] [Finite X]
    (s : Finset Plane) (hs : s.Nonempty)
    (L : Layout Plane X) (hL : L.supp ⊆ s) (t : J → X → K)
    (h : ∀ a ∈ s, Reads L t a) :
    SoftEq (Flat.width s) (expPrice p (Raw.of L (∑ j, t j)).obj)
      (fun j => expPrice p (Raw.of L (t j)).obj)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.PriceLaws -/
/-!
# Interfaces for rates

* `PriceCorrespondence` ordinary spectra identification. In particular
  outside number fields: the dual ticket formalism of TensorPrice gives
  exactly rates.
* `PriceHull` joint convexity & CAT hull on TensorPrice prices.
* `LabelCopyBound` copying on TensorPrice prices (infinite fields).
* `Recession` dilation limits on a flat.
* `RankLine` existence of the line for TensorPrice prices.

These don't depend on knowing existence of flat prices above dimension 1.
(This matters for one application.)

Also:

* `ProfileSpan` identifies with an earlier plane convention.
* `Planar` existence of floor price.

For more API on TensorPrice prices also try TensorPrice.Labels onwards. In
particular, if trying *not* to invoke existence of the plane, don't
use TensorPrice.Laws (which includes the plane);
e.g., TensorPrice.AsymptoticOrder.of_prices instead of Laws.compare.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Ordinary prices: TensorPrice.Prices give rates; no difference at
all outside number fields. Can even extend rates to such fields. -/
class PriceCorrespondence : Prop where
  rates {K S : Type} [Field K] (p : Price K S) : IsRates (p : Obj K S → ℝ)

  price {K S : Type} [Field K] (h : ¬ NumberField K) (p : Rates K S) :
    IsPrice (p : Obj K S → ℝ)

  lift {K F S : Type} [Field K] [Field F] (σ : K →+* F)
    (h : ¬ NumberField F) (p : Rates K S) :
    ∃ q : Price F S, ∀ x, q (Obj.base σ x) = p x

  base {K F S : Type} [Field K] [Field F] (σ : K →+* F) (p : Rates F S) :
    IsRates (fun x => p (Obj.base σ x))

  pull {K S T : Type} [Field K] (p : Rates K T) (f : S → T) :
    IsRates (fun x => p (Obj.map f x))

  direct {K S X I J : Type} [Field K] [Finite X] [Finite I] [Nonempty I] [Fintype J]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (g : I → S)
    (supp : L.supp ⊆ Set.range g)
    (read : ∀ i, Reads L t (g i)) :
    SoftEq (p.width g) (p.ρ (Raw.of L (∑ j, t j)).obj) (fun j => p.ρ (Raw.of L (t j)).obj)

/-- CAT(0) geometry. -/
class PriceHull : Prop where
  hull {K S : Type} [Field K] (p : Price K S) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Price K T) (f : S → T),
      q.d = dist ∧ q.pull f = p

  joint {K S T : Type} [Field K] (p : Price K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i))
    (hg : ∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) :
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

/-- Copy cost. -/
class LabelCopyBound : Prop where
  copy {K S X J A B : Type} [Field K] [Infinite K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Finite B] [Nonempty A]
    (p : Price K S)
    (L : Layout S X) (t : J → X → K) (a : A → S) (b : B → S)
    (read : ∀ i, Reads L t (a i)) :
    p (stamp L t b).obj ≤ p (Raw.of L (∑ j, t j)).obj +
      (p.width (Sum.elim a b) - p.width a) * bits J

open Filter Topology

/-- Translation and dilation. -/
class Recession : Prop where
  translate {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (v : E) (x : Obj K E) :
    p (Obj.map (· + v) x) = p x
  ratio {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) (x : Obj K E) :
    MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)
  up {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, p x ≤ q x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))
  down {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Price K E) (hp : p.d = dist) :
    ∃ q : Price K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, q x ≤ p x) ∧
      ∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) (𝓝[>] 0) (𝓝 (q x))

class RankLine : Prop where
  line (K : Type) [Field K] : ∃ p : Price K ℝ, p.d = dist

/-- Plane calibration. -/
class ProfileSpan : Prop where
  price (v : Flat.Profile) (hv : v.Tight) :
    ∃ p : Price ℂ Plane, p.d = dist ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t
  profile (p : Price ℂ Plane) (hd : p.d = dist) :
    ∃ v : Flat.Profile, v.Tight ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → ℂ),
        p.ρ (Raw.of L t).obj = v.ρ L t

  restrict {K : Type} [Field K] (σ : K →+* ℂ)
    (v : Flat.Profile) (hv : v.Tight) (hc : ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.Score.Conic v) :
    ∃ p, Exact p ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))
  extend {K : Type} [Field K] (σ : K →+* ℂ)
    (p : Obj K Plane → ℝ) (h : Exact p) :
    ∃ v : Flat.Profile, v.Tight ∧ ErhDzBsd.NumberTheory.Transcendence.PeriodRelations.Score.Conic v ∧
      ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) (t : X → K),
        p (Raw.of L t).obj = Real.log (v.ρ L (σ ∘ t))

  nats {K : Type} [Field K] (p : Price K Plane)
    (h : p.d = dist) (hc : ConeRates (p : Obj K Plane → ℝ)) :
    Exact (fun x => p x * Real.log 2)

class Planar : Prop where
  plane (K : Type) [Field K] [NumberField K] : ∃ p : Price K Plane, MinimalPrice p

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.ExactProfile -/
/-! Further backing for `Exact`. -/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

def ExactProfile : Prop :=
  ∀ {K : Type} [Field K] (H : Obj K Plane → ℝ),
    Exact H ↔ ∃ p : Rates K Plane, p.d = dist ∧
      ConeRates (p : Obj K Plane → ℝ) ∧
      ∀ x, p x * Real.log 2 = H x

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Patch -/
/-!
# Theorem 4.2

Also the whole-flat specialization on TensorPrice prices.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- In any ordinary system, on an isometrically embedded convex region,
width equals normalized Gaussian width. -/
def FlatLaw : Prop :=
  ∀ {K S E : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E]
    (p : Rates K S)
    (C : Set E), Convex ℝ C →
    ∀ (f : C → S), (∀ x y, p.d (f x) (f y) = dist x y) →
    ∀ {I : Type} [Fintype I] (g : I → C),
      p.width (f ∘ g) = W (Finset.univ.image (fun i => (g i : E)))

class Patch : Prop where
  width {K E I : Type} [Field K]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [DecidableEq E] [Fintype I]
    (p : Price K E) (h : p.d = dist) (g : I → E) :
    p.width g = W (Finset.univ.image g)

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.CopyLaw -/
/-!
# Copy cost, triangle, and dilations

Corollary 4.1, Lemma 4.3, and the prose on translations/dilations.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

/-- Corollary 4.1, allowing repeated sites.
In the entropy display we sum also the mass-zero terms,
using L4's real log and our real-price convention. -/
def CopyLaw : Prop :=
  ∀ {K S X J A : Type} [Field K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K) (a : A → S),
    (∀ i, Reads L t (a i)) →
    let h := p (Raw.of L (∑ j, t j)).obj
    (∀ {B : Type} [Finite B] (b : B → S),
      p (stamp L t b).obj ≤ h + (p.width (Sum.elim a b) - p.width a) * bits J) ∧
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 < w j → t j ≠ 0) →
      ∑ j, w j = 1 →
      p.width a * (-(∑ j, w j * Real.logb 2 (w j))) +
        ∑ j, w j * p (Raw.of L (t j)).obj ≤ h)

/-- Lemma 4.3. -/
def TriangleWidthLaw : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S) (a : Fin 3 → S),
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)

open Filter Topology

/-- The limit at infinity. We also record persistence of comparisons
that hold at every placement in the flat. -/
def DilationLaw : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist →
    (∀ (v : E) (x : Obj K E), p (Obj.map (· + v) x) = p x) ∧
    (∀ x : Obj K E, MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)) ∧
    ∃ q : Rates K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, ∀ r : ℝ, 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y))

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Layout -/
/-!
# Layout dictionary

For reading various statements on tensors, including those in the
preexisting TensorPrice convention. See `ArrayLaws`.

We read “tensor” literally in specified bases. Legs are finite-dimensional,
so based on finite alphabets. Local maps are matrices in specified bases.

* The type X enumerates joint coordinate indices. A layout gives
  equality tests on local indices. One can give the exact alphabet
  presentation (`Frame`); this also lets one disambiguate on empty
  tensor formats, where individual alphabets might not be determined.
* A local matrix can be read directly on X: giving just what's used,
  namely entries at local indices of joint indices. The condition
  is `Layout.At`.
* `Factors`: a family of such matrices, or similarly a family
  of local factors of a tensor. See also `Layout.Pure`.

Builds on tensor library (`ErhDzBsd.NumberTheory.Transcendence/Tensor/Layout` etc.).
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor

variable {S X Y K : Type}

structure Factors (K : Type) (L : Layout S X) where
  entry : S → X → K
  at_leg (s : S) : L.At s (entry s)

variable {L : Layout S X} {M : Layout S Y}

/-- Their product. -/
def Factors.val [Fintype S] [CommMonoid K] (f : Factors K L) (x : X) : K :=
  ∏ s, f.entry s x

def Factors.map {K' : Type} (f : Factors K L) (g : K → K') : Factors K' L where
  entry s x := g (f.entry s x)
  at_leg s := (f.at_leg s).then_apply g

/-- One matrix per site. -/
abbrev LegMaps (K : Type) (L : Layout S X) (M : Layout S Y) :=
  Factors K (L.prod M)

/-- Applying matrices: restriction X→Y. -/
def send [Fintype S] [Fintype X] [CommSemiring K]
    (f : LegMaps K L M) (t : X → K) (y : Y) :=
  ∑ x, t x * f.val (x,y)

/-- Giving the coordinate presentation. -/
def Frame (L : Layout S X) {A : S → Type} (e : X → ∀ s, A s) : Prop :=
  Function.Bijective e ∧ ∀ s x x', L.rel s x x' ↔ e x s = e x' s

/-- One leg at each site. -/
abbrev cart (A : S → Type) := Layout.pi (fun s => Layout.atom s (A s))

class ArrayLaws : Prop where
  cartesian {S : Type} (A : S → Type) : Frame (cart A) id

  available {S X : Type} [Nonempty S] [Finite X] (L : Layout S X) :
    ∃ (A : S → Type) (e : X → ∀ s, A s), (∀ s, Finite (A s)) ∧ Frame L e

  product {S X Y : Type} {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s} :
    Frame L e → Frame M f → Frame (L.prod M) (fun i s => (e i.1 s, f i.2 s))

  pi {S I : Type} {X : I → Type} {A : I → S → Type}
    {L : ∀ i, Layout S (X i)} {e : ∀ i, X i → ∀ s, A i s}
    (he : ∀ i, Frame (L i) (e i)) :
    Frame (Layout.pi L) (fun x s i => e i (x i) s)

  group {S T X : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (f : S → T) :
    Frame (L.map f) (fun x t (s : {s // f s = t}) => e x s.val)

  /-- Relabeling, when the alphabets are determined. -/
  relabel {S X Y : Type} [Nonempty X] {L : Layout S X} {M : Layout S Y}
    {A B : S → Type} {e : X → ∀ s, A s} {f : Y → ∀ s, B s}
    (he : Frame L e) (hf : Frame M f) (g : X ≃ Y) :
    L.Local M g ↔ ∀ s, ∃ h : A s ≃ B s, ∀ x, h (e x s) = f (g x) s

  /-- Local factors = matrices (or vectors).
  Can even control a predicate on all entries (including over empty joint formats). -/
  entry {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (z : K) (s : S) (P : K → Prop) (hz : P z)
    (u : X → K) :
    L.At s u ∧ (∀ x, P (u x)) ↔
      ∃ v : A s → K, (∀ i, P (v i)) ∧ ∀ x, u x = v (e x s)
  from_leg {S X K : Type} {L : Layout S X} {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) (v : A s → K) : L.At s (fun x => v (e x s))

  pure {S X K : Type} [Fintype S] [Nonempty S] [CommMonoid K]
    (L : Layout S X) (t : X → K) :
    L.Pure t ↔ ∃ f : Factors K L, t = f.val

  res {S X Y K : Type} [Fintype S] [Nonempty S] [Fintype X] [CommSemiring K]
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    L.Res t M u ↔ ∃ f : LegMaps K L M, u = send f t

  /-- Support = nontrivial sites, when alphabets are determined. -/
  supp {S X : Type} [Nonempty X] {L : Layout S X}
    {A : S → Type} {e : X → ∀ s, A s}
    (he : Frame L e) (s : S) :
    s ∈ L.supp ↔ Nontrivial (A s)
  finite {S X : Type} [Finite X] (L : Layout S X) : L.supp.Finite

  /-- Crossing to specified site subset; map back to insert unit legs. -/
  onSet {S X : Type} (L : Layout S X) (D : Set S) (hd : D.Nonempty)
    (h : L.supp ⊆ D) :
    ∃ L' : Layout D X, L = L'.map Subtype.val

  pure_map {S T X K : Type} [Nonempty S] [CommMonoid K] {f : S → T}
    (hf : Function.Injective f) (L : Layout S X) (t : X → K) :
    (L.map f).Pure t ↔ L.Pure t

  res_map {S T X Y K : Type} [Nonempty S] [CommSemiring K] {f : S → T}
    (hf : Function.Injective f)
    (L : Layout S X) (M : Layout S Y) (t : X → K) (u : Y → K) :
    (L.map f).Res t (M.map f) u ↔ L.Res t M u

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Semiring -/
/-!
# The tensor semiring

Encoding 'up to mutual restriction' and the spectrum definition.
Tokens are tensors up to that relation.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

def mutualSetoid (K S : Type) [Field K] : Setoid (Obj K S) where
  r x y := x.Res y ∧ y.Res x
  iseqv := ⟨fun _ => ⟨.refl _,.refl _⟩, And.symm,
    fun h h' => ⟨h.1.trans h'.1,h'.2.trans h.2⟩⟩

def TensorClass (K S : Type) [Field K] := Quotient (mutualSetoid K S)

def tensorClass : Obj K S → TensorClass K S := Quotient.mk _

section Disjoint

/-! The literal direct sum on coordinate arrays:
alphabet at each site the tagged disjoint union of alphabets.
Data `block`: the special case with tags all j.
-/

variable {J : Type} (A : J → S → Type)

def embedBlock (j : J) (x : ∀ s, A j s) : ∀ s, Σ j, A j s :=
  fun s => ⟨j, x s⟩

def block (j : J) (t : (∀ s, A j s) → K) :
    (∀ s, Σ j, A j s) → K :=
  Function.extend (embedBlock A j) t 0

end Disjoint

/-- Blocking distinct summands gives readable pieces; padding a summand
doesn't change its token. -/
structure ReadingRules (K S : Type) [Field K] [Finite S] : Prop where
  embed {J : Type} (A : J → S → Type) (j : J) (t : (∀ s, A j s) → K) :
    (∀ x, block A j t (embedBlock A j x) = t x) ∧
    (∀ y ∉ Set.range (embedBlock A j), block A j t y = 0)
  pad {J : Type} [Finite J] (A : J → S → Type) [∀ j s, Finite (A j s)]
    (j : J) (t : (∀ s, A j s) → K) :
    tensorClass (Raw.of (cart _) (block A j t)).obj = tensorClass (Raw.of (cart _) t).obj
  reads {J : Type} (A : J → S → Type) (t : ∀ j, (∀ s, A j s) → K) (s : S) :
    Reads (cart _) (fun j => block A j (t j)) s
  exists_rep {J : Type} [Finite J] (x : J → TensorClass K S) :
    ∃ (X : Type) (_ : Finite X) (L : Layout S X) (t : J → X → K),
      (∀ s, Reads L t s) ∧ ∀ j, tensorClass (Raw.of L (t j)).obj = x j

/-- Zero, unit, direct sums and products are the semiring operations. -/
structure TensorClassOps (K S : Type) [Field K] [Finite S] [CommSemiring (TensorClass K S)] : Prop where
  zero : tensorClass 0 = (0 : TensorClass K S)
  one : tensorClass 1 = (1 : TensorClass K S)
  mul (x y : Obj K S) : tensorClass (x*y) = tensorClass x * tensorClass y
  direct {J X : Type} [Fintype J] [Finite X]
    (L : Layout S X) (t : J → X → K) (_ : ∀ s, Reads L t s) :
    tensorClass (Raw.of L (∑ j, t j)).obj = ∑ j, tensorClass (Raw.of L (t j)).obj
  diag (A : Type) [Fintype A] :
    tensorClass (Raw.label K id A).obj = (Fintype.card A : TensorClass K S)

  copies (x : Obj K S) (n : ℕ) :
    tensorClass ((Raw.label K id (Fin n)).obj * x) = n • tensorClass x

open scoped NNReal

/-- Spectrum equivalence formulated by evaluations;
pointwise on all tokens is pointwise on all representatives. -/
class SemiringSpectrum : Prop where
  reading (K S : Type) [Field K] [Finite S] [Nonempty S] : ReadingRules K S
  exists_semiring (K S : Type) [Field K] [Finite S] [Nonempty S] :
    ∃ _ : CommSemiring (TensorClass K S), TensorClassOps K S
  spectrum {K S : Type} [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) (f : Obj K S → ℝ) :
    IsPoint f ↔ ∃ g : TensorClass K S →+* ℝ≥0,
      (∀ x, f x = g (tensorClass x)) ∧
      ∀ x y : Obj K S, x.Res y → g (tensorClass y) ≤ g (tensorClass x)

def tensorRank [Finite S] (x : Obj K S) : ℕ :=
  sInf {n | (Raw.label K id (Fin n)).obj.Res x}

/-- Rank characterization & bound. -/
structure RankRules (K S : Type) [Field K] [Finite S] : Prop where
  zero : tensorRank (0 : Obj K S) = 0
  res (x : Obj K S) (n : ℕ) :
    tensorRank x ≤ n ↔ (Raw.label K id (Fin n)).obj.Res x
  decomp {X : Type} [Finite X] (L : Layout S X) (t : X → K) (n : ℕ) :
    tensorRank (Raw.of L t).obj ≤ n ↔
      ∃ a : Fin n → X → K, t = ∑ i, a i ∧ ∀ i, L.Pure (a i)
  bounds (φ : Point K S) (x) : (x ≠ 0 → 1 ≤ φ x) ∧ φ x ≤ tensorRank x
  pure (φ : Point K S) {X : Type} [Finite X] (L : Layout S X)
    (t : X → K) (_ : L.Pure t) (_ : t ≠ 0) :
    φ (Raw.of L t).obj = 1

def RankBounds : Prop :=
  ∀ (K S : Type) [Field K] [Finite S] [Nonempty S], RankRules K S

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Modular -/
/-!
# Modular spectral points

Compare singleton tensors using the asymptotic preorder.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

/-- Preorder. For finite nonempty S. -/
def BelowMod (x y : Obj K S) : Prop := AsymptoticOrder {x} {y}

def Point.Modular (φ : Point K S) : Prop :=
  ∀ x y : Obj K S, BelowMod x y → φ x ≤ φ y

/-- Scaled functional on finite sites, in the modular sense. -/
def ModScale (p : Obj K S → ℝ) : Prop :=
  (∀ x, p x = 0) ∨
  ∃ φ : Point K S, φ.Modular ∧ ∃ a : ℝ, 0 < a ∧ ∀ x, p x = a * Real.logb 2 (φ x)

/-- Rates are modular if every finite subsystem is. -/
def IsModRates (p : Obj K S → ℝ) : Prop :=
  ∀ s : Finset S, ModScale (fun x => p (Obj.map (Subtype.val : s → S) x))

/-- Common spectral comparison. Also records compatibility
of the preorder, rational-to-K comparison and extension,
and system identification. -/
class ModularLaws : Prop where
  order (K S : Type) [Field K] [Finite S] [Nonempty S]
    [CommSemiring (TensorClass K S)] (_ : TensorClassOps K S) :
    ∃ r : TensorClass K S → TensorClass K S → Prop,
      (∀ x y : Obj K S, r (tensorClass x) (tensorClass y) ↔ BelowMod x y) ∧
      (∀ x, r x x) ∧
      (∀ x y z, r x y → r y z → r x z) ∧
      (∀ x y z, r x y → r (x+z) (y+z)) ∧
      (∀ x y z, r x y → r (x*z) (y*z)) ∧
      (Nontrivial S → ∀ m n : ℕ, r m n ↔ m ≤ n)
  res {K S : Type} [Field K] [Finite S] [Nonempty S]
    {x y : Obj K S} : y.Res x → BelowMod x y
  map {K S T : Type} [Field K] [Finite S] [Nonempty S] [Finite T]
    (f : S → T) (x y : Obj K S) :
    (BelowMod x y → BelowMod (Obj.map f x) (Obj.map f y)) ∧
    (Function.Injective f → BelowMod (Obj.map f x) (Obj.map f y) → BelowMod x y)

  comparison {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (x y : Obj K S) :
    BelowMod x y ↔ ∀ φ : Point K S, φ.Modular → φ x ≤ φ y

  reflect {K F S : Type} [Field K] [Field F] [Finite S] [Nonempty S]
    (σ : K →+* F) (x y : Obj K S) :
    BelowMod (Obj.base σ x) (Obj.base σ y) → BelowMod x y

  extend {K F S : Type} [Field K] [Field F] [Finite S] [Nontrivial S]
    (σ : K →+* F) (φ : Point K S) (_ : φ.Modular) :
    ∃ ψ : Point F S, ψ.Modular ∧ ∀ x, ψ (Obj.base σ x) = φ x

  closed (K S : Type) [Field K] [Finite S] [Nontrivial S] :
    IsClosed {φ : Point K S | φ.Modular}

  normalized {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S) :
    φ.Modular ↔ ∃ p : Price K S, p.width id = 1 ∧ ∀ x, p.ρ x = φ x

  system {K S : Type} [Field K] (p : Obj K S → ℝ) :
    IsPrice p ↔ IsModRates p
  finite {K S : Type} [Field K] [Finite S] (p : Obj K S → ℝ) :
    IsPrice p ↔ ModScale p

end ErhDzBsd.NumberTheory.Transcendence.TensorRate
/-! ### OAI.NumberTheory.Transcendence.TensorRate.Space -/
/-!
# Spatial geometry

For ordinary prices; and modularity persisting where applicable.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor
open ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

def JointConvexity : Prop :=
  ∀ {K S T : Type} [Field K] (p : Rates K T)
    (x : Obj K S) (f g h : S → T) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
    (∀ i, p.d (f i) (h i) ≤ t * p.d (f i) (g i)) →
    (∀ i, p.d (h i) (g i) ≤ (1 - t) * p.d (f i) (g i)) →
    p (Obj.map h x) ≤ (1 - t) * p (Obj.map f x) + t * p (Obj.map g x)

def SpatialExtension : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S),
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompleteSpace T)
      (_ : CAT.Space T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)

/-- CAT among geodesic spectral spaces. Even one metric-between
point for any two endpoints and parameter suffices; also the
CAT inequality holds on any configuration. -/
class SpatialCAT : Prop where
  space {K S : Type} [Field K] [MetricSpace S] (p : Rates K S) (_ : p.d = dist)
    (_ : ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ c, dist a c ≤ t * dist a b ∧ dist b c ≤ (1-t) * dist a b) :
    CAT.Space S
  cn {K S : Type} [Field K] (p : Rates K S)
    (a b c z : S) (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1)
    (_ : p.d a c ≤ t * p.d a b) (_ : p.d b c ≤ (1-t) * p.d a b) :
    p.d z c ^ 2 ≤ (1 - t) * p.d z a ^ 2 + t * p.d z b ^ 2 - t * (1-t) * p.d a b ^ 2

open Filter Topology

/-- Admissible sequences for metric pointed ultralimit.
(Compare ErhDzBsd.NumberTheory.Transcendence.Schanuel.CAT.UL.) -/
abbrev NearCenter {I : Type} (u : Ultrafilter I) {S : I → Type} [∀ i, MetricSpace (S i)]
    (o : ∀ i, S i) : Type :=
  {f : ∀ i, S i // ∃ C, ∀ᶠ i in (u : Filter I), dist (f i) (o i) ≤ C}

class SpatialStability : Prop where
  pull {K S T : Type} [Field K] (p : Rates K S) (f : T → S) :
    ∃ q : Rates K T, (∀ x, q x = p (Obj.map f x)) ∧ (IsModRates p → IsModRates q)
  separate {K S : Type} [Field K] (p : Rates K S) :
    ∃ (T : Type) (_ : MetricSpace T) (q : Rates K T) (e : S → T),
      q.d = dist ∧ Function.Surjective e ∧ (∀ a b, dist (e a) (e b) = p.d a b) ∧
      (∀ x, q (Obj.map e x) = p x) ∧ (IsModRates p → IsModRates q)
  scale {K S : Type} [Field K] (p : Rates K S) (r : ℝ) (_ : 0 ≤ r) :
    ∃ q : Rates K S, (∀ x, q x = r * p x) ∧
      (∀ a b, q.d a b = r * p.d a b) ∧ (IsModRates p → IsModRates q)

  completion {K S T : Type} [Field K] [MetricSpace T]
    (p : Rates K S) (e : S → T) (_ : DenseRange e) (_ : ∀ a b, dist (e a) (e b) = p.d a b) :
    ∃ q : Rates K T, q.d = dist ∧ (IsModRates p → IsModRates q) ∧
      (∀ x, q (Obj.map e x) = p x) ∧
      ∀ {I J : Type} (x : Obj K J) (l : Filter I)
        (f : I → J → S) (g : J → T), (∀ j, Tendsto (fun i => e (f i j)) l (𝓝 (g j))) →
          Tendsto (fun i => p (Obj.map (f i) x)) l (𝓝 (q (Obj.map g x)))

  ultralimit {K I : Type} [Field K] (u : Ultrafilter I)
    (S : I → Type) [∀ i, MetricSpace (S i)] (o : ∀ i, S i)
    (p : ∀ i, Rates K (S i)) (_ : ∀ i, (p i).d = dist) :
    ∃ (T : Type) (_ : MetricSpace T) (e : NearCenter u o → T) (q : Rates K T),
      q.d = dist ∧ ((∀ i, IsModRates (p i)) → IsModRates q) ∧
      Function.Surjective e ∧
      (∀ a b : NearCenter u o, Tendsto (fun i => dist (a.val i) (b.val i))
        u (𝓝 (dist (e a) (e b)))) ∧
      ∀ {J : Type} (x : Obj K J) (f : J → NearCenter u o),
        Tendsto (fun i => p i (Obj.map (fun j => (f j).val i) x))
          u (𝓝 (q (Obj.map (e ∘ f) x)))

def Point.d {K S : Type} [Field K] (φ : Point K S) (a b : S) : ℝ :=
  Real.logb 2 (φ (Raw.edge K a b (Fin 2)).obj)

def SegmentInsertion : Prop :=
  ∀ {K S : Type} [Field K] [Finite S] [Nontrivial S]
    (φ : Point K S), φ.Modular → ∀ (a b : S) (t : ℝ), t ∈ Set.Icc (0:ℝ) 1 →
      ∃ ψ : Point K (Option S), ψ.Modular ∧ (∀ x, ψ (Obj.map some x) = φ x) ∧
        ψ.d (some a) none = t * φ.d a b ∧ ψ.d (some b) none = (1 - t) * φ.d a b

end ErhDzBsd.NumberTheory.Transcendence.TensorRate