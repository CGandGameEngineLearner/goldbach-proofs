import Mathlib
import Conjectures.Bsd.ClosureShaAvInitialBaseV1
import Conjectures.Bsd.ShaStarGrowStepV1.P01aPriceCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Part 1c-1a of `p617` / `L-bsd-sha-star-grow-step-v1`: minimal `QPrice` core
(`ColumnBound`, `QPrice`, `Basic`, `Width`, `Push`, `Crude`, `Block`, `Direct`)
directly on `ClosureShaAvInitialBaseV1.OAI`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ExtendedRiemannHypothesis/Price/View/Push.lean
- OAI/NumberTheory/RankCircuits/QPrice/{Defs,Basic,Width,Push,Crude,Block,Direct}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore

open Filter Topology
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.ExtendedRiemannHypothesis
open Conjectures.Bsd.ShaStarGrowStepV1.PriceCore
open scoped Classical

/-! ## 1. Minimal `push` helpers (`ERH/Price/View/Push.lean`) -/

def push {X Y K : Type} [AddCommMonoid K] (f : X → Y) (T : X → K) (y : Y) : K :=
  ∑ᶠ x : {x // f x = y}, T x.val

lemma push_apply_filter {X Y K : Type} [AddCommMonoid K] [Fintype X] [DecidableEq Y]
    (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x with f x = y, T x := by
  rw [push, finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype _ (by simp) T).symm

lemma push_apply {X Y K : Type} [AddCommMonoid K] [Fintype X] [DecidableEq Y]
    (f : X → Y) (T : X → K) (y : Y) :
    push f T y = ∑ x, if f x = y then T x else 0 := by
  rw [push_apply_filter, Finset.sum_filter]

lemma push_injective {X Y K : Type} [AddCommMonoid K]
    (f : X → Y) (hf : Function.Injective f) (T : X → K) (x : X) :
    push f T (f x) = T x :=
  finsum_eq_single (fun z : {z // f z = f x} => T z) ⟨x, rfl⟩
    fun z h => (h (Subtype.ext (hf z.2))).elim

lemma push_apply_ne_zero {X Y K : Type} [AddCommMonoid K]
    {f : X → Y} {T : X → K} {y : Y} (h : push f T y ≠ 0) :
    ∃ x, f x = y ∧ T x ≠ 0 := by
  by_contra! h'
  apply h
  simp [push, fun x : {x // f x = y} => h' x x.2]

lemma push_of_notMem {X Y K : Type} [AddCommMonoid K]
    (f : X → Y) (T : X → K) {y : Y} (h : y ∉ Set.range f) :
    push f T y = 0 := by
  by_contra hn
  obtain ⟨x, hx, _⟩ := push_apply_ne_zero hn
  exact h ⟨x, hx⟩

@[simp] lemma push_id {X K : Type} [AddCommMonoid K] (T : X → K) : push id T = T :=
  funext (push_injective id Function.injective_id T)

lemma push_push {X Y Z K : Type} [AddCommMonoid K] [Finite X] [Finite Y]
    (g : Y → Z) (f : X → Y) (T : X → K) :
    push g (push f T) = push (g ∘ f) T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  funext z
  rw [push_apply_filter]
  simp_rw [push_apply]
  rw [Finset.sum_comm]
  simp

lemma push_tmul {X Y X' Y' K : Type} [CommSemiring K] [Finite X] [Finite Y]
    (f : X → X') (g : Y → Y') (T : X → K) (U : Y → K) :
    push (Prod.map f g) (tmul T U) = tmul (push f T) (push g U) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  ext ⟨x, y⟩
  rw [push_apply, tmul_apply, push_apply, push_apply, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x' _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y' _
  by_cases hx : f x' = x <;> by_cases hy : g y' = y <;> simp [hx, hy]

lemma push_shared {I J : Type} [Nonempty J] (K : Type) [Field K] :
    push (fun i (_ : J) => i) (fun _ => 1) = shared J I K := by
  let j := Classical.arbitrary J
  funext x
  unfold shared
  split
  · rename_i h
    have hef : Function.Injective (fun i : I => fun _ : J => i) :=
      fun _ _ e => congrFun e j
    have e : x = fun _ => x j := funext fun _ => h _ _
    rw [e]
    exact push_injective _ hef _ _
  · rename_i h
    apply push_of_notMem
    rintro ⟨i, rfl⟩
    exact h (fun _ _ => rfl)

/-! ## 2. `ColumnBound` & `QPrice` (`QPrice/Defs.lean`, `QPrice/Basic.lean`) -/

def ColumnBound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool)
    {Y : Type} [Fintype Y] (c : ℝ) (f : Y → K) : Prop :=
  if na then ∀ y, v (f y) ≤ c else ∑ y, v (f y) ≤ c

namespace ColumnBound

variable {K Y : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool}
  [Fintype Y] {c : ℝ} {f : Y → K}

@[simp] lemma true_iff : ColumnBound v true c f ↔ ∀ y, v (f y) ≤ c := Iff.rfl
@[simp] lemma false_iff : ColumnBound v false c f ↔ ∑ y, v (f y) ≤ c := Iff.rfl

lemma of_sum (h : ∑ y, v (f y) ≤ c) : ColumnBound v na c f := by
  cases na with
  | false => exact false_iff.mpr h
  | true =>
    exact true_iff.mpr fun y =>
      (Finset.single_le_sum (f := fun y => v (f y))
        (fun _ _ => v.nonneg _) (Finset.mem_univ y)).trans h

lemma of_single (hc : 0 ≤ c) (h : ∀ y, v (f y) ≤ c)
    (hu : ∀ y z, f y ≠ 0 → f z ≠ 0 → y = z) :
    ColumnBound v na c f := by
  apply of_sum
  by_cases hall : ∀ y, f y = 0
  · simpa [hall]
  push Not at hall
  obtain ⟨y, hy⟩ := hall
  rw [Finset.sum_eq_single y]
  · exact h y
  · intro z _ ne
    rw [show f z = 0 by by_contra hz; exact ne (hu z y hz hy), map_zero]
  · simp

end ColumnBound

structure QPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = scaleBot k (logBot (v c)) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Fintype Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f)
      (hi : ∀ x, ColumnBound v na 1 (fun y => f (x, y)))
      (h : ∀ y, U y = ∑ x, T x * f (x, y)) :
    val M U ≤ val L T
  binary (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ T U, val L (T + U) ≤ max (val L T) (val L U) + ↑c

namespace QPrice

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (P : QPrice S v na k)

def real {X : Type} [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (P.val L T).unbotD 0

def width (s : Finset S) : ℝ :=
  P.real (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K) / Real.log 2

def dist (a b : S) : ℝ := P.width {a, b}

lemma dist_eq [DecidableEq S] (a b : S) : P.dist a b = P.width {a, b} := by
  unfold dist
  congr
  exact Subsingleton.elim ..

section Basic

variable [Finite X] [Finite Y]

@[simp] lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl
@[simp] lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

lemma val_eq_real (L : Layout S X) {T : X → K} (hT : T ≠ 0) :
    P.val L T = ↑(P.real L T) := by
  unfold real
  have h : P.val L T ≠ ⊥ := P.val_eq_bot.not.mpr hT
  cases e : P.val L T
  · exact (h e).elim
  · rfl

lemma val_le_real (L : Layout S X) (T) : P.val L T ≤ ↑(P.real L T) := by
  rcases eq_or_ne T 0 with rfl | h
  · simp
  rw [P.val_eq_real L h]

lemma val_le_of_pull_mul {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} {g : Y → K}
    (hf : M.Local L f) (hinj : Function.Injective f) (hg : M.Pure g) (hi : ∀ y, v (g y) ≤ 1)
    (h : ∀ y, U y = T (f y) * g y) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  refine P.mono_kernel ((hg.pull (L.local_snd M)).mul
    (Layout.pure_eq (L.local_fst M) (hf.comp (L.local_snd M)))) ?_ ?_
  · intro x
    refine ColumnBound.of_single zero_le_one ?_ ?_
    · intro y
      by_cases hxy : x = f y <;> simp [hxy, hi]
    · intro y z hy hz
      have ey : x = f y := by by_contra hn; simp [hn] at hy
      have ez : x = f z := by by_contra hn; simp [hn] at hz
      exact hinj (ey.symm.trans ez)
  · intro y
    simp [h]

lemma val_le_of_pull {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f)
    (h : ∀ y, U y = T (f y)) : P.val M U ≤ P.val L T :=
  P.val_le_of_pull_mul hf hinj (M.pure_const 1) (by simp) (by simpa)

lemma val_pull_le {L : Layout S X} {M : Layout S Y} (T : X → K)
    {f : Y → X} (hf : M.Local L f) (hinj : Function.Injective f) :
    P.val M (T ∘ f) ≤ P.val L T :=
  P.val_le_of_pull hf hinj fun _ => rfl

lemma val_equiv {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} (e : X ≃ Y)
    (he : L.Local M e) (h : ∀ x, T x = U (e x)) :
    P.val L T = P.val M U :=
  le_antisymm (P.val_le_of_pull he e.injective h)
    (P.val_le_of_pull he.symm e.symm.injective fun y => by rw [h, e.apply_symm_apply])

lemma val_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.val (L.comap e) (T ∘ e) = P.val L T :=
  P.val_equiv e (L.local_comap e) (fun _ => rfl)

lemma real_comap (L : Layout S X) (T) (e : Y ≃ X) :
    P.real (L.comap e) (T ∘ e) = P.real L T := by rw [real, val_comap]; rfl

lemma val_le_of_push {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K}
    {f : X → Y} (hf : L.Local M f) (h : ∀ y, U y = ∑ᶠ x : {x // f x = y}, T x.val) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro x; apply ColumnBound.of_sum; simp)
    (by
      intro y
      rw [h y, ← push, push_apply]
      simp)

lemma val_contract_le [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x, y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [← push, push_apply, Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := X))]
  simp

lemma val_le_of_pull_contract [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hinj : Function.Injective f)
    (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y, z)) * g (y, z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hinj hg hi fun _ => rfl)

lemma val_one (L : Layout S X) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => 1) = 0 := by
  let T : X → K := fun _ => 1
  change P.val L T = 0
  have hT : T ≠ 0 := fun h => one_ne_zero (congrFun h (Classical.arbitrary X))
  have h : P.val (L.prod L) (tmul T T) = P.val L T :=
    le_antisymm
      (P.val_le_of_pull (L.local_fst L) (fun _ _ _ => Subsingleton.elim ..) fun _ => mul_one _)
      (P.val_le_of_pull (L.local_id.prod L.local_id)
        (fun _ _ _ => Subsingleton.elim ..) fun _ => (mul_one _).symm)
  rw [P.val_tmul, P.val_eq_real L hT, ← WithBot.coe_add, WithBot.coe_eq_coe] at h
  rw [P.val_eq_real L hT, add_eq_left.mp h]
  rfl

lemma val_const (L : Layout S X) (c : K) [Nonempty X] [Subsingleton X] :
    P.val L (fun _ => c) = scaleBot k (logBot (v c)) := by
  rw [show (fun _ : X => c) = c • fun _ => (1 : K) from funext fun _ => (mul_one _).symm,
    P.val_smul, P.val_one, add_zero]

lemma entry_le_val (L : Layout S X) (T : X → K) (x : X) :
    scaleBot k (logBot (v (T x))) ≤ P.val L T := by
  rw [← P.val_const (Layout.subsingle S Unit)]
  exact P.val_pull_le T ((Layout.subsingle S Unit).local_const L x)
    (fun _ _ _ => Subsingleton.elim ..)

lemma val_delta_mul [DecidableEq X] (L : Layout S X) (x : X) (c : K) :
    P.val L (fun y => if y = x then c else 0) = scaleBot k (logBot (v c)) :=
  le_antisymm (by
    let U := Layout.subsingle S Unit
    rw [← P.val_const U]
    exact P.val_le_of_push (U.local_const L x) (by
      intro y
      let := Fintype.ofFinite X
      have hf := push_apply (fun _ : Unit => x) (fun _ => c) y
      rw [push] at hf
      rw [hf]
      simp [eq_comm]))
    (by simpa using P.entry_le_val L (fun y => if y = x then c else 0) x)

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  rw [P.val_delta_mul]
  simp [scaleBot, logBot]

end Basic

lemma val_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) (T) :
    P.val (Layout.pi L) (tpi T) = ∑ i, P.val (L i) (T i) := by
  rcases isEmpty_or_nonempty I with h | ⟨⟨i⟩⟩
  · rw [Fintype.sum_empty]
    rw [show tpi T = fun _ => 1 from funext (fun x => Fintype.prod_empty _)]
    exact P.val_one _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i,
    ← val_tpi (fun j : {j // j ≠ i} => L j) (fun j => T j),
    ← P.val_tmul]
  refine P.val_equiv (Equiv.piSplitAt i A)
    (fun _ _ _ h => ⟨h i, fun j => h j⟩)
    (fun x => Fintype.prod_eq_mul_prod_subtype_ne _ _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (· rfl)

lemma val_tpow [Finite X] (L : Layout S X) (T) (n : ℕ) :
    P.val (L.pow n) (tpow T n) = n • P.val L T := by
  simp [Layout.pow, tpow, val_tpi]

/-! ## 3. `QPrice/Width.lean` -/

lemma shared_nonneg {I : Type} [Finite I] (a : I → S) (X : Type) [Finite X] [Nonempty X] :
    0 ≤ P.val (Layout.shared a X) (shared I X K) := by
  simpa [shared, logBot, scaleBot] using P.entry_le_val (Layout.shared a X) (shared I X K)
    (fun _ => Classical.arbitrary X)

lemma shared_real {I : Type} [Finite I] (a : I → S) (X : Type) [Finite X] [Nonempty X] :
    P.val (Layout.shared a X) (shared I X K) =
      ↑(P.real (Layout.shared a X) (shared I X K)) := by
  apply P.val_eq_real
  exact mt P.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (P.shared_nonneg a X))

private lemma compr {I : Type} [Finite I] (a : I → S) (X Y : Type)
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (m n : ℕ)
    (h : ↑m * Real.log (Fintype.card X) ≤ ↑n * Real.log (Fintype.card Y)) :
    ↑m * P.real (Layout.shared a X) (shared I X K) ≤
      ↑n * P.real (Layout.shared a Y) (shared I Y K) := by
  rw [← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  obtain ⟨e⟩ : Nonempty ((Fin m → X) ↪ (Fin n → Y)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
    WithBot.coe_nsmul, ← P.shared_real, ← P.shared_real, ← P.val_tpow, ← P.val_tpow]
  let f (x : Fin m → I → X) j i := e (fun k => x k i) j
  refine P.val_le_of_pull (f := f) ?_ ?_ ?_
  · intro s x y h j i he
    exact congrFun (congrArg e (funext (fun k => h k i he))) j
  · intro x y h
    exact funext fun k => funext fun i => congrFun (e.injective (funext fun j =>
      congrFun (congrFun h j) i)) k
  · intro x
    simp only [tpow_apply, shared, Finset.prod_boole, Finset.mem_univ, forall_true_left]
    exact if_congr
      ⟨fun h j i i' => congrFun (congrArg e (funext (fun k => h k i i'))) j,
       fun h k i i' => congrFun (e.injective (funext (fun j => h j i i'))) k⟩ rfl rfl

private lemma lin {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hb : 0 ≤ b)
    (h : ∀ m n : ℕ, m * x ≤ n * y → m * a ≤ n * b)
    (h' : ∀ n m : ℕ, n * y ≤ m * x → n * b ≤ m * a) :
    a = b / y * x := by
  by_contra hn
  obtain ⟨m, hm⟩ := exists_nat_gt (b / |a - b / y * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
    ← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m), ← abs_mul] at hm
  let n := ⌊(m : ℝ) * x / y⌋₊
  have lo : ↑n ≤ (m : ℝ) * x / y := Nat.floor_le (by positivity)
  have hi : (m : ℝ) * x / y ≤ ↑n.succ := by
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have l := h' n m ((le_div_iff₀ hy).mp lo)
  have u := h m n.succ ((div_le_iff₀ hy).mp hi)
  rw [Nat.cast_succ] at u hi
  apply not_le_of_gt hm
  rw [abs_le]
  rw [div_eq_mul_inv] at hi lo ⊢
  constructor
  · linarith only [l, mul_le_mul_of_nonneg_right hi hb]
  · linarith only [u, mul_le_mul_of_nonneg_right lo hb]

lemma width_nonneg (s : Finset S) : 0 ≤ P.width s := by
  have h := P.shared_nonneg (Subtype.val : s → S) Bool
  rw [P.shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact div_nonneg h (Real.log_pos one_lt_two).le

lemma width_empty : P.width ∅ = 0 := by
  let a := (Subtype.val : (∅ : Finset S) → S)
  have e := P.shared_real a Bool
  have h : shared (∅ : Finset S) Bool K = fun _ => 1 :=
    funext fun _ => ite_eq_left (fun i => isEmptyElim i)
  rw [h, P.val_one, ← WithBot.coe_zero] at e
  rw [width, h, ← WithBot.coe_eq_coe.mp e, zero_div]

lemma val_shared (s : Finset S) (X : Type) [Fintype X] [Nonempty X] :
    P.val (Layout.shared (Subtype.val : s → S) X) (shared s X K) =
      ↑(P.width s * Real.log (Fintype.card X)) := by
  let a := (Subtype.val : s → S)
  rw [P.shared_real, width]
  have h := P.shared_nonneg a Bool
  rw [P.shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact congrArg _ (lin
    (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X))))
    (Real.log_pos one_lt_two) h
    (by simpa using P.compr a X Bool) (by simpa using P.compr a Bool X))

/-! ## 4. `QPrice/Push.lean` -/

lemma local_extend {I : Type} {L : Layout S X} {M : Layout S Y} [Nonempty Y]
    (P' : I → Prop) (f : I → X) (g : I → Y)
    (h : ∀ s i j, P' i → P' j → L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    ∃ k : X → Y, L.Local M k ∧ ∀ i, P' i → k (f i) = g i := by
  let y := Classical.arbitrary Y
  have hh (s) (l : L.Leg s) :
      ∃ z, ∀ i, P' i → L.coord s (f i) = l → M.rel s z (g i) := by
    by_cases hex : ∃ i, P' i ∧ L.coord s (f i) = l
    · obtain ⟨i, hi, e⟩ := hex
      exact ⟨g i, fun j hj e' => h s i j hi hj ((L.coord_eq_iff ..).mp (e.trans e'.symm))⟩
    · exact ⟨y, fun i hi e => (hex ⟨i, hi, e⟩).elim⟩
  choose z hz using hh
  choose k hk using fun x => M.glue y (fun s => z s (L.coord s x))
  refine ⟨k, fun s a b h => ?_, fun i hi => ?_⟩
  · refine M.trans (hk a s) ?_
    rw [(L.coord_eq_iff ..).mpr h]
    exact M.symm (hk b s)
  · exact M.separate fun s => M.trans (hk _ s) (hz s _ i hi rfl)

lemma val_push_le [Finite X] [Finite Y] {L : Layout S X} {M : Layout S Y}
    {f : X → Y} (hf : L.Local M f) (T : X → K) :
    P.val M (push f T) ≤ P.val L T :=
  P.val_le_of_push hf (fun _ => rfl)

lemma val_push_le_push {I : Type} [Finite X] [Finite Y] [Finite I]
    {L : Layout S X} {M : Layout S Y}
    (t : I → K) (f : I → X) (g : I → Y)
    (h : ∀ s i j, t i ≠ 0 → t j ≠ 0 →
      L.rel s (f i) (f j) → M.rel s (g i) (g j)) :
    P.val M (push g t) ≤ P.val L (push f t) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · rw [show push g t = 0 from funext fun y => isEmptyElim y, P.val_zero]
    exact bot_le
  obtain ⟨k, hk, e⟩ := local_extend _ f g h
  have eq : push g t = push k (push f t) := by
    let := Fintype.ofFinite I
    rw [push_push]
    funext y
    rw [push_apply, push_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t i = 0
    · simp [h]
    · rw [Function.comp_apply, e i h]
  rw [eq]
  exact P.val_push_le hk _

/-! ## 5. `QPrice/Crude.lean`, `QPrice/Block.lean`, `QPrice/Direct.lean` -/

private lemma binary_pow {s : Finset S} {c : ℝ}
    (h : ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ t u, P.val L (t + u) ≤ max (P.val L t) (P.val L u) + ↑c)
    {I : Type} [Finite X] (L : Layout S X) (hL : L.supp ⊆ s)
    (t : I → X → K) {b : WithBot ℝ} (ht : ∀ i, P.val L (t i) ≤ b)
    {n : ℕ} {A : Finset I} (hA : A.card ≤ 2 ^ n) :
    P.val L (∑ i ∈ A, t i) ≤ b + ↑(n * c) := by
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at hA
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, P.val_zero]
      exact bot_le
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ n ih =>
    obtain ⟨B, _, hB, eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2 ^ n) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add, ← add_assoc]
    apply (h L hL ..).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

lemma crude (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
        L.supp ⊆ s →
        ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, P.val L (T i) ≤ b) →
          P.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I)) := by
  obtain ⟨c₀, h₀⟩ := P.binary s hs
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  have h : ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ t u, P.val L (t + u) ≤ max (P.val L t) (P.val L u) + ↑c :=
    fun L hL t u => (h₀ L hL t u).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
  have pos := Real.log_pos one_lt_two
  refine ⟨2 * c / Real.log 2, by positivity, ?_⟩
  intro X I _ _ L hL t b ht
  suffices ∃ n : ℕ, Fintype.card I ≤ 2 ^ n ∧
      ↑n * Real.log 2 ≤ 2 * Real.log (Fintype.card I) by
    obtain ⟨n, hn, en⟩ := this
    apply (P.binary_pow h L hL t ht (n := n) (by simpa)).trans
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_right_comm _ c, mul_right_comm 2 c]
    exact mul_le_mul_of_nonneg_right en hc
  rcases lt_or_ge (Fintype.card I) 2 with hI | hI
  · refine ⟨0, by rw [pow_zero]; omega, ?_⟩
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with e | e <;> simp [e]
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ Fintype.card I by omega) one_lt_two
  refine ⟨n + 1, hi.le, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Real.log_pow, two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
    (Real.log_le_log (by positivity) (by exact_mod_cast hI))

lemma val_copies {I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) [Nonempty I] (R : X → K)
    (copies : ∀ i, ∃ e : X ≃ X, L.Local L e ∧ ∀ x, T i (e x) = R x) :
    let y := P.val L R + ↑(P.width s * Real.log (Fintype.card I))
    P.val L (∑ i, T i) ≤ y ∧
      (IsBlock s L T → y ≤ P.val L (∑ i, T i)) := by
  dsimp only
  let := Fintype.ofFinite X
  have : Nonempty (↥s) := hs.to_subtype
  choose e loc eq using copies
  let r := tmul R (fun _ : I => 1)
  have h : (∑ i, T i) = push (fun q => e q.2 q.1) r := by
    funext x
    rw [Finset.sum_apply, push_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [r, tmul_apply, mul_one]
    rw [Finset.sum_eq_single ((e i).symm x)]
    · simp [← eq i]
    · intro y _ hy
      exact ite_eq_right (fun h => hy ((e i).eq_symm_apply.mpr h))
    · simp
  have h' : tmul R (shared s I K) =
      push (Prod.map id (fun i (_ : s) => i)) r := by
    rw [push_tmul, push_id, push_shared]
  rw [h, ← P.val_shared s I, ← P.val_tmul, h']
  constructor
  · apply P.val_push_le_push
    rintro a ⟨x, i⟩ ⟨y, j⟩ _ _ hr
    by_cases ha : a ∈ s
    · obtain rfl : i = j := hr.2 ⟨a, ha⟩ rfl
      exact loc i a hr.1
    · exact L.rel_of_notMem (fun h => ha (hL h)) _ _
  · intro hb
    apply P.val_push_le_push
    rintro a ⟨x, i⟩ ⟨y, j⟩ hi hj hr
    by_cases ha : a ∈ s
    · have he := hb a ha i j _ _ hr
      rw [eq, eq] at he
      simp only [r, tmul_apply, mul_one] at hi hj
      obtain rfl := he hi hj
      exact ⟨by simpa using (loc i).symm a hr, fun _ _ => rfl⟩
    · exact ⟨L.rel_of_notMem (fun h => ha (hL h)) _ _,
        fun b e => (ha (e ▸ b.property)).elim⟩

lemma val_block_subtype {I : Type} [Finite X] [Fintype I] {L : Layout S X} {s : Finset S}
    {T : I → X → K} (hs : s.Nonempty) (hb : IsBlock s L T)
    (P' : I → Prop) [DecidablePred P'] :
    P.val L (∑ i : {i // P' i}, T i) ≤ P.val L (∑ i, T i) := by
  obtain ⟨a, ha⟩ := hs
  let keep (l : L.Leg a) := ∃ i, P' i ∧ ∃ x, T i x ≠ 0 ∧ L.coord a x = l
  let f x : K := if keep (L.coord a x) then 1 else 0
  have hf : L.At a f := (L.at_coord a).then_apply (fun l => if keep l then 1 else 0)
  refine P.val_le_of_pull_mul L.local_id Function.injective_id hf.pure ?_ ?_
  · intro x; dsimp only [f]; split <;> simp
  · intro x
    rw [id_eq, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul,
      ← Finset.sum_subtype (p := P') (Finset.univ.filter P') (by simp) (fun i => T i x),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : T i x = 0
    · simp [h]
    have he : keep (L.coord a x) ↔ P' i := by
      refine ⟨?_, fun hp => ⟨i, hp, x, h, rfl⟩⟩
      rintro ⟨j, hj, y, hy, e⟩
      obtain rfl := hb a ha j i y x ((L.coord_eq_iff ..).mp e) hy h
      exact hj
    simp [f, he, mul_ite]

private lemma expBot_nsmul (x : WithBot ℝ) (n : ℕ) : expBot (n • x) = expBot x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, expBot_add, ih, pow_succ]

private lemma le_of_slow (I : Type) [Finite I] {x y c : ℝ} (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h : ∀ n : ℕ, x ^ n ≤ y ^ n * 2 ^ (c * bits (I → Fin (n + 1)))) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ => y * (2 : ℝ) ^ (c * ε)) (𝓝[>] 0)
      (𝓝 (y * (2 : ℝ) ^ (c * (0 : ℝ)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.rpow
      (tendsto_const_nhds.mul nhdsWithin_le_nhds) (.inl (by norm_num)))
  rw [mul_zero, Real.rpow_zero, mul_one] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop 0).and
    (eventually_bits_types I (show 0 < ε from hε))).exists
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ((h n).trans ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  gcongr
  norm_num

private lemma le_of_log_types (I : Type) [Fintype I] {x y : WithBot ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ n : ℕ, n • x ≤ n • y + ↑(c * Real.log (Fintype.card (I → Fin (n + 1))))) :
    x ≤ y := by
  rw [← expBot_le_expBot]
  apply le_of_slow I (expBot_nonneg y) hc
  intro n
  rw [mul_comm c, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), rpow_bits,
    Real.rpow_def_of_pos (by positivity)]
  rw [mul_comm (Real.log _) c, ← expBot_coe, ← expBot_nsmul, ← expBot_nsmul,
    ← expBot_add, expBot_le_expBot]
  exact h n

private abbrev word {I X : Type} {n : ℕ} (T : I → X → K) (f : Fin n → I) :=
  tpi (fun j => T (f j))

private lemma pow_expand {I X : Type} [Fintype I] (T : I → X → K) (n : ℕ) :
    tpow (∑ i, T i) n = ∑ f, word T f := by
  funext x
  simp [word, Fintype.prod_sum]

private lemma word_copy {I X : Type} {n : ℕ} (L : Layout S X) (T : I → X → K)
    {f g : Fin n → I} (h : wordType f = wordType g) :
    ∃ b : (Fin n → X) ≃ (Fin n → X), (L.pow n).Local (L.pow n) b ∧
      ∀ x, word T g (b x) = word T f x := by
  obtain ⟨e, he⟩ := perm_of_wordType_eq h.symm
  refine ⟨Equiv.arrowCongr e.symm (Equiv.refl X),
    fun _ _ _ h j => h _, fun x => ?_⟩
  change (∏ j, T (g j) (x (e j))) = ∏ j, T (f j) (x j)
  exact Fintype.prod_equiv e _ _ (fun j => by simp only [he])

private lemma word_block {I X : Type} {n : ℕ} {s : Finset S} {L : Layout S X}
    {T : I → X → K} (hb : IsBlock s L T) :
    IsBlock s (L.pow n) (word T) := by
  intro a ha i j x y r hx hy
  simp only [word, tpi_apply, Ne, Finset.prod_eq_zero_iff, not_exists, Finset.mem_univ,
    true_and] at hx hy
  exact funext (fun k => hb a ha _ _ _ _ (r k) (hx k) (hy k))

private def pot {I X : Type} [Finite X] [Fintype I] {n : ℕ}
    (w : ℝ) (L : Layout S X) (T : I → X → K) (a : I → Fin (n + 1)) :=
  soft w fun f : {f // wordType f = a} => P.val (L.pow n) (word T f.val)

private lemma soft_fiberwise_local {I J : Type} [Fintype I] [Fintype J]
    (w : ℝ) (g : I → J) [∀ j, Fintype {i // g i = j}] (c : I → WithBot ℝ) :
    soft w c = soft w (fun j => soft w (fun i : {i // g i = j} => c i.val)) := by
  by_cases hw : w = 0
  · subst hw
    simp only [soft_zero]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      exact le_trans (Finset.le_sup (f := fun k : {k // g k = g i} => c k.val)
        (Finset.mem_univ ⟨i, rfl⟩))
        (Finset.le_sup (f := fun j => Finset.univ.sup (fun k : {k // g k = j} => c k.val))
          (Finset.mem_univ (g i)))
    · refine Finset.sup_le fun j _ => Finset.sup_le fun i _ => ?_
      exact Finset.le_sup (f := c) (Finset.mem_univ i.val)
  · apply expBot_injective.comp (scaleBot_injective (inv_ne_zero hw))
    change expBot (scaleBot w⁻¹ (soft w c)) =
      expBot (scaleBot w⁻¹ (soft w (fun j => soft w (fun i : {i // g i = j} => c i.val))))
    rw [expBot_soft hw, expBot_soft hw]
    simp_rw [expBot_soft hw]
    rw [← Fintype.sum_fiberwise g]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (fun inst => @Finset.sum {i // g i = j} ℝ _ (@Finset.univ _ inst)
        (fun i => expBot (scaleBot w⁻¹ (c i.val)))) (Subsingleton.elim ..)

private lemma wb_max_add_right (a b c : WithBot ℝ) : max a b + c = max (a + c) (b + c) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add h le_rfl)]
  · rw [max_eq_left h, max_eq_left (add_le_add h le_rfl)]

private lemma wb_add_max_left (a b c : WithBot ℝ) : a + max b c = max (a + b) (a + c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (add_le_add le_rfl h)]
  · rw [max_eq_left h, max_eq_left (add_le_add le_rfl h)]

private lemma nsmul_soft_local {I : Type} [Fintype I] (w : ℝ) (c : I → WithBot ℝ) (n : ℕ) :
    n • soft w c = soft w (fun f : Fin n → I => ∑ j, c (f j)) := by
  by_cases hw : w = 0
  · subst hw
    simp only [soft_zero]
    induction n with
    | zero =>
      simp only [zero_smul]
      apply le_antisymm
      · exact (Finset.le_sup (f := fun f : Fin 0 → I => ∑ j, c (f j))
          (Finset.mem_univ Fin.elim0)).trans_eq' (by simp)
      · exact Finset.sup_le fun _ _ => by simp
    | succ n ih =>
      rw [succ_nsmul', ih]
      apply le_antisymm
      · have hsup : ∀ (s : Finset I) (t : Finset (Fin n → I)),
            s.sup c + t.sup (fun f => ∑ j, c (f j)) ≤
              Finset.univ.sup (fun f : Fin (n + 1) → I => ∑ j, c (f j)) := by
          intro s t
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s _ ihs =>
            rw [Finset.sup_insert]
            refine le_of_eq_of_le (wb_max_add_right ..) (max_le ?_ ihs)
            clear ihs
            induction t using Finset.induction_on with
            | empty => simp
            | @insert f t _ iht =>
              rw [Finset.sup_insert]
              refine le_of_eq_of_le (wb_add_max_left ..) (max_le ?_ iht)
              exact (Finset.le_sup (f := fun g : Fin (n + 1) → I => ∑ j, c (g j))
                (Finset.mem_univ (Fin.cons a f))).trans_eq' (by simp [Fin.sum_univ_succ])
        exact hsup Finset.univ Finset.univ
      · refine Finset.sup_le fun f _ => ?_
        rw [Fin.sum_univ_succ]
        exact add_le_add (Finset.le_sup (f := c) (Finset.mem_univ (f 0)))
          (Finset.le_sup (f := fun g : Fin n → I => ∑ j, c (g j)) (Finset.mem_univ (Fin.tail f)))
  · apply expBot_injective.comp (scaleBot_injective (inv_ne_zero hw))
    change expBot (scaleBot w⁻¹ (n • soft w c)) =
      expBot (scaleBot w⁻¹ (soft w (fun f : Fin n → I => ∑ j, c (f j))))
    have hns : scaleBot w⁻¹ (n • soft w c) = n • scaleBot w⁻¹ (soft w c) := by
      induction n with
      | zero => simp [scaleBot]
      | succ n ih => rw [succ_nsmul, succ_nsmul, scaleBot_add, ih]
    rw [hns, expBot_nsmul, expBot_soft hw, expBot_soft hw]
    have hprod : (∑ i, expBot (scaleBot w⁻¹ (c i))) ^ n =
        ∑ f : Fin n → I, ∏ j, expBot (scaleBot w⁻¹ (c (f j))) := by
      have hp : (∑ i, expBot (scaleBot w⁻¹ (c i))) ^ n =
          ∏ _ : Fin n, ∑ i, expBot (scaleBot w⁻¹ (c i)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hp, Fintype.prod_sum]
    rw [hprod]
    refine Finset.sum_congr rfl fun f _ => ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [scaleBot]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, scaleBot_add, expBot_add, ih]

private lemma soft_expand {I X : Type} [Finite X] [Fintype I]
    (w : ℝ) (L : Layout S X) (T : I → X → K) (n : ℕ) :
    n • soft w (fun i => P.val L (T i)) =
      soft w (fun a : I → Fin (n + 1) => P.pot w L T a) := by
  rw [nsmul_soft_local]
  rw [soft_fiberwise_local w wordType (fun f : Fin n → I => ∑ j, P.val L (T (f j)))]
  have hval (f : Fin n → I) : ∑ j, P.val L (T (f j)) = P.val (L.pow n) (word T f) :=
    (P.val_tpi (fun _ : Fin n => L) (fun j => T (f j))).symm
  simp_rw [hval]
  rfl

private lemma pot_eq {I X : Type} [Finite X] [Fintype I] {n : ℕ}
    (w : ℝ) (L : Layout S X) (T : I → X → K)
    {a : I → Fin (n + 1)} (f : {f // wordType f = a}) :
    P.pot w L T a = P.val (L.pow n) (word T f.val) +
      ↑(w * Real.log (Fintype.card {f // wordType f = a})) := by
  have : Nonempty {f // wordType f = a} := ⟨f⟩
  rw [pot, ← soft_const]
  refine congrArg _ (funext fun g => ?_)
  have h := f.property.trans g.property.symm
  obtain ⟨e, he, eq⟩ := word_copy L T h
  exact (P.val_equiv e he (fun x => (eq x).symm)).symm

lemma fold {I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (T : I → X → K) :
    P.val L (∑ i, T i) ≤ soft (P.width s) (fun i => P.val L (T i)) := by
  obtain ⟨c, hc, h⟩ := P.crude s hs
  have hw := P.width_nonneg s
  refine le_of_log_types I hc fun n => ?_
  rw [← P.val_tpow, pow_expand, ← Fintype.sum_fiberwise wordType, P.soft_expand]
  have hLn := (L.supp_pow n).trans hL
  refine h hLn _ fun a => le_trans ?_ (le_soft hw _ a)
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | hn
  · rw [Fintype.sum_empty, P.val_zero]
    exact bot_le
  let f := Classical.choice hn
  rw [P.pot_eq _ _ _ f]
  exact (P.val_copies hs hLn _ (fun g : {f // wordType f = a} =>
    word_copy L T (f.property.trans g.property.symm))).1

lemma direct {I : Type} [Finite X] [Fintype I] {s : Finset S} {L : Layout S X}
    {T : I → X → K} (hs : s.Nonempty) (hL : L.supp ⊆ s) (hb : IsBlock s L T) :
    P.val L (∑ i, T i) = soft (P.width s) (fun i => P.val L (T i)) := by
  apply le_antisymm (P.fold hs hL T)
  have hw := P.width_nonneg s
  refine le_of_log_types I hw fun n => ?_
  rw [P.soft_expand, ← P.val_tpow, pow_expand]
  refine soft_le_add_log_card hw fun a => ?_
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | hn
  · rw [pot, soft_empty]
    exact bot_le
  let f := Classical.choice hn
  rw [P.pot_eq _ _ _ f]
  have hLn := (L.supp_pow n).trans hL
  have hbn := word_block hb (n := n)
  refine le_trans ?_ (P.val_block_subtype hs hbn (fun g => wordType g = a))
  exact (P.val_copies hs hLn _ (fun g : {f // wordType f = a} =>
    word_copy L T (f.property.trans g.property.symm))).2
    (fun b h i j x y r hx hy => Subtype.ext (hbn b h i j x y r hx hy))

end QPrice
end Conjectures.Bsd.ShaStarGrowStepV1.QPriceCore
