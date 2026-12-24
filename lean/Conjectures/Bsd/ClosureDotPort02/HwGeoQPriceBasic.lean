import Conjectures.Bsd.ClosureDotPort02.HwGeoQPriceDefs
import Mathlib.Algebra.Order.Archimedean.Basic

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Actual QPrice Basic 307f96a2, Width bead0d88 and Crude 6eb54cf4. -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K X Y Z : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}

namespace ColumnBound

variable [Fintype Y] {c d : ℝ} {f : Y → K}

@[simp] lemma true_iff : ColumnBound v true c f ↔ ∀ y, v (f y) ≤ c := Iff.rfl

@[simp] lemma false_iff : ColumnBound v false c f ↔ ∑ y, v (f y) ≤ c := Iff.rfl

lemma mono (h : ColumnBound v na c f) (hle : c ≤ d) : ColumnBound v na d f := by
  cases na with
  | false => exact false_iff.mpr ((false_iff.mp h).trans hle)
  | true => exact true_iff.mpr fun y => (true_iff.mp h y).trans hle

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
  obtain ⟨y,hy⟩ := hall
  rw [Finset.sum_eq_single y]
  · exact h y
  · intro z _ ne
    rw [show f z = 0 by by_contra hz; exact ne (hu z y hz hy), map_zero]
  · simp

end ColumnBound

namespace QPrice

open scoped Classical

variable (P : QPrice S v na k)

section

variable [Finite X] [Finite Y]

@[simp]
lemma val_zero (L : Layout S X) : P.val L 0 = ⊥ := P.val_eq_bot.mpr rfl

@[simp]
lemma real_zero (L : Layout S X) : P.real L 0 = 0 := by simp [real]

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
    {f : Y → X}
    (hf : M.Local L f) (hinj : Function.Injective f)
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

end

lemma val_le_of_push [Fintype X] [Finite Y] [DecidableEq Y]
    {L : Layout S X} {M : Layout S Y} {T : X → K} {U : Y → K} {f : X → Y}
    (hf : L.Local M f) (h : ∀ y, U y = ∑ x, if f x = y then T x else 0) :
    P.val M U ≤ P.val L T := by
  let := Fintype.ofFinite Y
  exact P.mono_kernel (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    (by intro x; apply ColumnBound.of_sum; simp) (by simp [h])

lemma val_contract_le [Finite X] [Fintype Y]
    (L : Layout S X) (M : Layout S Y) (T : X × Y → K) :
    P.val L (fun x => ∑ y, T (x,y)) ≤ P.val (L.prod M) T := by
  let := Fintype.ofFinite X
  refine P.val_le_of_push (L.local_fst M) (fun x => ?_)
  rw [Fintype.sum_prod_type, Finset.sum_comm
    (s := Finset.univ (α := X))]
  simp

/-- A general contraction principle. Pull back along a local injection `f`,
multiply pointwise by an bounded pure tensor `g`, sum out `Z`. -/
lemma val_le_of_pull_contract [Finite X] [Finite Y] [Fintype Z]
    {L : Layout S X} {M : Layout S Y} (N : Layout S Z) {T : X → K} {U : Y → K}
    (f : Y × Z → X) (g : Y × Z → K)
    (hf : (M.prod N).Local L f) (hinj : Function.Injective f)
    (hg : (M.prod N).Pure g) (hi : ∀ i, v (g i) ≤ 1)
    (h : ∀ y, U y = ∑ z, T (f (y,z)) * g (y,z)) :
    P.val M U ≤ P.val L T := by
  rw [funext h]
  exact (P.val_contract_le M N (fun i => T (f i) * g i)).trans
    (P.val_le_of_pull_mul hf hinj hg hi fun _ => rfl)

section
variable [Finite X]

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
  rw [show (fun _ : X => c) = c • fun _ => (1:K) from funext fun _ => (mul_one _).symm,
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
    exact P.val_le_of_push (U.local_const L x) (by simp [eq_comm]))
    (by simpa using P.entry_le_val L (fun y => if y = x then c else 0) x)

lemma val_delta [DecidableEq X] (L : Layout S X) (x : X) :
    P.val L (fun y => if y = x then 1 else 0) = 0 := by
  rw [P.val_delta_mul]
  simp [scaleBot, logBot]

end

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

lemma real_tmul [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T U} (hT : T ≠ 0) (hU : U ≠ 0) :
    P.real (L.prod M) (tmul T U) = P.real L T + P.real M U := by
  have h := P.val_tmul L M T U
  rwa [P.val_eq_real _ (tmul_ne_zero hT hU), P.val_eq_real _ hT, P.val_eq_real _ hU,
    ← WithBot.coe_add, WithBot.coe_eq_coe] at h

lemma real_tpi {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)]
    (L : ∀ i, Layout S (A i)) {T : ∀ i, A i → K} (hT : ∀ i, T i ≠ 0) :
    P.real (Layout.pi L) (tpi T) = ∑ i, P.real (L i) (T i) := by
  apply WithBot.coe_eq_coe.mp
  rw [← P.val_eq_real _ (tpi_ne_zero hT), P.val_tpi, WithBot.coe_sum]
  exact Finset.sum_congr rfl (fun i _ => P.val_eq_real _ (hT i))

end QPrice
end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

section
variable {I : Type} [Finite I] (a : I → S) (X Y : Type) [Nonempty X] [Nonempty Y]

lemma shared_nonneg [Finite X] :
    0 ≤ p.val (Layout.shared a X) (shared I X K) := by
  simpa [shared, logBot, scaleBot] using p.entry_le_val (Layout.shared a X) (shared I X K)
    (fun _ => Classical.arbitrary X)

lemma shared_real [Finite X] :
    p.val (Layout.shared a X) (shared I X K) =
      ↑(p.real (Layout.shared a X) (shared I X K)) := by
  apply p.val_eq_real
  exact mt p.val_eq_bot.mpr (ne_bot_of_le_ne_bot (by simp) (shared_nonneg p a X))

variable [Fintype X] [Fintype Y]

private lemma compr (m n : ℕ)
    (h : ↑m * Real.log (Fintype.card X) ≤ ↑n * Real.log (Fintype.card Y)) :
    ↑m * p.real (Layout.shared a X) (shared I X K) ≤
      ↑n * p.real (Layout.shared a Y) (shared I Y K) := by
  classical
  rw [← Real.log_pow, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity)] at h
  obtain ⟨e⟩ : Nonempty ((Fin m → X) ↪ (Fin n → Y)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast h
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, ← WithBot.coe_le_coe, WithBot.coe_nsmul,
    WithBot.coe_nsmul, ← shared_real, ← shared_real, ← p.val_tpow, ← p.val_tpow]
  let f (x : Fin m → I → X) j i := e (fun k => x k i) j
  refine p.val_le_of_pull (f := f) ?_ ?_ ?_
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
    (h : ∀ m n : ℕ, m*x ≤ n*y → m*a ≤ n*b)
    (h' : ∀ n m : ℕ, n*y ≤ m*x → n*b ≤ m*a) :
    a = b / y * x := by
  by_contra hn
  obtain ⟨m,hm⟩ := exists_nat_gt (b / |a - b / y * x|)
  rw [div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hn)),
    ← abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m), ← abs_mul] at hm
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

end

lemma width_nonneg (s : Finset S) : 0 ≤ p.width s := by
  have h := p.shared_nonneg (Subtype.val : s → S) Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact div_nonneg h (Real.log_pos one_lt_two).le

lemma width_empty : p.width ∅ = 0 := by
  let a := (Subtype.val : (∅ : Finset S) → S)
  have e := p.shared_real a Bool
  have h : shared (∅ : Finset S) Bool K = fun _ => 1 :=
    funext fun _ => ite_eq_left (fun i => isEmptyElim i)
  rw [h, p.val_one, ← WithBot.coe_zero] at e
  rw [width, h, ← WithBot.coe_eq_coe.mp e, zero_div]

lemma val_shared (s : Finset S) (X : Type) [Fintype X] [Nonempty X] :
    p.val (Layout.shared (Subtype.val : s → S) X) (shared s X K) =
      ↑(p.width s * Real.log (Fintype.card X)) := by
  let a := (Subtype.val : s → S)
  rw [shared_real, width]
  have h := shared_nonneg p a Bool
  rw [shared_real, ← WithBot.coe_zero, WithBot.coe_le_coe] at h
  exact congrArg _ (lin
    (Real.log_nonneg (by exact_mod_cast (Fintype.card_pos (α := X))))
    (Real.log_pos one_lt_two) h
    (by simpa using compr p a X Bool) (by simpa using compr p a Bool X))

end OAI.NumberTheory.RankCircuits.QPrice

namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

private def Binary (s : Finset S) (c : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
    ∀ t u, p.val L (t+u) ≤ max (p.val L t) (p.val L u) + ↑c

variable {I : Type} {p} {s : Finset S} {c : ℝ}

private lemma Binary.pow (h : Binary p s c) {X : Type} [Finite X] (L : Layout S X)
    (hL : L.supp ⊆ s) (t : I → X → K) {b : WithBot ℝ}
    (ht : ∀ i, p.val L (t i) ≤ b) {n : ℕ} {A : Finset I} (hA : A.card ≤ 2^n) :
    p.val L (∑ i ∈ A, t i) ≤ b + ↑(n * c) := by
  classical
  induction n generalizing A with
  | zero =>
    rw [pow_zero] at hA
    simp only [Nat.cast_zero, zero_mul, WithBot.coe_zero, add_zero]
    rcases Nat.eq_zero_or_pos A.card with he | hp
    · rw [Finset.card_eq_zero.mp he, Finset.sum_empty, p.val_zero]
      exact bot_le
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    simpa using ht i
  | succ n ih =>
    obtain ⟨B,_,hB,eB⟩ := Finset.exists_subsuperset_card_eq
      (Finset.empty_subset A) (by simp) (min_le_right (2^n) A.card)
    rw [pow_succ] at hA
    rw [← Finset.sum_sdiff hB, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add,
      ← add_assoc]
    apply (h L hL ..).trans
    exact add_le_add
      (max_le (ih (by rw [Finset.card_sdiff_of_subset hB]; omega)) (ih (by omega)))
      le_rfl

theorem crude (p : QPrice S v na k) (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {X I : Type} [Finite X] [Fintype I] {L : Layout S X},
        L.supp ⊆ s →
        ∀ (T : I → X → K) {b : WithBot ℝ}, (∀ i, p.val L (T i) ≤ b) →
          p.val L (∑ i, T i) ≤ b + ↑(c * Real.log (Fintype.card I)) := by
  obtain ⟨c₀,h₀⟩ := p.binary s hs
  let c := max 0 c₀
  have hc : 0 ≤ c := le_max_left ..
  have h : Binary p s c :=
    fun L hL t u => (h₀ L hL t u).trans
      (add_le_add le_rfl (WithBot.coe_le_coe.mpr (le_max_right ..)))
  have pos := Real.log_pos one_lt_two
  refine ⟨2*c / Real.log 2, by positivity, ?_⟩
  intro X I _ _ L hL t b ht
  suffices ∃ n : ℕ, Fintype.card I ≤ 2^n ∧
      ↑n * Real.log 2 ≤ 2 * Real.log (Fintype.card I) by
    obtain ⟨n,hn,en⟩ := this
    apply (h.pow L hL t ht (n := n) (by simpa)).trans
    refine add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ pos, mul_right_comm _ c, mul_right_comm 2 c]
    exact mul_le_mul_of_nonneg_right en hc
  rcases lt_or_ge (Fintype.card I) 2 with hI | hI
  · refine ⟨0, by rw [pow_zero]; omega, ?_⟩
    rcases (show Fintype.card I = 0 ∨ Fintype.card I = 1 by omega) with e | e <;> simp [e]
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near (show 1 ≤ Fintype.card I by omega) one_lt_two
  refine ⟨n+1,hi.le,?_⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← Real.log_pow, two_mul]
  exact add_le_add (Real.log_le_log (by positivity) (by exact_mod_cast lo))
    (Real.log_le_log (by positivity) (by exact_mod_cast hI))

end OAI.NumberTheory.RankCircuits.QPrice
