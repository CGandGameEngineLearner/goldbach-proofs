module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.LongTerm
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.FinrankBoundIffToSubring

@[expose] public section

open Finset Filter

namespace ArithmeticProofFramework.SubIntegralTheory

theorem sEqZero {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)] {O : MemConstMaxMaxData}
    {S : (∀ v, X v) → ℚ} (h : MemExpCondition O S (0 : (∀ v, Y v) → ℚ)) : S = 0 :=
  h.aEqZero

theorem expBound_109 (k H : ℝ) (hH : 1 ≤ H) {η : ℝ} (hη : 0 < η) : ∃ n₁ : ℝ, ∀ n : ℕ, n₁ ≤ n →
    0 < n ∧ k ≤ Real.exp (η / 2 * n) ∧ H ^ n ≤ Real.exp (Real.exp (η * n)) := by
  refine ⟨max 1 (max (k / (η / 2)) (2 * Real.log H / η ^ 2)), fun n hn => ?_⟩
  simp only [max_le_iff] at hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  refine ⟨by exact_mod_cast one_pos.trans_le h₁, ?_, ?_⟩
  · rw [div_le_iff₀' (half_pos hη)] at h₂
    linarith [Real.add_one_le_exp (η / 2 * n)]
  · rw [div_le_iff₀' (by positivity)] at h₃
    rw [← Real.exp_log (one_pos.trans_le hH), ← Real.exp_nat_mul, Real.exp_le_exp]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp (η * n) (by positivity) 2)
    rw [Nat.factorial_two, Nat.cast_ofNat]
    nlinarith

variable {P Z : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z] {O : MemConstMaxMaxData}
  {A D : P → Type} {A' Y : P ⊕ Z → Type} [∀ p, Fintype (A p)] [∀ p, Fintype (D p)] [∀ v, Fintype (A' v)]
  [∀ v, Fintype (Y v)]

def SubmoduleSystemBasisSubmoduleRetData (A : P → Type) (A' : P ⊕ Z → Type) (H : ℝ) (T : (∀ v, Y v) → ℚ) (U : (∀ p, D p) → ℚ) : Prop :=
  ∀ (C : ∀ v, A' v → Y v → ℤ) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)),
    MaxConditionCondition H (fun x => applyTensorMaps (fun v a b => (C v a b : ℚ)) T (ev a₀ e x)) U

theorem halfPosCardGt {B' : (∀ v, A' v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ p, D p) → ℚ} (hU : Integral U)
    (h : MemExpCondition O B' T) (a₀ : ∀ v, A' v) (e : ∀ p, A p → A' (.inl p)) {β : Type} [Fintype β] {H : ℝ} (hH : 1 ≤ H)
    (split : ∀ n, 0 < n → ∃ matrixInProof_55 : β → (∀ v, Fin n → Y v) → ℚ, tensorPower n T = ∑ b, matrixInProof_55 b ∧ ∀ b,
      (∀ y, |(matrixInProof_55 b y : ℝ)| ≤ H ^ n) ∧
      SubmoduleSystemBasisSubmoduleRetData (fun p => Fin n → A p) (fun v => Fin n → A' v) (H ^ n) (matrixInProof_55 b) (tensorPower n U)) :
    MemExpCondition O (fun x => B' (ev a₀ e x)) U := by
  refine MemExpCondition.algebraMapIdentity_20 hU fun η hη => ?_
  obtain ⟨f, hf, happ⟩ := h (η / 2) (half_pos hη)
  have hc : (0 : ℝ) ≤ ∏ v, (Fintype.card (Y v) : ℝ) := by positivity
  obtain ⟨n₁, hn₁⟩ := expBound_109 (Fintype.card β) ((∏ v, (Fintype.card (Y v) : ℝ) + 1) * H) (by nlinarith) hη
  obtain ⟨g, hg, hmax⟩ := O.max f hf _ (O.const n₁)
  refine ⟨g, hg, fun C hC n hn θ => ?_⟩
  obtain ⟨hn0Impl, hβ, hHn⟩ := hn₁ n ((hmax C hC).2.trans hn)
  obtain ⟨J, hJImpl, M, k, SubgroupIntSubmoduleMatrixToHData, hZImpl⟩ := happ C hC n ((hmax C hC).1.trans hn) θ
  obtain ⟨matrixInProof_55, hT, hb⟩ := split n hn0Impl
  let ε : (∀ p, Fin n → A p) → ∀ v, Fin n → A' v := ev (fun v _ => a₀ v) fun p a i => e p (a i)
  refine ⟨Fin J × β, inferInstance, fun t x => cardInProof_7 (M t.1) (matrixInProof_55 t.2) (ε x), fun t => 1 / 2 ^ k t.1,
    fun x => SubgroupIntSubmoduleMatrixToHData (ε x), ?_, fun t => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, show η * n = η / 2 * n + η / 2 * n by ring, Real.exp_add]
    exact mul_le_mul hJImpl hβ (Nat.cast_nonneg _) (Real.exp_pos _).le
  · have := (hb t.2).2 (fun v a b => M t.1 v a b) (fun v _ => a₀ v) fun p a i => e p (a i)
    simp only [SignType.intCast_cast] at this
    exact this.mono (le_trans (pow_le_pow_left₀ (by linarith) (by nlinarith) n) hHn)
  · refine (cardHterm (a := fun _ => 1) (fun v a b => ?_) (hb t.2).1 _).trans (le_trans ?_ hHn)
    · cases M t.1 v a b <;> simp
    · simp only [one_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, prod_pow, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) n
  · have logHeightLeFinrank : tensorPower n (fun x => B' (ev a₀ e x)) x = tensorPower n B' (ε x) :=
      prod_congr rfl fun i _ => congrArg B' (funext fun v => by rcases v with p | z <;> rfl)
    have hsum : ∑ t : Fin J × β, 1 / 2 ^ k t.1 * (cardInProof_7 (M t.1) (matrixInProof_55 t.2) (ε x) : ℝ) =
        ∑ j, (cardInProof_7 (M j) (tensorPower n T) (ε x) : ℝ) / 2 ^ k j := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      simp only [hT, cardInProof_7, sumIdentity_29, Finset.sum_apply, Rat.cast_sum, ← mul_sum]
      ring
    rw [logHeightLeFinrank, hsum]
    exact hZImpl (ε x)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem univPush {κ : Type} [Fintype κ] [DecidableEq κ] {Y' : P ⊕ Z → Type}
    [∀ v, Fintype (Y' v)] {T : κ → (∀ v, Y v) → ℚ} {U : (∀ v, Y' v) → ℚ} {q : ℕ} (hq : 0 < q) {H : ℝ} (hH : q ≤ H)
    (h : ∀ u, MaxCondition ((q : ℚ) • T u) U) (s : Z → P) :
    SubmoduleSystemBasisSubmoduleRetData A A' H (∑ u, T u) (tensorKroneckerProduct (equalityTensor (A := κ) univ) (push (Sum.elim id s) U)) := by
  refine fun C a₀ e => ⟨q, hq, hH, ?_⟩
  have hsum : (q : ℚ) • (fun x => applyTensorMaps (fun v a b => (C v a b : ℚ)) (∑ u, T u) (ev a₀ e x)) =
      ∑ u, fun x => applyTensorMaps (fun v a b => (C v a b : ℚ)) ((q : ℚ) • T u) (ev a₀ e x) := by
    funext x
    simp only [sumIdentity_29, smulApplySmulEqMulEq, Pi.smul_apply, Finset.sum_apply, smul_sum]
  rw [hsum]
  refine MaxCondition.mprInProof fun u => (pushGt a₀ e s _).trans (MaxCondition.push ?_ _)
  exact MaxCondition.trans ⟨C, fun _ => rfl⟩ (h u)

abbrev valuationIdentity_6 {L : ℕ} (S : ι → (∀ v, Y v) → ℚ) (N : (ι → Fin (L + 1)) → ℕ) (s : (ι → Fin (L + 1)) → Z → P) :=
  sumMemSubmodule fun b => tensorKroneckerProduct (equalityTensor (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (elimEqMatrix S b))

omit [Nonempty P] in
theorem integralValuationIdentity {L : ℕ} {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j)) (N : (ι → Fin (L + 1)) → ℕ)
    (s : (ι → Fin (L + 1)) → Z → P) : Integral (valuationIdentity_6 S N s) :=
  Integral.sumMemSubmodule fun _ => (integralInProof_2 _).kroneckerMapEqTrace ((Integral.integralInProof fun _ => hS _).push _)

set_option synthInstance.maxSize 512 in
theorem termIdentity_4 {L n : ℕ} (hn : 0 < n) {S : ι → (∀ v, Y v) → ℚ} {y : ι → ∀ v, Y v} {t : ι → ℤ}
    (ht : ∀ j, S j (y j) = t j) (ht0Impl : ∀ j, t j ≠ 0) {N : (ι → Fin (L + 1)) → ℕ} (s : (ι → Fin (L + 1)) → Z → P)
    (b : ι → Fin (L + 1)) (hN : Fintype.card {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b} ≤ N b ^ n) {H : ℝ}
    (hH : ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ) ≤ H) :
    SubmoduleSystemBasisSubmoduleRetData A A' (H ^ n) (∑ u : {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b}, term S u.1) (tensorPower n (valuationIdentity_6 S N s)) := by
  intro C a₀ e
  have hq : 0 < (∏ m : Σ j, Fin (b j + 1), t m.1).natAbs := Int.natAbs_pos.2 (prod_ne_zero_iff.2 fun m _ => ht0Impl _)
  rcases isEmpty_or_nonempty {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b} with hu | hu
  · rw [Fintype.sum_empty, valueEqZero_171]
    exact (longMap _).onePos (one_le_pow₀ (le_trans (by exact_mod_cast hq) hH))
  have : Nonempty (Fin n → Fin (N b)) := Fintype.card_pos_iff.1 (by simpa using Fintype.card_pos.trans_le hN)
  refine (univPush (U := tensorPower n (elimEqMatrix S b)) (pow_pos hq n) ?_ ?_ (s b) C a₀ e).leRfl_5 ?_
  · rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hH n
  · rintro ⟨u, rfl⟩
    exact natAbsTerm ht hn u
  · refine MaxCondition.trans ?_ ((ofIsomorphicEquiv_2 _ _ n).2.trans ((MaxCondition.subInProof_44 (fun b =>
      tensorKroneckerProduct (equalityTensor (A := Fin (N b)) (univ : Finset P)) (push (Sum.elim id (s b)) (elimEqMatrix S b))) b).finrankEqSubmodule n))
    refine MaxCondition.kroneckerMapEqTrace ((embeddingNonemptyOfCardLe univ (by simpa using hN)).trans (ofIsomorphicEquiv_3 univ n).2) ?_
    exact MaxCondition.sub' (fun _ a i v => a v i) fun _ => rfl

theorem valuationIdentity_46 {X : P → Type} [∀ p, Fintype (X p)] {B : (∀ p, X p) → ℚ} (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, Integral (S j) ∧ S j ≠ 0) (h : MemExpCondition O (push Sum.inl B) (∑ j, S j)) (L : ℕ) {N : (ι → Fin (L + 1)) → ℕ}
    (hN : ∀ n, 0 < n → ∀ b, Fintype.card {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b} ≤ N b ^ n)
    (s : (ι → Fin (L + 1)) → Z → P) : MemExpCondition O (tensorPower L B) (valuationIdentity_6 S N s) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hB
  choose y hy using fun j => Function.ne_iff.1 (hS j).2
  choose t ht using fun j => (hS j).1 (y j)
  have ht0Impl : ∀ j, t j ≠ 0 := fun j h0 => hy j (by rw [ht, h0]; rfl)
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : ι × ∀ v, Y v => |(S p.1 p.2 : ℝ)|
  obtain ⟨r', hr'⟩ := Finite.exists_le fun b : ι → Fin (L + 1) => ((∏ m : Σ j, Fin (b j + 1), t m.1).natAbs : ℝ)
  obtain ⟨H, expInProof_149, coeffCondition_100, hCard_15⟩ : ∃ H : ℝ, 1 ≤ H ∧ (Fintype.card ι * |r|) ^ L ≤ H ∧ r' ≤ H :=
    ⟨max 1 (max _ r'), by simp, le_max_of_le_right (le_max_left ..), by simp⟩
  have logHeightLeFinrank : tensorPower L B = fun x => tensorPower L (push Sum.inl B) (ev (A' := fun _ : P ⊕ Z => Fin L → ∀ p, X p) (fun _ _ => x₀)
      (fun p a l => Function.update x₀ p (a l)) x) := funext fun x => by simp [tensorPower, push, ev]
  rw [logHeightLeFinrank]
  refine halfPosCardGt (integralValuationIdentity (fun j => (hS j).1) N s) (h.finrankEqSubmodule L) _ _ (β := ι → Fin (L + 1)) expInProof_149
    fun n hn => ⟨fun b => ∑ u : {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b}, term S u.1, ?_, fun b => ⟨fun z => ?_,
      termIdentity_4 hn ht ht0Impl s b (hN n hn b) ((hr' b).trans hCard_15)⟩⟩
  · rw [termInProof, Fintype.sum_fiberwise]
  · have hcard : Fintype.card {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b} ≤ (Fintype.card ι ^ L) ^ n :=
      (Fintype.card_subtype_le _).trans_eq (by simp [← pow_mul, mul_comm])
    simp only [Finset.sum_apply, Rat.cast_sum]
    calc _ ≤ ∑ _u : {u : Fin n × Fin L → ι // ltSuccOfLeDivLeOfLeMul u = b}, (|r| ^ L) ^ n := (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun u _ => termLePow (fun j y => (hr (j, y)).trans (le_abs_self r)) _ _)
      _ ≤ ((Fintype.card ι : ℝ) ^ L) ^ n * (|r| ^ L) ^ n := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ H ^ n := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) coeffCondition_100 n

end ArithmeticProofFramework.SubIntegralTheory
