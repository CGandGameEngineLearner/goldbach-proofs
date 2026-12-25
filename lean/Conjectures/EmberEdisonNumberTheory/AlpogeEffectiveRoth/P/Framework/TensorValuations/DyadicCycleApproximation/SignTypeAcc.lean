module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.Right

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory

variable {X Y R A B A' B' : Type}

def mvPolynomialGtBit [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def signType_2 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (T 0 (x 0) hAbel signType_10 : ℤ) * (T 1 (x 1) hAbel signType_9 : ℤ) *
    (T 2 (x 2) i₂₃ signType_9 : ℤ) * (T 3 (x 3) i₂₃ signType_10 : ℤ)

theorem integrableEqExp {N : ℕ} (t : DyadicFourCycleTable N) (x : Fin 4 → Fin (2 ^ N)) :
    t.contract x = signType_2 t.table x / 2 ^ t.h := by
  simp [DyadicFourCycleTable.contract, signType_2]

theorem cardSignType [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) :
    |signType_2 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have one : ∀ a b c d : SignType, |(a : ℤ) * b * c * d| ≤ 1 := by decide
  have step : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) (c : ℤ), (∀ i, |f i| ≤ c) → |∑ i, f i| ≤ Fintype.card ι * c :=
    fun f c h => (abs_sum_le_sum_abs _ _).trans (by simpa using sum_le_card_nsmul univ _ c fun i _ => h i)
  refine (step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => step _ _ fun _ => one ..).trans_eq ?_
  push_cast
  ring

private theorem sumIdentity_213 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e) (f : A' → ℤ)
    (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ _ h fun _ => rfl).symm

private theorem extendIdentity_5 [Fintype A] [Fintype B] [Fintype B'] (T : Fin 4 → X → A → B → SignType)
    {e : B → B'} (he : Function.Injective e) :
    signType_2 (fun v x i => Function.extend e (T v x i) 0) = signType_2 T := by
  have h0 : ∀ (g : B → SignType) (k : B'), k ∉ Set.range e → Function.extend e g 0 k = 0 :=
    fun g k hk => Function.extend_apply' _ _ _ hk
  funext x
  refine sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  rw [sumIdentity_213 he _ fun k hk => by simp [h0 _ k hk]]
  refine sum_congr rfl fun k _ => ?_
  rw [sumIdentity_213 he _ fun k hk => by simp [h0 _ k hk]]
  simp only [he.extend_apply]

private theorem extendIdentity_4 [Fintype A] [Fintype A'] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    {e : A → A'} (he : Function.Injective e) :
    signType_2 (fun v x => Function.extend e (T v x) 0) = signType_2 T := by
  have h0 : ∀ (g : A → B → SignType) (i : A'), i ∉ Set.range e → Function.extend e g 0 i = 0 :=
    fun g i hi => Function.extend_apply' _ _ _ hi
  funext x
  unfold signType_2
  rw [sumIdentity_213 he _ fun i hi => by simp [h0 _ i hi]]
  refine sum_congr rfl fun i _ => ?_
  rw [sumIdentity_213 he _ fun i hi => by simp [h0 _ i hi]]
  simp only [he.extend_apply]

def SignTypeCondition_2 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = signType_2 T

theorem embeddingNonemptyOfCardLe_3 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ} (hN : p + q ≤ N)
    (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) : SignTypeCondition_2 N (signType_2 T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := B) (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((extendIdentity_4 _ e.injective).trans (extendIdentity_5 T e'.injective)).symm⟩

theorem SignTypeCondition_2.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : SignTypeCondition_2 N f) (hN : N ≤ N') : SignTypeCondition_2 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact embeddingNonemptyOfCardLe_3 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem SignTypeCondition_2.intermediateFieldGt {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : SignTypeCondition_2 N f) (a : Fin 4 → Y → SignType) (g : Y → X) :
    SignTypeCondition_2 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [signType_2, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

def CardAccCondition_2 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, SignTypeCondition_2 N (f i)) ∧
    ∀ x, |θ * mvPolynomialGtBit x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem CardAccCondition_2.accBound (h : CardAccCondition_2 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ HasDyadicCycleApproximation n J' θ acc := by
  obtain ⟨ι, _, f, e, Z, hJImpl, hf, h⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → DyadicFourCycleTable n := fun i => ⟨p i, hp i, e i, T i⟩
  refine ⟨_, hJImpl, fun j => t ((Fintype.equivFin ι).symm j), Z, fun x => ?_⟩
  rw [(Fintype.equivFin ι).symm.sum_comp fun i => (t i).contract x]
  simpa only [integrableEqExp, t, ← hT, oppositePairIndicator, mvPolynomialGtBit] using h x

private theorem signTypeIdentity_7 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ)) = mvPolynomialGtBit x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · by_cases h0 : x 0 = x 2 <;> by_cases h1 : x 1 = x 3 <;> simp [mvPolynomialGtBit, Fin.prod_univ_four, h0, h1, eq_comm]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp_all [Fin.prod_univ_four]

theorem CardAccCondition_2.mvPolynomialIdentity_6 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R] (h : CardAccCondition_2 X N J θ acc)
    (e : Y ≃ X × R) : CardAccCondition_2 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, d, Z, hJImpl, hf, h⟩ := h
  refine ⟨ι × R × R, inferInstance, _, fun i => d i.1,
    fun y => mvPolynomialGtBit (fun v => (e (y v)).2) * Z fun v => (e (y v)).1, ?_,
    fun i => (hf i.1).intermediateFieldGt (fun v y => if (e y).2 = ![i.2.1, i.2.2, i.2.1, i.2.2] v then 1 else 0) fun y => (e y).1,
    fun y => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, ← sq]
    push_cast
    gcongr
  · have hc : mvPolynomialGtBit y = mvPolynomialGtBit (fun v => (e (y v)).2) * mvPolynomialGtBit fun v => (e (y v)).1 := by
      simp only [mvPolynomialGtBit, ← e.injective.eq_iff (a := y _), Prod.ext_iff, ite_zero_mul_ite_zero, mul_one]
      exact if_congr (by tauto) rfl rfl
    have hs := signTypeIdentity_7 fun v => (e (y v)).2
    have hle : |(mvPolynomialGtBit (fun v => (e (y v)).2) : ℝ)| ≤ 1 := by
      unfold mvPolynomialGtBit
      split_ifs <;> simp
    have := mul_le_mul hle (h fun v => (e (y v)).1) (abs_nonneg _) zero_le_one
    rw [one_mul, ← abs_mul] at this
    convert this using 2
    rw [Fintype.sum_prod_type, hc, mul_sub, mul_sub, mul_sum]
    simp only [Int.cast_mul, mul_div_assoc, ← sum_mul, ← Int.cast_sum, hs]
    ring

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory
