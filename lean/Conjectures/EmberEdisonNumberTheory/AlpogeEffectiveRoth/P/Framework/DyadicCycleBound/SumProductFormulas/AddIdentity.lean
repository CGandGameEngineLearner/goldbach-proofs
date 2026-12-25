module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.DyadicCycleBound.SumProductFormulas.AddMonoidAlgebraSignType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
open Finset hPowIdentity_7 Classical
open Fintype (card)
noncomputable section

section
variable {k k' : ℤ} {a b : ℚ} {ι : Type}

lemma destZpowAdd (h : AddMonoidAlgebraCondition_2 k a) (hk : k' ≤ k) : AddMonoidAlgebraCondition_2 k' a := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨n, rfl⟩ := Int.le.dest hk
  exact ⟨2 ^ n * z, by rw [zpow_add₀ two_ne_zero, zpow_natCast]; push_cast; ring⟩

lemma someInProof : AddMonoidAlgebraCondition_2 k 0 := ⟨0, by simp⟩

lemma someInProof_3 (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k b) : AddMonoidAlgebraCondition_2 k (a + b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z + z', by push_cast; ring⟩

lemma someInProof_2 (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k b) : AddMonoidAlgebraCondition_2 k (a - b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z - z', by push_cast; ring⟩

lemma zpowAddTwoNeZero (h : AddMonoidAlgebraCondition_2 k a) (h' : AddMonoidAlgebraCondition_2 k' b) : AddMonoidAlgebraCondition_2 (k + k') (a * b) := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨z', rfl⟩ := h'
  exact ⟨z * z', by rw [zpow_add₀ two_ne_zero]; push_cast; ring⟩

lemma exactsInProof (p : Prop) : AddMonoidAlgebraCondition_2 0 (adjoinEqTop p) := by
  by_cases hp : p
  exacts [⟨1, by simp [hp]⟩, ⟨0, by simp [hp]⟩]

lemma sumMembership_7 {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, AddMonoidAlgebraCondition_2 k (f j)) : AddMonoidAlgebraCondition_2 k (∑ j ∈ s, f j) :=
  sum_induction _ _ (fun _ _ => someInProof_3) someInProof h

lemma sumMemProd_2 (s : Finset ι) {k : ι → ℤ} {f : ι → ℚ} (h : ∀ j, AddMonoidAlgebraCondition_2 (k j) (f j)) :
    AddMonoidAlgebraCondition_2 (∑ j ∈ s, k j) (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj]; exact zpowAddTwoNeZero (h j) ih
end

lemma someEq (p : Prop) : ev (adjoinEqTop p) = adjoinEqTop p := by
  by_cases hp : p
  · simpa [hp] using submoduleEqZ_3 1
  · simpa [hp] using submoduleEqZ_3 0

lemma coeffIdentity_16 {ι : Type} (s : Finset ι) (f : ι → submoduleInProof_3) : ev (∏ j ∈ s, f j) = ∏ j ∈ s, ev (f j) := by
  induction s using Finset.induction_on with
  | empty => simpa using submoduleEqZ_3 1
  | insert j s hj ih => rw [prod_insert hj, prod_insert hj, searchProcedureMvPolynomial, ih]

variable {U : Type} [Fintype U] {σ : ℕ}

lemma sumEqAdd {K : Type} [AddCommMonoid K] (f : addMonoidAlgebra → K) :
    ∑ t, f t = f none + (f (some true) + f (some false)) := by
  rw [Fintype.sum_option, Fintype.sum_bool]

lemma condInProof_3 (w : (U → Bool) → ℚ) (g : U → addMonoidAlgebra → ℚ) :
    ∑ st : U → addMonoidAlgebra, w (fun u => decide (st u = some false)) * ∏ u, g u (st u) =
      ∑ S : U → Bool, w S * ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false)) := by
  have hfac : ∀ (u : U) (v : Bool), cond v (g u (some false)) (∑ t, g u t - g u (some false)) =
      ∑ t, adjoinEqTop (v = decide (t = some false)) * g u t := fun u v => by
    rw [sumEqAdd, sumEqAdd]
    cases v
    · simp [← add_assoc]
    · simp
  simp only [hfac, ← sumIdentity_8, prod_mul_distrib, prodIdentity, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (w _), sumIdentity_4]

lemma cardDivLeOne {e : ℕ} (g : U → addMonoidAlgebra → ℚ) (hI : ∀ u, |∑ t, g u t| ≤ 1)
    (hE : ∀ u, |g u (some false)| ≤ 1 / 2 ^ e) :
    |∑ st : U → addMonoidAlgebra, adjoinEqTop (σ < #{u | st u = some false}) * ∏ u, g u (st u)| ≤ 2 ^ (2 * card U) / 2 ^ (e * σ) := by
  have he : (1 : ℚ) / 2 ^ e ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ one_le_two)
  have hS := condInProof_3 (fun S => adjoinEqTop (σ < #{u | S u = true})) g
  simp only [decide_eq_true_eq] at hS
  have htermImpl : ∀ S : U → Bool, |adjoinEqTop (σ < #{u | S u = true}) *
      ∏ u, cond (S u) (g u (some false)) (∑ t, g u t - g u (some false))| ≤ 2 ^ card U * (1 / 2 ^ e) ^ σ := by
    intro S
    by_cases hσ : σ < #{u | S u = true}
    swap
    · rw [valueEqZero_9 hσ, zero_mul, abs_zero]; positivity
    rw [oneIdentity_2 hσ, one_mul, abs_prod]
    calc _ ≤ ∏ u, 2 * (if S u = true then (1 : ℚ) / 2 ^ e else 1) := by
          refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
          have h1 := hI u
          have h2 := hE u
          have h3 := abs_nonneg (g u (some false))
          cases S u
          · simp only [Bool.cond_false, Bool.false_eq_true, ite_false]
            linarith [abs_sub (∑ t, g u t) (g u (some false))]
          · simp only [Bool.cond_true, ite_true]
            linarith
      _ = 2 ^ card U * (1 / 2 ^ e) ^ #{u | S u = true} := by
          rw [prod_mul_distrib, prod_const, card_univ, ← prod_filter, prod_const]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) he hσ.le) (by positivity)
  rw [hS]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun S _ => htermImpl S).trans_eq ?_)
  have hcard : card (U → Bool) = 2 ^ card U := by simp
  rw [card_univ, hcard, nsmul_eq_mul, two_mul, pow_add, pow_mul, one_div_pow]
  push_cast
  ring

lemma cardInProof_51 {b ζ : ℕ} (g : U → addMonoidAlgebra → ℚ) (hI : ∀ u, AddMonoidAlgebraCondition_2 0 (∑ t, g u t))
    (hE : ∀ u, AddMonoidAlgebraCondition_2 (-b) (g u (some false))) (hZImpl : ∀ u, AddMonoidAlgebraCondition_2 ζ (g u (some true))) (st : U → addMonoidAlgebra)
    (hσ : σ < #{u | st u = some true}) : AddMonoidAlgebraCondition_2 (ζ * σ - b * card U) (∏ u, g u (st u)) := by
  have hX : ∀ u, AddMonoidAlgebraCondition_2 (-b) (g u none) := fun u => by
    have := someInProof_2 (destZpowAdd (hI u) (by omega)) (someInProof_3 (destZpowAdd (hZImpl u) (by omega)) (hE u))
    rwa [sumEqAdd, add_sub_cancel_right] at this
  have hfac : ∀ u, AddMonoidAlgebraCondition_2 ((if st u = some true then (ζ : ℤ) else 0) - b) (g u (st u)) := fun u => by
    rcases st u with _ | _ | _
    · simpa using hX u
    · simpa using hE u
    · exact destZpowAdd (hZImpl u) (by simp)
  refine destZpowAdd (sumMemProd_2 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_comm _ (b : ℤ),
    mul_comm _ (ζ : ℤ)]
  gcongr

lemma addIdentity_249 (n : Bool → ℕ) :
    (1 : ℚ) = adjoinEqTop (∀ b, n b ≤ σ) + adjoinEqTop (σ < n false) + adjoinEqTop (n false ≤ σ ∧ σ < n true) := by
  rw [Bool.forall_bool]
  simp only [← not_le]
  by_cases h : n false ≤ σ <;> by_cases h' : n true ≤ σ <;> simp [h, h', -not_le]

end
end ArithmeticProofFramework.DyadicCycleBound.AbsProdMapDomainRingHomTheory
