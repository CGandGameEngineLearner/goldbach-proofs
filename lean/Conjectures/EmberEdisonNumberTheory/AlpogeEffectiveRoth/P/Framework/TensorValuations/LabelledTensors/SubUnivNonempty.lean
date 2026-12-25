module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelledTensors.RecGt

@[expose] public section

open Finset

namespace ArithmeticProofFramework.L2Point

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  {M : Type} [Fintype M] [DecidableEq M] {P : Type} (F : TensorValuation P)

theorem aLeB_19 {a b c : ℝ} (h : ∀ n : ℕ, n * a ≤ n * b + c) : a ≤ b := by
  by_contra hab
  have hpos : 0 < a - b := by linarith [not_le.1 hab]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / (a - b))
  have h1 := (div_lt_iff₀ hpos).1 hn
  have h2 := h n
  nlinarith

noncomputable def subInProof_111 (y : V → P) (S : Finset V) : ℝ := F.g fun v : S => y v

theorem univIdentity_35 (y : V → P) : subInProof_111 F y univ = F.g y := by
  refine F.leAntisymmLogEq (Set.Subset.antisymm ?_ ?_)
  · rintro _ ⟨v, rfl⟩
    exact ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨⟨v, mem_univ v⟩, rfl⟩

def subInProof_61 (S : Finset V) (T : M → (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  ∑ m, if ∀ u ∈ S, (z u).2 = m then T m fun v => (z v).1 else 0

theorem sumEqSingleIteEqLeftGt {S : Finset V} (hS : S.Nonempty) (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {m : M}
    (h : ∀ u ∈ S, (z u).2 = m) : subInProof_61 S T z = T m fun v => (z v).1 := by
  obtain ⟨u, hu⟩ := hS
  rw [subInProof_61, sum_eq_single m, ite_eq_left h]
  · exact fun m' _ hm' => ite_eq_right fun h' => hm' ((h' u hu).symm.trans (h u hu))
  · exact fun hm => absurd (mem_univ m) hm

theorem valueEqZero_473 {S : Finset V} (T : M → (∀ v, X v) → ℚ) {z : ∀ v, X v × M} {u v : V} (hu : u ∈ S)
    (hvImpl : v ∈ S) (h : (z u).2 ≠ (z v).2) : subInProof_61 S T z = 0 :=
  sum_eq_zero fun _ _ => ite_eq_right fun h' => h ((h' u hu).trans (h' v hvImpl).symm)

theorem polynomialBound_46 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (q : V) :
    F.val (labelledTensor (subInProof_61 (insert q S) T) y) ≤
      F.val (labelledTensor (subInProof_61 S T) y) + (subInProof_111 F y (insert q S) - subInProof_111 F y S) * Real.log (Fintype.card M) := by
  have hc : ∀ z : ∀ v, X v × M, subInProof_61 S T z ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 :=
    fun z hz u hu v hvImpl => by_contra fun h => hz (valueEqZero_473 T hu hvImpl h)
  refine le_trans (F.finrankBound (IsRationalTensorRestriction.sub' (fun _ a => (a, a.2)) fun z => ?_) y)
    (F.polynomialBound (subInProof_61 S T) y S hS (fun _ a => a.2) hc q)
  by_cases h : ∀ u ∈ S, (z u).2 = (z q).2
  · rw [ite_eq_left h, sumEqSingleIteEqLeftGt hS T h, sumEqSingleIteEqLeftGt (insert_nonempty q S) T (m := (z q).2)]
    exact forall_mem_insert .. |>.2 ⟨rfl, h⟩
  · rw [ite_eq_right h]
    obtain ⟨u, hu, hNeInProof⟩ : ∃ u ∈ S, (z u).2 ≠ (z q).2 := by simpa using h
    exact valueEqZero_473 T (mem_insert_of_mem hu) (mem_insert_self q S) hNeInProof

theorem polynomialBound_29 (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) (B : Finset V) :
    F.val (labelledTensor (subInProof_61 (B ∪ S) T) y) ≤
      F.val (labelledTensor (subInProof_61 S T) y) + (subInProof_111 F y (B ∪ S) - subInProof_111 F y S) * Real.log (Fintype.card M) := by
  induction B using Finset.induction_on with
  | empty => simp
  | insert q B _ ih =>
    have := polynomialBound_46 F T y (hS.mono (subset_union_right (s₁ := B))) q
    rw [insert_union]
    linarith

theorem equivPerm_31 [Nonempty V] (T : M → (∀ v, X v) → ℚ) :
    IsRationalTensorRestriction (tensorKroneckerProduct (equalityTensor (A := Equiv.Perm M) univ) (integralInProof (X := fun _ : M => X) T))
      (integralInProof (X := fun (_ : M) v => X v × M) fun _ => subInProof_61 univ T) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.2 (a.1 i), a.1 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [tensorKroneckerProduct, integralInProof, equalityTensor]
  by_cases h : ∀ u ∈ (univ : Finset V), ∀ v ∈ (univ : Finset V), (z u).1 = (z v).1
  · have hσ : ∀ v, (z v).1 = (z o).1 := fun v => h v (mem_univ v) o (mem_univ o)
    rw [ite_eq_left h, one_mul, ← Equiv.prod_comp (z o).1]
    refine prod_congr rfl fun i _ => ?_
    rw [sumEqSingleIteEqLeftGt univ_nonempty T (m := (z o).1 i) fun u _ => by rw [hσ u]]
    simp only [hσ]
  · rw [ite_eq_right h, zero_mul]
    obtain ⟨u, v, i, hNeInProof⟩ : ∃ u v i, (z u).1 i ≠ (z v).1 i := by simpa [Equiv.ext_iff] using h
    exact (prod_eq_zero (mem_univ i) (valueEqZero_473 T (mem_univ u) (mem_univ v) hNeInProof)).symm

theorem logBound_228 (N : ℕ) : N * Real.log N - N ≤ Real.log N.factorial := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hfac : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h := Real.log_le_log (by positivity) (Real.pow_div_factorial_le_exp (N : ℝ) hpos.le N)
  rw [Real.log_div (by positivity) hfac.ne', Real.log_pow, Real.log_exp] at h
  linarith

theorem logLePolynomial_5 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * (Real.log (Fintype.card M) - 1) ≤ F.val (labelledTensor (subInProof_61 univ T) y) := by
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have hD : subInProof_61 univ T ≠ 0 := by
    obtain ⟨m⟩ := ‹Nonempty M›
    exact (IsRationalTensorRestriction.sub' (S := T m) (fun _ a => (a, m)) fun z =>
      (sumEqSingleIteEqLeftGt univ_nonempty T (z := fun v => (z v, m)) fun _ _ => rfl).symm).lamNeZero (hT m)
  have h1 := F.finrankBound (equivPerm_31 T) y
  rw [F.mul _ _ y (neIffArbitrary _) (integralNeZero hT), F.mvPolynomialIdentity, F.integralInProof _ hT, F.integralInProof _ fun _ => hD,
    Fintype.card_perm, sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : Fintype.card M * s ≤ ∑ m, F.val (labelledTensor (T m) y) := by
    simpa using card_nsmul_le_sum univ (fun m => F.val (labelledTensor (T m) y)) s fun m _ => (h m).2
  have h3 := mul_le_mul_of_nonneg_left (logBound_228 (Fintype.card M)) (F.valueNonneg_17 y)
  have hN : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_left ?_ hN
  linarith

theorem integralGt [Nonempty V] (T : M → (∀ v, X v) → ℚ) (n : ℕ) :
    IsRationalTensorRestriction (subInProof_61 univ fun w : Fin n → M => integralInProof (X := fun _ : Fin n => X) fun i => T (w i))
      (tensorPower n (subInProof_61 univ T)) := by
  refine IsRationalTensorRestriction.sub' (fun _ a i => (a.1 i, a.2 i)) fun z => ?_
  obtain ⟨o⟩ := ‹Nonempty V›
  by_cases h : ∀ u, (z u).2 = (z o).2
  · rw [sumEqSingleIteEqLeftGt univ_nonempty _ fun u _ => h u]
    exact prod_congr rfl fun i _ =>
      (sumEqSingleIteEqLeftGt univ_nonempty T (z := fun v => ((z v).1 i, (z v).2 i)) fun u _ => congrFun (h u) i).symm
  · obtain ⟨u, hu⟩ := not_forall.1 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    rw [valueEqZero_473 _ (mem_univ u) (mem_univ o) hu]
    exact (prod_eq_zero (mem_univ i) (valueEqZero_473 T (mem_univ u) (mem_univ o) hi)).symm

theorem logLePolynomial_6 [Nonempty V] [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + F.g y * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subInProof_61 univ T) y) := by
  refine aLeB_19 (c := F.g y) fun n => ?_
  have hT : ∀ m, T m ≠ 0 := fun m => (h m).1
  have h1 := logLePolynomial_5 F (fun w : Fin n → M => integralInProof (X := fun _ : Fin n => X) fun i => T (w i)) y
    (s := n * s) fun w => ⟨integralNeZero fun i => hT (w i), by
      rw [F.integralInProof _ fun i => hT (w i)]
      simpa using card_nsmul_le_sum univ (fun i => F.val (labelledTensor (T (w i)) y)) s fun i _ => (h (w i)).2⟩
  have h2 := F.finrankBound (integralGt T n) y
  rw [F.pow] at h2
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  linarith

theorem logLePolynomial_2 [Nonempty M] (T : M → (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {s : ℝ}
    (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y)) :
    s + subInProof_111 F y S * Real.log (Fintype.card M) ≤ F.val (labelledTensor (subInProof_61 S T) y) := by
  have : Nonempty V := ⟨hS.choose⟩
  have h1 := logLePolynomial_6 F T y h
  have h2 := polynomialBound_29 F T y hS univ
  rw [union_eq_left.2 (subset_univ S), univIdentity_35] at h2
  linarith

end ArithmeticProofFramework.L2Point
