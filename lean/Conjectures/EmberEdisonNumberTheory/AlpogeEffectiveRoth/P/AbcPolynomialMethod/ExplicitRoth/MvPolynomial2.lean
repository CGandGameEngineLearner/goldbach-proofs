import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.BinaryFormValueBounds.LogCondition

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

def mvPolynomialInProof_108 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  aeval (![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1] : Fin 2 → MvPolynomial (Fin 2) ℤ) F



private def mvPolynomialInProof_572 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C e * X 1]

private def mvPolynomialInProof_492 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![C (a : ℚ) * X 0 + C (b : ℚ) * X 1, C (c : ℚ) * X 0 + C (e : ℚ) * X 1]

private def mvPolynomialInProof_527 (a b c e : ℤ) : Fin 2 → MvPolynomial (Fin 2) ℚ :=
  ![(C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (e : ℚ) * X 0 - C (b : ℚ) * X 1),
    (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ)) * (C (a : ℚ) * X 1 - C (c : ℚ) * X 0)]

private theorem mvPolynomialEqAeval_21 (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    mvPolynomialInProof_108 a b c e F = aeval (mvPolynomialInProof_572 a b c e) F := rfl

private theorem evalIdentity_256 (g : Fin 2 → ℤ) (h : Fin 2 → MvPolynomial (Fin 2) ℤ)
    (P : MvPolynomial (Fin 2) ℤ) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem mvPolynomialEqAdd (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) :
    optionEquivLeftEqAeval_2 (mvPolynomialInProof_108 a b c e F) x y = optionEquivLeftEqAeval_2 F (a * x + b * y) (c * x + e * y) := by
  unfold optionEquivLeftEqAeval_2
  have hvImpl : (fun l => eval ![x, y] (mvPolynomialInProof_572 a b c e l)) = ![a * x + b * y, c * x + e * y] := by
    funext i
    fin_cases i <;> simp [mvPolynomialInProof_572]
  rw [mvPolynomialEqAeval_21, evalIdentity_256, hvImpl]

private theorem squarefreeInProof_5 {R G : Type*} [CommRing R] [FunLike G R R] [RingHomClass G
    R R]
    (f g : G) (hfg : ∀ p, f (g p) = p) (hgf : ∀ p, g (f p) = p) {P : R} (hP : Squarefree P) :
    Squarefree (f P) := by
  unfold Squarefree at hP ⊢
  intro y hy
  have h1 : g y * g y ∣ P := by
    obtain ⟨z, hz⟩ := hy
    exact ⟨g z, by rw [← map_mul, ← map_mul, ← hz, hgf]⟩
  have h2 := (hP _ h1).map f
  rwa [hfg] at h2

private theorem castRingHomEqAeval (a b c e : ℤ) (F : MvPolynomial (Fin 2) ℤ) :
    map (Int.castRingHom ℚ) (mvPolynomialInProof_108 a b c e F) = aeval (mvPolynomialInProof_492 a b c e) (map (Int.castRingHom ℚ)
        F) := by
  have hvw : ∀ i, map (Int.castRingHom ℚ) (mvPolynomialInProof_572 a b c e i) = mvPolynomialInProof_492 a b c e i := by
    intro i
    fin_cases i <;> simp [mvPolynomialInProof_572, mvPolynomialInProof_492]
  rw [mvPolynomialEqAeval_21]
  induction F using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, map_X, hp, hvw]

theorem mvPolynomialInProof_267 {d : ℕ} {a b c e : ℤ} {F : MvPolynomial (Fin 2) ℤ}
    (hdetImpl : a * e - b * c = 1 ∨ a * e - b * c = -1) (hF : IsHomogeneousSquarefreeCondition d F) : IsHomogeneousSquarefreeCondition d (mvPolynomialInProof_108 a
        b c e F) := by
  refine ⟨?_, ?_⟩
  · have hvImpl : ∀ i, (mvPolynomialInProof_572 a b c e i).IsHomogeneous 1 := by
      intro i
      fin_cases i
      · exact (isHomogeneous_C_mul_X a 0).add (isHomogeneous_C_mul_X b 1)
      · exact (isHomogeneous_C_mul_X c 0).add (isHomogeneous_C_mul_X e 1)
    have h := hF.1.eval₂ (algebraMap ℤ (MvPolynomial (Fin 2) ℤ)) (mvPolynomialInProof_572 a b c e)
      (fun r => by rw [MvPolynomial.algebraMap_eq]; exact isHomogeneous_C _ _) hvImpl
    rw [one_mul] at h
    rw [mvPolynomialEqAeval_21, aeval_def]
    exact h
  · have hz : (a * e - b * c) ^ 2 = 1 := by
      rcases hdetImpl with h | h <;> rw [h] <;> norm_num
    have hq : ((a : ℚ) * e - b * c) ^ 2 = 1 := by exact_mod_cast hz
    have hD : (C (a : ℚ) * C (e : ℚ) - C (b : ℚ) * C (c : ℚ) : MvPolynomial (Fin 2) ℚ) ^ 2 = 1 := by
      rw [← map_mul, ← map_mul, ← map_sub, ← map_pow, hq, map_one]
    have e1 : ∀ p, aeval (mvPolynomialInProof_492 a b c e) (aeval (mvPolynomialInProof_527 a b c e) p) = p := by
      have h : (aeval (mvPolynomialInProof_492 a b c e)).comp (aeval (mvPolynomialInProof_527 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvPolynomialInProof_492 a b c e) (aeval (mvPolynomialInProof_527 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvPolynomialInProof_492, mvPolynomialInProof_527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvPolynomialInProof_492 a b c e) (aeval (mvPolynomialInProof_527 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvPolynomialInProof_492, mvPolynomialInProof_527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    have e2 : ∀ p, aeval (mvPolynomialInProof_527 a b c e) (aeval (mvPolynomialInProof_492 a b c e) p) = p := by
      have h : (aeval (mvPolynomialInProof_527 a b c e)).comp (aeval (mvPolynomialInProof_492 a b c e)) = AlgHom.id ℚ _ := by
        refine MvPolynomial.algHom_ext fun i => ?_
        have h0 : aeval (mvPolynomialInProof_527 a b c e) (aeval (mvPolynomialInProof_492 a b c e) (X 0 : MvPolynomial (Fin 2) ℚ))
            = X 0 := by
          simp only [mvPolynomialInProof_492, mvPolynomialInProof_527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 0 : MvPolynomial (Fin 2) ℚ) * hD
        have h1 : aeval (mvPolynomialInProof_527 a b c e) (aeval (mvPolynomialInProof_492 a b c e) (X 1 : MvPolynomial (Fin 2) ℚ))
            = X 1 := by
          simp only [mvPolynomialInProof_492, mvPolynomialInProof_527, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.head_cons, map_add, map_sub,
            map_mul, aeval_C, MvPolynomial.algebraMap_eq]
          linear_combination (X 1 : MvPolynomial (Fin 2) ℚ) * hD
        fin_cases i
        · exact h0
        · exact h1
      exact fun p => AlgHom.congr_fun h p
    rw [castRingHomEqAeval]
    exact squarefreeInProof_5 (aeval (mvPolynomialInProof_492 a b c e)) (aeval (mvPolynomialInProof_527 a b c e))
      e1 e2 hF.2

private theorem valueNonneg_122 (p : MvPolynomial (Fin 2) ℤ) : 0 ≤ IsOpenIsConnectedCondition p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem coeffIdentity_124 {p : MvPolynomial (Fin 2) ℤ} {S : Finset (Fin 2 →₀ ℕ)}
    (h : p.support ⊆ S) : IsOpenIsConnectedCondition p = ∑ m ∈ S, |(p.coeff m : ℝ)| := by
  unfold IsOpenIsConnectedCondition
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff] at hm
  simp [hm]

private theorem addBound_350 (p q : MvPolynomial (Fin 2) ℤ) : IsOpenIsConnectedCondition (p + q) ≤ IsOpenIsConnectedCondition p + IsOpenIsConnectedCondition q := by
  rw [coeffIdentity_124 (MvPolynomial.support_add : (p + q).support ⊆ p.support ∪ q.support),
    coeffIdentity_124 (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    coeffIdentity_124 (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add, Int.cast_add]
  exact abs_add_le _ _

private theorem sumBound_91 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    IsOpenIsConnectedCondition (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IsOpenIsConnectedCondition (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsOpenIsConnectedCondition]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (addBound_350 _ _).trans (add_le_add le_rfl ih)

private theorem monomialBound_2 (s : Fin 2 →₀ ℕ) (c : ℤ) : IsOpenIsConnectedCondition (monomial s c) ≤ |(c : ℝ)| := by
  rw [coeffIdentity_124 MvPolynomial.support_monomial_subset]
  simp

private theorem mulBoundInProof_205 (p q : MvPolynomial (Fin 2) ℤ) : IsOpenIsConnectedCondition (p * q) ≤ IsOpenIsConnectedCondition p * IsOpenIsConnectedCondition q := by
  have hpq : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) :=
      by
    conv_lhs => rw [p.as_sum, q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [hpq]
  calc IsOpenIsConnectedCondition (∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j))
      ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, IsOpenIsConnectedCondition (monomial (i + j) (p.coeff i * q.coeff j)) :=
        (sumBound_91 _ _).trans (Finset.sum_le_sum fun i _ => sumBound_91 _ _)
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, |(p.coeff i : ℝ)| * |(q.coeff j : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (monomialBound_2 _ _).trans (le_of_eq ?_)
        rw [Int.cast_mul, abs_mul]
    _ = IsOpenIsConnectedCondition p * IsOpenIsConnectedCondition q := by simp only [IsOpenIsConnectedCondition, Finset.sum_mul_sum]

private theorem mvPolynomialLeOne_15 : IsOpenIsConnectedCondition (1 : MvPolynomial (Fin 2) ℤ) ≤ 1 := by
  have h : (1 : MvPolynomial (Fin 2) ℤ) = monomial 0 1 := by rw [← C_1, C_apply]
  rw [h]
  exact (monomialBound_2 _ _).trans (by simp)

private theorem powBoundInProof_894 (p : MvPolynomial (Fin 2) ℤ) (k : ℕ) : IsOpenIsConnectedCondition (p ^ k) ≤ IsOpenIsConnectedCondition p ^ k := by
  induction k with
  | zero => simpa using mvPolynomialLeOne_15
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_205 _ _).trans (mul_le_mul_of_nonneg_right ih (valueNonneg_122 _))

private theorem prodBound_19 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 2) ℤ) :
    IsOpenIsConnectedCondition (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IsOpenIsConnectedCondition (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialLeOne_15
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (mulBoundInProof_205 _ _).trans (mul_le_mul_of_nonneg_left ih (valueNonneg_122 _))

private theorem mulBoundInProof_187 (c : ℤ) (p : MvPolynomial (Fin 2) ℤ) : IsOpenIsConnectedCondition (C c * p) ≤ |(c : ℝ)| * IsOpenIsConnectedCondition p
    :=
  (mulBoundInProof_205 _ _).trans (mul_le_mul_of_nonneg_right (by rw [C_apply]; exact monomialBound_2 _ _)
      (valueNonneg_122 _))

private theorem mvPolynomialLeAdd_7 (a b : ℤ) :
    IsOpenIsConnectedCondition (C a * X 0 + C b * X 1 : MvPolynomial (Fin 2) ℤ) ≤ |(a : ℝ)| + |(b : ℝ)| := by
  refine (addBound_350 _ _).trans (add_le_add ?_ ?_) <;>
  · rw [C_mul_X_eq_monomial]
    exact monomialBound_2 _ _

theorem mvPolynomialLeMax_2 {d : ℕ} (a b c e : ℤ) {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    IsOpenIsConnectedCondition (mvPolynomialInProof_108 a b c e F) ≤ ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) ^ d * IsOpenIsConnectedCondition F := by
  set M : ℝ := ((max (|a| + |b|) (|c| + |e|) : ℤ) : ℝ) with hM
  have hvImpl : ∀ i, IsOpenIsConnectedCondition (mvPolynomialInProof_572 a b c e i) ≤ M := by
    intro i
    fin_cases i
    · refine (mvPolynomialLeAdd_7 a b).trans ?_
      rw [hM]
      push_cast
      exact le_max_left _ _
    · refine (mvPolynomialLeAdd_7 c e).trans ?_
      rw [hM]
      push_cast
      exact le_max_right _ _
  have hsum : mvPolynomialInProof_108 a b c e F =
      ∑ m ∈ F.support, aeval (mvPolynomialInProof_572 a b c e) (monomial m (F.coeff m)) := by
    rw [mvPolynomialEqAeval_21]
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine (sumBound_91 _ _).trans ?_
  rw [IsOpenIsConnectedCondition, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hdegImpl : ∑ i ∈ m.support, m i = d := by
    have h := hF (MvPolynomial.mem_support_iff.mp hm)
    have h2 : Finsupp.degree m = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact h
    exact h2
  have hprodImpl : IsOpenIsConnectedCondition (m.prod fun i k => mvPolynomialInProof_572 a b c e i ^ k) ≤ M ^ d := by
    rw [Finsupp.prod]
    refine (prodBound_19 _ _).trans ?_
    refine (Finset.prod_le_prod₀ (fun i _ => valueNonneg_122 _)
      (fun i _ => (powBoundInProof_894 _ _).trans (pow_le_pow_left₀ (valueNonneg_122 _) (hvImpl i) _))).trans (le_of_eq
          ?_)
    rw [Finset.prod_pow_eq_pow_sum, hdegImpl]
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (mulBoundInProof_187 _ _).trans ?_
  rw [mul_comm (M ^ d)]
  exact mul_le_mul_of_nonneg_left hprodImpl (abs_nonneg _)

end ExplicitBounds.RothTheorem
