module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace BinaryForms
namespace ComapEqTruncTheory
open SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} {q : ℕ}

abbrev lengthInProof (q r e : ℕ) : ℕ := (e + q - 1 - r) / q

theorem addIff_13 {r : ℕ} (hr : r < q) {e j : ℕ} : j < lengthInProof q r e ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem addIdentity_181 {r : ℕ} (hr : r < q) (e : ℕ) : lengthInProof q r (e + q) = lengthInProof q r e + 1 := by
  rw [lengthInProof, lengthInProof, ← Nat.add_div_right _ (by omega : 0 < q)]
  congr 1
  omega

theorem mulEqM {r : ℕ} (hr : r < q) (m : ℕ) : lengthInProof q r (q * m) = m := by
  refine eq_of_forall_lt_iff fun j => (addIff_13 hr).trans ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_mul_lt_mul_left (lt_of_le_of_lt (Nat.le_add_right _ r) h) q.zero_le
  · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
    rw [mul_add] at this
    omega

def comapDistinct (e : ℕ) (r : Fin q) (j : Fin (lengthInProof q r e)) : Fin e := ⟨q * j + r, (addIff_13 r.2).1 j.2⟩

theorem bijectiveGtComapDistinct (hq : 0 < q) (e : ℕ) :
    Function.Bijective fun p : Σ r : Fin q, Fin (lengthInProof q r e) => comapDistinct e p.1 p.2 := by
  constructor
  · rintro ⟨r, j⟩ ⟨r', j'⟩ h
    have h : q * j + r = q * j' + r' := congrArg Fin.val h
    obtain rfl : r = r' := Fin.ext <| by
      have := congrArg (· % q) h
      simpa [Nat.mod_eq_of_lt] using this
    obtain rfl : j = j' := Fin.ext (Nat.eq_of_mul_eq_mul_left hq (by omega))
    rfl
  · intro i
    exact ⟨⟨⟨i % q, Nat.mod_lt _ hq⟩, ⟨i / q, (addIff_13 (Nat.mod_lt _ hq)).2 (by rw [Nat.div_add_mod]; exact i.2)⟩⟩,
      Fin.ext (Nat.div_add_mod i q)⟩

theorem icoEqExp (hq : 0 < q) (e : ℕ) : ∑ r : Fin q, lengthInProof q r e = e := by
  simpa using Fintype.card_of_bijective (bijectiveGtComapDistinct hq e)

theorem addIdentity_257 (hq : 0 < q) (r : Fin q) (e : ℕ) :
    (r = ⟨e % q, Nat.mod_lt _ hq⟩ → lengthInProof q r e = e / q ∧ lengthInProof q r (e + 1) = e / q + 1) ∧
      (r ≠ ⟨e % q, Nat.mod_lt _ hq⟩ → lengthInProof q r (e + 1) = lengthInProof q r e) := by
  have he := Nat.div_add_mod e q
  refine ⟨?_, fun hr => eq_of_forall_lt_iff fun j => ?_⟩
  · rintro rfl
    constructor <;> refine eq_of_forall_lt_iff fun j => (addIff_13 (Nat.mod_lt _ hq)).trans ?_
    · rw [← Nat.mul_lt_mul_left (b := j) hq]
      omega
    · rw [Nat.lt_succ_iff (m := j), ← Nat.mul_le_mul_left_iff (n := j) hq]
      omega
  · rw [addIff_13 r.2, addIff_13 r.2]
    have : q * j + r ≠ e := fun h => hr (Fin.ext (by simp [← h, Nat.mod_eq_of_lt]))
    omega

theorem pullEqApprox (a : GradedFamily M) (e : ℕ) : a.pull q e = subInProof_55 (comapDistinct e) fun r : Fin q => a (lengthInProof q r e) := by
  refine iInf_congr fun r => congrArg (comap · _) ?_
  ext j i
  simp [comapEqValuation, selImpl, comapDistinct, Fin.ext_iff]

theorem pullEqSum_2 (hq : 0 < q) (a : GradedFamily M) (e : ℕ) : rank (a.pull q e) = ∑ r : Fin q, rank (a (lengthInProof q r e)) := by
  rw [pullEqApprox, sumIdentity_34 (bijectiveGtComapDistinct hq e)]

theorem pullBound (hq : 0 < q) {a a' : GradedFamily M} {e e' : ℕ} {t : Matrix (Fin e') (Fin e) K}
    (h : ∀ r' r : Fin q, (a (lengthInProof q r e)).map (t.submatrix (comapDistinct e' r') (comapDistinct e r)) ≤ a' (lengthInProof q r' e')) :
    (a.pull q e).map t ≤ a'.pull q e' := by
  rw [pullEqApprox, pullEqApprox]
  exact iffAppLe _ fun r' => bBound_6 (bijectiveGtComapDistinct hq e) (h r')

theorem expandEqCoeff_2 {P : K[X]} (hP : P.natDegree < q) (u : K[X]) (j : ℕ) {r : ℕ} (hr : r < q) :
    (P * expand K q u).coeff (q * j + r) = P.coeff r * u.coeff j := by
  induction u using Polynomial.induction_on' with
  | add u v hu hvImpl => simp only [_root_.map_add (expand K q), mul_add, coeff_add, hu, hvImpl]
  | monomial m c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, mul_left_comm, coeff_C_mul, coeff_mul_X_pow', coeff_monomial,
      mul_comm m q]
    rcases lt_trichotomy m j with h | rfl | h
    · have := Nat.mul_le_mul_left q (show m + 1 ≤ j from h)
      rw [mul_add] at this
      rw [coeff_eq_zero_of_natDegree_lt (n := q * j + r - q * m) (by omega)]
      simp [h.ne]
    · simp [mul_comm]
    · have := Nat.mul_le_mul_left q (show j + 1 ≤ m from h)
      rw [mul_add] at this
      rw [ite_eq_right (by omega)]
      simp [h.ne']

theorem submatrixEqCoeff {f u : ι → K[X]} {P : K[X]} (hP : P.natDegree < q) (h : ∀ j, f j = P * expand K q (u j))
    (n : ℕ) (r : Fin q) : (detNeZero_2 f n).submatrix (comapDistinct n r) id = P.coeff r • detNeZero_2 u (lengthInProof q r n) := by
  ext i j
  exact (congrArg (fun g : K[X] => g.coeff (q * (i : ℕ) + (r : ℕ))) (h j)).trans (expandEqCoeff_2 hP (u j) i r.2)

theorem submatrixEqCoeff_2 (hq : 0 < q) (k e e' : ℕ) (r' r : Fin q) :
    (polyMulMatrix (X ^ k : K[X]) e e').submatrix (comapDistinct e' r') (comapDistinct e r) =
      (X ^ ((k + r) % q) : K[X]).coeff r' • polyMulMatrix (X ^ ((k + r) / q)) (lengthInProof q r e) (lengthInProof q r' e') := by
  refine submatrixEqCoeff (f := fun j => X ^ k * X ^ (comapDistinct e r j : ℕ)) (by simpa using Nat.mod_lt _ hq) (fun j => ?_) e' r'
  simp only [comapDistinct, _root_.map_pow, expand_X, ← pow_mul, ← pow_add]
  congr 1
  have := Nat.div_add_mod (k + r) q
  rw [mul_add]
  omega

theorem expandEqCoeff (u : K[X]) (e e' : ℕ) (r' r : Fin q) :
    (polyMulMatrix (expand K q u) e e').submatrix (comapDistinct e' r') (comapDistinct e r) =
      (X ^ (r : ℕ) : K[X]).coeff r' • polyMulMatrix u (lengthInProof q r e) (lengthInProof q r' e') := by
  refine submatrixEqCoeff (f := fun j => expand K q u * X ^ (comapDistinct e r j : ℕ)) (by simp) (fun j => ?_) e' r'
  simp only [comapDistinct, map_mul, _root_.map_pow, expand_X, ← pow_mul, pow_add]
  ring

variable {a : GradedFamily M}

theorem pullBound_4 (hq : 0 < q) (h : a.FamIsSaturatedCondition) {k e e' : ℕ} (hk : k + e ≤ e') :
    (a.pull q e).map (polyMulMatrix (X ^ k) e e') ≤ a.pull q e' := by
  refine pullBound hq fun r' r => ?_
  rw [submatrixEqCoeff_2 hq, coeff_X_pow]
  split_ifs with hr
  · rw [one_smul]
    refine eqZeroOrPosSubsingletonLe h fun j hj => (addIff_13 r'.2).2 ?_
    have := Nat.div_add_mod (k + r) q
    rw [addIff_13 r.2] at hj
    rw [natDegree_X_pow, mul_add]
    omega
  · rw [zero_smul, matrixEqBot]
    exact bot_le

theorem pullInProof_11 (hq : 0 < q) (h : a.FamIsSaturatedCondition) : (a.pull q).FamIsSaturatedCondition := fun α β e => by
  have : linearMulMatrix α β e = α • polyMulMatrix (X ^ 1) e (e + 1) + β • polyMulMatrix (X ^ 0) e (e + 1) := by
    ext i j
    simp [matrixIdentity_30, polyMulMatrix, add_mul, mul_assoc]
  rw [this]
  exact (addBound_21 _ _ _).trans (sup_le
    ((matrixLeS _ _ _).trans (pullBound_4 hq h (by omega)))
    ((matrixLeS _ _ _).trans (pullBound_4 hq h (by omega))))

theorem pullBound_5 (hq : 0 < q) {u : K[X]} (h : FamDegNatDegreeTruncData a u 1) (e : ℕ) :
    (a.pull q (e + q)).comap (polyMulMatrix (expand K q u) e (e + q)) ≤ a.pull q e := by
  intro x hx
  rw [pullEqApprox] at hx ⊢
  refine (iffApp _).2 fun r => ?_
  rw [← h.comap_eq _ _ (addIdentity_181 r.2 e)]
  have hr : arithmeticAction M.W ((polyMulMatrix (expand K q u) e (e + q)).submatrix (comapDistinct _ r) id) x ∈ (a _).1 :=
    (iffApp _).1 (submoduleSystemIffArithmeticAction.1 hx) r
  rw [arithmeticActionIdentity_62 (bijectiveGtComapDistinct hq e), Finset.sum_eq_single r (fun r' _ hr' => ?_) (by simp)] at hr
  · simpa [expandEqCoeff] using hr
  · simp [expandEqCoeff, coeff_X_pow, Fin.ext_iff.not.1 hr'.symm]

theorem powEqExpand (Λ : Frobenius K) (α β : K) :
    (C α * X + C β) ^ Λ.q = expand K Λ.q (C (Λ.φ α) * X + C (Λ.φ β)) := by
  rw [map_add, map_mul, expand_C, expand_C, expand_X]
  rcases eq_or_ne α 0 with rfl | hα
  · simp [Λ.apply_eq_pow, Λ.q_pos.ne']
  · have : C α * X + C β = C α * (X - C (-β / α)) := by
      rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
    rw [this, mul_pow, Λ.poly, ← C_pow, ← Λ.apply_eq_pow, mul_sub, ← C_mul, ← map_mul, mul_div_cancel₀ _ hα, map_neg, C_neg,
      sub_neg_eq_add]

theorem valueNeZero_107 (Λ : Frobenius K) {α β : K} (h : (α, β) ≠ 0) : (Λ.φ α, Λ.φ β) ≠ 0 := by
  simpa using h

theorem pullIsSaturated (Λ : Frobenius K) (h : a.IsSaturated) : (a.pull Λ.q).IsSaturated := fun α β e h₀ => by
  have hmul := pullInProof_11 Λ.q_pos (mkEqZeroBotLe h)
  refine le_antisymm ?_ (comapSubmoduleIff.1 (hmul α β e))
  refine le_trans ?_ (pullBound_5 Λ.q_pos (FamDegNatDegreeTruncData.natDegreeNeEval h (valueNeZero_107 Λ h₀)) e)
  have hq := Λ.q_pos
  have hl := natDegreeLeOne α β
  rw [← powEqExpand, ← pow_sub_one_mul hq.ne', ← eIdentity_2 _ (e' := e + 1) (by omega), ← comapEqV, matrixIdentity_30]
  refine monotoneSetoid _ (comapSubmoduleIff.1 (eqZeroOrPosSubsingletonLe hmul fun j hj => ?_))
  have := natDegree_pow_le.trans (Nat.mul_le_mul_left (Λ.q - 1) hl)
  omega

end ComapEqTruncTheory
end BinaryForms
end ArithmeticProofFramework
