import Mathlib
open MvPolynomial
namespace LiuWeighted
variable {K J : Type} [Field K]

lemma homEval (r : J → ℕ) (F : J → MvPolynomial J K) (hf : ∀ j, (F j).IsHomogeneous (r j))
    (P : MvPolynomial J K) (n : ℕ) (hw : P.IsWeightedHomogeneous r n) :
    (aeval F P).IsHomogeneous n := by
  change (eval₂ C F P).IsHomogeneous n
  apply IsHomogeneous.sum
  intro i hi
  apply IsHomogeneous.C_mul
  convert! IsHomogeneous.prod _ _ (fun j => r j * i j) _ using 1
  · rw [Finsupp.mem_support_iff] at hi
    rw [← hw hi, Finsupp.weight_apply, Finsupp.sum]
    simp only [smul_eq_mul, mul_comm]
  · intro j _
    exact (hf j).pow _

theorem extract [Nonempty J] (r : J → ℕ) (hr : ∀ j, 1 ≤ r j)
    (F : J → MvPolynomial J K) (hf : ∀ j, (F j).IsHomogeneous (r j))
    (m : ℕ) (B : MvPolynomial J K) (hb : B.IsHomogeneous m)
    (P : MvPolynomial J K) (hp : P ≠ 0) (hd : B ∣ aeval F P) :
    ∃ (N : ℕ) (Q : MvPolynomial J K), m ≤ N ∧ Q.IsWeightedHomogeneous r N ∧
      B ∣ aeval F Q ∧ Q ≠ 0 := by
  classical
  let W := fun n => weightedHomogeneousComponent r n P
  have hfin : W.HasFiniteSupport := weightedHomogeneousComponent_finsupp P
  let S := hfin.toFinset
  have hs : ∑ n ∈ S, W n = P := by
    rw [← finsum_eq_sum _ hfin]
    exact sum_weightedHomogeneousComponent r P
  obtain ⟨n,hn,hne⟩ : ∃ n ∈ S, W n ≠ 0 := by
    by_contra! e
    exact hp (hs.symm.trans (Finset.sum_eq_zero e))
  let j := Classical.arbitrary J
  let T := (X j : MvPolynomial J K) ^ m
  have ht : T.IsWeightedHomogeneous r (m • r j) := (isWeightedHomogeneous_X K r j).pow m
  have hw (i : ℕ) : (W i * T).IsWeightedHomogeneous r (i + m • r j) :=
    (weightedHomogeneousComponent_isWeightedHomogeneous i P).mul ht
  have hmn : m ≤ n + m • r j := by
    rw [smul_eq_mul]
    exact le_trans (Nat.le_mul_of_pos_right m (hr j)) (Nat.le_add_left _ _)
  refine ⟨_, _, hmn, hw n, ?_, mul_ne_zero hne (pow_ne_zero _ (X_ne_zero _))⟩
  have he : homogeneousComponent (n + m • r j) (aeval F (P * T)) = aeval F (W n * T) := by
    rw [← hs, Finset.sum_mul, map_sum, map_sum, Finset.sum_eq_single_of_mem n hn]
    · exact homogeneousComponent_eq_self (homEval r F hf _ _ (hw n))
    · intro i _ hi
      rw [homogeneousComponent_of_mem (homEval r F hf _ _ (hw i)), if_neg]
      simpa using Ne.symm hi
  rw [← he, map_mul]
  obtain ⟨D, hD⟩ := hd
  rw [hD, mul_assoc, mul_comm B]
  change B ∣ weightedHomogeneousComponent (1 : J → ℕ) (n + m • r j) ((D * aeval F T) * B)
  rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right hb hmn]
  exact dvd_mul_left _ _

end LiuWeighted
