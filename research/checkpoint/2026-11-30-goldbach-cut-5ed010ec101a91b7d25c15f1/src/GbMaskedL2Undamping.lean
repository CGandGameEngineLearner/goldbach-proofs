import GbIdealConvolutionL2
import GbSquarefreeTotientConvolution

namespace GoldbachMaskedL2Undamping

open OAI OAI.IdealMobiusDivisorSum
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo mem_outsideIdealsUpTo)
open GoldbachIdealConvolutionL2 GoldbachSquarefreeTotientConvolution
open GoldbachFiniteIdealMask (IsSquarefreeWeight compactSum)
open scoped Classical BigOperators

local notation "Id" => Ideal OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

set_option maxHeartbeats 800000 in
/-- The exact coprime convolution transfers an aggregate damped estimate to the original coefficients. -/
theorem masked_l2_undamping (p : ℝ) (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type} (rows : Finset α) (S : Finset Id),
      (∀ P ∈ S, Prime P) → ∀ (D : ℕ) (W : ℝ → ℂ) (b Y : ℝ),
      0 ≤ b → 0 < Y → (∀ t, W t ≠ 0 → t ≤ b) → b*Y ≤ D →
      ∀ (w : α → Id → ℂ), (∀ i ∈ rows, IsSquarefreeWeight (w i)) → (∀ i ∈ rows, w i 1 = 1) →
      ∀ (M : α → Id), (∀ i ∈ rows, M i ≠ 0) → ∀ E : ℝ, 0 ≤ E →
      (∀ A ∈ squarefreeOutside ∅ D,
        (∑ i ∈ rows, ‖compactSum (dampedWeight (w i)) (primeSupport (A*M i)∪S) W (Y/N[A])‖^2) ≤
          E*N[A] ^ (-p)) →
      (∑ i ∈ rows, ‖∑ I ∈ outsideIdealsUpTo (primeSupport (M i)∪S) D, w i I * W (N[I]/Y)‖^2) ≤ K*E := by
  obtain ⟨K,hK,hK'⟩ := inverse_norm_l2_transfer p hp
  refine ⟨K,hK,?_⟩
  intro α rows S hS D W b Y hb hY hs hDY w hw hOne M hM E hE hdamped
  let parts := squarefreeOutside ∅ D
  let a (A : Id) (i : α) := if A ∈ squarefreeOutside (primeSupport (M i)∪S) D
    then w i A / (Ideal.absNorm A:ℂ) else 0
  let B (A : Id) (i : α) := compactSum (dampedWeight (w i)) (primeSupport (A*M i)∪S) W (Y/N[A])
  have hparts (A : Id) (hA : A ∈ parts) : A ≠ 0 := (Finset.mem_filter.mp hA).2.ne_zero
  have hanorm (A : Id) (hA : A ∈ parts) (i : α) (hi : i ∈ rows) : ‖a A i‖ ≤ 1/N[A] := by
    unfold a
    split_ifs
    · rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right ((hw i hi).norm_le_one A) (Nat.cast_nonneg _)
    · rw [norm_zero]
      positivity
  have hrow (i : α) (hi : i ∈ rows) :
      (∑ I ∈ outsideIdealsUpTo (primeSupport (M i)∪S) D, w i I * W (N[I]/Y)) =
        ∑ A ∈ parts, a A i * B A i := by
    let S' := primeSupport (M i)∪S
    have hS' (P : Id) (hP : P ∈ S') : Prime P := (Finset.mem_union.mp hP).elim support_prime (hS P)
    rw [undamped_sum_eq_masked_convolution (w i) (hw i hi) (hOne i hi) S' hS' D W b Y hb hY hs hDY]
    let allowed := squarefreeOutside S' D
    have hSub : allowed ⊆ parts := by
      intro A hA
      obtain ⟨hA0,hAsq⟩ := Finset.mem_filter.mp hA
      obtain ⟨hlo,hhi,_⟩ := mem_outsideIdealsUpTo.mp hA0
      exact Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr ⟨hlo,hhi,by simp⟩,hAsq⟩
    calc
      _ = ∑ A ∈ allowed, a A i * B A i := by
        apply Finset.sum_congr rfl
        intro A hA
        have hmask : primeSupport (A*M i)∪S = primeSupport A∪S' := by
          simp only [S',primeSupport,UniqueFactorizationMonoid.normalizedFactors_mul
            (hparts A (hSub hA)) (hM i hi),Multiset.toFinset_add,Finset.union_assoc]
        dsimp only [a,B]
        rw [ite_eq_left hA,hmask]
      _ = _ := by
        apply Finset.sum_subset hSub
        intro A hA hnot
        dsimp only [a]
        rw [ite_eq_right hnot,zero_mul]
  calc
    _ = ∑ i ∈ rows, ‖∑ A ∈ parts, a A i * B A i‖^2 := by
      exact Finset.sum_congr rfl (fun i hi => by rw [hrow i hi])
    _ ≤ _ := hK' rows parts hparts a B E hE hanorm hdamped

#print axioms masked_l2_undamping

end GoldbachMaskedL2Undamping
