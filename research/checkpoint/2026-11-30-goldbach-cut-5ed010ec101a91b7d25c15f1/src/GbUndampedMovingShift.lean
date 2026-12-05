import GbSquarefreeTotientConvolution
import GbMovingShiftedMoebius
import OAI.NumberTheory.DirichletL.QuadraticSieve.DyadicColumns

namespace GoldbachUndampedMovingShift

open OAI OAI.IdealMobiusDivisorSum OAI.SixthPowerAverage
open OAI.CanonicalRowCompletion (reflectionExcludedPrimes reflectionExcludedPrimes_prime idealRowHom idealRowHom_norm)
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo)
open OAI.CubicEisenstein (fullIdealWeight fullIdealWeight_summable_norm)
open OAI.ShortDraftHeckeBridge (baseChangeWeight)
open GoldbachSquarefreeTotientConvolution
open GoldbachFiniteIdealMask (IsSquarefreeWeight compactSum)
open scoped Classical BigOperators ContDiff

local notation "Eis" => OAI.ActualEisensteinCubic.O
local notation "Id" => Ideal Eis
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

set_option maxHeartbeats 750000 in
theorem uniform_undamping_constant (σ ε : ℝ) (hσε : ε < σ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (w : Id → ℂ), IsSquarefreeWeight w → w 1 = 1 →
      ∀ (S : Finset Id), (∀ P ∈ S, Prime P) →
      ∀ (W : ℝ → ℂ) (b B : ℝ), 0 ≤ b → 0 ≤ B → (∀ t, W t ≠ 0 → t ≤ b) →
      (∀ (M : Id), M ≠ 0 → ∀ Y : ℝ, 0 < Y →
        ‖compactSum (dampedWeight w) (primeSupport M ∪ S) W Y‖ ≤ B*N[M] ^ ε*Y^σ) →
      ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ), 0 < Y → b*Y ≤ D →
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M∪S) D, w I * W (N[I]/Y)‖ ≤ K*B*N[M] ^ ε*Y^σ := by
  let p : ℝ := 1+σ-ε
  let weight (I : Id) := ‖fullIdealWeight (p:ℂ) I‖
  have hp : 1 < p := by dsimp only [p]; linarith only [hσε]
  have hsum : Summable weight := fullIdealWeight_summable_norm (p:ℂ) (by simpa only [Complex.ofReal_re] using hp)
  let K := 1+∑' I, weight I
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun _ => norm_nonneg _))
  refine ⟨K,hK,?_⟩
  intro w hw hOne S hS W b B hb hB hs hBound M hM D Y hY hD
  let S' := primeSupport M∪S
  have hS' (P : Id) (hP : P ∈ S') : Prime P := (Finset.mem_union.mp hP).elim support_prime (hS P)
  rw [undamped_sum_eq_masked_convolution w hw hOne S' hS' D W b Y hb hY hs hD]
  let E := B*N[M] ^ ε*Y^σ
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hpoint (A : Id) (hA : A ∈ squarefreeOutside S' D) :
      ‖(w A/(Ideal.absNorm A:ℂ))*compactSum (dampedWeight w) (primeSupport A∪S') W (Y/N[A])‖ ≤ E*weight A := by
    have hA0 := (Finset.mem_filter.mp hA).2.ne_zero
    have hnA := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one _ hA0)
    let x := N[A]
    have hx : 0 < x := hnA
    have hnorm : (Ideal.absNorm (A*M):ℝ) = x*N[M] := by rw [map_mul,Nat.cast_mul]
    have hmask : primeSupport (A*M)∪S = primeSupport A∪S' := by
      simp only [S',primeSupport,UniqueFactorizationMonoid.normalizedFactors_mul hA0 hM,
        Multiset.toFinset_add,Finset.union_assoc]
    have h := hBound (A*M) (mul_ne_zero hA0 hM) (Y/x) (div_pos hY hx)
    rw [hmask,hnorm,Real.mul_rpow hx.le (Nat.cast_nonneg _),Real.div_rpow hY.le hx.le] at h
    have hweight : weight A = x^(-p) := by
      dsimp only [weight]
      rw [fullIdealWeight, ite_eq_right hA0, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hnA, Complex.neg_re, Complex.ofReal_re]
    have hscalar : (x^ε/x^σ)/x = x^(-p) := by
      calc
        _ = x^(ε-σ)/x := by rw [Real.rpow_sub hx]
        _ = x^(ε-σ)/x^(1:ℝ) := by rw [Real.rpow_one]
        _ = x^(ε-σ-1) := (Real.rpow_sub hx _ _).symm
        _ = _ := by congr 1; dsimp only [p]; ring
    rw [norm_mul,norm_div,Complex.norm_natCast]
    calc
      _ ≤ (1/x)*(B*(x^ε*N[M] ^ ε)*(Y^σ/x^σ)) := by
        apply mul_le_mul _ h (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (hw.norm_le_one A) hx.le
      _ = E*((x^ε/x^σ)/x) := by dsimp only [E]; ring
      _ = _ := by rw [hscalar, hweight]
  calc
    _ ≤ ∑ A ∈ squarefreeOutside S' D,
        ‖(w A/(Ideal.absNorm A:ℂ))*compactSum (dampedWeight w) (primeSupport A∪S') W (Y/N[A])‖ := norm_sum_le _ _
    _ ≤ ∑ A ∈ squarefreeOutside S' D, E*weight A := Finset.sum_le_sum hpoint
    _ = E*∑ A ∈ squarefreeOutside S' D, weight A := (Finset.mul_sum ..).symm
    _ ≤ E*K := by
      apply mul_le_mul_of_nonneg_left _ hE
      have hmass := hsum.sum_le_tsum (squarefreeOutside S' D) (fun I _ => norm_nonneg _)
      exact hmass.trans (le_add_of_nonneg_left zero_le_one)
    _ = _ := by dsimp only [E]; ring

noncomputable def rawShiftedWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (c : Eis) (I : Id) : ℂ :=
  baseChangeWeight χ I * idealRowHom c I

private theorem rawShiftedWeight_regular {q : ℕ} (χ : DirichletCharacter ℂ q) (c : Eis) :
    IsSquarefreeWeight (rawShiftedWeight χ c) := by
  constructor
  · unfold rawShiftedWeight
    rw [map_zero,mul_zero]
  · intro I hI
    rw [rawShiftedWeight,OAI.ShortDraftHeckeBridge.baseChangeWeight_zero_of_not_squarefree χ I hI,zero_mul]
  · intro I J hIJ
    simp only [rawShiftedWeight,OAI.ShortDraftHeckeBridge.baseChangeWeight_mul_of_isRelPrime χ I J hIJ,map_mul]
    ring
  · intro I
    rw [rawShiftedWeight,norm_mul]
    exact (mul_le_mul (OAI.ConcretePrimeRowBridge.baseChangeWeight_norm_le_one χ I) (idealRowHom_norm c I)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

set_option maxHeartbeats 750000 in
/-- The actual shifted far-column coefficient has the same power saving without totient damping. -/
theorem actual_undamped_shifted_mask_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eis), c ≠ 0 → ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ),
      0 < Y → b*Y ≤ D →
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M∪reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * idealRowHom c I * W (N[I]/Y)‖ ≤
        C * N[Ideal.span {c}] * N[M] ^ (1/10000:ℝ) * Y^(71/75+1/1000:ℝ) := by
  obtain ⟨K,hK,hRemove⟩ := uniform_undamping_constant (71/75+1/1000) (1/10000) (by norm_num)
  obtain ⟨B,hB,hShift⟩ := GoldbachMovingShiftedMoebius.shifted_moving_mask_bound q χ W a b
    (1/10000) ha hb hs hW (by norm_num)
  refine ⟨K*B,by positivity,?_⟩
  intro c hc M hM D Y hY hD
  have hone : rawShiftedWeight χ c 1 = 1 := by
    unfold rawShiftedWeight baseChangeWeight
    simp only [UniqueFactorizationMonoid.moebius_one, Int.cast_one, map_one, Nat.cast_one, one_mul]
  have hdiff : dampedWeight (rawShiftedWeight χ c) = GoldbachMovingShiftedMoebius.shiftedWeight χ c := by
    funext I
    unfold dampedWeight rawShiftedWeight GoldbachMovingShiftedMoebius.shiftedWeight weightedMoebius
    ring
  have hWs (t : ℝ) (ht : W t ≠ 0) : t ≤ b := (hs ht).2
  have h := hRemove (rawShiftedWeight χ c) (rawShiftedWeight_regular χ c) hone (reflectionExcludedPrimes q)
    (reflectionExcludedPrimes_prime q) W b (B*N[Ideal.span {c}]) (zero_le_one.trans hb)
    (by positivity) hWs (by rw [hdiff]; exact hShift c hc) M hM D Y hY hD
  refine h.trans_eq ?_
  ring

#print axioms actual_undamped_shifted_mask_bound

set_option maxHeartbeats 750000 in
/-- An explicit saving holds throughout the small-shift range even after removing totient damping. -/
theorem undamped_shifted_power_saving (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ) (Y : ℝ), 1 ≤ Y → b*Y ≤ D →
      ∀ (c : Eis), c ≠ 0 → N[Ideal.span {c}] ≤ Y^(1/20:ℝ) →
      ∀ (M : Id), M ≠ 0 → N[M] ≤ Y^2 →
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M∪reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * idealRowHom c I * W (N[I]/Y)‖ ≤ C * Y^(499/500:ℝ) := by
  obtain ⟨C,hC,h⟩ := actual_undamped_shifted_mask_bound q χ W a b ha hb hs hW
  refine ⟨C,hC,?_⟩
  intro D Y hY hDY c hc hcY M hM hMY
  have hYp := zero_lt_one.trans_le hY
  have hMY' : N[M] ^ (1/10000:ℝ) ≤ Y^(1/5000:ℝ) := by
    have he := Real.rpow_le_rpow (Nat.cast_nonneg (Ideal.absNorm M)) hMY (by norm_num : (0:ℝ) ≤ 1/10000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYp.le] at he
    norm_num at he
    exact he
  calc
    _ ≤ C*N[Ideal.span {c}]*N[M] ^ (1/10000:ℝ)*Y^(71/75+1/1000:ℝ) := h c hc M hM D Y hYp hDY
    _ ≤ C*Y^(1/20:ℝ)*Y^(1/5000:ℝ)*Y^(71/75+1/1000:ℝ) := by gcongr
    _ = C*Y^((1/20+1/5000)+(71/75+1/1000):ℝ) := by
      rw [Real.rpow_add hYp (1/20+1/5000) (71/75+1/1000), Real.rpow_add hYp (1/20) (1/5000)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) hC.le

#print axioms undamped_shifted_power_saving

set_option maxHeartbeats 700000 in
/-- Finite linear combinations of row phases retain the saving, uniformly in their coefficients. -/
theorem undamped_shifted_phase_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a) (hb : 1 ≤ b)
    (hs : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c : Eis), c ≠ 0 → ∀ (M : Id), M ≠ 0 → ∀ (D : ℕ) (Y : ℝ),
      0 < Y → b*Y ≤ D → ∀ (T : Finset Eis), (∀ t ∈ T, t ≠ 0) → ∀ β : Eis → ℂ,
      ‖∑ I ∈ outsideIdealsUpTo (primeSupport M∪reflectionExcludedPrimes q) D,
        baseChangeWeight χ I * idealRowHom c I * (∑ t ∈ T, β t * idealRowHom t I) * W (N[I]/Y)‖ ≤
        C * N[Ideal.span {c}] * N[M] ^ (1/10000:ℝ) * Y^(71/75+1/1000:ℝ) *
          ∑ t ∈ T, ‖β t‖ * N[Ideal.span {t}] := by
  obtain ⟨C,hC,h⟩ := actual_undamped_shifted_mask_bound q χ W a b ha hb hs hW
  refine ⟨C,hC,?_⟩
  intro c hc M hM D Y hY hD T hT β
  let F := outsideIdealsUpTo (primeSupport M∪reflectionExcludedPrimes q) D
  let G (t : Eis) := ∑ I ∈ F, baseChangeWeight χ I * idealRowHom (c*t) I * W (N[I]/Y)
  let B := C*N[Ideal.span {c}]*N[M] ^ (1/10000:ℝ)*Y^(71/75+1/1000:ℝ)
  have hsum : (∑ I ∈ F, baseChangeWeight χ I * idealRowHom c I *
      (∑ t ∈ T, β t * idealRowHom t I) * W (N[I]/Y)) = ∑ t ∈ T, β t * G t := by
    simp only [G, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t ht
    apply Finset.sum_congr rfl
    intro I hI
    rw [OAI.CanonicalRowCompletion.idealRowHom_argument_mul]
    ring
  have hbnd (t : Eis) (ht : t ∈ T) : ‖G t‖ ≤ B*N[Ideal.span {t}] := by
    have h' := h (c*t) (mul_ne_zero hc (hT t ht)) M hM D Y hY hD
    change ‖G t‖ ≤ _ at h'
    rw [← Ideal.span_singleton_mul_span_singleton, map_mul, Nat.cast_mul] at h'
    exact h'.trans_eq (by dsimp only [B]; ring)
  change ‖(∑ I ∈ F, _)‖ ≤ B*_
  rw [hsum]
  calc
    _ ≤ ∑ t ∈ T, ‖β t * G t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ T, B*(‖β t‖*N[Ideal.span {t}]) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hbnd t ht) (norm_nonneg _)).trans_eq (by ring)
    _ = _ := by rw [Finset.mul_sum]

#print axioms undamped_shifted_phase_bound

end GoldbachUndampedMovingShift
