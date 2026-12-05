import SexticFreeBootstrap

/-!
# Initial capacity from the exact free-row pair estimate

The weighted Gram argument adapts the lattice majorant from the upstream
`OAI.NumberTheory.DirichletL.QuadraticSieve.InitialBound` to sextic ideal
characters with their actual prime multiplicities.
-/

namespace GoldbachSexticFreeBootstrap
open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (Supported mem_fullRange supported_primaryGenerator_ne_zero)
open OAI.CanonicalRowCompletion (idealRowHom idealRowHom_norm)
open OAI.CompletedGauss (primaryGenerator primaryGenerator_spec)
open OAI.ConcreteTraceCRT (eisEmbedding)
open OAI.EisensteinSchwartzPoisson (scaledRadialTest_apply actual_eisenstein_summable_norm scaledRadialTest)
open OAI.QuadraticInitialBound (diagonalControl diagonalControl_nonneg
  radial_weight_lattice_bound sieveCutoff sieveCutoff_apply sieveBump sieveBump_eq_one)
open OAI.ConcretePrimeRowBridge (idealsUpTo mem_idealsUpTo)
open GoldbachSexticEisensteinCompletion (freeRange)
open GoldbachSexticBandOperatorCompletion (TransposedFreeCapacity)
open scoped BigOperators Classical SchwartzMap

noncomputable section
local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

private theorem radialWeight_summable (A : ℝ) (hA : 0 < A) :
    Summable (fun z : O => ‖sieveCutoff (‖eisEmbedding z‖ ^ 2 / A)‖) := by
  simpa only [scaledRadialTest_apply] using
    actual_eisenstein_summable_norm (scaledRadialTest sieveCutoff A hA)

def freePairKernel (A : ℝ) (I J : Id) : ℂ :=
  ∑' z : O, (star (idealRowHom z I) * idealRowHom z J) *
    sieveCutoff (‖eisEmbedding z‖ ^ 2 / A)

private theorem freePair_summable (A : ℝ) (hA : 0 < A) (I J : Id) :
    Summable (fun z : O => (star (idealRowHom z I) * idealRowHom z J) *
      sieveCutoff (‖eisEmbedding z‖ ^ 2 / A)) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (radialWeight_summable A hA)
  intro z
  rw [norm_mul, norm_mul, norm_star]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul (idealRowHom_norm z I) (idealRowHom_norm z J)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem freePair_diagonal (A : ℝ) (hA : 1 ≤ A) (I : Id) :
    ‖freePairKernel A I I‖ ≤ diagonalControl sieveCutoff * A := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hs := (freePair_summable A hpos I I).norm
  refine (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum ?_ (radialWeight_summable A hpos)).trans
      (radial_weight_lattice_bound sieveCutoff A hA))
  intro z
  rw [norm_mul, norm_mul, norm_star]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (mul_le_mul (idealRowHom_norm z I) (idealRowHom_norm z I)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Smoothing a finite lattice disk preserves the original energy lower bound. -/
private theorem freeEnergy_le_weighted_pair (F : Finset Id) (a : Id → ℂ)
    (A : ℝ) (hA : 0 < A) (R : Finset O)
    (hR : ∀ z ∈ R, ‖eisEmbedding z‖ ^ 2 ≤ A) :
    (∑ z ∈ R, ‖∑ I ∈ F, idealRowHom z I * a I‖ ^ 2) ≤
      ‖∑ I ∈ F, ∑ J ∈ F, (star (a I) * a J) * freePairKernel A I J‖ := by
  let E : O → ℝ := fun z => ‖∑ I ∈ F, idealRowHom z I * a I‖ ^ 2
  let V : O → ℝ := fun z => sieveBump (‖eisEmbedding z‖ ^ 2 / A) * E z
  let H : O → ℂ := fun z => sieveCutoff (‖eisEmbedding z‖ ^ 2 / A) * (E z : ℂ)
  let f (I J : Id) (z : O) := (star (a I) * a J) *
    ((star (idealRowHom z I) * idealRowHom z J) * sieveCutoff (‖eisEmbedding z‖ ^ 2 / A))
  have hf (I J : Id) : Summable (f I J) := (freePair_summable A hA I J).mul_left _
  have heq (z : O) : H z = ∑ I ∈ F, ∑ J ∈ F, f I J z := by
    have hsq : (E z : ℂ) =
        ∑ I ∈ F, ∑ J ∈ F, (star (a I) * a J) * (star (idealRowHom z I) * idealRowHom z J) := by
      dsimp [E]
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      simp only [map_sum, map_mul, starRingEnd_apply]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      ring
    simp only [H, hsq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I _
    apply Finset.sum_congr rfl
    intro J _
    dsimp [f]
    ring
  have hHs : Summable H :=
    (summable_sum (s := F) (fun I _ => summable_sum (s := F) (fun J _ => hf I J))).congr
      (fun z => (heq z).symm)
  have hV (z : O) : 0 ≤ V z := mul_nonneg sieveBump.nonneg (sq_nonneg _)
  have hH (z : O) : H z = (V z : ℂ) := by simp only [H, V, sieveCutoff_apply, Complex.ofReal_mul]
  have hVs : Summable V := hHs.norm.congr (fun z => by
    rw [hH, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hV z)])
  have htsum : (∑' z, H z) = ∑ I ∈ F, ∑ J ∈ F, (star (a I) * a J) * freePairKernel A I J := by
    rw [tsum_congr heq, Summable.tsum_finsetSum (fun I _ => summable_sum (fun J _ => hf I J))]
    apply Finset.sum_congr rfl
    intro I _
    rw [Summable.tsum_finsetSum (fun J _ => hf I J)]
    exact Finset.sum_congr rfl (fun J _ => tsum_mul_left)
  calc
    _ = ∑ z ∈ R, V z := by
      apply Finset.sum_congr rfl
      intro z hz
      have ht0 : 0 ≤ ‖eisEmbedding z‖ ^ 2 / A := div_nonneg (sq_nonneg _) hA.le
      have ht1 : ‖eisEmbedding z‖ ^ 2 / A ≤ 1 := (div_le_one hA).mpr (hR z hz)
      simp only [V, sieveBump_eq_one ht0 ht1, one_mul, E]
    _ ≤ ∑' z, V z := hVs.sum_le_tsum R (fun z _ => hV z)
    _ = ‖∑' z, H z‖ := by
      rw [tsum_congr hH, ← Complex.ofReal_tsum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg hV)]
    _ = _ := by rw [htsum]

private theorem pair_quadratic_form_le (F : Finset Id) (K : Id → Id → ℂ) (a : Id → ℂ)
    {D B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ I ∈ F, ‖K I I‖ ≤ D) (hOff : ∀ I ∈ F, ∀ J ∈ F, I ≠ J → ‖K I J‖ ≤ B) :
    ‖∑ I ∈ F, ∑ J ∈ F, (star (a I) * a J) * K I J‖ ≤
      (D + B * F.card) * ∑ I ∈ F, ‖a I‖ ^ 2 := by
  have hK (I : Id) (hi : I ∈ F) (J : Id) (hj : J ∈ F) :
      ‖K I J‖ ≤ (if I = J then D else 0) + B := by
    by_cases hij : I = J
    · subst J
      simpa only [ite_true] using (hD I hi).trans (le_add_of_nonneg_right hB)
    · simpa only [hij, ite_false, zero_add] using hOff I hi J hj hij
  have heq (I : Id) (hi : I ∈ F) :
      (∑ J ∈ F, ‖a I‖ * ‖a J‖ * ((if I = J then D else 0) + B)) =
        D * ‖a I‖ ^ 2 + B * ‖a I‖ * ∑ J ∈ F, ‖a J‖ := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, hi, ite_true]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hcalc : (∑ I ∈ F, ∑ J ∈ F, ‖a I‖ * ‖a J‖ * ((if I = J then D else 0) + B)) =
      D * (∑ I ∈ F, ‖a I‖ ^ 2) + B * (∑ I ∈ F, ‖a I‖) ^ 2 := by
    rw [Finset.sum_congr rfl heq]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  calc
    _ ≤ ∑ I ∈ F, ∑ J ∈ F, ‖(star (a I) * a J) * K I J‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ I ∈ F, ∑ J ∈ F, ‖a I‖ * ‖a J‖ * ((if I = J then D else 0) + B) := by
      apply Finset.sum_le_sum
      intro I hi
      apply Finset.sum_le_sum
      intro J hj
      simp only [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (hK I hi J hj) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := hcalc
    _ ≤ D * (∑ I ∈ F, ‖a I‖ ^ 2) + B * ((F.card : ℝ) * ∑ I ∈ F, ‖a I‖ ^ 2) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ hB
      simpa only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm] using
        Finset.sum_mul_sq_le_sq_mul_sq F (fun I => ‖a I‖) (fun _ => (1 : ℝ))
    _ = _ := by ring

theorem freeRange_card_le (X : ℝ) (hX : 1 ≤ X) : ((freeRange X).card : ℝ) ≤ 128 * X := by
  have hsub : freeRange X ⊆ idealsUpTo ⌊X⌋₊ := by
    intro I hI
    have hs := mem_fullRange.mp (Finset.mem_filter.mp hI).1
    apply mem_idealsUpTo.mpr
    exact ⟨Nat.one_le_iff_ne_zero.mpr (fun hz => hs.1.1 (Ideal.absNorm_eq_zero_iff.mp hz)),
      (Nat.le_floor_iff (zero_le_one.trans hX)).2 hs.2⟩
  have hn := (Finset.card_le_card hsub).trans (OAI.CompactScaleBridge.idealsUpTo_card_le ⌊X⌋₊)
  have hr : ((freeRange X).card : ℝ) ≤ 64 * ((⌊X⌋₊ : ℝ) + 1) := by exact_mod_cast hn
  linarith [Nat.floor_le (zero_le_one.trans hX)]

/-- An off-diagonal exponent `β` yields the actual forward seed
`A + X^(β+1)`. The theorem is stated on every real scale at least one. -/
theorem forward_seed_of_pair_bound {β P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hoff : ∀ X A : ℝ, 1 ≤ X → 1 ≤ A → ∀ I ∈ freeRange X, ∀ J ∈ freeRange X,
      I ≠ J → ‖freePairKernel A I J‖ ≤ P * X ^ β) :
    ∃ T : ℝ, 0 < T ∧ ForwardFreeCapacity (β + 1) ε T := by
  let D := diagonalControl sieveCutoff
  let T := D + 128 * P + 1
  have hD : 0 ≤ D := diagonalControl_nonneg sieveCutoff
  refine ⟨T, by dsimp [T]; positivity, ?_⟩
  intro rows hrows A hA hcap X hX v
  let F := freeRange X
  let a (I : Id) := if hI : I ∈ F then v ⟨I, hI⟩ else 0
  have hmass : (∑ I ∈ F, ‖a I‖ ^ 2) = ∑ I : F, ‖v I‖ ^ 2 := by
    rw [← Finset.sum_coe_sort F]
    apply Finset.sum_congr rfl
    intro I _
    simp only [a, I.property, dite_true]
    rfl
  have hsum' (z : O) : (∑ I ∈ F, idealRowHom z I * a I) =
      ∑ I : F, idealRowHom z I.val * v I := by
    rw [← Finset.sum_coe_sort F]
    apply Finset.sum_congr rfl
    intro I _
    simp only [a, I.property, dite_true]
    rfl
  let R := rows.image primaryGenerator
  have hgen : Set.InjOn primaryGenerator (↑rows : Set Id) := by
    intro I hI J hJ heq
    have sI := (primaryGenerator_spec I (supported_primaryGenerator_ne_zero I (hrows I hI).1)).1
    have sJ := (primaryGenerator_spec J (supported_primaryGenerator_ne_zero J (hrows J hJ).1)).1
    rw [heq, sJ] at sI
    exact sI.symm
  have hR (z : O) (hz : z ∈ R) : ‖eisEmbedding z‖ ^ 2 ≤ A := by
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hz
    rw [OAI.CompletedGauss.primaryGenerator_norm_sq I
      (supported_primaryGenerator_ne_zero I (hrows I hI).1)]
    exact hcap I hI
  have hEnergy := (freeEnergy_le_weighted_pair F a A (zero_lt_one.trans_le hA) R hR).trans
    (pair_quadratic_form_le F (freePairKernel A) a
      (mul_nonneg hP (Real.rpow_nonneg (zero_le_one.trans hX) β))
      (fun I _ => freePair_diagonal A hA I) (hoff X A hX hA))
  simp_rw [hsum', hmass] at hEnergy
  rw [Finset.sum_image hgen] at hEnergy
  have hStart : (∑ I : rows, ‖∑ J : F, forwardMatrix I J * v J‖ ^ 2) ≤
      (D * A + P * X ^ β * F.card) * ∑ J : F, ‖v J‖ ^ 2 := by
    change (∑ I : rows, ‖∑ J : F, idealRowHom (primaryGenerator I.val) J.val * v J‖ ^ 2) ≤ _
    rw [Finset.sum_coe_sort rows (fun I => ‖∑ J : F, idealRowHom (primaryGenerator I) J.val * v J‖ ^ 2)]
    exact hEnergy
  apply hStart.trans
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hcount := freeRange_card_le X hX
  have hAX : (1 : ℝ) ≤ A * X := by nlinarith
  have hrAX := Real.one_le_rpow hAX hε
  have hxp : 0 ≤ X ^ (β + 1) := Real.rpow_nonneg (zero_le_one.trans hX) _
  have hmix : 0 ≤ A ^ (5 / 6 : ℝ) * X ^ (1 / 3 : ℝ) := by positivity
  have hDp : D ≤ T := by dsimp [T]; linarith
  have hPp : 128 * P ≤ T := by dsimp [T]; linarith
  have hinner : 0 ≤ A + X ^ (β + 1) + A ^ (5 / 6 : ℝ) * X ^ (1 / 3 : ℝ) := by positivity
  calc
    _ ≤ D * A + P * X ^ β * (128 * X) := by
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hcount (mul_nonneg hP (Real.rpow_nonneg (zero_le_one.trans hX) β)))
    _ = D * A + (128 * P) * X ^ (β + 1) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hX), Real.rpow_one]
      ring
    _ ≤ T * (A + X ^ (β + 1)) := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hDp (zero_le_one.trans hA))
        (mul_le_mul_of_nonneg_right hPp hxp)
    _ ≤ T * forwardEnvelope (β + 1) ε A X := by
      apply mul_le_mul_of_nonneg_left _ (le_trans hD hDp)
      apply (le_add_of_nonneg_right hmix).trans
      exact le_mul_of_one_le_left hinner hrAX

/-- The initial Gram bound and duality give the transposed seed. -/
theorem transposed_seed_of_pair_bound {β P ε : ℝ} (hP : 0 ≤ P) (hε : 0 ≤ ε)
    (hoff : ∀ X A : ℝ, 1 ≤ X → 1 ≤ A → ∀ I ∈ freeRange X, ∀ J ∈ freeRange X,
      I ≠ J → ‖freePairKernel A I J‖ ≤ P * X ^ β) :
    ∃ T : ℝ, 0 < T ∧ TransposedFreeCapacity (β + 1) ε T := by
  obtain ⟨T, hT, hf⟩ := forward_seed_of_pair_bound hP hε hoff
  exact ⟨256 * T, by positivity, transposed_of_forward hT.le hf⟩

end
end GoldbachSexticFreeBootstrap

#print axioms GoldbachSexticFreeBootstrap.transposed_seed_of_pair_bound
