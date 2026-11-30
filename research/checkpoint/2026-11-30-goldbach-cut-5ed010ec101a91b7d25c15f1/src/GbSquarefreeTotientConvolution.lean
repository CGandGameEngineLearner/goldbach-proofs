import GbFiniteIdealMask
import OAI.NumberTheory.DirichletL.Mellin.SixthPowerAverage
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace GoldbachSquarefreeTotientConvolution

open OAI OAI.IdealMobiusDivisorSum OAI.SixthPowerAverage
open OAI.ConcretePrimeRowBridge (outsideIdealsUpTo mem_outsideIdealsUpTo)
open UniqueFactorizationMonoid
open GoldbachFiniteIdealMask (IsSquarefreeWeight compactSum compact_sum_hasSum)
open scoped Classical BigOperators

local notation "Id" => Ideal OAI.ActualEisensteinCubic.O
local notation "P[" s "]" => (∏ I ∈ s, I : Id)
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℂ)

private theorem weight_on_support_product (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (hOne : w 1 = 1) {I : Id} {s : Finset Id} (hs : s ⊆ primeSupport I) :
    w P[s] = ∏ P ∈ s, w P := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using hOne
  | @insert P s hP ih =>
    have hP' := support_prime (hs (Finset.mem_insert_self P s))
    have hs' : s ⊆ primeSupport I := fun Q hQ => hs (Finset.mem_insert_of_mem hQ)
    have hrel : IsRelPrime P P[s] := by
      apply hP'.irreducible.isRelPrime_iff_not_dvd.mpr
      intro hdiv
      have hm := (Ideal.mem_normalizedFactors_iff (support_product_ne_zero hs')).mpr
        ⟨Ideal.isPrime_of_prime hP', Ideal.dvd_iff_le.mp hdiv⟩
      rw [factors_support_product hs'] at hm
      exact hP hm
    rw [Finset.prod_insert hP, Finset.prod_insert hP, hw.mul_of_isRelPrime _ _ hrel, ih hs']

private theorem totient_density_on_support_product {I : Id} {s : Finset Id} (hs : s ⊆ primeSupport I) :
    totientDensity P[s] = ∏ P ∈ s, (1 - 1 / N[P]) := by
  have ht : primeSupport P[s] = s := by
    ext P
    rw [primeSupport, factors_support_product hs]
    simp
  rw [totientDensity, ht]

/-- Removing the ideal totient factor amounts to an exact sum over complementary prime supports. -/
theorem undamped_weight_eq_support_partition (w : Id → ℂ) (hw : IsSquarefreeWeight w)
    (hOne : w 1 = 1) (I : Id) (hI : Squarefree I) :
    w I = ∑ s ∈ (primeSupport I).powerset,
      (w P[s] / N[P[s]]) * (w P[primeSupport I \ s] * totientDensity P[primeSupport I \ s]) := by
  let U := primeSupport I
  let A (P : Id) := w P / N[P]
  let B (P : Id) := w P * (1 - 1 / N[P])
  calc
    w I = ∏ P ∈ U, w P := by
      rw [← squarefree_support_product_self hI, weight_on_support_product w hw hOne (Finset.Subset.rfl)]
    _ = ∏ P ∈ U, (A P+B P) := by
      apply Finset.prod_congr rfl
      intro P _
      dsimp only [A,B]
      ring
    _ = ∑ s ∈ U.powerset, (∏ P ∈ s, A P) * (∏ P ∈ U \ s, B P) := Finset.prod_add A B U
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsU : s ⊆ U := Finset.mem_powerset.mp hs
      have hcU : U \ s ⊆ U := Finset.sdiff_subset
      have hn : (∏ P ∈ s, N[P]) = N[P[s]] := by
        simp only [map_prod, Nat.cast_prod]
      dsimp only [A,B]
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, hn,
        ← weight_on_support_product w hw hOne hsU,
        ← weight_on_support_product w hw hOne hcU,
        ← totient_density_on_support_product hcU]

#print axioms undamped_weight_eq_support_partition

noncomputable def squarefreeOutside (S : Finset Id) (D : ℕ) : Finset Id :=
  (outsideIdealsUpTo S D).filter Squarefree

private theorem support_of_product {I : Id} {s : Finset Id} (hs : s ⊆ primeSupport I) :
    primeSupport P[s] = s := by
  ext P
  rw [primeSupport, factors_support_product hs]
  simp

private theorem partition_product {I : Id} (hI : Squarefree I) {s : Finset Id}
    (hs : s ⊆ primeSupport I) : P[s] * P[primeSupport I \ s] = I := by
  rw [mul_comm, Finset.prod_sdiff hs, squarefree_support_product_self hI]

private theorem squarefree_outside_of_dvd {S : Finset Id} {D : ℕ} {I J : Id}
    (hI : I ∈ squarefreeOutside S D) (hJ : Squarefree J) (hJI : J ∣ I) :
    J ∈ squarefreeOutside S D := by
  have hI' := mem_outsideIdealsUpTo.mp (Finset.mem_filter.mp hI).1
  have hN : Ideal.absNorm J ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr hJ.ne_zero
  refine Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr ⟨Nat.one_le_iff_ne_zero.mpr hN, ?_, ?_⟩,hJ⟩
  · exact (Nat.le_of_dvd (zero_lt_one.trans_le hI'.1) (map_dvd Ideal.absNorm hJI)).trans hI'.2.1
  · exact fun P hPS hPJ => hI'.2.2 P hPS (hPJ.trans hJI)

private theorem support_mul_of_nonzero {I J : Id} (hI : I ≠ 0) (hJ : J ≠ 0) :
    primeSupport (I*J) = primeSupport I ∪ primeSupport J := by
  simp only [primeSupport, normalizedFactors_mul hI hJ, Multiset.toFinset_add]

private theorem support_disjoint_of_relprime {I J : Id} (h : IsRelPrime I J) :
    Disjoint (primeSupport I) (primeSupport J) := by
  exact Multiset.disjoint_toFinset.mpr (disjoint_normalizedFactors h)

private theorem relprime_of_support_disjoint {I J : Id} (hI : I ≠ 0) (hJ : J ≠ 0)
    (h : Disjoint (primeSupport I) (primeSupport J)) : IsRelPrime I J := by
  apply (isRelPrime_iff_no_prime_factors hI).mpr
  intro P hPI hPJ hP
  exact Finset.disjoint_left.mp h
    (Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hI).mpr
      ⟨Ideal.isPrime_of_prime hP, Ideal.dvd_iff_le.mp hPI⟩))
    (Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hJ).mpr
      ⟨Ideal.isPrime_of_prime hP, Ideal.dvd_iff_le.mp hPJ⟩))

/-- Complementary prime supports are equivalent to a pair of coprime squarefree ideals. -/
theorem sum_partition_eq_pairs (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (D : ℕ) (f : Id → Id → ℂ) :
    (∑ I ∈ squarefreeOutside S D, ∑ s ∈ (primeSupport I).powerset, f P[s] P[primeSupport I \ s]) =
      ∑ A ∈ squarefreeOutside S D, ∑ B ∈ (squarefreeOutside S D).filter
        (fun B => IsRelPrime A B ∧ Ideal.absNorm (A*B) ≤ D), f A B := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun (x : Σ _ : Id, Finset Id) _ => ⟨P[x.2], P[primeSupport x.1 \ x.2]⟩)
    (fun (x : Σ _ : Id, Id) _ => ⟨x.1*x.2,primeSupport x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨I,s⟩ hs
    obtain ⟨hI,hsub⟩ := Finset.mem_sigma.mp hs
    have hsub' : s ⊆ primeSupport I := Finset.mem_powerset.mp hsub
    have hcmp : primeSupport I \ s ⊆ primeSupport I := Finset.sdiff_subset
    have hIsq := (Finset.mem_filter.mp hI).2
    have hsSq := squarefree_support_product hsub'
    have hcSq := squarefree_support_product hcmp
    have hA := squarefree_outside_of_dvd hI hsSq (support_product_dvd hIsq.ne_zero hsub')
    have hB := squarefree_outside_of_dvd hI hcSq (support_product_dvd hIsq.ne_zero hcmp)
    refine Finset.mem_sigma.mpr ⟨hA,Finset.mem_filter.mpr ⟨hB, ?_, ?_⟩⟩
    · apply relprime_of_support_disjoint hsSq.ne_zero hcSq.ne_zero
      rw [support_of_product hsub',support_of_product hcmp]
      exact Finset.disjoint_sdiff
    · rw [partition_product hIsq hsub']
      exact (mem_outsideIdealsUpTo.mp (Finset.mem_filter.mp hI).1).2.1
  · rintro ⟨A,B⟩ h
    obtain ⟨hA,hB⟩ := Finset.mem_sigma.mp h
    obtain ⟨hB,hr,hcap⟩ := Finset.mem_filter.mp hB
    obtain ⟨hA0,hAsq⟩ := Finset.mem_filter.mp hA
    obtain ⟨hB0,hBsq⟩ := Finset.mem_filter.mp hB
    have hPr := squarefree_mul_iff.mpr ⟨hr,hAsq,hBsq⟩
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_,hPr⟩,?_⟩
    · refine mem_outsideIdealsUpTo.mpr ⟨?_,hcap,?_⟩
      · exact Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hPr.ne_zero)
      · intro P hPS hd
        exact ((hS P hPS).dvd_mul.mp hd).elim
          ((mem_outsideIdealsUpTo.mp hA0).2.2 P hPS) ((mem_outsideIdealsUpTo.mp hB0).2.2 P hPS)
    · apply Finset.mem_powerset.mpr
      rw [support_mul_of_nonzero hAsq.ne_zero hBsq.ne_zero]
      exact Finset.subset_union_left
  · rintro ⟨I,s⟩ hs
    obtain ⟨hI,hsub⟩ := Finset.mem_sigma.mp hs
    have hsub' : s ⊆ primeSupport I := Finset.mem_powerset.mp hsub
    simp only [partition_product (Finset.mem_filter.mp hI).2 hsub', support_of_product hsub']
  · rintro ⟨A,B⟩ h
    obtain ⟨hA,hB⟩ := Finset.mem_sigma.mp h
    obtain ⟨hB,hr,hcap⟩ := Finset.mem_filter.mp hB
    have hAsq := (Finset.mem_filter.mp hA).2
    have hBsq := (Finset.mem_filter.mp hB).2
    have hdis := support_disjoint_of_relprime hr
    have he : primeSupport (A*B) \ primeSupport A = primeSupport B := by
      rw [support_mul_of_nonzero hAsq.ne_zero hBsq.ne_zero]
      ext P
      by_cases hp : P ∈ primeSupport A
      · have hp' : P ∉ primeSupport B := fun hB => Finset.disjoint_left.mp hdis hp hB
        simp [hp,hp']
      · simp [hp]
    simp only [he,squarefree_support_product_self hAsq,squarefree_support_product_self hBsq]
  · intro x hx
    rfl

#print axioms sum_partition_eq_pairs

noncomputable def dampedWeight (w : Id → ℂ) (I : Id) : ℂ := w I * totientDensity I

theorem dampedWeight_regular {w : Id → ℂ} (hw : IsSquarefreeWeight w) : IsSquarefreeWeight (dampedWeight w) := by
  constructor
  · simp only [dampedWeight,hw.zero,zero_mul]
  · intro I hI
    simp only [dampedWeight,hw.zero_of_not_squarefree I hI,zero_mul]
  · intro I J hIJ
    by_cases hI : I = 0
    · subst I
      simp only [dampedWeight,zero_mul,hw.zero]
    by_cases hJ : J = 0
    · subst J
      simp only [dampedWeight,mul_zero,hw.zero,zero_mul]
    have he : totientDensity (I*J) = totientDensity I * totientDensity J := by
      simp only [totientDensity,support_mul_of_nonzero hI hJ,Finset.prod_union (support_disjoint_of_relprime hIJ)]
    simp only [dampedWeight,hw.mul_of_isRelPrime I J hIJ,he]
    ring
  · intro I
    rw [dampedWeight,norm_mul]
    exact (mul_le_mul (hw.norm_le_one I) (totientDensity_norm_le_one I) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem mem_squarefree_outside_union {S : Finset Id} {D : ℕ} {A B : Id} (hA : A ≠ 0) :
    B ∈ squarefreeOutside (primeSupport A∪S) D ↔
      B ∈ squarefreeOutside S D ∧ IsRelPrime A B := by
  constructor
  · intro hb
    obtain ⟨hBy,hBsq⟩ := Finset.mem_filter.mp hb
    obtain ⟨hn,hd,havoid⟩ := mem_outsideIdealsUpTo.mp hBy
    refine ⟨Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr ⟨hn,hd,
      fun P hP => havoid P (Finset.mem_union_right _ hP)⟩,hBsq⟩,?_⟩
    apply relprime_of_support_disjoint hA hBsq.ne_zero
    apply Finset.disjoint_left.mpr
    intro P hpA hpB
    exact havoid P (Finset.mem_union_left _ hpA) (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hpB))
  · rintro ⟨hb,hr⟩
    obtain ⟨hBy,hBsq⟩ := Finset.mem_filter.mp hb
    obtain ⟨hn,hd,havoid⟩ := mem_outsideIdealsUpTo.mp hBy
    refine Finset.mem_filter.mpr ⟨mem_outsideIdealsUpTo.mpr ⟨hn,hd,?_⟩,hBsq⟩
    intro P hP hpB
    rcases Finset.mem_union.mp hP with hpA | hpS
    · exact (support_prime hpA).not_isUnit (hr (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hpA)) hpB)
    · exact havoid P hpS hpB

set_option maxHeartbeats 900000 in
/-- The undamped detector sum is a finite convolution of smaller damped sums with exact coprimality masks. -/
theorem undamped_sum_eq_masked_convolution (w : Id → ℂ) (hw : IsSquarefreeWeight w) (hOne : w 1 = 1)
    (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (D : ℕ) (W : ℝ → ℂ) (b Y : ℝ)
    (hb : 0 ≤ b) (hY : 0 < Y) (hWs : ∀ t, W t ≠ 0 → t ≤ b) (hD : b*Y ≤ D) :
    (∑ I ∈ outsideIdealsUpTo S D, w I * W ((Ideal.absNorm I : ℝ)/Y)) =
      ∑ A ∈ squarefreeOutside S D, (w A/N[A]) *
        compactSum (dampedWeight w) (primeSupport A∪S) W (Y/(Ideal.absNorm A : ℝ)) := by
  let f (A B : Id) := (w A/N[A]) * (dampedWeight w B * W ((Ideal.absNorm (A*B) : ℝ)/Y))
  have hfirst : (∑ I ∈ outsideIdealsUpTo S D, w I * W ((Ideal.absNorm I : ℝ)/Y)) =
      ∑ I ∈ squarefreeOutside S D, w I * W ((Ideal.absNorm I : ℝ)/Y) := by
    rw [squarefreeOutside,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro I hI
    by_cases hi : Squarefree I <;> simp [hi,hw.zero_of_not_squarefree]
  rw [hfirst]
  calc
    _ = ∑ I ∈ squarefreeOutside S D, ∑ s ∈ (primeSupport I).powerset, f P[s] P[primeSupport I \ s] := by
      apply Finset.sum_congr rfl
      intro I hI
      have hi := (Finset.mem_filter.mp hI).2
      rw [undamped_weight_eq_support_partition w hw hOne I hi, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      dsimp only [f,dampedWeight]
      rw [partition_product hi (Finset.mem_powerset.mp hs)]
      ring
    _ = ∑ A ∈ squarefreeOutside S D, ∑ B ∈ (squarefreeOutside S D).filter
          (fun B => IsRelPrime A B ∧ Ideal.absNorm (A*B) ≤ D), f A B :=
      sum_partition_eq_pairs S hS D f
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A ha
      have hA := (Finset.mem_filter.mp ha).2.ne_zero
      have hnA : 0 < (Ideal.absNorm A : ℝ) := zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one _ hA)
      let U := Y/(Ideal.absNorm A : ℝ)
      have hU : 0 < U := div_pos hY hnA
      have hAU : b*U ≤ D := (mul_le_mul_of_nonneg_left
        (div_le_self hY.le (OAI.CompletedGauss.norm_at_least_one _ hA)) hb).trans hD
      have hsets : (squarefreeOutside S D).filter (fun B => IsRelPrime A B ∧ Ideal.absNorm (A*B) ≤ D) =
          (squarefreeOutside (primeSupport A∪S) D).filter (fun B => Ideal.absNorm (A*B) ≤ D) := by
        ext B
        simp only [Finset.mem_filter,mem_squarefree_outside_union hA,and_assoc]
      have harg (B : Id) : (Ideal.absNorm (A*B) : ℝ)/Y = (Ideal.absNorm B : ℝ)/U := by
        rw [map_mul,Nat.cast_mul,show U = Y/(Ideal.absNorm A : ℝ) by rfl,div_div_eq_mul_div]
        ring
      have he : compactSum (dampedWeight w) (primeSupport A∪S) W U =
          ∑ B ∈ outsideIdealsUpTo (primeSupport A∪S) D, dampedWeight w B * W ((Ideal.absNorm B : ℝ)/U) :=
        (compact_sum_hasSum _ (dampedWeight_regular hw) _ W b U hU hWs D hAU).tsum_eq
      change _ = (w A/N[A])*compactSum (dampedWeight w) (primeSupport A∪S) W U
      rw [hsets, he, Finset.mul_sum]
      rw [Finset.sum_filter,squarefreeOutside,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro B hB
      dsimp only [f]
      rw [harg]
      by_cases hsB : Squarefree B
      · by_cases hcap : Ideal.absNorm (A*B) ≤ D
        · simp only [if_pos hsB,if_pos hcap]
        · have hzero : W ((Ideal.absNorm B : ℝ)/U) = 0 := by
            by_contra hW
            have h := (div_le_iff₀ hY).mp (hWs _ (by rwa [harg]))
            have hcap' : (D:ℝ) < Ideal.absNorm (A*B) := by exact_mod_cast lt_of_not_ge hcap
            linarith only [h,hcap',hD]
          simp only [if_pos hsB,if_neg hcap,hzero,mul_zero]
      · simp [hsB,(dampedWeight_regular hw).zero_of_not_squarefree B hsB]

#print axioms undamped_sum_eq_masked_convolution

end GoldbachSquarefreeTotientConvolution
