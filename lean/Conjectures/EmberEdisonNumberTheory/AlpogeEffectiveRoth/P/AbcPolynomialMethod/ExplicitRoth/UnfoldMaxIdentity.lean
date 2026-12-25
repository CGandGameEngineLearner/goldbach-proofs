import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.MvPolynomial2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitRoth.Polynomial

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic Arithmetic.Roth MvPolynomial

private theorem fNeZero_5 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousSquarefreeCondition d F) : F
    ≠ 0 := by
  rintro rfl
  have h := hF.2
  rw [map_zero] at h
  exact not_squarefree_zero h

private theorem valueNonneg_122 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ IsOpenIsConnectedCondition Φ :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem oneBound_187 {Φ : MvPolynomial (Fin 2) ℤ} (hΦ : Φ ≠ 0) : 1 ≤ IsOpenIsConnectedCondition Φ := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hΦ)
  have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
  have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0
  exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
      hm)

private theorem mulIdentity_833 (x : ℤ) : ∃ s : ℤ, |s| = 1 ∧ s * |x| = x := by
  rcases le_total 0 x with h | h
  · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
  · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩

theorem maxIdentity_25 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : IsHomogeneousSquarefreeCondition d F) {x y : ℤ}
    (hxy : IsCoprime x y) :
    ∃ (G : MvPolynomial (Fin 2) ℤ) (u v : ℤ), IsHomogeneousSquarefreeCondition d G ∧ IsOpenIsConnectedCondition G ≤ IsOpenIsConnectedCondition F ∧ 0 ≤ u ∧ u ≤ v ∧
      v = max |x| |y| ∧ IsCoprime u v ∧ optionEquivLeftEqAeval_2 G u v = optionEquivLeftEqAeval_2 F x y := by
  obtain ⟨s, hs, hsx⟩ := mulIdentity_833 x
  obtain ⟨r, hr, hryImpl⟩ := mulIdentity_833 y
  have hdetImpl : s * r = 1 ∨ s * r = -1 := by
    have h : |s * r| = 1 := by rw [abs_mul, hs, hr, one_mul]
    exact (abs_eq zero_le_one).mp h
  obtain ⟨a, b, hab⟩ := hxy
  rcases le_total |x| |y| with h | h
  · refine ⟨mvPolynomialInProof_108 s 0 0 r F, |x|, |y|, mvPolynomialInProof_267 ?_ hF, ?_, abs_nonneg x, h,
      (max_eq_right h).symm, ⟨a * s, b * r, by linear_combination hab + a * hsx + b * hryImpl⟩, ?_⟩
    · rcases hdetImpl with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    · simpa [hs, hr] using mvPolynomialLeMax_2 s 0 0 r hF.1
    · rw [mvPolynomialEqAdd]
      simp only [zero_mul, add_zero, zero_add, hsx, hryImpl]
  · refine ⟨mvPolynomialInProof_108 0 s r 0 F, |y|, |x|, mvPolynomialInProof_267 ?_ hF, ?_, abs_nonneg y, h,
      (max_eq_left h).symm, ⟨b * r, a * s, by linear_combination hab + a * hsx + b * hryImpl⟩, ?_⟩
    · rcases hdetImpl with h1 | h1
      · right; linear_combination -h1
      · left; linear_combination -h1
    · simpa [hs, hr] using mvPolynomialLeMax_2 0 s r 0 hF.1
    · rw [mvPolynomialEqAdd]
      simp only [zero_mul, add_zero, zero_add, hsx, hryImpl]

theorem logLeH_2 {d C : ℕ} {L L' H : ℝ} (hL : 1 ≤ L) (hL' : 0 < L') (hle : L' ≤ ((d : ℝ) +
    2) ^ d * L)
    (hH : ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) ≤ H) : (C : ℝ) * (1 + Real.log L') ≤
        H := by
  have differentiableOnEqExp : Real.log L' ≤ d * Real.log ((d : ℝ) + 2) + Real.log L := by
    have h := Real.log_le_log hL' hle
    rwa [Real.log_mul (by positivity) (by linarith : (0 : ℝ) < L).ne', Real.log_pow] at h
  have hlg : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have hℓ : 0 ≤ Real.log L := Real.log_nonneg hL
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hdl : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left hlg
      hd0Impl
  have hq : 0 ≤ (((d : ℝ) + 2) ^ 2 - 1) * Real.log L := mul_nonneg (by nlinarith) hℓ
  have hX : 1 + Real.log L' ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
  have hClosedBallMembership : 0 ≤ ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by positivity
  have hC0Impl : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  calc (C : ℝ) * (1 + Real.log L') ≤ (C : ℝ) * (((d : ℝ) + 2) ^ 2 * (1 + Real.log L)) :=
        mul_le_mul_of_nonneg_left hX hC0Impl
    _ ≤ ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 * (1 + Real.log L) := by nlinarith
    _ ≤ H := hH

theorem unfoldMaxIdentity_3 : MvPolynomialCondition_9 := by
  intro d C κ _ hPos F hF
  unfold DerivationLamCondition_2
  intro x y hxy hNeInProof hFieldTermLeMul
  obtain ⟨G, u, v, hG, monicInProof_37, hu, huv, hvImpl, hcop, logHeightLeFinrank⟩ := maxIdentity_25 hF hxy
  obtain ⟨j, hj1, hjd, hj⟩ := addNeZero hG
  have hF' : IsHomogeneousSquarefreeCondition d (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) := mvPolynomialInProof_267 (Or.inr (by ring)) hG
  have h10Impl : optionEquivLeftEqAeval_2 (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) 1 0 ≠ 0 := by
    rw [mvPolynomialEqAdd]
    simpa using hj
  have hxv : |x| ≤ v := hvImpl ▸ le_max_left _ _
  have hyv : |y| ≤ v := hvImpl ▸ le_max_right _ _
  have hv0Impl : 0 < v := by
    rcases lt_or_ge 0 v with h0 | h0
    · exact h0
    exfalso
    have hx0 : x = 0 := abs_nonpos_iff.mp (hxv.trans h0)
    have hy0 : y = 0 := abs_nonpos_iff.mp (hyv.trans h0)
    subst hx0 hy0
    exact not_isCoprime_zero_zero hxy
  have hCardEqMulLeMul_2 : (1 : ℤ) ≤ j := by exact_mod_cast hj1
  have hFinrankIdentity_13 : (j : ℤ) ≤ d + 1 := by exact_mod_cast hjd
  have hd0Impl : (0 : ℤ) ≤ d := Nat.cast_nonneg d
  have hw : v ≤ u + j * v := by nlinarith
  have hw' : u + j * v ≤ (d + 2) * v := by nlinarith
  have hIsCoprimeEqPowLeft : IsCoprime v (u + j * v) := by
    obtain ⟨a, b, hab⟩ := hcop
    exact ⟨b - a * j, a, by linear_combination hab⟩
  have hvalImpl : optionEquivLeftEqAeval_2 (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) v (u + j * v) = optionEquivLeftEqAeval_2 F x y := by
    rw [mvPolynomialEqAdd, ← logHeightLeFinrank]
    congr 1 <;> ring
  have hLF : 1 ≤ IsOpenIsConnectedCondition F := oneBound_187 (fNeZero_5 hF)
  have hLocIdentity_5 : 0 < IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) :=
    lt_of_lt_of_le one_pos (oneBound_187 (fNeZero_5 hF'))
  have logDiscr_23 : IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) ≤ ((d : ℝ) + 2) ^ d * IsOpenIsConnectedCondition F := by
    have hmax : max (|-(j : ℤ)| + |1|) (|1| + |0|) ≤ (d : ℤ) + 2 := by
      apply max_le <;> simp <;> omega
    have hMaxEqDivNonneg : (0 : ℤ) ≤ max (|-(j : ℤ)| + |1|) (|1| + |0|) := le_max_of_le_right (by positivity)
    have h2 : ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast hmax
    have h3 : (0 : ℝ) ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) := by exact_mod_cast hMaxEqDivNonneg
    calc IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G)
        ≤ ((max (|-(j : ℤ)| + |1|) (|1| + |0|) : ℤ) : ℝ) ^ d * IsOpenIsConnectedCondition G := mvPolynomialLeMax_2 _ _ _ _ hG.1
      _ ≤ ((d : ℝ) + 2) ^ d * IsOpenIsConnectedCondition F :=
        mul_le_mul (pow_le_pow_left₀ h3 h2 d) monicInProof_37 (valueNonneg_122 G) (by positivity)
  have hMaxIdentity_13 : maxInProof_14 x y = (v : ℝ) := by
    simp only [maxInProof_14, hvImpl, Int.cast_max, Int.cast_abs]
  have hsh : ((arithmeticRoth_20 C d : ℕ) : ℝ) = ((C : ℝ) + 1) * ((d : ℝ) + 2) ^ 2 := by
    unfold arithmeticRoth_20
    push_cast
    ring
  rw [hsh, hMaxIdentity_13] at hFieldTermLeMul
  have hLogLeR : (v : ℝ) ≤ ((u + (j : ℤ) * v : ℤ) : ℝ) := by exact_mod_cast hw
  have hminImpl : min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ) = v := min_eq_left hLogLeR
  have hC : (C : ℝ) * (1 + Real.log (IsOpenIsConnectedCondition (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G))) ≤
      Real.log (min (v : ℝ) ((u + (j : ℤ) * v : ℤ) : ℝ)) := by
    rw [hminImpl]
    exact logLeH_2 hLF hLocIdentity_5 logDiscr_23 hFieldTermLeMul
  have hpos := hPos (mvPolynomialInProof_108 (-(j : ℤ)) 1 1 0 G) hF' h10Impl
  unfold IsCoprimeLogCondition_3 at hpos
  have key := hpos v (u + j * v) hv0Impl (by linarith) hIsCoprimeEqPowLeft (by nlinarith) hw' (by rw [hvalImpl]; exact
      hNeInProof)
    hC
  simp only [hminImpl, hvalImpl] at key
  rw [sub_zero, hMaxIdentity_13]
  exact key

end ExplicitBounds.RothTheorem
