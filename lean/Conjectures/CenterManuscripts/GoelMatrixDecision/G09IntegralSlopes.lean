import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.CenterManuscripts.GoelMatrixDecision.G06AuxiliaryPolynomial

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16
https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Corollaries/Subspace/IntegralSlopes.lean
Proof by Alpöge et al. with Claude, rewritten by Luke Sernau with Claude.
Dependency paths, scopes and proof steps adapted to the Goldbach archive.
Licensed under the Apache License, Version 2.0. See the root file for full
notices and license text, including Mathlib credits.
-/

open MvPolynomial WittJet WittVector Matrix WittVanishing LogTangent Valuation

namespace Subspace

variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
  [DecidableEq ι] {v : Valuation S NNReal} [v.IsTrivialOn K]

section Line

variable {q X : ℕ} {par : AuxiliaryParameters (Fintype.card ι) q X}
  {Q : JetRing K ι (par.lastCoord + 1)} (balanced : par.IsBalanced p Q)

include balanced

omit [DecidableEq ι] [Fact p.Prime] in

theorem AuxiliaryParameters.IsBalanced.le :
    ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ (AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par) :=
  fun α hα i ↦ mod_cast (balanced α hα i).2

omit [DecidableEq ι] [Fact p.Prime] in

theorem AuxiliaryParameters.IsBalanced.mem_weightLE {ρ J : ℝ} (hρ : |ρ| ≤ J) :
    Q ∈ weightLE K (coordWeight p _ fun _ ↦ ρ) ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * (ρ + 2 / (X + 1) * J) * p ^ (AuxiliaryParameters.lastCoord par))) := by
  refine MvPolynomial.mem_weightLE.2 fun α hα ↦ ?_
  have term_le (i) : multidegree p α i • ρ ≤ (AuxiliaryParameters.degreeUnit par) * (ρ + 2 / (X + 1) * J) * p ^ (AuxiliaryParameters.lastCoord par) := by
    rw [nsmul_eq_mul]
    nlinarith [abs_le.1 hρ, Set.mem_Icc.1 (balanced α hα i)]
  grw [weight_eq_sum_multidegree_smul, term_le]
  simp

variable {j : ι} {t : ι → ℝ} {γ J : ℝ} (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
  (gap : ∀ b ≠ j, t j + γ ≤ t b) {V : Matrix ι ι (WittVector p S)}
  {h : ℝ} (nonneg : 0 ≤ h) (hV : ∀ l a, v.WittSizeLE K (par.lastCoord + 1) h (V l a))
  (det_large : Real.exp (-h) ≤ v (V.det.coeff 0))
  (tiny : v.HasSmallTerms K p t (.Iic (par.lightCutoff (∑ a, t a) γ J * p ^ par.lastCoord))
    (-(par.chartDegree * h) * p ^ par.lastCoord) (frameExpansion 0 V Q))

include hγ t_le gap nonneg hV det_large tiny

theorem hasOrderAt_smul_col [CharP S p] (two_le : 2 ≤ (Fintype.card ι)) {ζ : WittVector p S}
    (hζ : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h ζ) :
    v.HasOrderAt (ζ • V.col j) (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par)) (-(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ (AuxiliaryParameters.lastCoord par)) Q := by

  let F := frameExpansion 0 V Q
  let shift := (Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * (t j + 2 / (X + 1) * J) * p ^ (AuxiliaryParameters.lastCoord par))
  set P := par.lightCutoff (∑ a, t a) γ J * p ^ (AuxiliaryParameters.lastCoord par)
  have shift_le : F ∈ weightLE S (coordWeight p _ fun _ ↦ t j) shift :=
    frameExpansion_mem_weightLE (by simp) (by simp) (balanced.mem_weightLE t_le)
  have shifted : v.HasSmallTerms K p (t · - t j) (.Iic (P - shift))
      (-(par.chartDegree * h) * p ^ (AuxiliaryParameters.lastCoord par)) F :=
    tiny.of_mem_weightLE (.Iic _) (by simp) shift_le (by simp [le_sub_iff_add_le])

  let ξ : ι → WittVector p S := Pi.single j ζ
  let ρ (a) := t a - t j + (if a = j then γ else 0) - γ
  have hξ (l) : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h (ξ l) := by
    obtain rfl | ne := eq_or_ne l j <;> simp [ξ, IsIsobaricBelow.zero, *]

  have weightless (l) (ne : ξ l ≠ 0) : t l - t j ≤ 0 := by grind

  have ρ_nonneg (a) : 0 ≤ ρ a := by
    obtain rfl | ne := eq_or_ne a j <;> simp [ρ, le_sub_iff_add_le', *]

  have raised (l a) (ne : (1 : Matrix ι ι (WittVector p S)) l a ≠ 0) : t l - t j ≤ ρ a + γ := by
    obtain rfl : l = a := by_contra fun h ↦ ne (Matrix.one_apply_ne h)
    simp [ρ, ite_nonneg, hγ]
  have expand : frameExpansion (ζ • V.col j) V Q = frameExpansion ξ 1 F := by
    simp [F, ξ, frameExpansion_frameExpansion, WittVector.map_id]
  let r := -(par.chartDegree * h) * p ^ (AuxiliaryParameters.lastCoord par) + ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) : ℕ) * h
  have small : v.HasSmallTerms K p (ρ · + γ) (.Iic (P - shift)) r
      (frameExpansion (ζ • V.col j) V Q) := by
    have degree : F ∈ totalWeightLE p S _ ((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par))) :=
      frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le balanced.le)
    rw [expand]
    exact hasSmallTerms_frameExpansion shifted (.Iic _) degree nonneg hξ
      (wittSizeLE_one_apply nonneg) weightless raised

  have sum_ρ : ∑ a, ρ a = ∑ a, t a - (Fintype.card ι) * (t j + γ) + γ := by
    simp [ρ, Finset.sum_add_distrib]
    ring
  have bound_eq : ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) • ∑ a, ρ a + (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par) : ℕ) * γ = P - shift := by

    simp [sum_ρ, P, shift, AuxiliaryParameters.lightCutoff, two_le]
    ring
  have light_small : HasSmallLightTerms v (ζ • V.col j) V ρ ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) (((((Fintype.card ι) - 2) * (AuxiliaryParameters.degreeUnit par) + 1 : ℕ)) * p ^ (AuxiliaryParameters.lastCoord par)) r Q := by
    refine hasSmallLightTerms_iff.2 fun I low light ↦ small I ?_
    calc I.weight (coordWeight p _ (ρ · + γ))
      _ = I.weight (coordWeight p _ ρ) + monomialWeight p I * γ := by
        rw [weight_coordWeight_add, weight_coordWeight_const, nsmul_eq_mul]
      _ ≤ P - shift := by grw [light, low, bound_eq]

  have loss_le : r + ((Fintype.card ι) + 1) * (((Fintype.card ι) * ((AuxiliaryParameters.degreeUnit par) * p ^ (AuxiliaryParameters.lastCoord par)) : ℕ) * (((AuxiliaryParameters.lastCoord par) + 1) * ((2 * (Fintype.card ι) + 1) * h))) ≤
      -(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ (AuxiliaryParameters.lastCoord par) := by
    have room : 2 * ((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) + (Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) * (1 + ((Fintype.card ι) + 1) * (((AuxiliaryParameters.lastCoord par) + 1) * (2 * (Fintype.card ι) + 1))) ≤ par.chartDegree :=
      par.eliminationDegree_add_mul_le
    unfold r
    grw [← room]
    exact le_of_eq (by push_cast; ring)
  exact (hasOrderAt_of_light nonneg balanced.le hV ρ_nonneg light_small det_large).mono loss_le

theorem slope_le_one [CharP K p] [CharP S p] [IsAlgClosed K] (hp : par.chartDegree < p)
    (ne_zero : Q ≠ 0) {o : ι} {u : WittVector p S} (inverse : V o j * u = 1)
    (hu : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h u) (i : ι) : v ((V i j * u).coeff 0) ≤ 1 := by

  obtain rfl | ne := eq_or_ne o i
  · simp [inverse]
  obtain ⟨y, hy, unit⟩ :
      ∃ y : ι → WittVector p K, WittJet.eval K _ y Q ≠ 0 ∧ (y o).coeff 0 ≠ 0 := by
    simpa using exists_eval_ne_zero (p := p) (mul_ne_zero ne_zero (X_ne_zero ⟨o, 0⟩))
  let ζ := u * WittVector.map (algebraMap K S) (y o)
  let z := ζ • V.col j
  have hζ : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) h ζ := by simpa using hu.mul (.const (y o))
  have hz (l) : v.WittSizeLE K ((AuxiliaryParameters.lastCoord par) + 1) (h + h) (z l) := hζ.mul (hV l j)

  let T : Finset ι := {o, i}ᶜ
  have on_axis (l) (hl : l ∉ T) (off : l ∉ Set.range (Function.Embedding.punit i)) :
      z l = WittVector.map (algebraMap K S) (y l) := by
    obtain rfl : l = o := by simpa [T, show l ≠ i from (off ⟨(), ·.symm⟩)] using hl
    simp [z, ζ, mul_rotate u, mul_assoc, inverse]
  have order : v.HasOrderAt z ((T.card * (AuxiliaryParameters.degreeUnit par) + 1) * p ^ (AuxiliaryParameters.lastCoord par)) (-(((eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) + 1) * (h + h)) * p ^ (AuxiliaryParameters.lastCoord par)) Q := by
    rw [Finset.card_compl, Finset.card_pair ne]
    exact hasOrderAt_smul_col balanced hγ t_le gap nonneg hV det_large tiny
      (Fintype.one_lt_card_iff.2 ⟨o, i, ne⟩) hζ

  have e_lt : (eliminationDegree ((AuxiliaryParameters.lastCoord par) + 1) ((Fintype.card ι) * (AuxiliaryParameters.degreeUnit par) + 1)) < p := (par.eliminationDegree_add_mul_le.trans_lt hp).trans_le' (by lia)
  obtain ⟨g, g_ne, -, eliminates⟩ :=
    exists_aeval_mem_ball_of_eval_ne_zero (S := S) hy (.punit i) balanced.le (by simp) e_lt
  have value_mem : aeval (fun _ ↦ (z i).coeff 0) g ∈ v.ball K (-(h + h)) :=
    eliminates v T (by positivity) hz on_axis order
  have integral : v ((z i).coeff 0) ≤ 1 :=
    le_one_of_aeval_mem_ball g_ne ((hz i).coeff_zero_mem ((AuxiliaryParameters.lastCoord par)).succ_pos) value_mem
  simpa [z, ζ, mul_coeff_zero, IsTrivialOn.eq_one _ unit, mul_comm] using integral

end Line

omit [DecidableEq ι] in

theorem ghostComponent_mul_coeff_frameExpansion_mem [CharP S p] {m r : ℕ} (ne : r ≠ 0)
    {Q : JetRing K ι (m + 1)} (degree_le : ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ r * p ^ m)
    {u : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {θ b : ι → ℝ}
    (hu : ∀ i, v.WittSizeLE K (m + 1) (θ i) (u i))
    (hG : ∀ i a, v.WittSizeLE K (m + 1) (r * θ i + b a) (u i ^ r * G i a)) (I) :
    ghostComponent m (∏ i, u i ^ ((r + m) * r)) * (frameExpansion 0 G Q).coeff I ∈
      v.ball K (((r + m) * r : ℕ) * (∑ i, θ i) * p ^ m + Finsupp.weight (coordWeight p _ b) I) := by

  simp only [map_prod, map_pow]
  refine mul_mem_ball_iff.2 fun ne_prod ↦ ?_
  have ne_zero : ∀ i, v ((u i).coeff 0) ≠ 0 := by
    simpa [ghostComponent_eq_pow, Finset.prod_eq_zero_iff, ne, NeZero.ne p] using ne_prod
  let size (i) := Real.log (v ((u i).coeff 0))
  let c (i) := (r + m) * (θ i - size i)
  have nonneg (i) : 0 ≤ c i := mul_nonneg (by positivity) <| sub_nonneg.2 <|
    log_le_of_mem_ball (ne_zero i) ((hu i).coeff_zero_mem m.succ_pos)
  have divided (i a) : v.WittSizeLE K (m + 1) (c i + b a) (G i a) :=
    ((hu i).of_pow_mul le_rfl (ne_zero i) (hG i a)).mono (le_of_eq (by ring))
  have coeff_mem : (frameExpansion 0 G Q).coeff I ∈
      v.ball K ((r * p ^ m) • ∑ i, c i + Finsupp.weight (coordWeight p _ b) I) :=
    coeff_frameExpansion_mem_ball (mem_weightLE_smul_sum_of_multidegree_le degree_le nonneg)
      divided I

  refine ball_mono (le_of_eq ?_) coeff_mem
  simp [c, size, ghostComponent_eq_pow, Real.log_prod, ne_zero, ← Finset.mul_sum]
  ring

end Subspace
