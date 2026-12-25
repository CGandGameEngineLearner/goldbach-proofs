import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.BoxMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.TotalDegreeEqArithmetic
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.ArithmeticBound

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Factors

variable {K : Type} [Field K] {d r : ℕ}

private def mvPolynomialInProof_418 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) (i : Fin d) :
    MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K :=
  if j ≤ (i : ℕ) then mvPolynomialArithmetic K d r h i else mvPolynomialInProof_82 K d r κ δ i

private theorem mvPolynomialEqProd_4 (h : MvPolynomial (Fin 2) K) (κ δ j : ℕ) :
    mvPolynomialInProof_43 K d r h κ δ j = ∏ i, mvPolynomialInProof_418 (r := r) h κ δ j i := by
  simp only [mvPolynomialInProof_43, mvPolynomialInProof_418, Finset.prod_ite, not_le]

private theorem mvPolynomialEqUniv_5 (h : MvPolynomial (Fin 2) K) (κ δ : ℕ) {j : ℕ}
    (hj : j < d) :
    mvPolynomialInProof_43 K d r h κ δ j = mvPolynomialArithmetic K d r h ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvPolynomialInProof_418 (r := r) h κ δ j i ∧
      mvPolynomialInProof_43 K d r h κ δ (j + 1) = mvPolynomialInProof_82 K d r κ δ ⟨j, hj⟩ *
        ∏ i ∈ Finset.univ.erase ⟨j, hj⟩, mvPolynomialInProof_418 (r := r) h κ δ j i := by
  simp only [mvPolynomialEqProd_4]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨j, hj⟩ : Fin d))]
  refine ⟨by simp [mvPolynomialInProof_418], ?_⟩
  congr 1
  · simp [mvPolynomialInProof_418]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hNeInProof : (i : ℕ) ≠ j := fun e ↦ (Finset.mem_erase.1 hi).1 (Fin.ext e)
  simp only [mvPolynomialInProof_418]
  split_ifs <;> first | rfl | omega

private theorem mvPolynomialLeCard_5 (s : Finset (Fin d)) (y : Arithmetic.modularFormCard.LtImpl r) :
    (∏ i ∈ s, (X (y, i) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) K)).totalDegree ≤ d := by
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun i _ ↦ (totalDegree_X _).le).trans ?_
  simpa using s.card_le_univ

private theorem totalDegreeBound_40 (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) : (mvPolynomialArithmetic K d r h i).totalDegree ≤ δ := by
  have H : (mvPolynomialArithmetic K d r h i).IsHomogeneous (1 * δ) := by
    rw [mvPolynomialArithmetic, aeval_def]
    refine hh.eval₂ _ _ (fun c ↦ isHomogeneous_C _ c) fun k ↦ ?_
    fin_cases k
    · exact isHomogeneous_X _ _
    · exact (isHomogeneous_X _ _).sub (isHomogeneous_X _ _)
  rw [one_mul] at H
  exact H.totalDegree_le

private theorem mvPolynomialLeAdd_18 (κ δ : ℕ) (i : Fin d) :
    (mvPolynomialInProof_82 K d r κ δ i).totalDegree ≤
      δ + arithmeticSubgroupEquiv d κ i + arithmeticSubgroupEquiv d κ i * d := by
  refine (totalDegree_mul _ _).trans (add_le_add ((totalDegree_mul _ _).trans
    (add_le_add ?_ ?_)) ?_) <;> refine (totalDegree_pow _ _).trans ?_
  · simp
  · simp
  · exact Nat.mul_le_mul_left _ (mvPolynomialLeCard_5 _ _)

end Factors

private theorem grpOverMemSubmoduleDep_30 {ι : Type} {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l) {K : Type} [Field K]
    (f : MvPolynomial ι K) {N : ℕ} (hf : f.totalDegree ≤ N) : grpOver p dep K f ∈ submoduleDep p dep K 1 N := by
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha ↦
    qMemDep (grpOverMemSubmoduleDep_7 h0 (isHomogeneous_monomial _ rfl)) ?_
  exact_mod_cast (le_totalDegree ha).trans hf

private theorem arithmeticBound_28 {d : ℕ} (hd : 1 ≤ d) (κ : ℕ) {i j : ℕ} (h : i ≤ j) : Arithmetic.modularFormCard.subgroupEquiv d κ i ≤
    Arithmetic.modularFormCard.subgroupEquiv d κ j :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

private theorem arithmeticBound_22 {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : 2 ≤ r) (s l m κ : ℕ)
    {j : ℕ} (hj : j < d) :
    d * (κ + (d + 1) * Arithmetic.modularFormCard.subgroupEquiv d κ j) + Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) * d + 3 * Arithmetic.modularFormCard.subgroupEquiv d κ (j +
        1) + κ ≤
      Arithmetic.modularFormCard.powEqMul d r s l m κ / 2 := by
  have hG : Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) = 8 * d * Arithmetic.modularFormCard.subgroupEquiv d κ j := by unfold Arithmetic.modularFormCard.subgroupEquiv; ring
  have hκ : κ + 1 ≤ Arithmetic.modularFormCard.subgroupEquiv d κ j := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hgeImpl : 8 * d * (κ + 1) ≤ Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := hG ▸ Nat.mul_le_mul_left _ hκ
  have hDLeCard := Nat.mul_le_mul_left (50 * d) (arithmeticBound_28 hd κ (show j + 1 ≤ d + 1 by omega))
  have hkA : 50 * d * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num), Arithmetic.modularFormCard.powEqMul]
    calc 50 * d * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) * 2 = 100 * d * 1 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) := by ring
      _ ≤ 100 * d * r ^ 4 * (Arithmetic.modularFormCard.submoduleInProof_26 m * (l + s + 1) + Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))) (Nat.le_add_left                      _ _)
  have ha : (d + 1) * Arithmetic.modularFormCard.subgroupEquiv d κ j ≤ Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := by
    rw [hG]; exact Nat.mul_le_mul_right _ (by omega)
  have hb := Nat.mul_le_mul_left d ha
  have hc : Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) ≤ d * Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1) := Nat.le_mul_of_pos_left _ hd
  nlinarith

theorem grpOverMemSubmodule_11 (s l m κ d r k : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (hk : Arithmetic.modularFormCard.powEqMul d r s l m κ ≤ k) (p : ℕ) [Fact p.Prime] (hp : k < p)
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ κ) (j : ℕ) (hj : j < d) :
    grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ (j + 1)) ∈
      (Submodule.span (PrimeFieldClosure p)
          {(∏ i, grpOver p (arithmeticInProof_87 d r m) _ (X (Arithmetic.modularFormCard.LtImpl.c, i))) ^ Arithmetic.modularFormCard.subgroupEquiv d κ (j +
              1)} ⊔
              submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k ⊔
        Submodule.span (PrimeFieldClosure p)
          {grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ j)}) *
      submoduleDep p (arithmeticInProof_87 d r m) _ 1 ((Arithmetic.modularFormCard.powEqMul d r s l m κ / 2 : ℕ) : ℝ) := by
  have hB := arithmeticBound_22 hd hr s l m κ hj
  obtain ⟨subfieldInProof_128, hAddEqPow_3⟩ := mvPolynomialEqUniv_5 (r := r) h κ δ hj
  obtain ⟨Q₁, Q₂, Q₃, Q₄, h1, h2, h3, h4, hE⟩ :=
    totalDegreeEqArithmetic (PrimeFieldClosure p) d r h δ (Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1)) ⟨j, hj⟩ h0 hh
  set i₀ : Fin d := ⟨j, hj⟩
  set G := Arithmetic.modularFormCard.subgroupEquiv d κ (j + 1)
  set R := ∏ i ∈ Finset.univ.erase i₀, mvPolynomialInProof_418 (K := PrimeFieldClosure p) (r := r) h κ δ j i
  set C := (∏ i ∈ Finset.univ.erase i₀, (X (Arithmetic.modularFormCard.LtImpl.c, i) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r ×
      Fin d) (PrimeFieldClosure p))) ^ G
  have rangeConst :
      (X (Arithmetic.modularFormCard.LtImpl.c, i₀) : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) (PrimeFieldClosure p)) ^ G * C = (∏ i, X
          (Arithmetic.modularFormCard.LtImpl.c, i)) ^ G := by
    rw [← mul_pow, Finset.mul_prod_erase Finset.univ
        (fun i ↦ X (Arithmetic.modularFormCard.LtImpl.c, i)) (Finset.mem_univ i₀)]
  have key : mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ (j + 1) =
      mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ j * (C * Q₁) + (∏ i, X (Arithmetic.modularFormCard.LtImpl.c, i)) ^ G * (R * Q₂) +
        mvPolynomialPlaceCarrier (PrimeFieldClosure p) d r 4 i₀ * (R * C * Q₃) + mvPolynomialPlaceCarrier (PrimeFieldClosure p) d r 5 i₀ * (R * C * Q₄) := by
    have hm : mvPolynomialInProof_82 (PrimeFieldClosure p) d r κ δ i₀ = X (Arithmetic.modularFormCard.LtImpl.c, i₀) ^ δ * X
        (Arithmetic.modularFormCard.LtImpl.m, i₀) ^ G * C := rfl
    rw [hAddEqPow_3, subfieldInProof_128, hm, hE, ← rangeConst]
    ring
  have hk1Impl : 1 ≤ k := by have := (smallBound s l m κ d r hd hr).1; omega
  have hrel (t : Fin 7) : grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialPlaceCarrier (PrimeFieldClosure p) d r t i₀) ∈
      submoduleArithmetic_4 p (PrimeFieldClosure p) d r m k := by
    have := subfieldBound_2 p d r m k i₀
      (Submodule.mem_map_of_mem (grpOverMemSubfield p r m k t hk1Impl))
    rwa [AlgHom.toLinearMap_apply, boxEqGrpOver] at this
  have hTopIdentity_6 (i : Fin d) :
      (mvPolynomialInProof_418 (K := PrimeFieldClosure p) (r := r) h κ δ j i).totalDegree ≤ κ + (d + 1) * Arithmetic.modularFormCard.subgroupEquiv d κ j :=
          by
    unfold mvPolynomialInProof_418
    split_ifs with hji
    · exact (totalDegreeBound_40 h hh i).trans (by omega)
    · refine (mvPolynomialLeAdd_18 κ δ i).trans ?_
      have := arithmeticBound_28 hd κ (show (i : ℕ) + 1 ≤ j by omega)
      have := Nat.mul_le_mul_right d this
      unfold arithmeticSubgroupEquiv
      nlinarith
  have hR : R.totalDegree ≤ d * (κ + (d + 1) * Arithmetic.modularFormCard.subgroupEquiv d κ j) := by
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hTopIdentity_6 i).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans (by simp))
  have hC : C.totalDegree ≤ G * d := (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (mvPolynomialLeCard_5 _ _))
  have hD (y : MvPolynomial (Arithmetic.modularFormCard.LtImpl r × Fin d) (PrimeFieldClosure p)) (hy : y.totalDegree ≤ Arithmetic.modularFormCard.powEqMul d
      r s l m κ / 2) :
      grpOver p (arithmeticInProof_87 d r m) _ y ∈
        submoduleDep p (arithmeticInProof_87 d r m) _ 1 ((Arithmetic.modularFormCard.powEqMul d r s l m κ / 2 : ℕ) : ℝ) :=
    grpOverMemSubmoduleDep_30 (fun _ ↦ Nat.succ_pos m) y hy
  have injectiveAlgebraMap_27 := totalDegree_mul R C
  rw [key, map_add, map_add, map_add]
  refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> rw [map_mul] <;>
    refine Submodule.mul_mem_mul ?_ (hD _ ((totalDegree_mul _ _).trans (by omega)))
  · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  · rw [map_pow, map_prod]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 4))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_right (hrel 5))

end ExplicitBounds.DepRelTheory
