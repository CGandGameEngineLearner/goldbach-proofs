import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubmoduleSpan
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.Specialization.GrpOverMemSubmoduleDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.NumberFieldAbcTriples.CanonicalEmbeddingHouse

section

noncomputable section

namespace ExplicitBounds.DepRelTheory

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial ExplicitBounds.DepFactTheory
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

section Weights

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d r m : ℕ} (ω : Arithmetic.modularFormCard.LtImpl r × Fin d → ℝ)

private theorem depMembership_4 (x : Arithmetic.modularFormCard.LtImpl r × Fin d) :
    grpOver p (arithmeticInProof_87 d r m) K (X x) ∈ submoduleDep p (arithmeticInProof_87 d r m) K ω (ω x) := by
  rw [grpOver, aeval_X, DepWittVectorTheory.aevalIdentityIdentity (dep := arithmeticInProof_87 d r m) (l := x)
    (Nat.succ_pos m), X_pow_eq_monomial, submoduleDep, monomial_mem_restrictSupport]
  left
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  change asIdealEqP p ω (Finsupp.single _ _) ≤ ω x
  rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
  simp only [natDegreeBound, DepWittVectorTheory.elimInrDep_4, arithmeticInProof_87, Nat.add_sub_cancel, zero_add, pow_one,
    Nat.cast_pow]
  field_simp
  exact le_of_eq (by ring)

private theorem grpOverMemSubmoduleDep_34 {M : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (i : Fin d) (ha : ω (Arithmetic.modularFormCard.LtImpl.a, i) ≤ M) (hc : ω
        (Arithmetic.modularFormCard.LtImpl.c, i) ≤ M) :
    grpOver p (arithmeticInProof_87 d r m) K (mvPolynomialArithmetic K d r h i) ∈
      submoduleDep p (arithmeticInProof_87 d r m) K ω (δ * M) := by
  have hX (x) (hx : ω x ≤ M) := qMemDep (depMembership_4 (p := p) (K := K) (m := m) ω x) hx
  rw [mvPolynomialArithmetic, ← AlgHom.comp_apply]
  refine submoduleDepMembership_9 _ (fun k => ?_) hh
  fin_cases k
  · simpa using hX _ ha
  · simpa using Submodule.sub_mem _ (hX _ hc) (hX _ ha)

private theorem grpOverMemSubmoduleDep_20 (κ δ : ℕ) (i : Fin d) :
    grpOver p (arithmeticInProof_87 d r m) K (mvPolynomialInProof_82 K d r κ δ i) ∈
      submoduleDep p (arithmeticInProof_87 d r m) K ω (δ * ω (Arithmetic.modularFormCard.LtImpl.c, i) + arithmeticSubgroupEquiv d κ i *
        (ω (Arithmetic.modularFormCard.LtImpl.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic.modularFormCard.LtImpl.c, i'))) :=
            by
  have hX (x) := depMembership_4 (p := p) (K := K) (m := m) ω x
  simp only [mvPolynomialInProof_82, map_mul, map_pow, map_prod]
  convert mulMemDep (mulMemDep (powMemDep (hX _) δ) (powMemDep (hX _) _))
    (powMemDep (prodMemDep _ _ _
        fun i' _ => hX (Arithmetic.modularFormCard.LtImpl.c, i')) (arithmeticSubgroupEquiv d κ i)) using 2
  ring

private theorem grpOverMemSubmoduleDep_29 {M E : ℝ} {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (κ j : ℕ) (hjd : j ≤ d) (ha : ∀ i, ω (Arithmetic.modularFormCard.LtImpl.a, i) ≤ M)
    (hc : ∀ i, ω (Arithmetic.modularFormCard.LtImpl.c, i) ≤ M)
    (hE : ∀ i, ω (Arithmetic.modularFormCard.LtImpl.m, i) + ∑ i' ∈ Finset.univ.erase i, ω (Arithmetic.modularFormCard.LtImpl.c,
        i') ≤ E) :
    grpOver p (arithmeticInProof_87 d r m) K (mvPolynomialInProof_43 K d r h κ δ j) ∈
      submoduleDep p (arithmeticInProof_87 d r m) K ω
        (d * δ * M + E * ∑ k ∈ Finset.range j, (Arithmetic.modularFormCard.subgroupEquiv d κ (k + 1) : ℝ)) := by
  rw [mvPolynomialInProof_43, map_mul, map_prod, map_prod]
  refine qMemDep (mulMemDep
    (prodMemDep _ _ (fun _ => δ * M) fun i _ => grpOverMemSubmoduleDep_34 ω hh i (ha i) (hc i))
    (prodMemDep _ _ (fun i => δ * M + arithmeticSubgroupEquiv d κ i * E) fun i _ =>
      qMemDep (grpOverMemSubmoduleDep_20 ω κ δ i) (by gcongr; exacts [hc i, hE i]))) ?_
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j),
      (arithmeticSubgroupEquiv d κ i : ℝ) * E = E * ∑ k ∈ Finset.range j, (Arithmetic.modularFormCard.subgroupEquiv d κ (k + 1) : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, Finset.sum_filter]
    congr 1
    refine (Fin.sum_univ_eq_sum_range
      (fun k => if k < j then (Arithmetic.modularFormCard.subgroupEquiv d κ (k + 1) : ℝ) else 0) d).trans ?_
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin d => j ≤ (i : ℕ))
  simp only [not_le, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Finset.sum_add_distrib, hsum, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcardImpl : ((Finset.univ.filter fun i : Fin d => j ≤ (i : ℕ)).card : ℝ) +
      (Finset.univ.filter fun i : Fin d => (i : ℕ) < j).card = d := by exact_mod_cast hcard
  apply le_of_eq
  linear_combination (δ * M) * hcardImpl

end Weights

private theorem univIdentity_48 {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : ι → M) (g : ι → ℕ) :
    ∏ i, (∏ j ∈ Finset.univ.erase i, f j) ^ g i = ∏ j, f j ^ ∑ i ∈ Finset.univ.erase j, g i := by
  simp_rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_comm' fun i j => by simp [ne_comm]

theorem grpOverMemSubmoduleDep_16 (s l m κ d r : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) (p : ℕ) [Fact p.Prime]
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ) (hh : h.IsHomogeneous δ) (hδ : δ ≤ κ)
    (τ : Arithmetic.modularFormCard.LtImpl r → ℝ) (hτ : ∀ x, 0 ≤ τ x) (j : ℕ) (hj1 : 1 ≤ j) (hjd : j ≤ d) :
    grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ j) ∈
            submoduleDep p (arithmeticInProof_87 d r m) _ 1 (Arithmetic.modularFormCard.powEqMul d r s l m κ : ℝ) ∧
      grpOver p (arithmeticInProof_87 d r m) _ (mvPolynomialInProof_43 (PrimeFieldClosure p) d r h κ δ j) ∈
        submoduleDep p (arithmeticInProof_87 d r m) _ (fun x => τ x.1) (Arithmetic.modularFormCard.gam d r s l m κ τ j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hUnivEqMul (c : ℝ) (i : Fin d) : ∑ _i' ∈ Finset.univ.erase i, c = ((d : ℝ) - 1) * c := by
    simp [Finset.card_erase_of_mem, Nat.cast_sub hd]
  constructor
  · refine qMemDep (grpOverMemSubmoduleDep_29 (M := 1) (E := d) 1 hh κ (j + 1) hjd
      (fun _ => le_rfl) (fun _ => le_rfl) fun i => by simp [hUnivEqMul]) ?_
    have h1 := rangeLeArithmetic hd κ (j + 1)
    have h2 := arithmeticBound_17 hd κ (show j + 1 + 1 ≤ d + 1 by omega)
    have h3 := addLeArithmetic hd κ d
    have h4 : 2 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ := by
      have : 2 ≤ 100 * d * r ^ 4 := by nlinarith [Nat.one_le_pow 4 r (by omega)]
      calc 2 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) ≤ 100 * d * r ^ 4 * Arithmetic.modularFormCard.subgroupEquiv d κ (d + 1) :=
          Nat.mul_le_mul_right _ this
        _ ≤ Arithmetic.modularFormCard.powEqMul d r s l m κ := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    have : d * δ + d * ∑ k ∈ Finset.range (j + 1), Arithmetic.modularFormCard.subgroupEquiv d κ (k + 1) ≤ Arithmetic.modularFormCard.powEqMul d r s l
        m κ := by
      nlinarith [Nat.mul_le_mul_left d hδ]
    rw [mul_one]
    exact_mod_cast this
  · have hM : 0 ≤ max (τ Arithmetic.modularFormCard.LtImpl.a) (max (τ Arithmetic.modularFormCard.LtImpl.b) (τ Arithmetic.modularFormCard.LtImpl.c)) := (hτ
      _).trans (le_max_left _ _)
    refine qMemDep (grpOverMemSubmoduleDep_29 (M := max (τ Arithmetic.modularFormCard.LtImpl.a) (max (τ
        Arithmetic.modularFormCard.LtImpl.b) (τ Arithmetic.modularFormCard.LtImpl.c)))
      (E := (d - 1) * τ Arithmetic.modularFormCard.LtImpl.c + τ Arithmetic.modularFormCard.LtImpl.m) (fun x => τ x.1) hh
      κ (j + 1) hjd (fun _ => le_max_left _ _)
      (fun _ => (le_max_right _ _).trans (le_max_right _ _))
      fun i => by simp [hUnivEqMul]; linarith) ?_
    rw [Arithmetic.modularFormCard.gam]
    gcongr

theorem mvPolynomialEqArithmetic_2 (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K) :
    mvPolynomialInProof_43 K d r h κ δ d =
      ∏ i, X (Arithmetic.modularFormCard.LtImpl.c, i) ^ univErase_7 d κ δ i * X (Arithmetic.modularFormCard.LtImpl.m, i) ^
          explicitBounds_68 d κ i := by
  have h0 : Finset.univ.filter (fun i : Fin d => d ≤ (i : ℕ)) = ∅ :=
    Finset.filter_false_of_mem fun i _ => not_le.2 i.isLt
  have h1 : Finset.univ.filter (fun i : Fin d => (i : ℕ) < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simp only [mvPolynomialInProof_43, h0, h1, Finset.prod_empty, one_mul, mvPolynomialInProof_82, univErase_7,
    explicitBounds_68, Finset.prod_mul_distrib, pow_add, univIdentity_48]
  ring

end ExplicitBounds.DepRelTheory
