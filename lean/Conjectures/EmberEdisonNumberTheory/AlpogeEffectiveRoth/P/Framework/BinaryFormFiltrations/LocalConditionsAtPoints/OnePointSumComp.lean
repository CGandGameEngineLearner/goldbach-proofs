module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SubmoduleIdentity

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace SubVecMulTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms SubmoduleSystem.Sub FiniteMassSubmoduleSystem
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

abbrev subInProof_112 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R q : ℕ) : M.Sub (MatrixCoeffCarrier q) :=
  submoduleIdentity q (submoduleInProof_28.maximalIdealMembership g fun j => z.step (R - j))

theorem rangeIdentity_145 {e : ℕ} {A : M.Sub (Fin e)} {a : ℕ → ℝ} (h : rank A = ∑ j ∈ Finset.range e, a j) :
    subInProof_50 A = ∑ j ∈ Finset.range e, (M.mass - a j) := by
  simp [subInProof_50, h, rank_top_eq_card_mul_mass]

theorem mulIdentity_666 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {q : ℕ}
    (hq : 2 * R ≤ q) : subInProof_50 (subInProof_112 g z R q) = q * onePoint_11 z R - onePoint_10 z R := by
  rw [submoduleIdentityEqRange, ← rangeEqMul hz hq]
  refine Finset.sum_congr rfl fun d _ => rangeIdentity_145 ?_
  rw [submoduleInProof_28.maximalIdealMembership, ComapEqTruncTheory.subInfBotEq (ComapEqTruncTheory.comapSubmoduleEqBot_2 (matrixNeZero_2 hg _)), sumIdentity_7,
    Finset.sum_range fun j => rank (z.step (R - j))]

variable [Infinite K]

theorem sumIdentity_236 {k : ℕ} (D : Data M k) {s : K × K} (hs : s ≠ 0) {q : ℕ} (hq : 2 * D.sumR ≤ q) :
    ∑ v, subInProof_50 (subInProof_112 (D.g v) (D.z v) (D.R v) q) - subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      onePoint_10 (D.saturatedFiltration.fiber s) D.sumR - ∑ v, onePoint_10 (D.z v) (D.R v) := by
  have hR : ∀ v, 2 * D.R v ≤ q := fun v =>
    (Nat.mul_le_mul_left 2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))).trans hq
  have h₁ : subInProof_50 (⨅ v, subInProof_112 (D.g v) (D.z v) (D.R v) q) =
      q * onePoint_11 (D.saturatedFiltration.fiber s) D.sumR - onePoint_10 (D.saturatedFiltration.fiber s) D.sumR := by
    rw [submoduleIdentityIdentity, submoduleIdentityEqRange, ← rangeEqMul (D.onePointInfty hs) hq]
    exact Finset.sum_congr rfl fun d _ => rangeIdentity_145 (D.rangeIdentity_12 hs (d + 1))
  have h₂ : onePoint_11 (D.saturatedFiltration.fiber s) D.sumR = ∑ v, onePoint_11 (D.z v) (D.R v) := by
    simp only [onePoint_11, D.sumIdentity_3 hs, Data.sumR, Nat.cast_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  rw [h₁, h₂, Finset.sum_congr rfl fun v _ => mulIdentity_666 (D.det v) (D.int v) (hR v), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

variable {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

omit [Infinite K] in
theorem cardEqAdd_11 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_congr (Equiv.refl (Option (ZMod p)))).trans (by simp)

theorem matrixEqOnePoint {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) {q : ℕ}
    (hq : 2 * ((p + 1) * R) ≤ q) :
    ∑ t, subInProof_50 (subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (y t) R q) - subInProof_50 (⨅ t, subInProof_112 (toZeroMatrix (onePointEmbedding p t)) (y t) R q) =
      onePoint_10 (onePointData (onePoint_7 p K) (onePoint_6 p y) R OnePoint.infty) ((p + 1) * R) - ∑ t, onePoint_10 (y t) R := by
  let e : OnePoint (ZMod p) ≃ Fin (onePoint_7 p K).card :=
    (Equiv.ofBijective (fun t => (⟨onePointEmbedding p t, Finset.mem_map_of_mem _ (Finset.mem_univ t)⟩ : onePoint_7 p K))
      ⟨fun _ _ h => (onePointEmbedding p).injective (congrArg Subtype.val h), fun v => by
        obtain ⟨t, -, ht⟩ := Finset.mem_map.1 v.2
        exact ⟨t, Subtype.ext ht⟩⟩).trans (onePoint_7 p K).equivFin
  let D := dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R
  have he : ∀ t, ((onePoint_7 p K).equivFin.symm (e t)).1 = onePointEmbedding p t := fun t =>
    congrArg Subtype.val ((onePoint_7 p K).equivFin.symm_apply_apply _)
  have hg : ∀ t, D.g (e t) = toZeroMatrix (onePointEmbedding p t) := fun t => congrArg toZeroMatrix (he t)
  have hz : ∀ t, D.z (e t) = y t := fun t => by
    simp only [D, dataOfPoints, onePoint_6, he, Function.leftInverse_invFun (onePointEmbedding p).injective t, (hy t).zIdentity]
  have hR : D.sumR = (p + 1) * R := by
    rw [Data.sumR, ← e.sum_comp, ← cardEqAdd_11]
    simp [D, dataOfPoints]
  have h := sumIdentity_236 D (valueNeZero_4 OnePoint.infty) (hR ▸ hq)
  rw [← e.sum_comp, ← e.sum_comp, ← e.iInf_comp, hR] at h
  simp only [hg, hz, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  exact h

end SubVecMulTheory
end ArithmeticProofFramework.ResidueGeometry
