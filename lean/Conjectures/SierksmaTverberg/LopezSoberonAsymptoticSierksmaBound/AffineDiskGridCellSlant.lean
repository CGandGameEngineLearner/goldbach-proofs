import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskPartitions
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantStarApproximation
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ProductCountingStatements
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.SingleSupportedPrime
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.StaircaseCount

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### CountSpecialization -/
section PortCountSpecialization
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- `ZMod p` and `Fin p` give the exact same unordered partitions. -/
theorem zmod_geometric_partitions_fin (p N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→ D) :
    successfulColoringPartitions (0:Fin (N+1)) (0:ZMod p)
      (SuccessfulColoring (Fin (N+1)) (ZMod p) f) =
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin p)
      (SuccessfulColoring (Fin (N+1)) (Fin p) f) :=
  geometric_partitions_fin f 0 0 p (ZMod.card p)

theorem zmod_partition_count_eq (p N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→ D) :
    (successfulColoringPartitions (0:Fin (N+1)) (0:ZMod p)
      (SuccessfulColoring (Fin (N+1)) (ZMod p) f)).card = tverbergPartitionCount N p f := by
  rw [zmod_geometric_partitions_fin]
  rfl

/-- The product color group and the conventional `Fin (p^m)` have the exact
same successful partition set on the unchanged original vertex labels. -/
theorem primePower_geometric_partitions_fin (p m N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→ D) :
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin m→ ZMod p)
      (SuccessfulColoring (Fin (N+1)) (Fin m→ ZMod p) f) =
    successfulColoringPartitions (0:Fin (N+1)) (0:Fin (p^m))
      (SuccessfulColoring (Fin (N+1)) (Fin (p^m)) f) :=
  geometric_partitions_fin f 0 0 (p^m) (by simp)

theorem primePower_partition_count_eq (p m N : ℕ) [NeZero p] {D : Type*}
    (f : RealSimplex (Fin (N+1))→ D) :
    (successfulColoringPartitions (0:Fin (N+1)) (0:Fin m→ ZMod p)
      (SuccessfulColoring (Fin (N+1)) (Fin m→ ZMod p) f)).card =
        tverbergPartitionCount N (p^m) f := by
  rw [primePower_geometric_partitions_fin]
  rfl

/-- Transport only the displayed dimension equality of a simplex map. -/
def simplexDimensionCast {n N : ℕ} {D : Type*} (h : n=N)
    (f : RealSimplex (Fin (N+1))→ D) : RealSimplex (Fin (n+1))→ D :=
  fun x=>f (cast (congrArg (fun b=>↥(RealSimplex (Fin (b+1)))) h) x)

/-- An equality of displayed dimensions changes neither the map nor the
original-label partition count after its canonical dependent transport. -/
theorem tverbergPartitionCount_dimensionCast {n N : ℕ} (r : ℕ) [NeZero r]
    {D : Type*} (h : n=N) (f : RealSimplex (Fin (N+1))→ D) :
    tverbergPartitionCount n r (simplexDimensionCast h f) = tverbergPartitionCount N r f := by
  subst N
  rfl

/-- The odd-prime product bound at exactly the manuscript degrees and
original dimension, with the genuine supported-cochain bridge still explicit. -/
theorem odd_primePower_count_specialized (p m d : ℕ) [Fact p.Prime] (hp : 2< p)
    {D : Type*} (f : RealSimplex (Fin ((p^m-1)*(d+1)+1))→ D)
    (A : OrderedJoinCochain (ZMod p) (Fin m→ ZMod p)
      (∑ i,2*manuscriptHalfDegrees p m d i) (∑ i,2*manuscriptHalfDegrees p m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,2*manuscriptHalfDegrees p m d i)+1)) (Fin m→ ZMod p)
        (simplexDimensionCast (sum_twice_manuscriptHalfDegrees p m d hp) f) c)
    (η : (Fin (∑ i,2*manuscriptHalfDegrees p m d i)→(Fin m→ ZMod p))→ ZMod p)
    (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod p) (ZMod p) (Fin m)
        (fun j=>2*manuscriptHalfDegrees p m d j)
        (productDeficientDegree (Fin m) (fun j=>2*manuscriptHalfDegrees p m d j) i),
      shiftedStaircaseProductCochain p (manuscriptHalfDegrees p m d) A t =
        η t • productCarryCochain p (manuscriptHalfDegrees p m d) +
          productTopCoboundary (ZMod p) (ZMod p) m (fun i=>2*manuscriptHalfDegrees p m d i)
            (fun i=>Nat.mul_pos (Nat.succ_pos 1) (manuscriptHalfDegrees_pos p m d hp i)) v) :
    (p^m)^((p^m-1)*(d+1)) ≤
      4^((p^m-1)*(d+1)) * Nat.factorial (p^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees p m d) *
          tverbergPartitionCount ((p^m-1)*(d+1)) (p^m) f := by
  have h := staircase_partition_count_of_product_cohomology p m (manuscriptHalfDegrees p m d)
    hp (manuscriptHalfDegrees_pos p m d hp)
    (simplexDimensionCast (sum_twice_manuscriptHalfDegrees p m d hp) f) A hsupport η hη hcohomology
  rw [primePower_partition_count_eq,tverbergPartitionCount_dimensionCast] at h
  rw [twice_manuscriptHalfDegrees p m d hp,sum_manuscriptDegrees p m d (by omega)] at h
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- The binary specialization uses every actual degree `(d+1)2^i` and yields
the stronger denominator `2^N`, hence also the common `4^N` scale. -/
theorem binary_primePower_count_specialized (m d : ℕ) {D : Type*}
    (f : RealSimplex (Fin ((2^m-1)*(d+1)+1))→ D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ ZMod 2)
      (∑ i,manuscriptDegrees 2 m d i) (∑ i,manuscriptDegrees 2 m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,manuscriptDegrees 2 m d i)+1)) (Fin m→ ZMod 2)
        (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) c)
    (η : (Fin (∑ i,manuscriptDegrees 2 m d i)→(Fin m→ ZMod 2))→ ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        (manuscriptDegrees 2 m d) (productDeficientDegree (Fin m) (manuscriptDegrees 2 m d) i),
      shiftedBinaryProductCochain (manuscriptDegrees 2 m d) A t =
        η t • productSignCochain (manuscriptDegrees 2 m d) +
          productTopCoboundary (ZMod 2) (ZMod 2) m (manuscriptDegrees 2 m d)
            (manuscriptDegrees_pos 2 m d (by decide)) v) :
    (2^m)^((2^m-1)*(d+1)) ≤
      2^((2^m-1)*(d+1)) * Nat.factorial (2^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 m d) *
          tverbergPartitionCount ((2^m-1)*(d+1)) (2^m) f := by
  have h := binary_staircase_partition_count_of_product_cohomology m (manuscriptDegrees 2 m d)
    (manuscriptDegrees_pos 2 m d (by decide))
    (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) A hsupport η hη hcohomology
  rw [primePower_partition_count_eq,tverbergPartitionCount_dimensionCast,
    sum_manuscriptDegrees 2 m d (by decide)] at h
  simpa only [mul_assoc,mul_comm,mul_left_comm] using h

/-- The binary bound in exactly the common scale of the prime-power target. -/
theorem binary_primePower_count_specialized_uniform (m d : ℕ) {D : Type*}
    (f : RealSimplex (Fin ((2^m-1)*(d+1)+1))→ D)
    (A : OrderedJoinCochain (ZMod 2) (Fin m→ ZMod 2)
      (∑ i,manuscriptDegrees 2 m d i) (∑ i,manuscriptDegrees 2 m d i))
    (hsupport : ∀c,A (OrderedJoinFace.top c)≠0→
      SuccessfulColoring (Fin ((∑ i,manuscriptDegrees 2 m d i)+1)) (Fin m→ ZMod 2)
        (simplexDimensionCast (sum_manuscriptDegrees 2 m d (by decide)) f) c)
    (η : (Fin (∑ i,manuscriptDegrees 2 m d i)→(Fin m→ ZMod 2))→ ZMod 2) (hη : ∀t,η t≠0)
    (hcohomology : ∀t,∃v:∀i,ProductJoinCochain (ZMod 2) (ZMod 2) (Fin m)
        (manuscriptDegrees 2 m d) (productDeficientDegree (Fin m) (manuscriptDegrees 2 m d) i),
      shiftedBinaryProductCochain (manuscriptDegrees 2 m d) A t =
        η t • productSignCochain (manuscriptDegrees 2 m d) +
          productTopCoboundary (ZMod 2) (ZMod 2) m (manuscriptDegrees 2 m d)
            (manuscriptDegrees_pos 2 m d (by decide)) v) :
    (2^m)^((2^m-1)*(d+1)) ≤
      4^((2^m-1)*(d+1)) * Nat.factorial (2^m-1) *
        Nat.multinomial Finset.univ (manuscriptDegrees 2 m d) *
          tverbergPartitionCount ((2^m-1)*(d+1)) (2^m) f := by
  apply (binary_primePower_count_specialized m d f A hsupport η hη hcohomology).trans
  gcongr
  norm_num

end AsymptoticSierksma
end
end PortCountSpecialization

/-! ### PrimeSierksmaExact -/
section PortPrimeSierksmaExact
/-! The continuous odd-prime theorem on the original labeled simplex,
with unordered partitions represented using the conventional color type. -/


noncomputable section
namespace AsymptoticSierksma

/-- Equality transport of the displayed simplex dimension preserves continuity. -/
theorem continuous_simplexDimensionCast {n N : ℕ} {D : Type*} [TopologicalSpace D]
    (h : n=N) (f : RealSimplex (Fin (N+1))→ D) (hf : Continuous f) :
    Continuous (simplexDimensionCast h f) := by
  subst N
  exact hf

/-- The end-to-end asymptotic Sierksma lower bound for every odd prime,
counting actual unordered partitions of all original simplex vertices.
The sole map hypothesis is continuity. -/
theorem continuous_prime_sierksma (p d : ℕ) [Fact p.Prime] (hp : 2< p)
    (f : RealSimplex (Fin ((p-1)*(d+1)+1)) → Fin d → ℝ) (hf : Continuous f) :
    p^((p-1)*(d+1)) ≤
      4^((p-1)*(d+1)) * Nat.factorial (p-1) *
        tverbergPartitionCount ((p-1)*(d+1)) p f := by
  have heven := prime_top_dimension_even p d hp
  have hpos : 0<(p-1)*(d+1) := Nat.mul_pos (by omega) (Nat.succ_pos d)
  obtain ⟨k,hk⟩ : ∃k,2*(k+1)=(p-1)*(d+1) := by
    refine ⟨((p-1)*(d+1))/2-1,?_⟩
    omega
  have hdim : 2*(k+1)=Fintype.card (Option (Fin d))*(p-1) := by
    simpa only [Fintype.card_option,Fintype.card_fin,Nat.mul_comm] using hk
  have h := continuous_prime_count_even p k hp hdim
    (simplexDimensionCast hk f) (continuous_simplexDimensionCast hk f hf)
  rw [zmod_partition_count_eq,tverbergPartitionCount_dimensionCast,hk] at h
  simpa only [mul_assoc] using h

/-- The previously displayed prime target proposition is now certified. -/
theorem primeSierksmaTarget_proved : PrimeSierksmaTarget := by
  intro p d inst hp
  dsimp only
  intro f hf
  exact continuous_prime_sierksma p d hp f hf

end AsymptoticSierksma
end
end PortPrimeSierksmaExact

/-! ### AffineBoundedDimension -/
section PortAffineBoundedDimension
/-! The linear dimension obstruction used to remove oversized affine blocks. -/


noncomputable section
open Set
namespace AsymptoticSierksma

/-- A lower-dimensional linear image misses a dense set of translations. -/
theorem dense_compl_linearMap_range {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    [TopologicalSpace W] [ContinuousAdd W] [ContinuousSMul ℝ W]
    (L : V →ₗ[ℝ] W) (hdim : Module.finrank ℝ V < Module.finrank ℝ W) :
    Dense ((LinearMap.range L : Set W)ᶜ) := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  have htop := (LinearMap.range L).eq_top_of_nonempty_interior'
    (Set.nonempty_iff_ne_empty.mpr h)
  have hle : Module.finrank ℝ W ≤ Module.finrank ℝ V := by
    rw [← finrank_top ℝ W, ← htop]
    exact L.finrank_range_le
  omega

/-- The complement of every affine translate of a lower-dimensional image is dense. -/
theorem dense_compl_affineLinearMap_range {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    (L : V →ₗ[ℝ] W) (b : W)
    (hdim : Module.finrank ℝ V < Module.finrank ℝ W) :
    Dense {y : W | y + b ∉ LinearMap.range L} := by
  exact (dense_compl_linearMap_range L hdim).preimage (isOpenMap_add_right b)

end AsymptoticSierksma
end
end PortAffineBoundedDimension

/-! ### AffineBoundedCardinality -/
section PortAffineBoundedCardinality
namespace AsymptoticSierksma

/-- Delete one entire color and one anchor from each of the remaining colors. -/
theorem card_nonanchor_complement {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I]
    [DecidableEq C] (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) (b : C) :
    Fintype.card {i // w i ≠ b ∧ i ≠ a (w i)} + Fintype.card {c : C // c ≠ b} +
      Fintype.card {i // w i = b} = Fintype.card I := by
  let J := {i // w i ≠ b ∧ i ≠ a (w i)}
  let D := {c : C // c ≠ b}
  let B := {i // w i = b}
  let f : (J ⊕ D) ⊕ B → I := Sum.elim (Sum.elim Subtype.val (fun c => a c.val)) Subtype.val
  have hf : Function.Bijective f := by
    constructor
    · intro u v h
      rcases u with (u|u)|u <;> rcases v with (v|v)|v <;> dsimp [f] at h
      all_goals have := u.property
      all_goals have := v.property
      all_goals first | congr 1 <;> congr 1 <;> exact Subtype.ext h | grind
    · intro i
      by_cases h : w i = b
      · exact ⟨.inr ⟨i,h⟩,rfl⟩
      by_cases h' : i = a (w i)
      · exact ⟨.inl (.inr ⟨w i,h⟩),h'.symm⟩
      exact ⟨.inl (.inl ⟨i,h,h'⟩),rfl⟩
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.ofBijective f hf)
end AsymptoticSierksma
end PortAffineBoundedCardinality

/-! ### AffineBoundedTranslation -/
section PortAffineBoundedTranslation
/-! Independent block translations and their lower-dimensional obstruction. -/


noncomputable section
namespace AsymptoticSierksma
open Finset

section Basic
variable {I C E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]

theorem affineSimplexMap_blockShift (x : I → E) (w : I → C) (t : C → E)
    (u : RealSimplex I) (c : C) (hu : ∀ i, w i ≠ c → u.val i = 0) :
    affineSimplexMap (fun i => x i + t (w i)) u = affineSimplexMap x u + t c := by
  classical
  dsimp [affineSimplexMap]
  simp only [smul_add, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ i, u.val i • t (w i) = ∑ i, u.val i • t c := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : w i = c
      · rw [h]
      · simp [hu i h]
    _ = t c := by rw [← Finset.sum_smul, u.property.2, one_smul]

theorem affineSimplexMap_sub_anchor (x : I → E) (u : RealSimplex I) (a : I) :
    affineSimplexMap x u - x a = ∑ i, u.val i • (x i - x a) := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, u.property.2,
    one_smul, affineSimplexMap]

end Basic

section Translation
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- All remaining nonanchor labels after one entire color class is removed. -/
abbrev BlockFreeLabels (w : I → C) (a : C → I) (b : C) :=
  {i // w i ≠ b ∧ i ≠ a (w i)}

/-- Translations of all colors except the removed one, extended by zero there. -/
def extendBlockTranslation {E : Type*} [Zero E] (b : C) (t : {c : C // c ≠ b} → E)
    (c : C) : E := if h : c ≠ b then t ⟨c,h⟩ else 0

@[simp]
theorem extendBlockTranslation_apply {E : Type*} [Zero E] (b : C)
    (t : {c : C // c ≠ b} → E) (c : {c : C // c ≠ b}) :
    extendBlockTranslation b t c.val = t c := by
  simp [extendBlockTranslation, c.property]

/-- Common-point coordinates minus the independent within-block directions. -/
def blockTranslationLinear (d : ℕ) (x : I → Fin d → ℝ) (w : I → C)
    (a : C → I) (b : C) :
    ((Fin d → ℝ) × (BlockFreeLabels w a b → ℝ)) →ₗ[ℝ]
      ({c : C // c ≠ b} → Fin d → ℝ) where
  toFun z c := z.1 - ∑ j, z.2 j •
    (if w j.val = c.val then x j.val - x (a c.val) else 0)
  map_add' u v := by
    funext c
    change u.1 + v.1 - (∑ j, (u.2 j + v.2 j) • _) =
      (u.1 - ∑ j, u.2 j • _) + (v.1 - ∑ j, v.2 j • _)
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    funext c
    change r • u.1 - (∑ j, (r * u.2 j) • _) = r • (u.1 - ∑ j, u.2 j • _)
    simp only [smul_sub, Finset.smul_sum, mul_smul]

/-- The coefficient data of actual simplex witnesses supply a preimage under
the obstruction map; no affine general-position hypothesis is assumed. -/
theorem blockTranslationLinear_of_success (d : ℕ) (x : I → Fin d → ℝ)
    (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) (b : C)
    (t : {c : C // c ≠ b} → Fin d → ℝ) [Nonempty C]
    (hs : SuccessfulColoring I C
      (affineSimplexMap (fun i => x i + extendBlockTranslation b t (w i))) w) :
    (fun c : {c : C // c ≠ b} => t c + x (a c.val)) ∈
      LinearMap.range (blockTranslationLinear d x w a b) := by
  classical
  obtain ⟨u,hu,he⟩ := hs
  let c₀ : C := Classical.choice inferInstance
  let y := affineSimplexMap (fun i => x i + extendBlockTranslation b t (w i)) (u c₀)
  let β : BlockFreeLabels w a b → ℝ := fun j => (u (w j.val)).val j.val
  refine ⟨(y,β),?_⟩
  ext c k
  have hcenter : (∑ j : BlockFreeLabels w a b, β j •
      (if w j.val = c.val then x j.val - x (a c.val) else 0)) =
      affineSimplexMap x (u c.val) - x (a c.val) := by
    rw [affineSimplexMap_sub_anchor]
    calc
      _ = ∑ j : BlockFreeLabels w a b, (u c.val).val j.val •
          (x j.val - x (a c.val)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : w j.val = c.val
        · simp [β,hj]
        · simp [hj,hu c.val j.val hj]
      _ = ∑ i : I, (u c.val).val i • (x i - x (a c.val)) := by
        have hsum := Finset.sum_subtype (p := fun i => w i ≠ b ∧ i ≠ a (w i))
          (F := inferInstance) (Finset.univ.filter
          (fun i => w i ≠ b ∧ i ≠ a (w i))) (by simp)
          (fun i => (u c.val).val i • (x i - x (a c.val)))
        refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hi
        by_cases hwi : w i = c.val
        · have hb : w i ≠ b := hwi ▸ c.property
          have hai : i = a c.val := by simpa [hwi] using not_not.mp (hi hb)
          simp [hai]
        · simp [hu c.val i hwi]
  have hcommon : y = affineSimplexMap x (u c.val) + t c := by
    dsimp [y]
    rw [he c₀ c.val, affineSimplexMap_blockShift x w _ (u c.val) c.val (hu c.val),
      extendBlockTranslation_apply]
  change (y - ∑ j : BlockFreeLabels w a b, β j •
    (if w j.val = c.val then x j.val - x (a c.val) else 0)) k = _
  rw [hcenter,hcommon]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end Translation
end AsymptoticSierksma
end
end PortAffineBoundedTranslation

/-! ### AffineBoundedDensity -/
section PortAffineBoundedDensity
/-! Dense configurations with no oversized successful block. The proof moves
the remaining blocks by independent translations and uses only a strict linear
dimension inequality. Coincident original points cause no exceptional case. -/


noncomputable section
namespace AsymptoticSierksma
open Set

theorem dense_affine_failure_of_large_block {I C : Type*} [Fintype I] [Fintype C]
    [DecidableEq C]
    (d : ℕ) (w : I → C) (hw : Function.Surjective w) (b : C)
    (hcard : Fintype.card I = (Fintype.card C - 1)*(d+1)+1)
    (hbig : d+1 < Fintype.card {i // w i = b}) :
    Dense {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  letI : Nonempty C := ⟨b⟩
  choose a ha using hw
  have hD : Fintype.card {c : C // c ≠ b} = Fintype.card C - 1 := by
    simpa using Fintype.card_subtype_compl (fun c : C => c = b)
  have hJ := card_nonanchor_complement w a ha b
  rw [hD,hcard] at hJ
  have hdim : Module.finrank ℝ ((Fin d → ℝ) × (BlockFreeLabels w a b → ℝ)) <
      Module.finrank ℝ ({c : C // c ≠ b} → Fin d → ℝ) := by
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hD]
    change d + Fintype.card {i // w i ≠ b ∧ i ≠ a (w i)} < _
    nlinarith
  apply dense_iff_inter_open.mpr
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  let P : ({c : C // c ≠ b} → Fin d → ℝ) → (I → Fin d → ℝ) :=
    fun t i => x i + extendBlockTranslation b t (w i)
  have hP : Continuous P := by
    apply continuous_pi
    intro i
    change Continuous (fun t : {c : C // c ≠ b} → Fin d → ℝ =>
      x i + extendBlockTranslation b t (w i))
    by_cases hw : w i ≠ b
    · simp only [extendBlockTranslation, dif_pos hw]
      exact continuous_const.add (continuous_apply _)
    · simp only [extendBlockTranslation, dif_neg hw]
      exact continuous_const
  have hP0 : P 0 = x := by
    funext i
    simp only [P,extendBlockTranslation]
    split_ifs <;> simp
  have hopen : IsOpen (P ⁻¹' U) := hU.preimage hP
  have hne : (P ⁻¹' U).Nonempty := ⟨0,by simpa only [Set.mem_preimage,hP0] using hx⟩
  have hdense := dense_compl_affineLinearMap_range
    (blockTranslationLinear d x w a b) (fun c : {c : C // c ≠ b} => x (a c.val)) hdim
  obtain ⟨t,htU,ht⟩ := hdense.inter_open_nonempty _ hopen hne
  refine ⟨P t,htU,?_⟩
  intro hs
  exact ht (blockTranslationLinear_of_success d x w a ha b t hs)

theorem dense_affine_failure_of_unbounded (p d : ℕ) (hp : 1 < p)
    (w : Fin ((p-1)*(d+1)+1) → Fin p) (hw : ¬ ColoringBlocksBounded (d+1) w) :
    Dense {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      ¬ SuccessfulColoring _ (Fin p) (affineSimplexMap x) w} := by
  classical
  letI : NeZero p := ⟨by omega⟩
  by_cases hs : Function.Surjective w
  · simp only [ColoringBlocksBounded, not_forall, not_le] at hw
    obtain ⟨b,hb⟩ := hw
    apply dense_affine_failure_of_large_block d w hs b (by simp)
    rw [Fintype.card_subtype]
    convert hb using 1
    congr 1
    ext i
    simp
  · have heq : {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
        ¬ SuccessfulColoring _ (Fin p) (affineSimplexMap x) w} = Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact fun h => hs (SuccessfulColoring.surjective _ _ h)
    rw [heq]
    exact dense_univ

/-- At the critical number of labeled points there is a dense set of
configurations in which every successful partition has blocks of size at most
`d+1`. This precise property is sufficient for the bounded-block count. -/
theorem dense_affine_no_oversized_success (p d : ℕ) (hp : 1 < p) :
    Dense {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      ∀ w : Fin ((p-1)*(d+1)+1) → Fin p,
        SuccessfulColoring _ (Fin p) (affineSimplexMap x) w →
          ColoringBlocksBounded (d+1) w} := by
  classical
  let U (w : Fin ((p-1)*(d+1)+1) → Fin p) :=
    {x : Fin ((p-1)*(d+1)+1) → Fin d → ℝ |
      SuccessfulColoring _ (Fin p) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w}
  have ho (w) : IsOpen (U w) := by
    by_cases hb : ColoringBlocksBounded (d+1) w
    · simp [U,hb]
    · simp only [U,hb,imp_false]
      exact (isClosed_affine_successfulColoring (E:=Fin d→ℝ) w).isOpen_compl
  have hd (w) : Dense (U w) := by
    by_cases hb : ColoringBlocksBounded (d+1) w
    · simpa [U,hb] using (dense_univ : Dense (Set.univ : Set (Fin ((p-1)*(d+1)+1)→ Fin d→ℝ)))
    · simpa [U,hb] using dense_affine_failure_of_unbounded p d hp w hb
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨w,rfl⟩; exact ho w) (by rintro _ ⟨w,rfl⟩; exact hd w)
  simpa only [Set.sInter_range, U, Set.iInter_setOf] using h

end AsymptoticSierksma
end
end PortAffineBoundedDensity

/-! ### AffineBoundedSubcritical -/
section PortAffineBoundedSubcritical
/-! Subcritical collections of labeled points generically have no common
convex-hull partition. This is the proper-skeleton analogue of the bounded-block
translation argument. -/


noncomputable section
namespace AsymptoticSierksma
open Set

section
variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

abbrev AllBlockFreeLabels (w : I → C) (a : C → I) := {i // i ≠ a (w i)}

def allBlockTranslationLinear (d : ℕ) (x : I → Fin d → ℝ) (w : I → C)
    (a : C → I) : ((Fin d → ℝ) × (AllBlockFreeLabels w a → ℝ)) →ₗ[ℝ]
      (C → Fin d → ℝ) where
  toFun z c := z.1 - ∑ j, z.2 j • (if w j.val = c then x j.val - x (a c) else 0)
  map_add' u v := by
    funext c
    change u.1 + v.1 - (∑ j, (u.2 j + v.2 j) • _) =
      (u.1 - ∑ j, u.2 j • _) + (v.1 - ∑ j, v.2 j • _)
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    funext c
    change r • u.1 - (∑ j, (r * u.2 j) • _) = r • (u.1 - ∑ j, u.2 j • _)
    simp only [smul_sub, Finset.smul_sum, mul_smul]

theorem allBlockTranslationLinear_of_success (d : ℕ) (x : I → Fin d → ℝ)
    (w : I → C) (a : C → I) (t : C → Fin d → ℝ) [Nonempty C]
    (hs : SuccessfulColoring I C (affineSimplexMap (fun i => x i + t (w i))) w) :
    (fun c => t c + x (a c)) ∈ LinearMap.range (allBlockTranslationLinear d x w a) := by
  classical
  obtain ⟨u,hu,he⟩ := hs
  let c₀ : C := Classical.choice inferInstance
  let y := affineSimplexMap (fun i => x i + t (w i)) (u c₀)
  let β : AllBlockFreeLabels w a → ℝ := fun j => (u (w j.val)).val j.val
  refine ⟨(y,β),?_⟩
  ext c k
  have hcenter : (∑ j : AllBlockFreeLabels w a, β j •
      (if w j.val = c then x j.val - x (a c) else 0)) =
      affineSimplexMap x (u c) - x (a c) := by
    rw [affineSimplexMap_sub_anchor]
    calc
      _ = ∑ j : AllBlockFreeLabels w a, (u c).val j.val • (x j.val - x (a c)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : w j.val = c
        · simp [β,hj]
        · simp [hj,hu c j.val hj]
      _ = ∑ i : I, (u c).val i • (x i - x (a c)) := by
        have hsum := Finset.sum_subtype (p := fun i => i ≠ a (w i))
          (F := inferInstance) (Finset.univ.filter (fun i => i ≠ a (w i))) (by simp)
          (fun i => (u c).val i • (x i - x (a c)))
        refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
        intro i _ hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
        by_cases hwi : w i = c
        · have hai : i = a c := by simpa [hwi] using hi
          simp [hai]
        · simp [hu c i hwi]
  have hcommon : y = affineSimplexMap x (u c) + t c := by
    dsimp [y]
    rw [he c₀ c, affineSimplexMap_blockShift x w t (u c) c (hu c)]
  change (y - ∑ j : AllBlockFreeLabels w a, β j •
    (if w j.val = c then x j.val - x (a c) else 0)) k = _
  rw [hcenter,hcommon]
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem card_allBlockFreeLabels (w : I → C) (a : C → I) (ha : ∀ c, w (a c) = c) :
    Fintype.card (AllBlockFreeLabels w a) + Fintype.card C = Fintype.card I := by
  let e : {i // i = a (w i)} ≃ C :=
    { toFun := fun i => w i.val
      invFun := fun c => ⟨a c,by rw [ha c]⟩
      left_inv := fun i => Subtype.ext i.property.symm
      right_inv := ha }
  have hA := Fintype.card_congr e
  have hJ := Fintype.card_subtype_compl (fun i => i = a (w i))
  have hle : Fintype.card C ≤ Fintype.card I :=
    Fintype.card_le_of_injective a (Function.LeftInverse.injective ha)
  dsimp [AllBlockFreeLabels]
  rw [hJ,hA]
  omega

end

theorem dense_affine_subcritical_failure {I C : Type*} [Fintype I] [Fintype C]
    [Nonempty C] (d : ℕ) (hcard : Fintype.card I ≤ (Fintype.card C - 1)*(d+1))
    (w : I → C) :
    Dense {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  by_cases hw : Function.Surjective w
  · choose a ha using hw
    have hcpos := Fintype.card_pos (α := C)
    have hJ := card_allBlockFreeLabels w a ha
    have hdim : Module.finrank ℝ ((Fin d → ℝ) × (AllBlockFreeLabels w a → ℝ)) <
        Module.finrank ℝ (C → Fin d → ℝ) := by
      simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hc : Fintype.card C - 1 + 1 = Fintype.card C := by omega
      nlinarith
    apply dense_iff_inter_open.mpr
    intro U hU hUne
    obtain ⟨x,hx⟩ := hUne
    let P : (C → Fin d → ℝ) → (I → Fin d → ℝ) := fun t i => x i + t (w i)
    have hP : Continuous P := continuous_pi (fun i => continuous_const.add (continuous_apply _))
    have hP0 : P 0 = x := by ext i k; simp [P]
    have hopen : IsOpen (P ⁻¹' U) := hU.preimage hP
    have hne : (P ⁻¹' U).Nonempty := ⟨0,by simpa only [Set.mem_preimage,hP0] using hx⟩
    have hdense := dense_compl_affineLinearMap_range
      (allBlockTranslationLinear d x w a) (fun c => x (a c)) hdim
    obtain ⟨t,htU,ht⟩ := hdense.inter_open_nonempty _ hopen hne
    exact ⟨P t,htU,fun hs => ht (allBlockTranslationLinear_of_success d x w a t hs)⟩
  · have heq : {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w} =
        Set.univ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      rintro ⟨u,hu,_⟩
      apply hw
      intro c
      by_contra hn
      have hz : ∀ i, (u c).val i = 0 := fun i => hu c i (fun hi => hn ⟨i,hi⟩)
      have hh := (u c).property.2
      exact zero_ne_one (by simpa only [hz, Finset.sum_const_zero] using hh)
    rw [heq]
    exact dense_univ

end AsymptoticSierksma
end
end PortAffineBoundedSubcritical

/-! ### AffineBoundedSkeleton -/
section PortAffineBoundedSkeleton
/-! Density of actual affine configurations whose deleted-join test map is
nonzero on the entire proper skeleton. The result holds for every number of
colors, independently of primality. -/


noncomputable section
namespace AsymptoticSierksma
open Set

theorem dense_affine_subcritical_no_success {I C : Type*} [Fintype I] [Fintype C]
    [Nonempty C] (d : ℕ) (hcard : Fintype.card I ≤ (Fintype.card C - 1)*(d+1)) :
    Dense {x : I → Fin d → ℝ | ∀ w : I → C,
      ¬ SuccessfulColoring I C (affineSimplexMap x) w} := by
  classical
  let U (w : I → C) := {x : I → Fin d → ℝ | ¬ SuccessfulColoring I C (affineSimplexMap x) w}
  have ho (w) : IsOpen (U w) := (isClosed_affine_successfulColoring w).isOpen_compl
  have hd (w) : Dense (U w) := dense_affine_subcritical_failure d hcard w
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨w,rfl⟩; exact ho w) (by rintro _ ⟨w,rfl⟩; exact hd w)
  simpa only [Set.sInter_range,U,Set.iInter_ofPred] using h

/-- Removing a zero barycentric coordinate gives an actual simplex point. -/
def simplexOmitIndex {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I)
    (u : RealSimplex I) (hu : u.val i₀ = 0) : RealSimplex {i : I // i ≠ i₀} :=
  ⟨fun i => u.val i.val, fun i => u.property.1 i.val, by
    have hsum := Finset.sum_subtype (p := fun i : I => i ≠ i₀) (F:=inferInstance)
      (Finset.univ.filter (fun i => i ≠ i₀)) (by simp) u.val
    rw [← hsum]
    calc
      _ = ∑ i : I, u.val i := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i _ hi
        have h : i = i₀ := by simpa using hi
        simpa [h] using hu
      _ = 1 := u.property.2⟩

theorem affineSimplexMap_simplexOmitIndex {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid E] [Module ℝ E] (x : I → E) (i₀ : I) (u : RealSimplex I)
    (hu : u.val i₀ = 0) :
    affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val) (simplexOmitIndex i₀ u hu) =
      affineSimplexMap x u := by
  classical
  change (∑ i : {i : I // i ≠ i₀}, u.val i.val • x i.val) = ∑ i, u.val i • x i
  have hsum := Finset.sum_subtype (p := fun i : I => i ≠ i₀) (F:=inferInstance)
    (Finset.univ.filter (fun i => i ≠ i₀)) (by simp) (fun i => u.val i • x i)
  refine hsum.symm.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_)
  intro i _ hi
  have h : i = i₀ := by simpa using hi
  simp [h,hu]

theorem exists_coloringFacet {I C : Type*} [Fintype I] [Fintype C] [Nonempty C]
    (z : DeletedJoin I C) : ∃ w : I → C, InColoringFacet I C w z := by
  classical
  let w : I → C := fun i => if h : ∃ c, z.val.val (i,c) ≠ 0 then
    Classical.choose h else Classical.choice inferInstance
  refine ⟨w,?_⟩
  intro i c hi
  by_contra hz
  have he : ∃ c, z.val.val (i,c) ≠ 0 := ⟨c,hz⟩
  have hw : z.val.val (i,w i) ≠ 0 := by
    simpa only [w,dif_pos he] using Classical.choose_spec he
  exact (mul_ne_zero hw hz) (z.property i (w i) c hi)

theorem no_punctured_success_geometricTestMap_ne_zero {I C : Type*}
    [Fintype I] [Fintype C] [Nonempty I] [Nonempty C] [DecidableEq I]
    (d : ℕ) (x : I → Fin d → ℝ)
    (hx : ∀ (i₀ : I) (w : {i : I // i ≠ i₀} → C),
      ¬ SuccessfulColoring _ C
        (affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val)) w)
    (z : DeletedJoin I C) (hz : ∃ i, ∀ c, z.val.val (i,c) = 0) :
    geometricTestMap I C (Fin d) (affineSimplexMap x) z ≠ 0 := by
  intro hzero
  obtain ⟨i₀,hi₀⟩ := hz
  obtain ⟨w,hw⟩ := exists_coloringFacet z
  obtain ⟨hm,hf⟩ := (geometricTestMap_zero_iff I C (Fin d) (affineSimplexMap x) z).mp hzero
  have hmne (c) : colorMass I C z c ≠ 0 := by
    rw [hm c]
    exact one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α:=C))
  have hu (c) : (colorPoint I C z c).val i₀ = 0 := by
    have he := colorMass_mul_colorPoint I C z c i₀
    rw [hi₀ c] at he
    exact (mul_eq_zero.mp he).resolve_left (hmne c)
  apply hx i₀ (fun i => w i.val)
  refine ⟨fun c => simplexOmitIndex i₀ (colorPoint I C z c) (hu c),?_,?_⟩
  · intro c i hi
    change (colorPoint I C z c).val i.val = 0
    have he := colorMass_mul_colorPoint I C z c i.val
    rw [hw i.val c hi] at he
    exact (mul_eq_zero.mp he).resolve_left (hmne c)
  · intro c e
    rw [affineSimplexMap_simplexOmitIndex,affineSimplexMap_simplexOmitIndex]
    exact hf c e

/-- Generic configurations have no zero on any face missing an original label. -/
theorem dense_affine_properSkeleton_zeroFree (r d : ℕ) (hr : 1 < r) :
    Dense {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      ∀ z : DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃ i, ∀ c, z.val.val (i,c) = 0) →
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z ≠ 0} := by
  classical
  letI : NeZero r := ⟨by omega⟩
  let I := Fin ((r-1)*(d+1)+1)
  let U (i₀ : I) := {x : I → Fin d → ℝ | ∀ w : {i : I // i ≠ i₀} → Fin r,
    ¬ SuccessfulColoring _ (Fin r)
      (affineSimplexMap (fun i : {i : I // i ≠ i₀} => x i.val)) w}
  have ho (i₀ : I) : IsOpen (U i₀) := by
    have hc : Continuous (fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) :=
      continuous_pi (fun i => continuous_apply i.val)
    change IsOpen ((fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) ⁻¹'
      {y | ∀ w, ¬ SuccessfulColoring _ (Fin r) (affineSimplexMap y) w})
    apply IsOpen.preimage hc
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun w => (isClosed_affine_successfulColoring w).isOpen_compl)
  have hd (i₀ : I) : Dense (U i₀) := by
    have hcard : Fintype.card {i : I // i ≠ i₀} ≤ (Fintype.card (Fin r)-1)*(d+1) := by
      simp [I,Fintype.card_subtype_compl]
    have h := dense_affine_subcritical_no_success (C:=Fin r) d hcard
    have hopen : IsOpenMap
        (fun x : I → Fin d → ℝ => fun i : {i : I // i ≠ i₀} => x i.val) :=
      isOpenMap_snd.comp (Homeomorph.piSplitAt i₀ (fun _ : I => Fin d → ℝ)).isOpenMap
    exact h.preimage hopen
  have h := (Set.finite_range U).dense_sInter
    (by rintro _ ⟨i,rfl⟩; exact ho i) (by rintro _ ⟨i,rfl⟩; exact hd i)
  apply h.mono
  intro x hx z hz
  apply no_punctured_success_geometricTestMap_ne_zero d x ?_ z hz
  intro i w
  exact (Set.mem_sInter.mp hx (U i) ⟨i,rfl⟩) w

/-- Excluding finitely many oversized successful colorings is an open condition. -/
theorem isOpen_affine_no_oversized_success (r d : ℕ) :
    IsOpen {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      ∀ w : Fin ((r-1)*(d+1)+1) → Fin r,
        SuccessfulColoring _ (Fin r) (affineSimplexMap x) w →
          ColoringBlocksBounded (d+1) w} := by
  classical
  simp only [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro w
  by_cases hb : ColoringBlocksBounded (d+1) w
  · simp [hb]
  · simp only [hb,imp_false]
    exact (isClosed_affine_successfulColoring (E:=Fin d→ℝ) w).isOpen_compl

/-- Both affine genericity properties can be imposed simultaneously and
arbitrarily close to any prescribed configuration. -/
theorem dense_affine_bounded_and_properSkeleton (r d : ℕ) (hr : 1 < r) :
    Dense {x : Fin ((r-1)*(d+1)+1) → Fin d → ℝ |
      (∀ w : Fin ((r-1)*(d+1)+1) → Fin r,
        SuccessfulColoring _ (Fin r) (affineSimplexMap x) w → ColoringBlocksBounded (d+1) w) ∧
      ∀ z : DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃ i, ∀ c, z.val.val (i,c) = 0) →
          geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z ≠ 0} :=
  (dense_affine_no_oversized_success r d hr).inter_of_isOpen_left
    (dense_affine_properSkeleton_zeroFree r d hr) (isOpen_affine_no_oversized_success r d)

end AsymptoticSierksma
end
end PortAffineBoundedSkeleton

/-! ### AffineDiskAssembly -/
section PortAffineDiskAssembly
/-! Final finite assembly and perturbation transfer for the affine disk route.
The relative bad-face primitive is the explicitly isolated geometric input. -/


noncomputable section
namespace AsymptoticSierksma

/-- The literal affine all-r estimate follows from the invariant primitive
on actual bad input faces. No supported-cochain or rank premise remains. -/
theorem affineDisk_count_of_bad_primitives (r p d k:ℕ) [Fact p.Prime] [NeZero r]
    (hp:2< p) (hpr:p≤ r) (hk:0< k) (hdim:(p-1)*(d+1)=2*k) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→ D)
    (hprimitive:∀t:Fin ((r-1)*(d+1)+1)→ ZMod p,
      ∃φ:List (Fin (2*k+1)×ZMod p)→ ZMod p,
        (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
          φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
        ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
          affineDiskBadFace (r:=r) d f t (2*k) σ→
          carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  classical
  choose φ hinv hexact using hprimitive
  have hs (t:Fin ((r-1)*(d+1)+1)→ ZMod p) :=
    affineDisk_supported_cochain_of_bad_primitive (by omega:0<2*k) d f t
      (carryCupCochain p k) (φ t) (hinv t) (hexact t)
  choose u v hu hgood using hs
  apply affineDisk_partition_count_of_cohomologous_cochains r p d k hp hpr hk hdim
    f u (fun _=>1) (fun _=>one_ne_zero)
  · intro t
    refine ⟨-v t,?_⟩
    rw [hu t,map_neg,one_smul,sub_eq_add_neg]
  · intro t w hw
    have h := (affineDiskGoodWord_cast d f t hdim.symm (Fin.cons 0 w)).mp (hgood t (Fin.cons 0 w) hw)
    have he := finCons_cast hdim.symm (0:ZMod p) w
    rw [he] at h
    exact h

/-- Enlarging the set of successful full colorings enlarges the actual
unordered partition count. -/
theorem tverbergPartitionCount_mono_success (n r:ℕ) [NeZero r] {D E:Type*}
    (f:RealSimplex (Fin (n+1))→ D) (g:RealSimplex (Fin (n+1))→ E)
    (h:∀w,SuccessfulColoring (Fin (n+1)) (Fin r) f w→
      SuccessfulColoring (Fin (n+1)) (Fin r) g w) :
    tverbergPartitionCount n r f≤ tverbergPartitionCount n r g := by
  classical
  apply Finset.card_le_card
  intro P hP
  simp only [tverbergPartitionCount,successfulColoringPartitions,Finset.mem_image,
    rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hP ⊢
  obtain ⟨w,⟨hw0,hw⟩,he⟩ := hP
  exact ⟨w,⟨hw0,h w hw⟩,he⟩

/-- A finite affine partition lower bound proved on any dense family extends
to every configuration, including all coincidences and boundary witnesses. -/
theorem affine_partition_bound_of_dense (n r L K:ℕ) [NeZero r]
    {E:Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [T2Space E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]
    (S:Set (Fin (n+1)→ E)) (hS:Dense S)
    (hbound:∀y∈S,L≤ K*tverbergPartitionCount n r (affineSimplexMap y))
    (x:Fin (n+1)→ E) : L≤ K*tverbergPartitionCount n r (affineSimplexMap x) := by
  obtain ⟨y,hyS,hy⟩ := hS.inter_nhds_nonempty (eventually_affine_successfulColorings_subset
    (C:=Fin r) x)
  exact (hbound y hyS).trans (Nat.mul_le_mul_left K
    (tverbergPartitionCount_mono_success n r (affineSimplexMap y) (affineSimplexMap x) hy))

/-- The zero-dimensional disk case is already the certified odd-prime theorem. -/
theorem affineDisk_point_case (p d:ℕ) [Fact p.Prime] (hp:2< p)
    (x:Fin ((p-1)*(d+1)+1)→ Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      p.choose p*((p-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((p-1)*(d+1)) p (affineSimplexMap x) := by
  simpa only [Nat.choose_self,mul_one] using continuous_prime_sierksma p d hp
    (affineSimplexMap x) (continuous_affineSimplexMap x)

/-- The exact remaining relative-disk interface on a configuration: an
invariant original list primitive on the actual bad cyclic input faces. -/
def AffineDiskBadPrimitive (r p d k:ℕ) [Fact p.Prime]
    (x:Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) : Prop :=
  ∀t:Fin ((r-1)*(d+1)+1)→ ZMod p,
    ∃φ:List (Fin (2*k+1)×ZMod p)→ ZMod p,
      (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
        affineDiskBadFace (r:=r) d (affineSimplexMap x) t (2*k) σ→
        carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord)

/-- The finite affine count for every configuration, including coincident
vertices, once the displayed relative primitive is constructed for generic
positive-dimensional disks. The point-disk case and perturbation argument
are discharged in the proof. -/
theorem affineDisk_count_of_generic_bad_primitives (r p d k:ℕ)
    [Fact p.Prime] [NeZero r] (hp:2< p) (hpr:p≤ r) (hk:0< k) (hdim:(p-1)*(d+1)=2*k)
    (hrelative:p< r→∀x:Fin ((r-1)*(d+1)+1)→ Fin d→ℝ,
      (∀w,SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) (affineSimplexMap x) w→
        ColoringBlocksBounded (d+1) w)→
      (∀z:DeletedJoin (Fin ((r-1)*(d+1)+1)) (Fin r),
        (∃i,∀c,z.val.val (i,c)=0)→
        geometricTestMap _ (Fin r) (Fin d) (affineSimplexMap x) z≠0)→
      AffineDiskBadPrimitive r p d k x)
    (x:Fin ((r-1)*(d+1)+1)→ Fin d→ℝ) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r (affineSimplexMap x) := by
  by_cases he:r=p
  · subst r
    exact affineDisk_point_case p d hp x
  · have hlt:p< r := lt_of_le_of_ne hpr (Ne.symm he)
    apply affine_partition_bound_of_dense ((r-1)*(d+1)) r
      (p^((p-1)*(d+1)))
      (4^((p-1)*(d+1))*(p-1).factorial*r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1)))
      _ (dense_affine_bounded_and_properSkeleton r d (by omega)) _ x
    intro y hy
    exact affineDisk_count_of_bad_primitives r p d k hp hpr hk hdim
      (affineSimplexMap y) (hrelative hlt y hy.1 hy.2)

end AsymptoticSierksma
end
end PortAffineDiskAssembly

/-! ### AffineDiskGridPrimitive -/
section PortAffineDiskGridPrimitive
/-! The literal moving carry reference is recovered from a relative suspended
primitive on a grid of any fineness, with its integral signs and cyclic action. -/


noncomputable section
namespace AsymptoticSierksma

/-- The actual winding cup coefficient on original position/color tuples. -/
def affineDiskCarryTuple (p k:ℕ) :
    TupleCochain (ZMod p) (Fin (2*k+1)×ZMod p) (2*k) :=
  fun w=>carryCupCoefficient p k (fun i=>(w i).2)

@[simp] theorem affineDiskCarryTuple_vertexWord (p k:ℕ) [Fact p.Prime]
    (σ:OrderedJoinFace (2*k) (2*k) (ZMod p)) :
    tupleListCochain (2*k+1) (affineDiskCarryTuple p k) σ.vertexWord=carryCupCochain p k σ := by
  rw [OrderedJoinFace.vertexWord,tupleListCochain_ofFn]
  rfl

/-- The actual slanted list primitive, with both orientation signs included. -/
def affineGridSlantListPrimitive {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (l:List V) : F :=
  (affineCubeOrientationSign m q*(-1:ℤ)^q) • P (affineGridCubePrism L q (Finsupp.single l 1))

theorem eval_affineGridSlantListPrimitive {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (c:OrderedListChain V) :
    evalListCochain (affineGridSlantListPrimitive L m q P) c=
      (affineCubeOrientationSign m q*(-1:ℤ)^q) • P (affineGridCubePrism L q c) := by
  have he : evalListCochain (affineGridSlantListPrimitive L m q P)=
      ((affineCubeOrientationSign m q*(-1:ℤ)^q) • P).comp (affineGridCubePrism L q) := by
    ext l
    simp only [Finsupp.lsingle_apply,evalListCochain_single,one_smul,affineGridSlantListPrimitive,
      LinearMap.comp_apply,LinearMap.smul_apply]
  exact congrArg (fun T:OrderedListChain V→ₗ[ℤ]F=>T c) he

/-- Cyclic invariance survives the actual signed grid integration. -/
theorem affineGridSlantListPrimitive_invariant {V F:Type*} [Field F] (L m q:ℕ)
    (P:OrderedListChain (affineGridCubeSlots L V q)→ₗ[ℤ]F) (f:V→ V)
    (hinv:∀c,P (orderedListChainMap (affineGridCubeMap L f q) c)=P c) (l:List V) :
    affineGridSlantListPrimitive L m q P (l.map f)=affineGridSlantListPrimitive L m q P l := by
  have hn := affineGridCubePrism_natural L q f (Finsupp.single l 1)
  rw [orderedListChainMap_single] at hn
  unfold affineGridSlantListPrimitive
  rw [←hn,hinv]

/-- A relative primitive for the actual suspended carry cochain on every bad
product cell yields the exact original bad-face primitive needed for counting. -/
theorem affineDisk_bad_primitive_at_of_grid_relative {n r p d k:ℕ} [Fact p.Prime]
    {D:Type*} (f:RealSimplex (Fin (n+1))→ D) (t:Fin (n+1)→ ZMod p)
    (L q:ℕ) (b:Fin (L+1)→ ZMod p) (hb:b (Fin.last L)-b 0=1)
    (P:OrderedListChain (affineGridCubeSlots L (Fin (2*k+1)×ZMod p) q)→ₗ[ℤ]ZMod p)
    (hside:AffineGridCubeRelative L q P)
    (hinv:∀(g:ZMod p) c,P (orderedListChainMap
      (affineGridCubeMap L (fun v:Fin (2*k+1)×ZMod p=>(v.1,v.2+g)) q) c)=P c)
    (hexact:∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),
      affineDiskBadFace (r:=r) d f t (2*k) σ→
      evalListCochain (tupleListCochain (2*k+q+1)
        (affineGridCubeSuspension b (affineDiskCarryTuple p k) q))
        (affineGridCubePrism L q (Finsupp.single σ.vertexWord 1))=
      P (orderedListBoundary _ (affineGridCubePrism L q (Finsupp.single σ.vertexWord 1)))) :
    ∃φ:List (Fin (2*k+1)×ZMod p)→ ZMod p,
      (∀σ:OrderedJoinFace (2*k) (2*k-1) (ZMod p),∀g,
        φ (σ.translate g).vertexWord=φ σ.vertexWord) ∧
      ∀σ:OrderedJoinFace (2*k) (2*k) (ZMod p),affineDiskBadFace (r:=r) d f t (2*k) σ→
        carryCupCochain p k σ=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  refine ⟨affineGridSlantListPrimitive L (2*k) q P,?_,?_⟩
  · intro σ g
    rw [OrderedJoinFace.vertexWord_translate]
    exact affineGridSlantListPrimitive_invariant L (2*k) q P _ (hinv g) σ.vertexWord
  · intro σ hσ
    have hc : Finsupp.single σ.vertexWord (1:ℤ)∈
        homogeneousListChains (Fin (2*k+1)×ZMod p) (2*k) :=
      Finsupp.single_mem_supported ℤ _ σ.vertexWord_length
    have h := affineGridCube_descend_relative_primitive L (2*k) q b hb
      (affineDiskCarryTuple p k) P hside (Finsupp.single σ.vertexWord 1) hc (hexact σ hσ)
    simp only [evalListCochain_single,one_smul,affineDiskCarryTuple_vertexWord,
      orderedListBoundary_single] at h
    rw [eval_affineGridSlantListPrimitive]
    simpa only [one_smul] using h

end AsymptoticSierksma
end
end PortAffineDiskGridPrimitive

/-! ### AffineDiskGridExtension -/
section PortAffineDiskGridExtension
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- Extend a genuine cell cochain by zero on other degrees and invalid words. -/
def affineExtendCell {V M : Type*} [Fintype V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M) :
    OrderedListChain V →ₗ[ℤ] M := by
  classical
  exact evalListCochain (fun l => if l.length=n ∧ IsOrderedComplexWord K l then P (Finsupp.single l 1) else 0)

theorem affineExtendCell_eq {V M : Type*} [Fintype V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M)
    (c : OrderedListChain V) (hc : c∈orderedComplexChains K n) : affineExtendCell K n P c=P c := by
  classical
  apply listChainMaps_eq_of_supported _ _ _ c hc
  intro l hl
  change l.length=n ∧ IsOrderedComplexWord K l at hl
  simp [affineExtendCell,hl]

theorem affineOrderedWord_smul {G V : Type*} [Group G] [MulAction G V] [Fintype V] [DecidableEq V]
    (K : PreAbstractSimplicialComplex V) (hK : ∀(g:G) s,s∈K→ g • s∈K)
    (l : List V) (g : G) : IsOrderedComplexWord K (l.map (g • ·)) ↔ IsOrderedComplexWord K l := by
  classical
  have forward (a : G) (w : List V) (hw : IsOrderedComplexWord K w) : IsOrderedComplexWord K (w.map (a • ·)) := by
    obtain ⟨hn,hem|hf⟩ := hw
    · subst w
      exact ⟨by simp,Or.inl rfl⟩
    · refine ⟨hn.map (MulAction.injective a),Or.inr ?_⟩
      let T := @List.toFinset V (fun _ _ => Classical.propDecidable _) w
      have ht : T∈K := hf
      have hs := hK a T ht
      convert! hs using 1
      ext v
      simp [Finset.smul_finset_def,T,List.mem_map]
  refine ⟨fun h => ?_,forward g l⟩
  have hi := forward g⁻¹ _ h
  simpa [List.map_map,Function.comp_def] using hi

theorem affineExtendCell_invariant {G V M : Type*} [Group G] [MulAction G V] [Fintype V] [DecidableEq V] [AddCommGroup M]
    (K : PreAbstractSimplicialComplex V) (hK : ∀(g:G) s,s∈K→ g • s∈K)
    (n : ℕ) (P : OrderedListChain V →ₗ[ℤ] M)
    (hi : ∀(g:G) c,c∈orderedComplexChains K n → P (orderedListChainMap (g • ·) c)=P c)
    (g : G) (c : OrderedListChain V) :
    affineExtendCell K n P (orderedListChainMap (g • ·) c)=affineExtendCell K n P c := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single l a =>
    simp only [orderedListChainMap_single,affineExtendCell,evalListCochain_single,
      List.length_map,affineOrderedWord_smul K hK]
    by_cases h : l.length=n ∧ IsOrderedComplexWord K l
    · have e := hi g (Finsupp.single l 1) (Finsupp.single_mem_supported ℤ 1 h)
      simpa [h,orderedListChainMap_single] using congrArg (a • ·) e
    · simp [h]

/-- The subset of grid slots on one literal coordinate side. -/
def affineGridSideSet {V : Type*} (L q : ℕ) (i : Fin q × Bool) : Set (affineGridCubeSlots L V q) :=
  {v | gridCubeCoordinates L q v i.1 = if i.2 then Fin.last L else 0}

theorem affineGridSide_range {V : Type*} {L q : ℕ}
    {f : affineGridCubeSlots L V q → affineGridCubeSlots L V (q+1)} (hf : AffineGridCubeSide L V q f) :
    ∃ j : Fin (q+1)×Bool, ∀ v, f v∈affineGridSideSet L (q+1) j := by
  induction hf with
  | lo q => exact ⟨(Fin.last q,false),fun v => by simp [affineGridSideSet,gridCubeCoordinates,gridEnd]⟩
  | hi q => exact ⟨(Fin.last q,true),fun v => by simp [affineGridSideSet,gridCubeCoordinates,gridEnd]⟩
  | lift f hf ih =>
    obtain ⟨⟨i,s⟩,hi⟩ := ih
    exact ⟨(i.castSucc,s),fun v => by simpa [affineGridSideSet,gridCubeCoordinates] using hi v.1⟩

theorem affineExtendCell_relative {V M : Type*} [AddCommGroup M] (L q n : ℕ)
    [Fintype (affineGridCubeSlots L V q)] (K : PreAbstractSimplicialComplex (affineGridCubeSlots L V q))
    (P : OrderedListChain (affineGridCubeSlots L V q) →ₗ[ℤ] M)
    (hB : ∀j c,c∈orderedComplexChains K n → c∈orderedListSupported _ n (affineGridSideSet L q j) → P c=0) :
    AffineGridCubeRelative L q (affineExtendCell K n P) := by
  cases q with
  | zero => trivial
  | succ q =>
    intro f hf c
    obtain ⟨j,hj⟩ := affineGridSide_range hf
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx,hy]
    | single l a =>
      classical
      simp only [orderedListChainMap_single,affineExtendCell,evalListCochain_single]
      split_ifs with h
      · rw [hB j _ (Finsupp.single_mem_supported ℤ 1 h)]
        · simp
        · apply Finsupp.single_mem_supported
          refine ⟨h.1,?_⟩
          intro v hv
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
          exact hj w
      · simp
end AsymptoticSierksma
end
end PortAffineDiskGridExtension

/-! ### AffineDiskGridCellSlant -/
section PortAffineDiskGridCellSlant
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma

/-- The degree-zero coordinate on an arbitrary mesh is normalized at the two
endpoints, even if the mesh size itself is zero in the coefficient field. -/
def affineGridEndpointValue {F : Type*} [Field F] (L : ℕ) (a : Fin (L+1)) : F :=
  if a=Fin.last L then 1 else 0

theorem affineGridEndpointValue_normalized {F : Type*} [Field F] {L : ℕ} (hL : 0< L) :
    affineGridEndpointValue (F:=F) L (Fin.last L) - affineGridEndpointValue L 0 = 1 := by
  have h : (0:Fin (L+1)) ≠ Fin.last L := fun he => (Nat.ne_of_gt hL).symm (congrArg Fin.val he)
  simp [affineGridEndpointValue,h]

/-- One relative primitive on the genuine grid cells suffices. Extension by
zero handles other words before slanting, so cyclic invariance holds on all
lower-dimensional input faces, including ones with no bad top coface. -/
theorem affineGridSlant_of_cell_primitive {n r p d : ℕ} [Fact p.Prime] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) (t : Fin (n+1) → ZMod p) (m L q : ℕ)
    (b : Fin (L+1) → ZMod p) (hb : b (Fin.last L)-b 0=1)
    (u : TupleCochain (ZMod p) (Fin (m+1) × ZMod p) m) :
    letI := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
    letI := Classical.decEq (affineGridCubeSlots L (Fin (m+1)×ZMod p) q)
    let K := affineGridBadComplex (r:=r) (d:=d) f t m L q
    ∀ (hK : ∀(g:Multiplicative (ZMod p)) s,s∈K→ g • s∈K)
      (P : OrderedListChain _ →ₗ[ℤ] ZMod p),
      (∀(g:Multiplicative (ZMod p)) c,c∈orderedComplexChains K (m+q)→ P (orderedListChainMap (g • ·) c)=P c) →
      (∀c,c∈orderedComplexChains K (m+q+1) →
        evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) c=P (orderedListBoundary _ c)) →
      (∀j c,c∈orderedComplexChains K (m+q) →
        c∈orderedListSupported _ (m+q) (affineGridSideSet L q j) → P c=0) →
      ∃ φ : List (Fin (m+1)×ZMod p)→ ZMod p,
        (∀(g:ZMod p) l,φ (l.map (fun v => (v.1,v.2+g)))=φ l) ∧
        ∀σ:OrderedJoinFace m m (ZMod p),affineDiskBadFace (r:=r) d f t m σ →
          tupleListCochain (m+1) u σ.vertexWord=evalListCochain φ (orderedListBoundaryWord σ.vertexWord) := by
  classical
  letI := affineGridCubeFintype L (Fin (m+1)×ZMod p) q
  intro K hK P hinv hboundary hside
  let Ψ := affineExtendCell K (m+q) P
  have hΨside : AffineGridCubeRelative L q Ψ := affineExtendCell_relative L q (m+q) K P hside
  refine ⟨affineGridSlantListPrimitive L m q Ψ,?_,?_⟩
  · intro g l
    apply affineGridSlantListPrimitive_invariant
    intro z
    have hmap : (fun v : affineGridCubeSlots L (Fin (m+1)×ZMod p) q => Multiplicative.ofAdd g • v) =
        affineGridCubeMap L (fun v : Fin (m+1)×ZMod p => (v.1,v.2+g)) q :=
      funext (affineGridCube_smul_eq_map L q (Multiplicative.ofAdd g))
    rw [←hmap]
    exact affineExtendCell_invariant K hK _ P hinv _ _
  · intro σ hbad
    let c := Finsupp.single σ.vertexWord (1:ℤ)
    let z := affineGridCubePrism L q c
    have hz : z∈orderedComplexChains K (m+q+1) :=
      affineGridBadComplex_prism_mem f t m L q σ hbad
    have he : evalListCochain (tupleListCochain (m+q+1) (affineGridCubeSuspension b u q)) z =
        Ψ (orderedListBoundary _ z) := by
      rw [hboundary z hz]
      exact (affineExtendCell_eq K _ P _ (orderedComplexChains_boundary K _ _ hz)).symm
    have h := affineGridCube_descend_relative_primitive L m q b hb u Ψ hΨside c
      (Finsupp.single_mem_supported ℤ 1 σ.vertexWord_length) he
    simp only [c,evalListCochain_single,one_smul,orderedListBoundary_single] at h
    rwa [eval_affineGridSlantListPrimitive]
end AsymptoticSierksma
end
end PortAffineDiskGridCellSlant
