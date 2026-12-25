module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AddSubmonoidFormIsHomogeneousData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.ScalarColumnImage

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
namespace FinRotateCeilSubNatCastTheory
open BinaryForms BinaryForms.FinRotateCeilSubNatCastTheory SubmoduleSystem.Sub FiniteMassSubmoduleSystem MvPolynomialMatrixCarrier
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem onePointEqAdd_2 : (onePoint_7 p K).card = p + 1 := by
  have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [onePoint_7, Finset.card_map, Finset.card_univ, this, Fintype.card_option, ZMod.card]

theorem onePointEqAdd_3 (z : OnePoint K → M.F) (R : ℕ) : (dataOfPoints (onePoint_7 p K) z R).sumR = (p + 1) * R := by
  simp [Data.sumR, dataOfPoints, onePointEqAdd_2]

theorem yIdentity_4 {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStepWithin (y t) R) (v : Fin (onePoint_7 p K).card) :
    ∃ t, (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).g v = toZeroMatrix (onePointEmbedding p t) ∧
      (dataOfPoints (onePoint_7 p K) (onePoint_6 p y) R).z v = y t := by
  obtain ⟨t, -, ht⟩ := Finset.mem_map.1 ((onePoint_7 p K).equivFin.symm v).2
  refine ⟨t, congrArg toZeroMatrix ht.symm, ?_⟩
  change roundedTruncation R (y (Function.invFun (onePointEmbedding p) ((onePoint_7 p K).equivFin.symm v).1)) = _
  rw [← ht, Function.leftInverse_invFun (onePointEmbedding p).injective, (hy t).zIdentity]

variable (K) in
def matrixInProof_408 (j : OnePoint (ZMod p)) : Matrix (Fin 2) (Fin 2) K :=
  j.elim !![0, 1; 1, 0] fun s => !![1, algebraMap _ K s; 0, 1]
def mvPolynomialDvdAeval (a : K) : Matrix (Fin 3) (Fin 3) K := !![1, a, 0; 0, 1, 0; 0, 0, 1]

theorem matrixNeZero_57 (j : OnePoint (ZMod p)) : (matrixInProof_408 K j).det ≠ 0 := by
  cases j <;> simp [matrixInProof_408]

theorem matrixInProof_344 (j : OnePoint (ZMod p)) (a : ZMod p) : (matrixInProof_165 (K := K) p j a).det ≠ 0 := by
  cases j <;> simp [matrixInProof_165, Matrix.det_fin_three]

theorem matrixInProof_392 (j : OnePoint (ZMod p)) (a : ZMod p) : matrixInProof_165 (K := K) p j a 1 = Pi.single 0 1 := by
  funext i
  cases j <;> fin_cases i <;> simp [matrixInProof_165]

theorem matrixInProof_615 (j : OnePoint (ZMod p)) (a : ZMod p) :
    matrixInProof_165 (K := K) p j a = mvPolynomialDvdAeval (algebraMap _ K a) * matrixInProof_165 p j 0 := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [matrixInProof_165, mvPolynomialDvdAeval, Matrix.mul_apply, Fin.sum_univ_three]

theorem submatrixConditionMatrix (j : OnePoint (ZMod p)) :
    SubmatrixCondition (matrixInProof_165 (K := K) p j 0) (Equiv.swap 1 2) (finRotate 3) (matrixInProof_408 K j) := by
  ext r i
  cases j <;> fin_cases r <;> fin_cases i <;> simp [matrixInProof_165, matrixInProof_408, Equiv.swap_apply_def]

theorem submatrixConditionEquiv (a : K) : SubmatrixCondition (mvPolynomialDvdAeval a) 1 (Equiv.swap 0 1) !![a, 1; 1, 0] := by
  ext r i
  fin_cases r <;> fin_cases i <;> simp [mvPolynomialDvdAeval, Equiv.swap_apply_def]

theorem arithmeticActionEqY_2 {g : Matrix (Fin 3) (Fin 3) K} (hg : g.det ≠ 0) {n : ℕ} (y : ProjectiveVarietiesCondition n → M.W) :
    arithmeticAction M.W (matrixInProof_210 g⁻¹ n) (arithmeticAction M.W (matrixInProof_210 g n) y) = y := by
  rw [arithmeticActionIdentity_4, ← mulIdentity_107, Matrix.mul_nonsing_inv g hg.isUnit, matrixEqOne_22, arithmeticActionEqEval]

variable (P : ComputableIrreducibleCondition p M) {n : ℕ}

theorem stepIff {x : ProjectiveVarietiesCondition n → M.W} : x ∈ (P.E n).1 ↔ (∀ m : ProjectiveVarietiesCondition n, (fun _ => x m) ∈ (P.c.z.step (P.c.R - m.1 0)).1) ∧
    ∀ j a, x ∈ (subInProof_63 (matrixInProof_165 p j a) (P.z j a) P.c.R n).1 := by
  rw [ComputableIrreducibleCondition.E, iffIff, subInProof_63, matrixEqOne_22, SubmoduleSystem.Sub.matrixEqS, iffEquivIdentity]
  simp only [ComapEqTruncTheory.iffKeyInf]

def differentialEqAevalAeval (n i : ℕ) : M.Sub (ProjectiveVarietiesCondition n) :=
  P.E n ⊓ piSubspace fun m : ProjectiveVarietiesCondition n => P.c.z.step (P.c.R - m.1 0 + if m.1 0 < i then 1 else 0)

theorem stepSubLe {i : ℕ} {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n i).1) (m : ProjectiveVarietiesCondition n) :
    (fun _ => y m) ∈ (P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
  have hm : m.1 1 ≤ n := by have := addEqN 1 m; simp at this; omega
  have hd : n - m.1 1 ≤ n := Nat.sub_le ..
  obtain ⟨r, hr⟩ := isFiniteMeasureEqStep (Equiv.swap 1 2) hd (m := m) (by simp; omega)
  have : y ∘ slice (Equiv.swap 1 2) hd ∈
      (piSubspace fun _ => P.c.z.step (P.c.R - m.1 1 + if m.1 1 < i then 1 else 0)).1 := by
    refine xMembership_23 (matrixNeZero_2 (matrixNeZero_57 j) _) ?_
    rw [← (submatrixConditionMatrix j).arithmeticActionIdentity_45 hd]
    refine (iffEquivIdentity _ _).2 fun r => ?_
    have e : (slice (finRotate 3) hd r).1 0 = m.1 1 := (sliceEqSub (finRotate 3) hd r).trans (by omega)
    simpa only [e, Function.comp_apply] using (iffEquivIdentity _ _).1 hy.2 (slice (finRotate 3) hd r)
  simpa only [Function.comp_apply, hr] using (iffEquivIdentity _ _).1 this r

abbrev star (j : OnePoint (ZMod p)) : Data M (onePoint_7 p K).card := dataOfPoints (onePoint_7 p K) (onePoint_12 P.c.z P.z j) P.c.R

theorem arithmeticActionMatrix_2 {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (P.E n).1) {d : ℕ} (hd : d ≤ n) :
    arithmeticAction M.W (symPowMatrix (toZeroMatrix (K := K) OnePoint.infty) (d + 1)) (y ∘ slice (Equiv.swap 0 1) hd) ∈
      ((star P j).sections (d + 1)).1 := by
  refine ComapEqTruncTheory.iffKeyInf.2 fun v => ?_
  obtain ⟨t, hg, hz⟩ := yIdentity_4 (y := fun t => t.elim P.c.z (P.z j)) (R := P.c.R)
    (fun t => by cases t; exacts [P.c.int, P.int j _]) v
  change _ ∈ (submoduleInProof_28.maximalIdealMembership ((star P j).g v) (fun r => ((star P j).z v).step (P.c.R - r)) (d + 1)).1
  rw [show (star P j).g v = _ from hg, show (star P j).z v = _ from hz]
  cases t with
  | infty =>
    refine ⟨_, (iffEquivIdentity _ _).2 fun r => ?_, rfl⟩
    have hy' : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n 0).1 :=
      ⟨hy, (iffEquivIdentity _ _).2 fun m => by simpa using ((stepIff P).1 hy).1 m⟩
    have e : (slice (Equiv.swap 0 1) hd r).1 1 = r := sliceEqR (Equiv.swap 0 1) hd r
    simpa [e] using stepSubLe P hy' (slice (Equiv.swap 0 1) hd r)
  | coe a =>
    obtain ⟨y', hy', e⟩ := ((stepIff P).1 hy).2 j a
    rw [matrixInProof_615, mulIdentity_107, arithmeticActionIdentity] at e
    obtain rfl : arithmeticAction M.W (matrixInProof_210 (mvPolynomialDvdAeval (algebraMap _ K a)) n) y' = y := by
      rw [← arithmeticActionEqY_2 (matrixInProof_344 j 0) y, ← e, arithmeticActionEqY_2 (matrixInProof_344 j 0)]
    rw [(submatrixConditionEquiv _).arithmeticActionIdentity_45 hd, arithmeticActionIdentity_4, ← matrixIdentity_16]
    refine mulAddMulAssocLe (c := -1) (by rw [matrixEqOne_2]; exact one_ne_zero) ?_
      (fun r r' h => L2Filtration.anti _ (sub_le_sub_left (by exact_mod_cast h) _)) _ ⟨_, (iffEquivIdentity _ _).2 fun r => ?_, rfl⟩
    · funext i
      fin_cases i <;> simp [toZeroMatrix, onePointEmbedding, Matrix.mul_apply, Fin.sum_univ_two]
    · have e : (slice 1 hd r).1 0 = r := sliceEqR 1 hd r
      simpa [e] using (iffEquivIdentity _ _).1 hy' (slice 1 hd r)

variable [Infinite K]

theorem stepEqStar (j : OnePoint (ZMod p)) (a : ℝ) :
    (P.H j).step a = ((star P j).saturatedHull ((star P j).sectionCoeffCountAt a)).subInProof_12 (toZeroMatrix OnePoint.infty) P.c := rfl

theorem onePointInfty_5 (j : OnePoint (ZMod p)) : IsIntegerStepWithin (P.H j) ((p + 1) * P.c.R) := by
  have hg : (toZeroMatrix (K := K) OnePoint.infty).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  rw [← onePointEqAdd_3 (K := K) (onePoint_12 P.c.z P.z j)]
  refine ⟨fun a => by simp only [stepEqStar, Data.sectionCoeffCountAt, Int.ceil_intCast], ?_, ?_⟩
  · have : (star P j).saturatedHull ((star P j).sectionCoeffCountAt (-(star P j).sumR)) = SaturatedFamily.const ⊤ := SaturatedFamily.ext (funext fun e =>
      (Data.topIdentity_5 _ (by rw [Data.sectionCoeffCountAt, Int.ceil_neg, Int.floor_natCast]; omega) e).trans (SaturatedFamily.constEqTop e).symm)
    rw [stepEqStar, this, SaturatedFamily.constIdentity_5 hg, TopIntSmulSubData.topIdentity_13]
  · have h₀ : (star P j).sectionCoeffCountAt ((star P j).sumR + 1) = 0 := by
      rw [Data.sectionCoeffCountAt, Int.ceil_add_one, Int.ceil_natCast]; omega
    have : (star P j).saturatedHull 0 = SaturatedFamily.const ⊥ :=
      SaturatedFamily.ext (funext fun e => (Data.botIdentity_3 _ e).trans (SaturatedFamily.constEqBot_2 e).symm)
    rw [stepEqStar, h₀, this, SaturatedFamily.constIdentity_5 hg, TopIntSmulSubData.botIdentity_8]

theorem stepEquiv {j : OnePoint (ZMod p)} {y : ProjectiveVarietiesCondition n → M.W} {m : ProjectiveVarietiesCondition n}
    (hy : arithmeticAction M.W (matrixInProof_210 (matrixInProof_165 (K := K) p j 0) n) y ∈ (differentialEqAevalAeval P n (m.1 1)).1) {π}
    (hπ : AddSubmonoidFormIsHomogeneousData P.c (P.c.R - m.1 1) π) :
    (fun _ => π (y m)) ∈ ((P.H j).step (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ))).1 := by
  have hm := addEqN 1 m
  simp only [Equiv.Perm.one_apply] at hm
  have hd : m.1 1 + m.1 0 ≤ n := by omega
  obtain ⟨i, hi⟩ := isFiniteMeasureEqStep (Equiv.swap 0 1) hd (m := m) (by simp [Equiv.swap_apply_def]; omega)
  have e : ∀ r, (slice (Equiv.swap 0 1) hd r).1 1 = r := sliceEqR (Equiv.swap 0 1) hd
  have hi' : m.1 1 = i := by rw [← e, hi]
  have idx : (star P j).sectionCoeffCountAt (((p + 1) * P.c.R : ℕ) - (m.1 1 + m.1 0 : ℕ)) = m.1 1 + m.1 0 + 1 := by
    rw [Data.sectionCoeffCountAt, Int.ceil_sub_natCast, Int.ceil_natCast, onePointEqAdd_3]
    omega
  rw [stepEqStar, idx]
  have := AddSubmonoidFormIsHomogeneousData.ltOrGeBotLeMem P.c (𝔟 := (star P j).saturatedHull _) (by rw [matrixEqOne_2]; exact one_ne_zero)
    ((star P j).leRflMonotoneLe le_rfl (arithmeticActionMatrix_2 P hy.1 hd)) (i := i)
    (fun r => by simpa only [e, ← hi', Function.comp_apply] using stepSubLe P hy (slice (Equiv.swap 0 1) hd r))
    (hi' ▸ hπ)
  simpa only [Function.comp_apply, hi] using this

end FinRotateCeilSubNatCastTheory
end ArithmeticProofFramework.ResidueGeometry
