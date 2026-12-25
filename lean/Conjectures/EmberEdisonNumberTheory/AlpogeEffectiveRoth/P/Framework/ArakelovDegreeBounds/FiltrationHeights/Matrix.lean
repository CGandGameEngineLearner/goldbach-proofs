module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.SubBound

@[expose] public section

open scoped BigOperators Kronecker
noncomputable section
namespace ArithmeticProofFramework.BasisTensorProductTheory
open SubmoduleSystem SubmoduleSystem.Sub FiniteMassSubmoduleSystem
universe u

section Blocks
variable {R : Type} [CommRing R] {ι κ J J' : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype J']

omit [Fintype κ] in
theorem arithmeticActionIdentity_46 {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq J] (t : Matrix κ ι R)
    (x : ι × J → W) (j : J) :
    (fun k => arithmeticAction W (Matrix.blockDiagonal fun _ : J => t) x (k, j)) = arithmeticAction W t fun i => x (i, j) := by
  funext k
  simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem subIdentity_30 {M : SubmoduleSystem.{u} R} [DecidableEq J] (t : Matrix κ ι R) (A : J → M.Sub ι) :
    (Sub.pi A).map (Matrix.blockDiagonal fun _ : J => t) = Sub.pi fun j => (A j).map t := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact submoduleSystemIff.2 fun j => ⟨_, submoduleSystemIff.1 hx j, (arithmeticActionIdentity_46 t x j).symm⟩
  · choose x hx e using fun j => specIffTop.1 (submoduleSystemIff.1 hy j)
    exact ⟨fun p => x p.2 p.1, submoduleSystemIff.2 hx, funext fun p =>
      (congrFun (arithmeticActionIdentity_46 t (fun p => x p.2 p.1) p.2) p.1).trans (congrFun (e p.2) p.1)⟩

theorem subBound_23 {M : SubmoduleSystem.{u} R} [DecidableEq ι] (P : Matrix J' J R) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) ≤ Sub.pi fun _ : J' => A := by
  rintro _ ⟨x, hx, rfl⟩
  refine submoduleSystemIff.2 fun j' => ?_
  have e : (fun i => arithmeticAction M.W ((1 : Matrix ι ι R) ⊗ₖ P) x (i, j')) = ∑ j, P j' j • fun i => x (i, j) := by
    funext i
    simp [arithmeticActionEqSum, Fintype.sum_prod_type, Matrix.one_apply]
  rw [e]
  exact A.1.sum_mem fun j _ => A.1.smul_mem _ (submoduleSystemIff.1 hx j)

theorem subIdentity_59 {M : SubmoduleSystem.{u} R} [DecidableEq ι] [DecidableEq J'] {P : Matrix J' J R} {Q : Matrix J J' R}
    (h : P * Q = 1) (A : M.Sub ι) :
    (Sub.pi fun _ : J => A).map ((1 : Matrix ι ι R) ⊗ₖ P) = Sub.pi fun _ : J' => A := by
  refine le_antisymm (subBound_23 P A) ?_
  rw [← Sub.matrixEqS (Sub.pi fun _ : J' => A), ← Matrix.one_kronecker_one, ← h]
  nth_rw 1 [← Matrix.mul_one (1 : Matrix ι ι R)]
  rw [Matrix.mul_kronecker_mul, ← hIdentity]
  exact monoIdentity _ (subBound_23 Q A)

omit [Fintype κ] [Fintype J] in
theorem selEqSubmatrix (f : κ → ι) (t : Matrix ι J R) : selImpl R f * t = t.submatrix f id := matrixEqSubmatrix f t

omit [Fintype ι] [Fintype J] in
theorem selEqSubmatrix_2 (t : Matrix J κ R) (e : κ ≃ ι) : t * selImpl R e = t.submatrix id e.symm := by
  ext j i
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm i) (fun k _ h => ?_) (by simp)]
  · simp [selImpl]
  · simp [selImpl, ← e.symm_apply_eq, h.symm]

theorem subIdentity_72 {M : FiniteMassSubmoduleSystem.{u} R} [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : rank (A.map t : M.Sub κ) = rank A := by
  rw [rank_eq_rank_map_add_rank_inf_ker t A, comapSubmoduleEqBot h, inf_bot_eq, FiniteMassSubmoduleSystem.rank_bot, add_zero]

theorem selIdentity_6 {M : FiniteMassSubmoduleSystem.{u} R} (e : κ ≃ ι) (A : M.Sub ι) : rank (A.map (selImpl R e) : M.Sub κ) = rank A := by
  classical
  refine subIdentity_72 (s := selImpl R e.symm) ?_ A
  rw [selIdentity, e.self_comp_symm, oneIdentity_6]
end Blocks

section CoeffEvalCondition
variable {K F E : Type} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
  {n m m' ι κ : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']

def matrixInProof_179 (b : Module.Basis n K F) (t : Matrix κ ι F) : Matrix (κ × n) (ι × n) K :=
  Matrix.of fun k i => Algebra.leftMulMatrix b (t k.1 i.1) k.2 i.2

theorem matrixEqRepr (b : Module.Basis n K F) (t : Matrix κ ι F) (k : κ × n) (i : ι × n) :
    matrixInProof_179 b t k i = b.repr (t k.1 i.1 * b i.2) k.2 := Algebra.leftMulMatrix_eq_repr_mul _ _ _ _

theorem matrixIdentity_234 (b : Module.Basis n K F) (t : Matrix κ ι K) :
    matrixInProof_179 b (t.map (algebraMap K F)) = Matrix.blockDiagonal fun _ : n => t := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  simp [matrixInProof_179, Matrix.blockDiagonal_apply, Matrix.algebraMap_matrix_apply]

variable [Fintype ι] [Fintype κ] {M : FiniteMassSubmoduleSystem.{u} K}

theorem matrixIdentity_711 [DecidableEq ι] [DecidableEq κ] (c : Module.Basis m K E) (c' : Module.Basis m' K E)
    (t : Matrix κ ι E) :
    matrixInProof_179 c t = ((1 : Matrix κ κ K) ⊗ₖ c.toMatrix c') * matrixInProof_179 c' t * ((1 : Matrix ι ι K) ⊗ₖ c'.toMatrix c) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  have h := congrFun₂ (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c c' c c'
    (Algebra.lmul K E (t k i))) l l'
  simp only [Matrix.mul_apply] at h
  simpa [matrixInProof_179, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Algebra.leftMulMatrix_apply] using h.symm

theorem subProductSubmodules_2 (c : Module.Basis m K E) (c' : Module.Basis m' K E) (t : Matrix κ ι E) (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : m => A).map (matrixInProof_179 c t)) = rank (M := M) ((Sub.pi fun _ : m' => A).map (matrixInProof_179 c' t)) := by
  classical
  rw [matrixIdentity_711 c c', ← hIdentity, ← hIdentity, subIdentity_59 (Module.Basis.toMatrix_mul_toMatrix_flip c' c)]
  refine subIdentity_72 (s := (1 : Matrix κ κ K) ⊗ₖ c'.toMatrix c) ?_ _
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.one_kronecker_one]

theorem subProductSubmodules [Algebra F E] [IsScalarTower K F E] (b : Module.Basis n K F) (d : Module.Basis m F E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    rank (M := M) ((Sub.pi fun _ : n × m => A).map (matrixInProof_179 (b.smulTower d) (t.map (algebraMap F E)))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) := by
  have hA : (Sub.pi fun _ : n × m => A).map (selImpl K (Equiv.prodAssoc ι n m)) =
      Sub.pi fun _ : m => Sub.pi fun _ : n => A := by
    refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact submoduleSystemIff.2 fun j => submoduleSystemIff.2 fun l => submoduleSystemIff.1 hx (l, j)
    · exact ⟨y ∘ (Equiv.prodAssoc ι n m).symm, submoduleSystemIff.2 fun p => submoduleSystemIff.1 (submoduleSystemIff.1 hy p.2) p.1, rfl⟩
  have ht : selImpl K (Equiv.prodAssoc κ n m) * matrixInProof_179 (b.smulTower d) (t.map (algebraMap F E)) =
      (Matrix.blockDiagonal fun _ : m => matrixInProof_179 b t) * selImpl K (Equiv.prodAssoc ι n m) := by
    rw [selEqSubmatrix, selEqSubmatrix_2]
    ext ⟨⟨k, l⟩, j⟩ ⟨i, l', j'⟩
    simp [matrixInProof_179, Algebra.smulTower_leftMulMatrix_algebraMap, Matrix.blockDiagonal_apply]
  rw [← selIdentity_6 (Equiv.prodAssoc κ n m), hIdentity, ht, ← hIdentity, hA, subIdentity_30, submoduleSystemEqSum]
  simp

theorem cardInProof_43 (φ : F →ₐ[K] E) (b : Module.Basis n K F) (c : Module.Basis m K E)
    (t : Matrix κ ι F) (A : M.Sub ι) :
    Fintype.card n * rank (M := M) ((Sub.pi fun _ : m => A).map (matrixInProof_179 c (t.map φ))) =
      Fintype.card m * rank (M := M) ((Sub.pi fun _ : n => A).map (matrixInProof_179 b t)) := by
  let _ : Algebra F E := φ.toAlgebra
  have : IsScalarTower K F E := .of_algHom φ
  have : Module.Finite K E := .of_basis c
  have : Module.Finite F E := .of_restrictScalars_finite K F E
  let d := Module.finBasis F E
  have card : Fintype.card m = Fintype.card n * Fintype.card (Fin (Module.finrank F E)) := by
    rw [← Fintype.card_prod, Fintype.card_congr (c.indexEquiv (b.smulTower d))]
  rw [subProductSubmodules_2 c (b.smulTower d), card, Nat.cast_mul, mul_assoc]
  exact congrArg _ (subProductSubmodules b d t A)

theorem subIdentity_38 (b : Module.Basis n K F) (t : Matrix κ ι F) (U : ι → M.Sub Unit) :
    (Sub.pi fun _ : n => Sub.pi U).map (matrixInProof_179 b (Matrix.of fun k (p : Unit × ι) => t k p.2)) =
      (⨆ p : ι × n, Sub.columnImage (fun r => matrixInProof_179 b t r p) (U p.1) : M.Sub (κ × n)) := by
  have hU : (Sub.pi fun p : ι × n => U p.1).map (selImpl K (Equiv.prodAssoc Unit ι n)) =
      Sub.pi fun _ : n => Sub.pi U := by
    refine Sub.ext fun y => selIff.trans ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact submoduleSystemIff.2 fun l => submoduleSystemIff.2 fun i => submoduleSystemIff.1 hx (i, l)
    · exact ⟨y ∘ (Equiv.prodAssoc Unit ι n).symm, submoduleSystemIff.2 fun p => submoduleSystemIff.1 (submoduleSystemIff.1 hy p.2) p.1, rfl⟩
  rw [submoduleSystemIdentity_2, ← hU, hIdentity, selEqSubmatrix_2]
  rfl
end CoeffEvalCondition

end ArithmeticProofFramework.BasisTensorProductTheory
