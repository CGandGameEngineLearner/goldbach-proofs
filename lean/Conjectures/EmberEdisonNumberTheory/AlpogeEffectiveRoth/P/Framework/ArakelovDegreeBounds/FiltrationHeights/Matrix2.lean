module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

open Classical in
def matrixInProof_76 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
theorem matrixIdentity_112 {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (matrixInProof_76 R f).map φ = matrixInProof_76 S f := by
  ext k i; simp only [matrixInProof_76, Matrix.map_apply]; split_ifs <;> simp
theorem matrixEqSubmatrix {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι) (t : Matrix ι μ R) :
    matrixInProof_76 R f * t = t.submatrix f id := by
  classical
  ext k m; simp [matrixInProof_76, Matrix.mul_apply]
theorem matrixEqOne_21 {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ] {f : κ → ι}
    (hf : Function.Injective f) : matrixInProof_76 R f * (matrixInProof_76 R f).transpose = 1 := by
  ext k m; simp [matrixEqSubmatrix, matrixInProof_76, Matrix.one_apply, hf.eq_iff]
theorem matrixEqOne_32 (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J] [DecidableEq (ι × J)] :
    ∑ j : J, (matrixInProof_76 R fun i : ι => (i, j)).transpose * matrixInProof_76 R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨i, j⟩ ⟨i', j'⟩
  by_cases hi : i = i' <;> by_cases hj : j = j' <;>
    simp [Matrix.sum_apply, Matrix.mul_apply, matrixInProof_76, Matrix.one_apply, ite_and, hi, hj, @eq_comm _ i', @eq_comm _ j']
theorem matrixEqOne_16 (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (matrixInProof_76 R fun _ : Unit => j).transpose * matrixInProof_76 R (fun _ : Unit => j) = 1 := by
  ext i i'
  simp [Matrix.sum_apply, Matrix.mul_apply, matrixInProof_76, Matrix.one_apply, @eq_comm _ i']

section Action
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem arithmeticActionIdentity_19 (f : κ → ι) (x : ι → W) : arithmeticAction W (matrixInProof_76 R f) x = fun k => x (f k) := by
  classical
  funext k; simp [arithmeticActionEqSum, matrixInProof_76]
end Action

namespace SubmoduleSystem.Sub
variable {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem infIff {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mem_top x
  | insert j s hj ih => simp [Finset.inf_insert, iffIff, ih]

theorem comapSubmoduleLeB (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap t).map t ≤ B := comapSubmoduleIff_3.2 le_rfl
theorem aLeComapSubmodule (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap t := comapSubmoduleIff_3.1 le_rfl
theorem leInfInfLeLeftLe (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (monoIdentity t inf_le_left) (monoIdentity t inf_le_right)
theorem matrixLeS (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨c • x, A.1.smul_mem c hx, by rw [actIdentity, map_smul]⟩
theorem comapSubmoduleEqBot [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap t (⊥ : M.Sub κ) = ⊥ :=
  le_bot_iff.1 fun x hx => subIff_3.2 <| by
    rw [← arithmeticActionEqEval (R := R) x, ← h, arithmeticActionIdentity, subIff_3.1 (submoduleSystemIffArithmeticAction.1 hx), LinearMap.map_zero]
theorem subEqTop_5 [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_le_iff.1 fun y _ => ⟨arithmeticAction M.W s y, xMemSub _, by rw [← arithmeticActionIdentity, h, arithmeticActionEqEval]⟩
theorem comapSubmoduleIdentity_13 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap (1 - t * s) ⊥ ⊓ A.comap s := by
  refine aEqB fun y => ?_
  simp only [specIffTop, iffIff, submoduleSystemIffArithmeticAction, subIff_3, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionIdentity, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← arithmeticActionIdentity s, h, arithmeticActionEqEval]
    exact ⟨rfl, hx⟩
  · exact fun ⟨h₁, h₂⟩ => ⟨_, h₂, h₁.symm⟩

theorem comapSubmoduleIff_4 {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap (matrixInProof_76 R f)).1 ↔ (fun k => x (f k)) ∈ B.1 := by rw [submoduleSystemIffArithmeticAction, arithmeticActionIdentity_19]

theorem arithmeticActionSumMemLe (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rintro _ ⟨x, hx, rfl⟩
  refine aevalMemSubmodule_3.2 fun k => ?_
  have : (fun _ : Unit => arithmeticAction M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [arithmeticActionEqSum]
  rw [this]
  exact U.1.sum_mem fun i _ => U.1.smul_mem _ (aevalMemSubmodule_3.1 hx i)
theorem powEqObj [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U :=
  le_antisymm (arithmeticActionSumMemLe t U) <| by
    rw [← matrixEqS (pow κ U), ← h, ← hIdentity]
    exact monoIdentity t (arithmeticActionSumMemLe s U)
theorem nIdentity (U : M.Sub Unit) : pow Unit U = U :=
  aEqB fun x => by rw [aevalMemSubmodule_3]; exact ⟨fun h => h (), fun h _ => h⟩
theorem directSumSubmodulesIdentity_6 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R) (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.directSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).directSum (A'.map t') := by
  refine aEqB fun y => ?_
  simp only [specIffTop, directSumSubmodulesIffInl, arithmeticActionEqElim_2, arithmeticActionEqZero, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨⟨_, h, rfl⟩, _, h', rfl⟩
  · rintro ⟨⟨a, ha, e⟩, a', ha', e'⟩
    refine ⟨Sum.elim a a', ⟨ha, ha'⟩, ?_⟩
    funext k
    cases k
    exacts [congrFun e _, congrFun e' _]
theorem directSumSubmodulesIdentity {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') : (A.directSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  refine aEqB fun y => ?_
  simp only [specIffTop, directSumSubmodulesIffInl, addIff_3, arithmeticActionIdentity_6]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩
    exact ⟨_, ⟨_, h, rfl⟩, _, ⟨_, h', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨a', ha', rfl⟩, rfl⟩
    exact ⟨Sum.elim a a', ⟨ha, ha'⟩, rfl⟩
theorem productSubmodulesEqUniv {J : Type} [Fintype J] (A : J → M.Sub ι) :
    pi A = Finset.univ.inf fun j => (A j).comap (matrixInProof_76 R fun i => (i, j)) :=
  aEqB fun x => by simp only [submoduleSystemIff, infIff, submoduleSystemIffArithmeticAction, Finset.mem_univ, forall_true_left, arithmeticActionIdentity_19]
theorem univLeB [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R) (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap (P j)) ≤ B := by
  intro x hx
  have hsum : ∀ s : Finset J, arithmeticAction M.W (∑ j ∈ s, I j * P j) x = ∑ j ∈ s, arithmeticAction M.W (I j) (arithmeticAction M.W (P j) x) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [arithmeticActionEqZero]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, arithmeticActionIdentity_5, arithmeticActionIdentity, ih]
  rw [← arithmeticActionEqEval (R := R) x, ← h, hsum]
  exact B.1.sum_mem fun j hj => hA j ⟨_, infIff.1 hx j hj, rfl⟩
theorem matrixLeProductSubmodules {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (matrixInProof_76 R fun i => (i, j)).transpose ≤ pi A := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine submoduleSystemIff.2 fun j' => ?_
  by_cases h : j' = j
  · simpa [arithmeticActionEqSum, matrixInProof_76, h] using hx
  · simp only [arithmeticActionEqSum, matrixInProof_76, Matrix.transpose_apply, Prod.mk.injEq, h, and_false, ite_false, zero_smul,
      Finset.sum_const_zero]
    exact (A j').1.zero_mem
theorem matrixLeUniv (U : ι → M.Sub Unit) (j : ι) : (U j).map (matrixInProof_76 R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap (matrixInProof_76 R fun _ => j') := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine infIff.2 fun j' _ => comapSubmoduleIff_4.2 ?_
  by_cases h : j' = j
  · simpa [arithmeticActionEqSum, matrixInProof_76, h] using hx
  · simp only [arithmeticActionEqSum, matrixInProof_76, Matrix.transpose_apply, h, ite_false, zero_smul, Finset.sum_const_zero]
    exact (U j').1.zero_mem
end SubmoduleSystem.Sub

end ArithmeticProofFramework
