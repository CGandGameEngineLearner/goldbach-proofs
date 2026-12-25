module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Trunc

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}
open SubmoduleSystem SubmoduleSystem.Sub

section ElimRowCondition
variable {u : Matrix (Fin 2) (Fin 2) K}

private def distBound_6 (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (rowPolynomial u 0 ^ (j : ℕ) * rowPolynomial u 1 ^ (e - 1 - j)).coeff i

private theorem coeffIdentity_195 (hu : u 0 1 = 0) (i j n : ℕ) : (rowPolynomial u 0 ^ j * rowPolynomial u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (rowPolynomial u 1 ^ n).coeff (i - j) else 0 := by
  rw [rowPolynomial, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem truncEqDistBound (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symPowMatrix u e = distBound_6 u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, symPowMatrix, distBound_6]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [symPowMatrix, coeffIdentity_195 hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem distBoundNeZero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (distBound_6 u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [distBound_6, coeffIdentity_195 hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [distBound_6, coeffIdentity_195 hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [rowPolynomial] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem distBoundBound_6 (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (piSubspace fun i : Fin q => X i).map (distBound_6 u q e) ≤ piSubspace fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (iffEquivIdentity _ _).2 fun i => ?_
  have sum : (fun _ : Unit => arithmeticAction M.W (distBound_6 u q e) x i) = ∑ j, distBound_6 u q e i j • fun _ : Unit => x j := by
    funext _
    simp [arithmeticActionEqSum]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((iffEquivIdentity _ _).1 hx j))
  · rw [distBound_6, coeffIdentity_195 hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem mulBoundInProof_168 (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.truncInProof (u * g) q X ≤ 𝔟.truncInProof g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotoneGtComapSubmodule hg' q
  rw [SaturatedFamily.truncInProof, inf_comm, SaturatedFamily.supportMemIdeal, CompleteRankLattice.infLeInfLeftRelBoundEq mono.directed_le]
  refine (CompleteRankLattice.isLUBGt (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (RealValuedLattice.strictMonotoneLe (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : SubmoduleSystem.Sub.comap (M := M.toSubmoduleSystem) (distBound_6 u q (max e q)) ⊥ = ⊥ :=
    comapSubmoduleEqBot (Matrix.nonsing_inv_mul _ (distBoundNeZero hu hd q _).isUnit)
  rw [FiniteMassSubmoduleSystem.subCardEq, ← FiniteMassSubmoduleSystem.subInfBotEq ker, SaturatedFamily.truncInProof, inf_comm (𝔟.supportMemIdeal g q)]
  refine RealValuedLattice.strictMonotoneLe ((leInfInfLeLeftLe _ _ _).trans (inf_le_inf (distBoundBound_6 hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.hIdentity, ← truncEqDistBound hu (le_max_right e q), ← Sub.hIdentity, matrixIdentity_16, ← Sub.comapEqV]
  exact Sub.monoIdentity _ (comapSubmoduleLeB _ _)

private theorem matrixNonsingInvMulCancelRightLe (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X ≤ 𝔟.truncInProof g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact mulBoundInProof_168 𝔟 hg hu hd q hX

theorem SaturatedFamily.hgMatrixEq_3 (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.truncInProof g' q X = 𝔟.truncInProof g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (matrixNonsingInvMulCancelRightLe 𝔟 hg hg' h q hX)
    (matrixNonsingInvMulCancelRightLe 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end ElimRowCondition

theorem appIdentity_25 {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (piSubspace A) = piSubspace (M := N) fun j => φ.app Unit (A j) := by
  simp only [piSubspace, ← Finset.inf_univ_eq_iInf, φ.appEqInf]
  exact congrArg _ (funext fun j => φ.app_comap _ _)

theorem SaturatedFamily.appMatrix_4 (𝔟 : SaturatedFamily M) {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).truncInProof g q (fun i => φ.app Unit (X i)) = 𝔟.truncInProof g q X := by
  rw [SaturatedFamily.truncInProof, SaturatedFamily.truncInProof, 𝔟.appIdentity_22 φ hφ, ← appIdentity_25 φ fun i : Fin q => X i, ← φ.appIdentity, appISupCongr φ hφ]

private theorem addLtTop {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem frameIff {p m : ℕ} (a : GradedFamily M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, addLtTop j r⟩) ∈ (a m).1 := by
  rw [GradedFamily.pull, FiniteMassSubmoduleSystem.iffIInfLeOfFinite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (arithmeticAction M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, addLtTop j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [arithmeticActionIdentity_10 (fun j => ⟨p * j + r, addLtTop j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem SaturatedFamily.pullEqSum (𝔟 : SaturatedFamily M) (Λ : Frobenius K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).truncInProof (toZeroMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.truncInProof (toZeroMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, addLtTop j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SaturatedFamily.truncInProof]
  rw [← FiniteMassSubmoduleSystem.submoduleSystemEqSum, ← FiniteMassSubmoduleSystem.comapSubmoduleSel e, 𝔟.pullEqFam]
  congr 1
  refine aEqB fun x => ?_
  rw [comapSubmoduleIff_2, Sub.submoduleSystemIff]
  simp only [Sub.iffIff, frameIff, iffEquivIdentity, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, addLtTop j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end BinaryForms
end ArithmeticProofFramework
