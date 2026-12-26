import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.NormTrace
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M02
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M03

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M04.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.FamInv
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset UpperHalfPlane
open scoped MatrixGroups ModularForm
theorem jj_eq_denom_an3 (σ : SL(2,ℤ)) (τ : ℂ) :
    denom (Matrix.SpecialLinearGroup.toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) σ))
      τ = jj (σ : Mat2) τ := by
  simp [denom, jj]
theorem coe_smul_SL_an3 (σ : SL(2,ℤ)) (τ : ℍ) : ((σ • τ : ℍ) : ℂ) = mob (σ : Mat2) τ := by
  unfold mob jj
  simp [UpperHalfPlane.specialLinearGroup_apply]
theorem slash_apply_SL_an3 (w : ℕ) (h : ℍ → ℂ) (σ : SL(2,ℤ)) (τ : ℍ) :
    (h ∣[-(w:ℤ)] σ) τ = h (σ • τ) * (jj (σ : Mat2) (τ : ℂ)) ^ w := by
  rw [ModularForm.SL_slash_apply, jj_eq_denom_an3]
  simp
theorem det_SL_an3 (σ : SL(2,ℤ)) : (σ : Mat2).det = 1 := σ.2
theorem mob_im_SL_an3 (σ : SL(2,ℤ)) {z : ℂ} (hz : 0 < z.im) : 0 < (mob (σ : Mat2) z).im :=
  mob_im (by rw [det_SL_an3]; exact one_pos) hz
abbrev IsPrimAn3 (N : ℕ) (x : PVec N) : Prop := addOrderOf x = N
theorem isPrim_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N} (hx : IsPrimAn3 N x) :
    IsPrimAn3 N (rowAct N x (σ : Mat2)) := by
  unfold IsPrimAn3 at *
  rw [addOrderOf_rowAct_an3 N x (det_SL_an3 σ), hx]
theorem isPrim_of_rowAct_an3 {N : ℕ} (σ : SL(2,ℤ)) {x : PVec N}
    (hx : IsPrimAn3 N (rowAct N x (σ : Mat2))) : IsPrimAn3 N x := by
  unfold IsPrimAn3 at *
  rwa [addOrderOf_rowAct_an3 N x (det_SL_an3 σ)] at hx
theorem actF_fiber_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) (Φ : PVec N → ℂ → ℂ)
    (x : PVec N) (z : ℂ) :
    actF N w (σ : Mat2) Φ (rowAct N x (σ : Mat2)) z = jj (σ : Mat2) z ^ w * Φ x (mob (σ : Mat2) z) := by
  classical
  unfold actF
  have : (Finset.univ.filter fun x' : PVec N => rowAct N x' (σ : Mat2) = rowAct N x (σ : Mat2)) =
      {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have := congrArg (fun v => rowAct N v (σ : Mat2).adjugate) h
      simpa [rowAct_adjugate_an3 N _ (det_SL_an3 σ)] using this
    · rintro rfl; rfl
  rw [this, Finset.sum_singleton]
theorem actF_congr_an3 (N : ℕ) [NeZero N] (w : ℕ) (σ : SL(2,ℤ)) {Ψ Ψ' : PVec N → ℂ → ℂ}
    (h : ∀ u, IsPrimAn3 N u → ∀ z : ℂ, 0 < z.im → Ψ u z = Ψ' u z)
    {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    actF N w (σ : Mat2) Ψ y z = actF N w (σ : Mat2) Ψ' y z := by
  unfold actF
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : rowAct N u (σ : Mat2) = y := by simpa using hu
  have : IsPrimAn3 N u := isPrim_of_rowAct_an3 σ (by rw [hu']; exact hy)
  rw [h u this _ (mob_im_SL_an3 σ hz)]
theorem actF_one_an3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (y : PVec N) (z : ℂ) :
    actF N w (1 : SL(2,ℤ)) Φ y z = Φ y z := by
  have := actF_fiber_an3 N w (1 : SL(2,ℤ)) Φ y z
  simpa [rowAct_one_an3, jj, mob] using this
def FamInvAn3 (N : ℕ) [NeZero N] (w : ℕ) (Φ : PVec N → ℂ → ℂ) (σ : SL(2,ℤ)) : Prop :=
  ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w (σ : Mat2) Φ y z = Φ y z
theorem FamInvAn3.mul_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ τ : SL(2,ℤ)}
    (h1 : FamInvAn3 N w Φ σ) (h2 : FamInvAn3 N w Φ τ) : FamInvAn3 N w Φ (σ * τ) := by
  intro y hy z hz
  rw [Matrix.SpecialLinearGroup.coe_mul,
    actF_mul_an3 N w (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz,
    actF_congr_an3 N w τ (Ψ' := Φ) (fun u hu z hz => h1 u hu z hz) hy hz]
  exact h2 y hy z hz
theorem FamInvAn3.inv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) : FamInvAn3 N w Φ σ⁻¹ := by
  intro y hy z hz
  have key := actF_mul_an3 N w (M := (σ : Mat2)) (M' := ((σ⁻¹ : SL(2,ℤ)) : Mat2))
    (by rw [det_SL_an3]; exact one_pos) (by rw [det_SL_an3]; exact one_pos) Φ y hz
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel] at key
  have := actF_one_an3 N w Φ y z
  rw [Matrix.SpecialLinearGroup.coe_one] at key
  have e : actF N w (1 : Mat2) Φ y z = Φ y z := by
    simpa using actF_one_an3 N w Φ y z
  rw [e] at key
  rw [key]
  exact (actF_congr_an3 N w σ⁻¹ (fun u hu z hz => h u hu z hz) hy hz).symm
theorem famInv_of_gen_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS Φ y z = Φ y z)
    (hT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT Φ y z = Φ y z)
    (σ : SL(2,ℤ)) : FamInvAn3 N w Φ σ := by
  have hσ : σ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have : ((ModularGroup.S : SL(2,ℤ)) : Mat2) = matS := by
        rw [ModularGroup.coe_S]; rfl
      intro y hy z hz; rw [this]; exact hS y hy z hz
    · have : ((ModularGroup.T : SL(2,ℤ)) : Mat2) = matT := by
        rw [ModularGroup.coe_T]; rfl
      intro y hy z hz; rw [this]; exact hT y hy z hz
  | one => intro y hy z hz; exact actF_one_an3 N w Φ y z
  | mul a b _ _ ha hb => exact ha.mul_an3 hb
  | inv a _ ha => exact ha.inv_an3
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Neg
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem slash_hfun_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ) (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) (τ : ℍ) :
    ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) τ = Φ (rowAct N x (σ : Mat2)) τ := by
  rw [slash_apply_SL_an3, coe_smul_SL_an3, mul_comm, ← actF_fiber_an3 N w σ Φ x τ]
  exact hinv σ _ (isPrim_rowAct_an3 σ hx) τ τ.2
theorem rowAct_Gamma_an3 {N : ℕ} (σ : SL(2,ℤ)) (hσ : σ ∈ Gamma N) (x : PVec N) :
    rowAct N x (σ : Mat2) = x := by
  rw [Gamma_mem] at hσ
  obtain ⟨h00, h01, h10, h11⟩ := hσ
  funext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h00, h01, h10, h11]
theorem isBoundedAtImInfty_famInv_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) (σ : SL(2,ℤ)) :
    IsBoundedAtImInfty (((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ)) := by
  have : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) = fun τ : ℍ => Φ (rowAct N x (σ : Mat2)) τ :=
    funext (slash_hfun_an3 hinv x hx σ)
  rw [this, UpperHalfPlane.isBoundedAtImInfty_iff]
  obtain ⟨A, B, h⟩ := hbdd _ (isPrim_rowAct_an3 σ hx)
  exact ⟨B, A, fun τ hτ => h τ τ.2 hτ⟩
theorem family_neg_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hinv : ∀ σ, FamInvAn3 N w Φ σ)
    (hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (Φ x) {z | 0 < z.im})
    (hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖Φ x z‖ ≤ B)
    (x : PVec N) (hx : IsPrimAn3 N x) :
    (0 < w → ∀ z : ℂ, 0 < z.im → Φ x z = 0) ∧
      (w = 0 → ∃ c, ∀ z : ℂ, 0 < z.im → Φ x z = c) := by
  have mk : ∀ k : ℤ, k = -(w:ℤ) →
      ∃ F : ModularForm ((Gamma N : Subgroup SL(2,ℤ)) : Subgroup (GL (Fin 2) ℝ)) k,
        ∀ τ : ℍ, F τ = Φ x τ := by
    intro k hk
    subst hk
    refine ⟨
      { toFun := fun τ : ℍ => Φ x τ
        slash_action_eq' := by
          rintro γ ⟨σ, hσ, rfl⟩
          have e : ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ σ) =
              ((fun τ : ℍ => Φ x τ) ∣[-(w:ℤ)] σ) := (ModularForm.SL_slash _ _).symm
          rw [e]
          funext τ
          rw [slash_hfun_an3 hinv x hx σ τ, rowAct_Gamma_an3 σ hσ]
        holo' := by
          rw [UpperHalfPlane.mdifferentiable_iff]
          refine (hhol x hx).congr fun z hz => ?_
          simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
        bdd_at_cusps' := by
          intro c hc
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          rw [OnePoint.isBoundedAt_iff_exists_SL2Z hc]
          obtain ⟨g, hg⟩ := isCusp_SL2Z_iff'.mp hc
          exact ⟨g, hg.symm, isBoundedAtImInfty_famInv_an3 hinv hbdd x hx g⟩ }, fun _ => rfl⟩
  constructor
  · intro hw z hz
    obtain ⟨F, hF⟩ := mk (-(w:ℤ)) rfl
    have h0 := ModularForm.isZero_of_neg_weight (k := -(w:ℤ)) (by omega) F
    have := DFunLike.congr_fun h0 ⟨z, hz⟩
    rw [hF] at this
    simpa using this
  · intro hw
    subst hw
    obtain ⟨F, hF⟩ := mk 0 (by simp)
    obtain ⟨c, hc⟩ := ModularForm.eq_const_of_weight_zero F
    refine ⟨c, fun z hz => ?_⟩
    have := congrFun hc ⟨z, hz⟩
    rw [hF] at this
    simpa using this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.PolyCompat
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem eval_polyActW_an3 (w : ℕ) (M : Mat2) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) {z : ℂ}
    (hj : jj M z ≠ 0) :
    (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · have := (mem_degreeLT.mp hP); exact (natDegree_lt_iff_degree_lt h0).mpr this
  have e : (polyActW w M P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e, eval_finsetSum, Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hjj : jj M z = (M 1 0 : ℂ) * z + M 1 1 := rfl
  simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mob, div_pow]
  rw [← hjj]
  have : jj M z ^ w = jj M z ^ (w - i) * jj M z ^ i := by
    rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp
theorem actF_poly_an3 (N : ℕ) [NeZero N] (w : ℕ) {M : Mat2} (hM : 0 < M.det) (Q : FunN N)
    (hQ : ∀ x, Q x ∈ degreeLT ℂ (w + 1)) (y : PVec N) {z : ℂ} (hz : 0 < z.im) :
    actF N w M (fun x z => (Q x).eval z) y z = (actN N w M Q y).eval z := by
  have hj : jj M z ≠ 0 := jj_ne_zero hM hz
  unfold actF
  show _ = (∑ x ∈ Finset.univ.filter fun x : PVec N => rowAct N x M = y, polyActW w M (Q x)).eval z
  rw [eval_finsetSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eval_polyActW_an3 w M (hQ x) hj]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.InjectAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
open scoped MatrixGroups
theorem polyActW_one_an3 (w : ℕ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · exact (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp hP)
  have e : (polyActW w 1 P) = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C ((1 : Mat2) 0 0 : ℂ) * X + C ((1 : Mat2) 0 1 : ℂ)) ^ i *
      (C ((1 : Mat2) 1 0 : ℂ) * X + C ((1 : Mat2) 1 1 : ℂ)) ^ (w - i) := rfl
  rw [e]
  conv_rhs => rw [Polynomial.as_sum_range' P (w + 1) hdeg]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [← Polynomial.C_mul_X_pow_eq_monomial]
theorem algActN_S_an3 (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : ∀ v, Q v ∈ degreeLT ℂ (w + 1)) :
    algActN N w (hk matS - 1) Q = actN N w matS Q - Q := by
  have hne : matS ≠ (1 : Mat2) := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [matS] at this
  have hsupp : (hk matS - 1 : HeckeAlg).coeff.support ⊆ {matS, 1} := by
    intro M hM
    by_contra hM'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hM'
    apply Finsupp.mem_support_iff.mp hM
    simp [hk, MonoidAlgebra.of_apply, hM'.1, hM'.2, MonoidAlgebra.one_def]
  have e : algActN N w (hk matS - 1) =
      ∑ M ∈ ({matS, 1} : Finset Mat2), ((hk matS - 1 : HeckeAlg).coeff M : ℂ) • actN N w M := by
    unfold algActN
    refine Finset.sum_subset hsupp fun M _ hM => ?_
    rw [Finsupp.notMem_support_iff.mp hM]; simp
  rw [e, Finset.sum_pair hne]
  have c1 : ((hk matS - 1 : HeckeAlg).coeff matS : ℂ) = 1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne]
  have c2 : ((hk matS - 1 : HeckeAlg).coeff 1 : ℂ) = -1 := by
    simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.one_def, hne.symm]
  rw [c1, c2]
  funext y
  have h1 : actN N w 1 Q y = Q y := by
    have hf : (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y) = {y} := by
      ext x; simp [rowAct_one_an3]
    show ∑ x ∈ (Finset.univ.filter fun x : PVec N => rowAct N x 1 = y), polyActW w 1 (Q x) = Q y
    rw [hf, Finset.sum_singleton, polyActW_one_an3 w (hQ y)]
  simp [h1, sub_eq_add_neg]
theorem actF_add_an3 (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ Ψ : PVec N → ℂ → ℂ) (y : PVec N)
    (z : ℂ) : actF N w M (fun x z => Φ x z + Ψ x z) y z = actF N w M Φ y z + actF N w M Ψ y z := by
  unfold actF
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring
theorem FamInvAn3.pow_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ} {σ : SL(2,ℤ)}
    (h : FamInvAn3 N w Φ σ) (n : ℕ) : FamInvAn3 N w Φ (σ ^ n) := by
  induction n with
  | zero => intro y hy z hz; simpa using actF_one_an3 N w Φ y z
  | succ n ih => rw [pow_succ]; exact ih.mul_an3 h
theorem periodic_of_famInv_T_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (h : FamInvAn3 N w Φ ModularGroup.T) {y : PVec N} (hy : IsPrimAn3 N y) {z : ℂ} (hz : 0 < z.im) :
    Φ y (z + N) = Φ y z := by
  have h1 := (h.pow_an3 N) y hy z hz
  have hT : (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = !![1, (N : ℤ); 0, 1] := by
    have := ModularGroup.coe_T_zpow (N : ℤ)
    simpa using this
  have hrow : rowAct N y (((ModularGroup.T ^ N : SL(2,ℤ))) : Mat2) = y := by
    rw [hT]
    funext i
    fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h2 := actF_fiber_an3 N w (ModularGroup.T ^ N) Φ y z
  rw [hrow] at h2
  rw [h2] at h1
  rw [hT] at h1
  simpa [jj, mob] using h1
theorem const_of_periodic_an3 (P : ℂ[X]) (N : ℕ) (hN : 0 < N)
    (h : ∀ z : ℂ, 0 < z.im → P.eval (z + N) = P.eval z) : ∃ c, P = C c := by
  refine ⟨P.eval Complex.I, ?_⟩
  have key : ∀ n : ℕ, P.eval (Complex.I + (n * N : ℕ)) = P.eval Complex.I := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have him : 0 < (Complex.I + ((n * N : ℕ) : ℂ)).im := by simp
      have := h _ him
      rw [← ih, ← this]
      congr 1
      push_cast
      ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => Complex.I + ((n * N : ℕ) : ℂ))
  · intro a b hab
    have := add_left_cancel hab
    have h2 : a * N = b * N := by exact_mod_cast this
    exact Nat.eq_of_mul_eq_mul_right hN h2
  · intro n
    have := key n
    simpa using this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Inject
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open scoped MatrixGroups ModularForm
theorem isPrim_e0_an3 (N : ℕ) [NeZero N] (hN : 2 ≤ N) : IsPrimAn3 N (![0, 1] : PVec N) := by
  have hN0 : 0 < N := by omega
  unfold IsPrimAn3
  rw [addOrderOf_eq_iff hN0]
  refine ⟨?_, fun m hm hm0 h => ?_⟩
  · funext i
    fin_cases i <;> simp
  · have := congrFun h 1
    simp only [Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, nsmul_eq_mul, mul_one,
      Pi.zero_apply] at this
    have hd := (ZMod.natCast_eq_zero_iff m N).mp (by simpa using this)
    exact absurd (Nat.le_of_dvd hm0 hd) (by omega)
theorem famInv_T_of_an3 {N : ℕ} [NeZero N] {w : ℕ} {Φ : PVec N → ℂ → ℂ}
    (hT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT Φ y z = Φ y z) :
    FamInvAn3 N w Φ ModularGroup.T := by
  have : ((ModularGroup.T : SL(2,ℤ)) : Mat2) = matT := by rw [ModularGroup.coe_T]; rfl
  intro y hy z hz; rw [this]; exact hT y hy z hz
theorem eichFam_not_coboundary (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (hf : f ≠ 0) (Q : FunN N) (hQ : Q ∈ IndT N w) :
    ¬ ∀ x : PVec N, addOrderOf x = N → ∀ z : ℂ, 0 < z.im →
      eichFam N w f x z - actF N w matS (eichFam N w f) x z =
        (algActN N w (hk matS - 1) Q x).eval z := by
  intro H
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  have hQV : ∀ v, Q v ∈ degreeLT ℂ (w + 1) := fun v => (hQ.1 v).1
  have hQT : actN N w matT Q = Q := by
    have := LinearMap.mem_ker.mp hQ.2
    simpa [sub_eq_zero] using this
  set F := eichFam N w f with hF
  have hdata : ∀ x : PVec N, ExpDecayAn3 (famF N ((w:ℤ) + 2) f x) ∧
      DifferentiableOn ℂ (famF N ((w:ℤ) + 2) f x) UHPAn3 := fun x =>
    slash_cuspForm_an3 N hk f (liftSL N x)
  let G : PVec N → ℂ → ℂ := fun x z => F x z + (Q x).eval z
  have hFT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT F y z = F y z :=
    fun y hy z hz => actF_T_eichFam N w f y hy z hz
  have hdetS : 0 < matS.det := by simp [matS, Matrix.det_fin_two]
  have hdetT : 0 < matT.det := by simp [matT, Matrix.det_fin_two]
  have hGS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS G y z = G y z := by
    intro y hy z hz
    have h1 : actF N w matS G y z = actF N w matS F y z + (actN N w matS Q y).eval z := by
      rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
        actF_poly_an3 N w hdetS Q hQV y hz]
    have h2 := H y hy z hz
    rw [algActN_S_an3 N w hQV] at h2
    simp only [LinearMap.sub_apply, Pi.sub_apply, eval_sub] at h2
    rw [h1]
    show _ = F y z + (Q y).eval z
    linear_combination (-1 : ℂ) * h2
  have hGT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT G y z = G y z := by
    intro y hy z hz
    rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
      actF_poly_an3 N w hdetT Q hQV y hz, hQT, hFT y hy z hz]
  have hinv : ∀ σ, FamInvAn3 N w G σ := famInv_of_gen_an3 hGS hGT
  have hFinvT : FamInvAn3 N w F ModularGroup.T := famInv_T_of_an3 hFT
  have hQconst : ∀ x, IsPrimAn3 N x → ∃ c, Q x = C c := by
    intro x hx
    refine const_of_periodic_an3 (Q x) N (NeZero.pos N) fun z hz => ?_
    have h1 := periodic_of_famInv_T_an3 (hinv ModularGroup.T) hx hz
    have h2 := periodic_of_famInv_T_an3 hFinvT hx hz
    simp only [G] at h1
    linear_combination h1 - h2
  have hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (G x) UHPAn3 := by
    intro x hx
    exact (differentiableOn_eich_an3 (hdata x).2 (hdata x).1 w).add
      (Polynomial.differentiable _).differentiableOn
  have hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖G x z‖ ≤ B := by
    intro x hx
    obtain ⟨B1, hB1⟩ := norm_eich_le_an3 (hdata x).1 w
    obtain ⟨c, hc⟩ := hQconst x hx
    refine ⟨1, B1 + ‖c‖, fun z hz hz1 => ?_⟩
    calc ‖G x z‖ ≤ ‖F x z‖ + ‖(Q x).eval z‖ := norm_add_le _ _
      _ ≤ B1 + ‖c‖ := by
        rw [hc, eval_C]
        exact add_le_add (hB1 z hz1) le_rfl
  have hx0 := isPrim_e0_an3 N (by omega)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z : ℂ, 0 < z.im → G ![0, 1] z = c := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact (family_neg_an3 hinv hhol hbdd _ hx0).2 h0
    · exact ⟨0, (family_neg_an3 hinv hhol hbdd _ hx0).1 h0⟩
  set x0 : PVec N := ![0, 1] with hx0def
  have hP : (C c - Q x0).natDegree ≤ w := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : Q x0 = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (hQV x0))
      omega
  have hzero := eich_poly_zero_an3 (hdata x0).2 (hdata x0).1 w (C c - Q x0) hP (fun z hz => by
    have := hc z hz
    show F x0 z = _
    simp only [G] at this
    rw [eval_sub, eval_C]
    linear_combination this)
  have hσ : liftSL N x0 ∈ Gamma0 N := by
    rw [Gamma0_mem]
    have := liftSL_spec_an3 N x0 hx0 0
    simpa [hx0def] using this
  apply hf
  refine DFunLike.ext _ _ fun τ => ?_
  have h1 := hzero τ τ.2
  have h2 : famF N ((w:ℤ) + 2) f x0 τ = f τ := by
    unfold famF
    rw [dite_eq_left τ.2, slash_eq_of_mem_Gamma0_an3 f _ hσ]
  rw [h2] at h1
  simpa using h1
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.EichlerGamma1Inject
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
open RamanujanPeterssonGeneral
open scoped MatrixGroups ModularForm
theorem eichFam₁_not_coboundary (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2)) (hf : f ≠ 0) (Q : FunN N) (hQ : Q ∈ IndTParity N w) :
    ¬ ∀ x : PVec N, addOrderOf x = N → ∀ z : ℂ, 0 < z.im →
      eichFam₁ N w f x z - actF N w matS (eichFam₁ N w f) x z =
        (algActN N w (hk matS - 1) Q x).eval z := by
  intro H
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by positivity
  have hQV : ∀ v, Q v ∈ degreeLT ℂ (w + 1) := fun v => (hQ.1 v).1
  have hQT : actN N w matT Q = Q := by
    have := LinearMap.mem_ker.mp hQ.2
    simpa [sub_eq_zero] using this
  set F := eichFam₁ N w f with hF
  have hdata : ∀ x : PVec N, ExpDecayAn3 (famF₁ N ((w:ℤ) + 2) f x) ∧
      DifferentiableOn ℂ (famF₁ N ((w:ℤ) + 2) f x) UHPAn3 := fun x =>
    slash_cuspForm_gamma1 N hk f (liftSL N x)
  let G : PVec N → ℂ → ℂ := fun x z => F x z + (Q x).eval z
  have hFT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT F y z = F y z :=
    fun y hy z hz => actF_T_eichFam₁ N w f y hy z hz
  have hdetS : 0 < matS.det := by simp [matS, Matrix.det_fin_two]
  have hdetT : 0 < matT.det := by simp [matT, Matrix.det_fin_two]
  have hGS : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matS G y z = G y z := by
    intro y hy z hz
    have h1 : actF N w matS G y z = actF N w matS F y z + (actN N w matS Q y).eval z := by
      rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
        actF_poly_an3 N w hdetS Q hQV y hz]
    have h2 := H y hy z hz
    rw [algActN_S_an3 N w hQV] at h2
    simp only [LinearMap.sub_apply, Pi.sub_apply, eval_sub] at h2
    rw [h1]
    show _ = F y z + (Q y).eval z
    linear_combination (-1 : ℂ) * h2
  have hGT : ∀ y, IsPrimAn3 N y → ∀ z : ℂ, 0 < z.im → actF N w matT G y z = G y z := by
    intro y hy z hz
    rw [show G = fun x z => F x z + (Q x).eval z from rfl, actF_add_an3,
      actF_poly_an3 N w hdetT Q hQV y hz, hQT, hFT y hy z hz]
  have hinv : ∀ σ, FamInvAn3 N w G σ := famInv_of_gen_an3 hGS hGT
  have hFinvT : FamInvAn3 N w F ModularGroup.T := famInv_T_of_an3 hFT
  have hQconst : ∀ x, IsPrimAn3 N x → ∃ c, Q x = C c := by
    intro x hx
    refine const_of_periodic_an3 (Q x) N (NeZero.pos N) fun z hz => ?_
    have h1 := periodic_of_famInv_T_an3 (hinv ModularGroup.T) hx hz
    have h2 := periodic_of_famInv_T_an3 hFinvT hx hz
    simp only [G] at h1
    linear_combination h1 - h2
  have hhol : ∀ x, IsPrimAn3 N x → DifferentiableOn ℂ (G x) UHPAn3 := by
    intro x hx
    exact (differentiableOn_eich_an3 (hdata x).2 (hdata x).1 w).add
      (Polynomial.differentiable _).differentiableOn
  have hbdd : ∀ x, IsPrimAn3 N x → ∃ A B : ℝ, ∀ z : ℂ, 0 < z.im → A ≤ z.im → ‖G x z‖ ≤ B := by
    intro x hx
    obtain ⟨B1, hB1⟩ := norm_eich_le_an3 (hdata x).1 w
    obtain ⟨c, hc⟩ := hQconst x hx
    refine ⟨1, B1 + ‖c‖, fun z hz hz1 => ?_⟩
    calc ‖G x z‖ ≤ ‖F x z‖ + ‖(Q x).eval z‖ := norm_add_le _ _
      _ ≤ B1 + ‖c‖ := by
        rw [hc, eval_C]
        exact add_le_add (hB1 z hz1) le_rfl
  have hx0 := isPrim_e0_an3 N (by omega)
  obtain ⟨c, hc⟩ : ∃ c, ∀ z : ℂ, 0 < z.im → G ![0, 1] z = c := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · exact (family_neg_an3 hinv hhol hbdd _ hx0).2 h0
    · exact ⟨0, (family_neg_an3 hinv hhol hbdd _ hx0).1 h0⟩
  set x0 : PVec N := ![0, 1] with hx0def
  have hP : (C c - Q x0).natDegree ≤ w := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : Q x0 = 0
    · simp [h0]
    · have := (natDegree_lt_iff_degree_lt h0).mpr (mem_degreeLT.mp (hQV x0))
      omega
  have hzero := eich_poly_zero_an3 (hdata x0).2 (hdata x0).1 w (C c - Q x0) hP (fun z hz => by
    have := hc z hz
    show F x0 z = _
    simp only [G] at this
    rw [eval_sub, eval_C]
    linear_combination this)
  have hslash : (⇑f ∣[((w : ℤ) + 2)] liftSL N x0) = ⇑f := by
    have heq : (⇑f ∣[((w : ℤ) + 2)] liftSL N x0) =
        ⇑f ∣[((w : ℤ) + 2)] (1 : SL(2, ℤ)) := by
      refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
      have hr := liftSL_row_an1 hx0
      fin_cases i
      · simpa [hx0def] using congrFun hr 0
      · simpa [hx0def] using congrFun hr 1
    simpa using heq
  apply hf
  refine DFunLike.ext _ _ fun τ => ?_
  have h1 := hzero τ τ.2
  have h2 : famF₁ N ((w:ℤ) + 2) f x0 τ = f τ := by
    unfold famF₁
    rw [dite_eq_left τ.2, hslash]
  rw [h2] at h1
  simpa using h1
theorem Pfam₁_not_mem_CNParity (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hf : f.toCuspForm ≠ 0) :
    Pfam₁ w f ∉ CNParity N w := by
  intro h
  obtain ⟨Q, hQ, hQe⟩ := h
  refine eichFam₁_not_coboundary N hN w f.toCuspForm hf Q hQ
    (fun x hx z hz => ?_)
  rw [Pfam₁_spec w f x hx z hz]
  have heq : algActN N w (hk matS - 1) Q = Pfam₁ w f := hQe
  rw [heq]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ActionAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem polyActW_eq_hom (w : ℕ) (M : Mat2) (P : ℂ[X]) :
    polyActW w M P =
      hom w (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) P := by
  simp only [polyActW, hom_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem hom_polyActW (w : ℕ) (M : Mat2) (s t P : ℂ[X]) :
    hom w s t (polyActW w M P) =
      hom w (C (M 0 0 : ℂ) * s + C (M 0 1 : ℂ) * t) (C (M 1 0 : ℂ) * s + C (M 1 1 : ℂ) * t) P := by
  have hlin : ∀ a b : ℂ, hom 1 s t (C a * X + C b) = C a * s + C b * t := by
    intro a b
    simp [hom_apply, Finset.sum_range_succ, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    ring
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom w M P]
  conv_rhs => rw [hom_apply w _ _ P]
  conv_lhs => rw [hom_apply w _ _ P]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [hom_C_mul]
  have hm := hom_mul i (w - i) s t ((C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    ((C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)]))
    (natDegree_pow_le.trans (by nlinarith [hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)]))
  rw [Nat.add_sub_cancel' (by omega)] at hm
  rw [hm, hom_pow _ _ _ (hdeg _ _), hom_pow _ _ _ (hdeg _ _), hlin, hlin]
set_option maxHeartbeats 600000 in
theorem polyActW_mul (w : ℕ) (M N : Mat2) (P : ℂ[X]) :
    polyActW w (M * N) P = polyActW w N (polyActW w M P) := by
  rw [polyActW_eq_hom w N, hom_polyActW, polyActW_eq_hom w (M * N)]
  have hrow (i : Fin 2) :
      C ((M*N) i 0 : ℂ) * X + C ((M*N) i 1 : ℂ) =
      C (M i 0 : ℂ) * (C (N 0 0 : ℂ) * X + C (N 0 1 : ℂ)) +
      C (M i 1 : ℂ) * (C (N 1 0 : ℂ) * X + C (N 1 1 : ℂ)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, map_add, map_mul]
    ring
  exact congrArg₂ (fun a b => hom w a b P) (hrow 0) (hrow 1)
theorem polyActW_mem (w : ℕ) (M : Mat2) (P : ℂ[X]) : polyActW w M P ∈ degreeLT ℂ (w + 1) := by
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  rw [polyActW_eq_hom, hom_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := w) ?_) (by exact_mod_cast Nat.lt_succ_self w)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_pow_le (p := C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (n := i)
  have h2 := natDegree_pow_le (p := C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) (n := w - i)
  have h3 := hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)
  have h4 := hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)
  have h5 := natDegree_mul_le (p := (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    (q := (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i))
  have h6 : (C (P.coeff i)).natDegree = 0 := natDegree_C _
  have : i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)).natDegree ≤ i := by nlinarith
  have : (w - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)).natDegree ≤ w - i := by nlinarith
  omega
theorem polyActW_one (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w 1 P = P := by
  by_cases hP0 : P = 0
  · subst hP0; simp
  have hd : P.natDegree < w + 1 := by
    rw [mem_degreeLT] at hP
    exact (natDegree_lt_iff_degree_lt hP0).mpr hP
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  simp [polyActW, ← C_mul_X_pow_eq_monomial]
theorem polyActW_neg (w : ℕ) (hw : Even w) (M : Mat2) : polyActW w (-M) = polyActW w M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (w - i)]
  have h10 : (-1 : ℂ[X]) ^ i * (-1) ^ (w - i) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; exact hw.neg_one_pow
  calc _ = C (P.coeff i) * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
        (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (w - i) * ((-1 : ℂ[X]) ^ i * (-1) ^ (w - i)) := by ring
    _ = _ := by rw [h10, mul_one]
theorem matN_mul (N : ℕ) (M M' : Mat2) : matN N (M * M') = matN N M * matN N M' := by
  unfold matN
  exact Matrix.map_mul (f := Int.castRingHom (ZMod N))
theorem matN_one (N : ℕ) : matN N 1 = 1 := by
  unfold matN
  exact Matrix.map_one (Int.castRingHom (ZMod N)) (map_zero _) (map_one _)
theorem matN_neg (N : ℕ) (M : Mat2) : matN N (-M) = -matN N M := by
  ext i j; simp [matN]
theorem rowAct_mul (N : ℕ) (x : PVec N) (M M' : Mat2) :
    rowAct N x (M * M') = rowAct N (rowAct N x M) M' := by
  simp [rowAct, matN_mul, Matrix.vecMul_vecMul]
theorem rowAct_one (N : ℕ) (x : PVec N) : rowAct N x 1 = x := by
  simp [rowAct, matN_one]
theorem rowAct_neg_mat (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N x (-M) = -rowAct N x M := by
  simp [rowAct, matN_neg, Matrix.vecMul_neg]
theorem rowAct_neg_vec (N : ℕ) (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Action
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem actN_apply (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ : FunN N) (y : PVec N) :
    actN N w M Φ y = ∑ x with rowAct N x M = y, polyActW w M (Φ x) := rfl
theorem actN_mul (N : ℕ) [NeZero N] (w : ℕ) (M M' : Mat2) (Φ : FunN N) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  classical
  ext1 y
  rw [actN_apply, actN_apply]
  simp only [actN_apply, map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := {x | rowAct N x (M * M') = y})
    (t := {z | rowAct N z M' = y}) (g := fun x => rowAct N x M)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : rowAct N x M = z
    · simp [h, rowAct_mul, hz, polyActW_mul]
    · simp [h]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx, rowAct_mul]
theorem algActN_eq_sum (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (s : Finset Mat2)
    (h : ξ.coeff.support ⊆ s) :
    algActN N w ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) • actN N w M := by
  unfold algActN
  refine Finset.sum_subset h fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]; simp
theorem rowAct_inj (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective fun x : PVec N => rowAct N x M := by
  have hd : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      unfold matN
      exact (RingHom.map_det (Int.castRingHom (ZMod N)) M).symm
    rw [this]; exact hM
  intro x y h
  have h1 : (matN N M) * (matN N M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have := congrArg (fun z => Matrix.vecMul z (matN N M)⁻¹) h
  simpa [rowAct, Matrix.vecMul_vecMul, h1] using this
theorem rowAct_addOrderOf (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let f : PVec N →+ PVec N :=
    AddMonoidHom.mk' (fun x : PVec N => rowAct N x M) (fun a b => by simp [rowAct, Matrix.add_vecMul])
  exact addOrderOf_injective f (rowAct_inj N M hM) x
theorem actN_neg_mat (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2) (Φ : FunN N)
    (hΦ : ∀ v, Φ (-v) = Φ v) : actN N w (-M) Φ = actN N w M Φ := by
  ext1 y
  rw [actN_apply, actN_apply, polyActW_neg w hw]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec]; rw [rowAct_neg_mat] at hx; exact hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec, rowAct_neg_mat, hx, neg_neg]
  · intro x _; simp
  · intro x _; simp
  · intro x _; rw [hΦ]
theorem algActN_add (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) :
    algActN N w (ξ + etaVar) = algActN N w ξ + algActN N w etaVar := by
  classical
  have hs : (ξ + etaVar).coeff.support ⊆ ξ.coeff.support ∪ etaVar.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActN_eq_sum N w (ξ + etaVar) _ hs, algActN_eq_sum N w ξ (ξ.coeff.support ∪ etaVar.coeff.support)
    Finset.subset_union_left, algActN_eq_sum N w etaVar (ξ.coeff.support ∪ etaVar.coeff.support)
    Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; push_cast; rw [add_smul]
theorem algActN_zero (N : ℕ) [NeZero N] (w : ℕ) : algActN N w 0 = 0 := by
  have := algActN_add N w 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this
theorem algActN_sub (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) :
    algActN N w (ξ - etaVar) = algActN N w ξ - algActN N w etaVar := by
  have := algActN_add N w (ξ - etaVar) etaVar
  rw [sub_add_cancel] at this
  rw [this]; abel
theorem algActN_smul (N : ℕ) [NeZero N] (w : ℕ) (c : ℚ) (ξ : HeckeAlg) :
    algActN N w (c • ξ) = (c : ℂ) • algActN N w ξ := by
  classical
  rw [algActN_eq_sum N w (c • ξ) ξ.coeff.support (by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul)]
  unfold algActN
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]; push_cast; rfl
theorem algActN_hk (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : algActN N w (hk M) = actN N w M := by
  classical
  have hs : (hk M).coeff.support ⊆ {M} := by
    simp only [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [algActN_eq_sum N w _ _ hs, Finset.sum_singleton]
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
theorem algActN_one (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w 1 Φ = Φ := by
  have h1 : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algActN_hk]
  ext1 y
  rw [actN_apply]
  simp [rowAct_one, Finset.filter_eq', polyActW_one w _ (hΦ y).1]
theorem algActN_mul (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (ξ * etaVar) Φ = algActN N w etaVar (algActN N w ξ Φ) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction etaVar using MonoidAlgebra.induction_on with
    | of N' =>
      have : hk M * hk N' = hk (M * N') := (map_mul (MonoidAlgebra.of ℚ Mat2) M N').symm
      rw [this, algActN_hk, algActN_hk, algActN_hk, actN_mul]
    | add x y hx hy =>
      rw [mul_add, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]
theorem actN_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w := by
  refine fun v => ⟨?_, fun h => ?_, ?_⟩
  · rw [actN_apply]
    exact Submodule.sum_mem _ fun x _ => polyActW_mem w M _
  · rw [actN_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x ≠ N := by
      rw [← rowAct_addOrderOf N M hM x, hx]; exact h
    rw [(hΦ x).2.1 hx']; simp
  · rw [actN_apply, actN_apply]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x _; simp
    · intro x _; simp
    · intro x _; rw [(hΦ x).2.2]
theorem algActN_pmEq (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) {ξ etaVar : HeckeAlg} (h : PMEq ξ etaVar)
    (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = algActN N w etaVar Φ := by
  have key : ∀ x ∈ pmSpan, algActN N w x Φ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algActN_sub, algActN_hk, algActN_hk, LinearMap.sub_apply,
        actN_neg_mat N w hw M Φ (fun v => (hΦ v).2.2), sub_self]
    | zero => rw [algActN_zero]; rfl
    | add x y _ _ hx hy => rw [algActN_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [algActN_smul, LinearMap.smul_apply, hx, smul_zero]
  have := key _ h
  rwa [algActN_sub, LinearMap.sub_apply, sub_eq_zero] at this
theorem finiteDimensional_VMod (N : ℕ) [NeZero N] (w : ℕ) : FiniteDimensional ℂ (VMod N w) := by
  haveI : FiniteDimensional ℂ (VN N w) := by
    let f : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
      { toFun := fun Φ v => ⟨Φ.1 v, (Φ.2 v).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    haveI : FiniteDimensional ℂ (degreeLT ℂ (w + 1)) :=
      LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
    refine Module.Finite.of_injective f fun Φ Ψ h => Subtype.ext (funext fun v => ?_)
    exact congrArg Subtype.val (congrFun h v)
  haveI : FiniteDimensional ℂ (WN N w) :=
    Module.Finite.of_injective (Submodule.inclusion (show WN N w ≤ VN N w from fun Φ h => h.1.1))
      (Submodule.inclusion_injective _)
  unfold VMod
  infer_instance
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityAction
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
theorem polyActW_neg_parity (w : ℕ) (M : Mat2) :
    polyActW w (-M) = centralScalar w • polyActW w M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.smul_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (w - i)]
  have hs : (-1 : ℂ[X]) ^ i * (-1) ^ (w - i) = C (centralScalar w) := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    simp [centralScalar]
  rw [smul_eq_C_mul, ← hs]
  ring
theorem actN_neg_mat_parity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Φ : FunN N) (hΦ : ∀ v, Φ (-v) = centralScalar w • Φ v) :
    actN N w (-M) Φ = actN N w M Φ := by
  ext1 y
  rw [actN_apply, actN_apply, polyActW_neg_parity]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec]
    rw [rowAct_neg_mat] at hx
    exact hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec, rowAct_neg_mat, hx, neg_neg]
  · intro x _
    simp
  · intro x _
    simp
  · intro x _
    rw [LinearMap.smul_apply, hΦ, map_smul]
theorem actN_mem_VNParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) : actN N w M Φ ∈ VNParity N w := by
  refine fun v => ⟨?_, fun h => ?_, ?_⟩
  · rw [actN_apply]
    exact Submodule.sum_mem _ fun x _ => polyActW_mem w M _
  · rw [actN_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x ≠ N := by
      rw [← rowAct_addOrderOf N M hM x, hx]
      exact h
    rw [(hΦ x).2.1 hx']
    simp
  · rw [actN_apply, actN_apply, Finset.smul_sum]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [rowAct_neg_vec, hx, neg_neg]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [rowAct_neg_vec, hx]
    · intro x _
      simp
    · intro x _
      simp
    · intro x _
      rw [(hΦ x).2.2, map_smul, smul_smul,
        centralScalar_mul_self, one_smul]
theorem algActN_pmEq_parity (N : ℕ) [NeZero N] (w : ℕ)
    {ξ etaVar : HeckeAlg} (h : PMEq ξ etaVar) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    algActN N w ξ Φ = algActN N w etaVar Φ := by
  have key : ∀ x ∈ pmSpan, algActN N w x Φ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algActN_sub, algActN_hk, algActN_hk, LinearMap.sub_apply,
        actN_neg_mat_parity N w M Φ (fun v => (hΦ v).2.2), sub_self]
    | zero =>
      rw [algActN_zero]
      rfl
    | add x y _ _ hx hy =>
      rw [algActN_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx =>
      rw [algActN_smul, LinearMap.smul_apply, hx, smul_zero]
  have hz := key _ h
  rwa [algActN_sub, LinearMap.sub_apply, sub_eq_zero] at hz
theorem actF_neg_parity (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    actF L w (-M) Ψ y z = actF L w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x _
    rw [hΨ, neg_pow]
    simp only [smul_eq_mul]
    simp only [centralScalar]
    ring
theorem algActF_pmEq_parity (L : ℕ) [NeZero L] (w : ℕ)
    {ξ etaVar : HeckeAlg} (h : PMEq ξ etaVar) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ y z = algActF L w etaVar Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg_parity L w M Ψ hΨ y z) h
theorem actF_parity (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    actF L w M Ψ (-y) z = centralScalar w • actF L w M Ψ y z := by
  rw [actF_def, actF_def, Finset.smul_sum]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
    simp only [smul_eq_mul]
    calc
      jj M z ^ w * Ψ x (mob M z) =
          1 * (jj M z ^ w * Ψ x (mob M z)) := by rw [one_mul]
      _ = (centralScalar w * centralScalar w) *
          (jj M z ^ w * Ψ x (mob M z)) := by
            rw [centralScalar_mul_self]
      _ = centralScalar w *
          (jj M z ^ w * (centralScalar w * Ψ x (mob M z))) := by ring
theorem algActF_parity (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w • Ψ x z)
    (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ (-y) z = centralScalar w • algActF L w ξ Ψ y z := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    rw [algActF_hk, algActF_hk]
    exact actF_parity L w M Ψ hΨ y z
  | add x y hx hy =>
    rw [algActF_add, algActF_add, hx, hy, smul_add]
  | smul r x hx =>
    rw [algActF_smul, algActF_smul, hx]
    ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.PreserveAux
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def matTinv : Mat2 := !![1, -1; 0, 1]
theorem matT_mul_matTinv : matT * matTinv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matT, matTinv, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_matS : matS * matS = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_eq : matS = matTinv * matU := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_matU : matS * matU = matTinv * (matU * matU) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem matS_mul_UU : matS * (matU * matU) = -matTinv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matS, matTinv, matU, Matrix.mul_apply, Fin.sum_univ_two]
theorem hk_mul_hk (a b : Mat2) : hk a * hk b = hk (a * b) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) a b).symm
theorem hk_one_eq : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
theorem algActN_sub_apply (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) (Φ : FunN N) :
    algActN N w (ξ - etaVar) Φ = algActN N w ξ Φ - algActN N w etaVar Φ := by
  rw [algActN_sub, LinearMap.sub_apply]
theorem algActN_add_apply (N : ℕ) [NeZero N] (w : ℕ) (ξ etaVar : HeckeAlg) (Φ : FunN N) :
    algActN N w (ξ + etaVar) Φ = algActN N w ξ Φ + algActN N w etaVar Φ := by
  rw [algActN_add, LinearMap.add_apply]
theorem actN_one_apply (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w 1 Φ = Φ := by
  rw [← algActN_hk, ← hk_one_eq]; exact algActN_one N w Φ hΦ
theorem det_unit_of_coprime (N : ℕ) (m : ℕ) (hm : m.Coprime N) (M : Mat2) (h : M.det = m) :
    IsUnit ((M.det : ℤ) : ZMod N) := by
  rw [h, Int.cast_natCast]
  exact (ZMod.isUnit_iff_coprime m N).mpr hm
theorem algActN_mem_VN_of_supp (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w ξ Φ ∈ VN N w := by
  rw [algActN_eq_sum N w ξ ξ.coeff.support le_rfl, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun M hM => ?_
  rw [LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ (actN_mem_VN N w hw M (det_unit_of_coprime N m hm M (hS M hM)) Φ hΦ)
theorem algActN_sum {ι : Type*} (N : ℕ) [NeZero N] (w : ℕ) (s : Finset ι) (f : ι → HeckeAlg) :
    algActN N w (∑ i ∈ s, f i) = ∑ i ∈ s, algActN N w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [algActN_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, algActN_add, ih]
theorem algActN_heckeInfty_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (heckeInfty m) Φ ∈ VN N w := by
  unfold heckeInfty
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [algActN_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [algActN_hk]
  refine actN_mem_VN N w hw _ ?_ Φ hΦ
  rw [Nat.mem_divisors] at ha
  have : (!![(a : ℤ), (b : ℤ); 0, ((m / a : ℕ) : ℤ)] : Mat2).det = (m : ℤ) := by
    rw [Matrix.det_fin_two_of]
    have := Nat.mul_div_cancel' ha.1
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  exact det_unit_of_coprime N m hm _ this
theorem pScal_det_unit (N s : ℕ) (hs : s.Coprime N) : IsUnit (((pScal s).det : ℤ) : ZMod N) :=
  det_unit_of_coprime N (s * s) (Nat.Coprime.mul_left hs hs) _ (by
    simp [pScal, Matrix.det_fin_two_of])
theorem pScal_commute (s : ℕ) (ξ : HeckeAlg) : hk (pScal s) * ξ = ξ * hk (pScal s) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    rw [hk_mul_hk, hk_mul_hk]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pScal, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | smul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]
theorem algActN_comm_pScal (N : ℕ) [NeZero N] (w : ℕ) (s : ℕ) (ξ : HeckeAlg) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) :
    algActN N w (hk (pScal s)) (algActN N w ξ Φ) = algActN N w ξ (algActN N w (hk (pScal s)) Φ) := by
  rw [← algActN_mul N w ξ _ Φ hΦ, ← algActN_mul N w _ ξ Φ hΦ, pScal_commute]
end RamanujanPeterssonGeneral
end
end
