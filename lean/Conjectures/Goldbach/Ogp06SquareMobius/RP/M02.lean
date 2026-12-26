import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.ModularForms.NormTrace
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M02.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Nebentypus.ParitySymbols
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial
open RamanujanPeterssonGeneral
def centralScalar (w : ℕ) : ℂ := (-1 : ℂ) ^ w
@[simp]
theorem centralScalar_even {w : ℕ} (hw : Even w) :
    centralScalar w = 1 := by
  exact hw.neg_one_pow
@[simp]
theorem centralScalar_mul_self (w : ℕ) :
    centralScalar w * centralScalar w = 1 := by
  simp only [centralScalar, ← pow_add, ← two_mul]
  exact (even_two_mul w).neg_one_pow
def VNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  { carrier := {Φ | ∀ v,
      Φ v ∈ degreeLT ℂ (w + 1) ∧
        (addOrderOf v ≠ N → Φ v = 0) ∧
        Φ (-v) = centralScalar w • Φ v}, add_mem' {Φ Ψ} hΦ hΨ v :=
      ⟨add_mem (hΦ v).1 (hΨ v).1,
        fun h => by simp [(hΦ v).2.1 h, (hΨ v).2.1 h],
        by simp only [Pi.add_apply, (hΦ v).2.2, (hΨ v).2.2, smul_add]⟩
    zero_mem' v := ⟨zero_mem _, fun _ => rfl, by simp⟩
    smul_mem' c {Φ} hΦ v :=
      ⟨Submodule.smul_mem _ c (hΦ v).1,
        fun h => by simp [(hΦ v).2.1 h],
        by
          simp only [Pi.smul_apply, (hΦ v).2.2, smul_smul]
          rw [mul_comm]⟩ }
theorem mem_VNParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ VNParity N w ↔
      ∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
        (addOrderOf v ≠ N → Φ v = 0) ∧
        Φ (-v) = centralScalar w • Φ v :=
  Iff.rfl
def WNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (algActN N w (1 + hk matS)) ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
def IndTParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (actN N w matT - LinearMap.id)
def CNParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (FunN N) :=
  (IndTParity N w).map (algActN N w (hk matS - 1))
def CNWParity (N : ℕ) [NeZero N] (w : ℕ) :
    Submodule ℂ (WNParity N w) :=
  (CNParity N w).comap (WNParity N w).subtype
abbrev VModParity (N : ℕ) [NeZero N] (w : ℕ) :=
  WNParity N w ⧸ CNWParity N w
theorem mem_WNParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ WNParity N w ↔
      Φ ∈ VNParity N w ∧
        algActN N w (1 + hk matS) Φ = 0 ∧
        algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 := by
  rw [WNParity, Submodule.mem_inf, Submodule.mem_inf]
  simp only [LinearMap.mem_ker]
  tauto
theorem mem_IndTParity_iff {N : ℕ} [NeZero N] {w : ℕ} {Φ : FunN N} :
    Φ ∈ IndTParity N w ↔
      Φ ∈ VNParity N w ∧ actN N w matT Φ = Φ := by
  simp [IndTParity, sub_eq_zero]
theorem mem_CNWParity_iff {N : ℕ} [NeZero N] {w : ℕ}
    {Φ : WNParity N w} :
    Φ ∈ CNWParity N w ↔ (Φ : FunN N) ∈ CNParity N w :=
  Iff.rfl
theorem VNParity_eq_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    VNParity N w = VN N w := by
  ext Φ
  rw [mem_VNParity_iff]
  change
    (∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
      (addOrderOf v ≠ N → Φ v = 0) ∧
      Φ (-v) = centralScalar w • Φ v) ↔
    (∀ v, Φ v ∈ degreeLT ℂ (w + 1) ∧
      (addOrderOf v ≠ N → Φ v = 0) ∧ Φ (-v) = Φ v)
  rw [centralScalar_even hw]
  simp
theorem WNParity_eq_WN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    WNParity N w = WN N w := by
  simp only [WNParity, WN, VNParity_eq_VN N w hw]
theorem IndTParity_eq_IndT (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    IndTParity N w = IndT N w := by
  simp only [IndTParity, IndT, VNParity_eq_VN N w hw]
theorem CNParity_eq_CN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) :
    CNParity N w = CN N w := by
  simp only [CNParity, CN, IndTParity_eq_IndT N w hw]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.EichlerGamma1
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset MeasureTheory
open CongruenceSubgroup RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.An4
open scoped MatrixGroups ModularForm
def famF₁ (N : ℕ) (k : ℤ) (f : CuspForm (Gamma1 N) k)
    (x : PVec N) (z : ℂ) : ℂ :=
  if h : 0 < z.im then
    (⇑f ∣[k] liftSL N x) (UpperHalfPlane.mk z h)
  else
    0
def eichFam₁ (N w : ℕ) (f : CuspForm (Gamma1 N) ((w : ℤ) + 2))
    (x : PVec N) : ℂ → ℂ :=
  eich w (famF₁ N ((w : ℤ) + 2) f x)
theorem slash_eq_of_row_gamma1 {N : ℕ} {k : ℤ}
    (f : CuspForm (Gamma1 N) k) (A B : SL(2, ℤ))
    (h : ∀ i, ((A 1 i : ℤ) : ZMod N) = ((B 1 i : ℤ) : ZMod N)) :
    (⇑f ∣[k] A) = ⇑f ∣[k] B := by
  have hmem : A * B⁻¹ ∈ Gamma1 N := by
    rw [Gamma1_mem]
    have h0 := h 0
    have h1 := h 1
    simp only [Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    constructor
    · rw [← h0, ← h1]
      have hd := congrArg (fun n : ℤ => (n : ZMod N))
        (Matrix.SpecialLinearGroup.det_coe A)
      rw [Matrix.det_fin_two] at hd
      push_cast at hd
      linear_combination hd
    constructor
    · rw [h0, h1]
      have hd := congrArg (fun n : ℤ => (n : ZMod N))
        (Matrix.SpecialLinearGroup.det_coe B)
      rw [Matrix.det_fin_two] at hd
      push_cast at hd
      linear_combination hd
    · rw [h0, h1]
      ring
  have hA : A = (A * B⁻¹) * B := by group
  conv_lhs => rw [hA]
  rw [SlashAction.slash_mul]
  congr 1
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq f _
    (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hmem)
private lemma rowAct_matT_gamma1 {N : ℕ} (y : PVec N) :
    rowAct N y matT = ![y 0, y 0 + y 1] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matT, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matT_gamma1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matT = x) = {![x 0, x 1 - x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matT_gamma1]
  constructor
  · intro h
    have h0 : y 0 = x 0 := by simpa using congrFun h 0
    have h1 : y 0 + y 1 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simpa using h0
    · simp [← h1, h0]
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_T_gamma1 {N : ℕ} [NeZero N] {x : PVec N}
    (hx : addOrderOf x = N) :
    addOrderOf (![x 0, x 1 - x 0] : PVec N) = N := by
  let g : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![y 0, y 1 - y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hg : Function.Injective g := by
    intro a b hab
    have h0 : a 0 = b 0 := by simpa [g] using congrFun hab 0
    have h1 : a 1 - a 0 = b 1 - b 0 := by simpa [g] using congrFun hab 1
    ext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]
      rw [h0] at h1
      simpa using h1
  have h := addOrderOf_injective g hg x
  rw [hx] at h
  exact h
private lemma slash_T_apply_gamma1 (h : UpperHalfPlane → ℂ) (k : ℤ)
    (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.T) τ = h ((1 : ℝ) +ᵥ τ) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.T)) (τ : ℂ) = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [UpperHalfPlane.modular_T_smul, hd]
  simp
private lemma T_row_gamma1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.T) 1 0 : ℤ) = L 1 0 ∧
      ((L * ModularGroup.T) 1 1 : ℤ) = L 1 0 + L 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T]
theorem actF_T_eichFam₁ (N : ℕ) [NeZero N] (w : ℕ)
    (f : CuspForm (Gamma1 N) ((w : ℤ) + 2))
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) (hz : 0 < z.im) :
    actF N w matT (eichFam₁ N w f) x z = eichFam₁ N w f x z := by
  set x' : PVec N := ![x 0, x 1 - x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_T_gamma1 hx
  have hslash :
      ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.T) =
        ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_gamma1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := T_row_gamma1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.T) 1 0 : ℤ) : ZMod N) =
        (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.T) 1 1 : ℤ) : ZMod N) =
        (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h'', h2]
      simp [hx']
  have hfam : ∀ τ : ℂ, 0 < τ.im →
      famF₁ N ((w : ℤ) + 2) f x' (τ + 1) =
        famF₁ N ((w : ℤ) + 2) f x τ := by
    intro τ hτ
    have hτ1 : 0 < (τ + 1).im := by simpa using hτ
    simp only [famF₁, dite_eq_left hτ, dite_eq_left hτ1]
    have ht := congrFun hslash (UpperHalfPlane.mk τ hτ)
    rw [slash_T_apply_gamma1] at ht
    have e : UpperHalfPlane.mk (τ + 1) hτ1 =
        (1 : ℝ) +ᵥ UpperHalfPlane.mk τ hτ := by
      ext
      simp [UpperHalfPlane.coe_vadd, add_comm]
    rw [e]
    exact ht
  unfold actF
  rw [fibre_matT_gamma1, Finset.sum_singleton]
  have hj : jj matT z = 1 := by simp [jj, matT]
  have hm : mob matT z = z + 1 := by
    simp only [mob, hj, div_one]
    simp [matT]
  rw [hj, hm, one_pow, one_mul]
  unfold eichFam₁ eich
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hpos : 0 < (z + Complex.I * t).im := by
    have ht0 : (0 : ℝ) < t := ht
    simpa using add_pos_of_pos_of_nonneg hz (by simpa using ht0.le)
  have he := hfam _ hpos
  rw [show z + 1 + Complex.I * t = z + Complex.I * t + 1 by ring, he]
private theorem mul_inv_mem_Gamma0_gamma1 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) :
    γ' * γ⁻¹ ∈ Gamma0 N := by
  rw [Gamma0_mem]
  have he : (γ' * γ⁻¹) 1 0 = γ' 1 0 * γ 1 1 - γ' 1 1 * γ 1 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [he]
  push_cast
  rw [h0, h1]
  ring
private theorem mul_inv_bottom_right_gamma1 (N : ℕ) (γ γ' : SL(2, ℤ)) (u : ZMod N)
    (h0 : ((γ' 1 0 : ℤ) : ZMod N) = u * (γ 1 0 : ℤ))
    (h1 : ((γ' 1 1 : ℤ) : ZMod N) = u * (γ 1 1 : ℤ)) :
    (((γ' * γ⁻¹) 1 1 : ℤ) : ZMod N) = u := by
  have he : (γ' * γ⁻¹) 1 1 = -γ' 1 0 * γ 0 1 + γ' 1 1 * γ 0 0 := by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two]
  rw [he]
  push_cast
  rw [h0, h1]
  have hdet :
      ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) -
          ((γ 0 1 : ℤ) : ZMod N) * ((γ 1 0 : ℤ) : ZMod N) = 1 := by
    have hd := congrArg (fun n : ℤ => (n : ZMod N))
      (Matrix.SpecialLinearGroup.det_coe γ)
    rw [Matrix.det_fin_two] at hd
    push_cast at hd
    exact hd
  linear_combination u * hdet
theorem famF₁_neg {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N k χ)
    (x : PVec N) (hx : addOrderOf x = N) (z : ℂ) :
    famF₁ N k f.toCuspForm (-x) z = χ (-1) * famF₁ N k f.toCuspForm x z := by
  unfold famF₁
  split_ifs with hz
  · have hx' : addOrderOf (-x) = N := by
      rw [addOrderOf_neg]
      exact hx
    have r1 := liftSL_row_an1 hx
    have r2 := liftSL_row_an1 hx'
    have h0 : (((liftSL N (-x)) 1 0 : ℤ) : ZMod N) =
        (-1 : ZMod N) * ((liftSL N x) 1 0 : ℤ) := by
      rw [congrFun r2 0, congrFun r1 0]
      simp
    have h1 : (((liftSL N (-x)) 1 1 : ℤ) : ZMod N) =
        (-1 : ZMod N) * ((liftSL N x) 1 1 : ℤ) := by
      rw [congrFun r2 1, congrFun r1 1]
      simp
    let g : SL(2, ℤ) := liftSL N (-x) * (liftSL N x)⁻¹
    have hg0 : g ∈ Gamma0 N := mul_inv_mem_Gamma0_gamma1 N _ _ (-1) h0 h1
    have hgd : ((g 1 1 : ℤ) : ZMod N) = -1 :=
      mul_inv_bottom_right_gamma1 N _ _ (-1) h0 h1
    have hinv : (⇑f.toCuspForm ∣[k] g) = χ (-1) • (⇑f.toCuspForm : UpperHalfPlane → ℂ) := by
      simpa [hgd] using f.nebentypus g hg0
    have hdecomp : liftSL N (-x) = g * liftSL N x := by
      dsimp [g]
      group
    conv_lhs => rw [hdecomp, SlashAction.slash_mul, hinv]
    simp [Pi.smul_apply, smul_eq_mul]
  · simp
theorem eichFam₁_neg {N : ℕ} [NeZero N] (w : ℕ) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) (hx : addOrderOf x = N) :
    eichFam₁ N w f.toCuspForm (-x) = χ (-1) • eichFam₁ N w f.toCuspForm x := by
  funext z
  unfold eichFam₁ eich
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [famF₁_neg f x hx]
  ring
theorem eichFam₁_neg_of_parity {N : ℕ} [NeZero N] (w : ℕ)
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = (-1 : ℂ) ^ w) (x : PVec N) (hx : addOrderOf x = N) :
    eichFam₁ N w f.toCuspForm (-x) =
      ((-1 : ℂ) ^ w) • eichFam₁ N w f.toCuspForm x := by
  rw [eichFam₁_neg w f x hx, hχ]
theorem actF_neg_of_centralParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    actF N w (-M) Ψ y z = actF N w M Ψ y z := by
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
    rw [hΨ]
    rw [show (-jj M z) ^ w = centralScalar w * jj M z ^ w by
      unfold centralScalar
      rw [neg_eq_neg_one_mul, mul_pow]]
    ac_rfl
theorem algActF_pmEq_of_centralParity (N : ℕ) [NeZero N] (w : ℕ)
    {ξ ξ' : HeckeAlg} (h : PMEq ξ ξ') (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    algActF N w ξ Ψ y z = algActF N w ξ' Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg_of_centralParity N w M Ψ hΨ y z) h
theorem actF_centralParity (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    actF N w M Ψ (-y) z = centralScalar w * actF N w M Ψ y z := by
  rw [actF_def, actF_def, Finset.mul_sum]
  show
    (∑ x : PVec N with rowAct N x M = -y,
        jj M z ^ w * Ψ x (mob M z)) =
      ∑ x : PVec N with rowAct N x M = y,
        centralScalar w * (jj M z ^ w * Ψ x (mob M z))
  refine Finset.sum_nbij' (fun x : PVec N => -x) (fun x : PVec N => -x)
    ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]
    calc
      jj M z ^ w * Ψ x (mob M z) =
          jj M z ^ w * Ψ x (mob M z) *
            (centralScalar w * centralScalar w) := by
              rw [centralScalar_mul_self, mul_one]
      _ = centralScalar w *
          (jj M z ^ w * (centralScalar w * Ψ x (mob M z))) := by ring
theorem algActF_centralParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg)
    (Ψ : PVec N → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = centralScalar w * Ψ x z)
    (y : PVec N) (z : ℂ) :
    algActF N w ξ Ψ (-y) z = centralScalar w * algActF N w ξ Ψ y z := by
  rw [algActF_def, algActF_def]
  simp only [linA, actF_centralParity N w _ Ψ hΨ y z, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  ring
def Fm₁ {N : ℕ} {w : ℕ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ) :
    PVec N → ℂ → ℂ :=
  msk N (eichFam₁ N w f.toCuspForm)
private theorem goodMat_T_gamma1 (N : ℕ) : GoodMat N matT :=
  ⟨by simp [matT, Matrix.det_fin_two], by simp [matT, Matrix.det_fin_two]⟩
theorem Fm₁_T {N : ℕ} [NeZero N] {w : ℕ} {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (z : ℂ) :
    actF N w matT (Fm₁ f) y z = Fm₁ f y z := by
  unfold Fm₁
  rw [actF_msk N w matT (goodMat_T_gamma1 N) _ y z]
  unfold msk
  split_ifs with h
  · exact actF_T_eichFam₁ N w f.toCuspForm y h.1 z h.2
  · rfl
@[simp] theorem Fm₁_zero {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (x : PVec N) : Fm₁ f x 0 = 0 := by
  simp [Fm₁, msk]
theorem Fm₁_centralParity {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (hχ : χ (-1) = centralScalar w) (x : PVec N) (z : ℂ) :
    Fm₁ f (-x) z = centralScalar w * Fm₁ f x z := by
  unfold Fm₁ msk
  by_cases hx : addOrderOf x = N
  · have hx' : addOrderOf (-x) = N := by
      rw [addOrderOf_neg]
      exact hx
    by_cases hz : 0 < z.im
    · rw [ite_eq_left ⟨hx', hz⟩, ite_eq_left ⟨hx, hz⟩,
        eichFam₁_neg w f x hx, hχ]
      rfl
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      simp
  · have hx' : ¬ addOrderOf (-x) = N := by
      rwa [addOrderOf_neg]
    rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
    simp
theorem famF₁_unit_smul {N : ℕ} [NeZero N] {k : ℤ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N k χ)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    famF₁ N k f.toCuspForm (fun i => (u : ZMod N) * y i) =
      χ (u : ZMod N) • famF₁ N k f.toCuspForm y := by
  have hy' : addOrderOf (fun i => (u : ZMod N) * y i) = N := by
    rw [addOrderOf_unit_smul_an3]
    exact hy
  set γ' := liftSL N (fun i => (u : ZMod N) * y i) with hγ'
  set γ := liftSL N y with hγ
  have r' := liftSL_row_an1 hy'
  have r := liftSL_row_an1 hy
  have h0 : (((γ' 1 0 : ℤ) : ZMod N)) = (u : ZMod N) * (γ 1 0 : ℤ) := by
    rw [hγ', hγ, congrFun r' 0, congrFun r 0]
  have h1 : (((γ' 1 1 : ℤ) : ZMod N)) = (u : ZMod N) * (γ 1 1 : ℤ) := by
    rw [hγ', hγ, congrFun r' 1, congrFun r 1]
  let g : SL(2, ℤ) := γ' * γ⁻¹
  have hg0 : g ∈ Gamma0 N := mul_inv_mem_Gamma0_gamma1 N _ _ u h0 h1
  have hgd : ((g 1 1 : ℤ) : ZMod N) = u :=
    mul_inv_bottom_right_gamma1 N _ _ u h0 h1
  have hinv : (⇑f.toCuspForm ∣[k] g) =
      χ (u : ZMod N) • (⇑f.toCuspForm : UpperHalfPlane → ℂ) := by
    have h := f.nebentypus g hg0
    rw [hgd] at h
    exact h
  have hdecomp : γ' = g * γ := by
    dsimp [g]
    group
  have hslash : (⇑f.toCuspForm ∣[k] γ') =
      χ (u : ZMod N) • (⇑f.toCuspForm ∣[k] γ) := by
    rw [hdecomp, SlashAction.slash_mul, hinv]
    simp
  funext z
  unfold famF₁
  split_ifs with hz
  · rw [← hγ', ← hγ, hslash]
    simp [Pi.smul_apply, smul_eq_mul, hz]
  · simp [Pi.smul_apply, smul_eq_mul, hz]
theorem eichFam₁_unit_smul {N : ℕ} [NeZero N] {w : ℕ}
    {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (u : (ZMod N)ˣ) (y : PVec N) (hy : addOrderOf y = N) :
    eichFam₁ N w f.toCuspForm (fun i => (u : ZMod N) * y i) =
      χ (u : ZMod N) • eichFam₁ N w f.toCuspForm y := by
  funext z
  unfold eichFam₁ eich
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hfun := congrFun (famF₁_unit_smul f u y hy) (z + Complex.I * t)
  simp only [Pi.smul_apply, smul_eq_mul] at hfun
  rw [hfun]
  ring
theorem actF_pScal_eichFam₁ (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (hy : addOrderOf y = N) (z : ℂ) (hz : 0 < z.im) :
    let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN))⁻¹
    actF N w (pScal p) (eichFam₁ N w f.toCuspForm) y z =
      (p : ℂ) ^ w * χ (u : ZMod N) * eichFam₁ N w f.toCuspForm y z := by
  dsimp only
  have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN
  set u : (ZMod N)ˣ := (ZMod.unitOfCoprime p hcop)⁻¹ with hu
  have hup : (u : ZMod N) * p = 1 := by
    have h1 := (ZMod.unitOfCoprime p hcop).inv_mul
    simpa [hu, ZMod.coe_unitOfCoprime] using h1
  have hrow : ∀ x : PVec N,
      rowAct N x (pScal p) = y ↔ x = fun i => (u : ZMod N) * y i := by
    intro x
    have hx : rowAct N x (pScal p) = fun i => (p : ZMod N) * x i := by
      funext i
      fin_cases i <;>
        simp [rowAct, matN, pScal, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hx]
    constructor
    · intro h
      funext i
      have h' := congrFun h i
      linear_combination (u : ZMod N) * h' + (-(x i)) * hup
    · intro h
      subst h
      funext i
      linear_combination (y i) * hup
  have hfib : (Finset.univ.filter fun x : PVec N => rowAct N x (pScal p) = y) =
      {fun i => (u : ZMod N) * y i} := by
    ext x
    simp [hrow]
  have hjj : jj (pScal p) z = p := by simp [jj, pScal]
  have hmob : mob (pScal p) z = z := by
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold mob
    rw [hjj]
    simp [pScal]
    field_simp
  unfold actF
  rw [hfib, Finset.sum_singleton, hjj, hmob,
    congrFun (eichFam₁_unit_smul f u y hy) z]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring
theorem Fm₁_pScal {N : ℕ} [NeZero N] {w : ℕ} (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) {χ : DirichletCharacter ℂ N}
    (f : RamanujanPeterssonNebentypus.NebentypusCuspForm N ((w : ℤ) + 2) χ)
    (y : PVec N) (z : ℂ) :
    let u : (ZMod N)ˣ := (ZMod.unitOfCoprime p
      ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hpN))⁻¹
    actF N w (pScal p) (Fm₁ f) y z =
      (p : ℂ) ^ w * χ (u : ZMod N) * Fm₁ f y z := by
  dsimp only
  have hg : GoodMat N (pScal p) := by
    refine ⟨?_, ?_⟩
    · rw [det_pScal]
      have := (Fact.out : p.Prime).pos
      positivity
    · rw [det_pScal]
      have hu := (unit_natCast_of_not_dvd N p hpN).pow 2
      simpa using hu
  unfold Fm₁
  rw [actF_msk N w _ hg]
  unfold msk
  split_ifs with h
  · rw [actF_pScal_eichFam₁ N w p hpN f y h.1 z h.2]
  · simp
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.EichAnalysis
section
section
namespace RamanujanPeterssonGeneral
open MeasureTheory Set Filter Topology
def ExpDecayAn3 (g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)
abbrev UHPAn3 : Set ℂ := {z : ℂ | 0 < z.im}
theorem isOpen_UHP_an3 : IsOpen UHPAn3 := isOpen_lt continuous_const Complex.continuous_im
theorem integrableOn_pow_exp_an3 (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (m : ℝ)) (b := c)
    (by have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith) one_pos hc
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]
def eichIntAn3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  g (z + Complex.I * t) * (Complex.I * t) ^ m * Complex.I
theorem eich_eq_an3 (m : ℕ) (g : ℂ → ℂ) (z : ℂ) :
    eich m g z = ∫ t in Ioi (0 : ℝ), eichIntAn3 m g z t := rfl
theorem norm_eichInt_le_an3 {g : ℂ → ℂ} (m : ℕ) {ε C c : ℝ} (hc : 0 < c)
    (hg : ∀ τ : ℂ, ε ≤ τ.im → ‖g τ‖ ≤ C * Real.exp (-c * τ.im)) {z : ℂ} (hz : ε ≤ z.im)
    (hε : 0 ≤ ε) {t : ℝ} (ht : 0 < t) :
    ‖eichIntAn3 m g z t‖ ≤ |C| * (t ^ m * Real.exp (-c * t)) := by
  unfold eichIntAn3
  have him : (z + Complex.I * t).im = z.im + t := by simp
  have h1 := hg (z + Complex.I * t) (by rw [him]; linarith)
  rw [him] at h1
  have h2 : Real.exp (-c * (z.im + t)) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr; nlinarith
  have h3 : ‖g (z + Complex.I * t)‖ ≤ |C| * Real.exp (-c * t) :=
    h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (by gcongr))
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, mul_one, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_of_nonneg ht.le, one_mul]
  calc ‖g (z + Complex.I * t)‖ * t ^ m ≤ |C| * Real.exp (-c * t) * t ^ m := by gcongr
    _ = |C| * (t ^ m * Real.exp (-c * t)) := by ring
theorem continuousOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (m : ℕ) (z : ℂ)
    (hz : z ∈ UHPAn3) : ContinuousOn (eichIntAn3 m g z) (Ioi 0) := by
  unfold eichIntAn3
  have hmaps : MapsTo (fun t : ℝ => z + Complex.I * t) (Ioi 0) UHPAn3 := fun t ht => by
    simp only [UHPAn3, mem_setOf_eq, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have : 0 < z.im := hz
    have : (0:ℝ) < t := ht
    simp; linarith
  refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const
  · exact hcont.comp (by fun_prop) hmaps
  · fun_prop
theorem integrableOn_eichInt_an3 {g : ℂ → ℂ} (hcont : ContinuousOn g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : IntegrableOn (eichIntAn3 m g z) (Ioi 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  refine Integrable.mono' ((integrableOn_pow_exp_an3 m hc).const_mul |C|)
    ((continuousOn_eichInt_an3 hcont m z hz).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg le_rfl (le_of_lt hz) ht
theorem norm_eich_le_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (m : ℕ) :
    ∃ B : ℝ, ∀ z : ℂ, 1 ≤ z.im → ‖eich m g z‖ ≤ B := by
  obtain ⟨C, c, hc, hg⟩ := hdec 1 one_pos
  refine ⟨∫ t in Ioi (0:ℝ), |C| * (t ^ m * Real.exp (-c * t)), fun z hz => ?_⟩
  rw [eich_eq_an3]
  refine norm_integral_le_of_norm_le ((integrableOn_pow_exp_an3 m hc).const_mul |C|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact norm_eichInt_le_an3 m hc hg hz zero_le_one ht
theorem expDecay_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g) :
    ExpDecayAn3 (deriv g) := by
  intro ε hε
  obtain ⟨C, c, hc, hg⟩ := hdec (ε / 2) (by linarith)
  refine ⟨|C| * Real.exp (c * (ε / 2)) / (ε / 2), c, hc, fun τ hτ => ?_⟩
  have hR : 0 < ε / 2 := by linarith
  have hsub : Metric.closedBall τ (ε / 2) ⊆ UHPAn3 := fun u hu => by
    have := Complex.abs_im_le_norm (u - τ)
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h2 : |(u - τ).im| ≤ ε / 2 := this.trans hu
    have h3 := (abs_le.mp h2).1
    simp only [UHPAn3, mem_setOf_eq]
    simp at h3
    linarith
  have hdc : DiffContOnCl ℂ g (Metric.ball τ (ε / 2)) :=
    ⟨(hd.mono ((Metric.ball_subset_closedBall).trans hsub)),
      (hd.continuousOn.mono (by rw [closure_ball _ hR.ne']; exact hsub))⟩
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := τ) (R := ε / 2)
    (C := |C| * Real.exp (-c * (τ.im - ε / 2))) hR hdc (fun u hu => by
      have hu' : dist u τ = ε / 2 := hu
      have := Complex.abs_im_le_norm (u - τ)
      rw [← dist_eq_norm, hu'] at this
      have h3 := (abs_le.mp this).1
      simp at h3
      have h4 := hg u (by linarith)
      calc ‖g u‖ ≤ C * Real.exp (-c * u.im) := h4
        _ ≤ |C| * Real.exp (-c * u.im) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
        _ ≤ |C| * Real.exp (-c * (τ.im - ε / 2)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
            apply Real.exp_le_exp.mpr
            nlinarith)
  refine key.trans (le_of_eq ?_)
  rw [show -c * (τ.im - ε / 2) = c * (ε / 2) + -c * τ.im by ring, Real.exp_add]
  ring
theorem hasDerivAt_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) : HasDerivAt (eich m g) (eich m (deriv g) z) z := by
  have hzi : 0 < z.im := hz
  have hcont := hd.continuousOn
  have hdec' := expDecay_deriv_an3 hd hdec
  obtain ⟨C, c, hc, hg'⟩ := hdec' (z.im / 2) (by linarith)
  have hball : ∀ x ∈ Metric.ball z (z.im / 2), z.im / 2 ≤ x.im ∧ x ∈ UHPAn3 := fun x hx => by
    have := Complex.abs_im_le_norm (x - z)
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h3 := (abs_lt.mp (this.trans_lt hx)).1
    simp at h3
    exact ⟨by linarith, by show 0 < x.im; linarith⟩
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun (x : ℂ) (t : ℝ) => eichIntAn3 m g x t) (F' := fun (x : ℂ) (t : ℝ) => eichIntAn3 m (deriv g) x t)
    (x₀ := z) (bound := fun t => |C| * (t ^ m * Real.exp (-c * t))) (s := Metric.ball z (z.im / 2))
    (Metric.ball_mem_nhds z (by linarith)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · have : ∀ᶠ x in 𝓝 z, x ∈ UHPAn3 := isOpen_UHP_an3.mem_nhds hz
    filter_upwards [this] with x hx
    exact (continuousOn_eichInt_an3 hcont m x hx).aestronglyMeasurable measurableSet_Ioi
  · exact integrableOn_eichInt_an3 hcont hdec m hz
  · exact (continuousOn_eichInt_an3 ((hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn) m z hz).aestronglyMeasurable
      measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    exact norm_eichInt_le_an3 m hc hg' (hball x hx).1 (by linarith) ht
  · exact (integrableOn_pow_exp_an3 m hc).const_mul |C|
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x hx
    have hx' := (hball x hx).2
    have hmem : x + Complex.I * t ∈ UHPAn3 := by
      show 0 < (x + Complex.I * t).im
      have : (0:ℝ) < t := ht
      have : 0 < x.im := hx'
      simp; linarith
    have hga : HasDerivAt g (deriv g (x + Complex.I * t)) (x + Complex.I * t) :=
      (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
    unfold eichIntAn3
    exact ((hga.comp_add_const x (Complex.I * t)).mul_const _).mul_const _
theorem tendsto_pow_exp_an3 (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-c * t)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
    (tendsto_id.const_mul_atTop hc)).const_mul ((c ^ k)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun t => ?_
  simp only [Function.comp, id]
  rw [mul_pow, neg_mul]
  field_simp
set_option maxHeartbeats 800000 in
theorem hasDerivAt_u_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (k : ℕ) {z : ℂ}
    (hz : z ∈ UHPAn3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k)
      (deriv g (z + Complex.I * t) * Complex.I * (Complex.I * t) ^ k +
        g (z + Complex.I * t) * ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I)) t := by
  have hmem : z + Complex.I * t ∈ UHPAn3 := by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hga : HasDerivAt g (deriv g (z + Complex.I * t)) (z + Complex.I * t) :=
    (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hmem)).hasDerivAt
  have hk : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I)
  have hk' : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I t := hk.const_add z
  have h1 : HasDerivAt (fun t : ℝ => g (z + Complex.I * (t : ℂ)))
      (deriv g (z + Complex.I * t) * Complex.I) t := hga.comp t hk'
  have h3 : HasDerivAt (fun t : ℝ => (Complex.I * (t : ℂ)) ^ k)
      ((k : ℂ) * (Complex.I * t) ^ (k - 1) * Complex.I) t :=
    (hasDerivAt_pow k (Complex.I * (t : ℂ))).comp t hk
  exact h1.mul h3
theorem tendsto_u_an3 {g : ℂ → ℂ} (hdec : ExpDecayAn3 g) (k : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    Tendsto (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ k) atTop (𝓝 0) := by
  obtain ⟨C, c, hc, hg⟩ := hdec z.im hz
  have h0 : Tendsto (fun t : ℝ => |C| * (t ^ k * Real.exp (-c * t))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_exp_an3 k hc).const_mul |C|
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have h := norm_eichInt_le_an3 k hc hg le_rfl (le_of_lt (show 0 < z.im from hz)) ht
  unfold eichIntAn3 at h
  rw [norm_mul, Complex.norm_I, mul_one] at h
  exact h
theorem eich_zero_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    {z : ℂ} (hz : z ∈ UHPAn3) : eich 0 (deriv g) z = - g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hmem : ∀ t : ℝ, 0 < t → z + Complex.I * t ∈ UHPAn3 := fun t ht => by
    show 0 < (z + Complex.I * t).im
    have : 0 < z.im := hz
    simp; linarith
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0)
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ 0) (f' := eichIntAn3 0 (deriv g) z)
    hcz (fun t ht => (hasDerivAt_u_an3 hd 0 hz ht).congr_deriv (by simp [eichIntAn3]))
    (integrableOn_eichInt_an3 (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn hdec' 0 hz)
    (tendsto_u_an3 hdec 0 hz)
  rw [eich_eq_an3, key]
  simp
theorem eich_succ_deriv_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) {z : ℂ} (hz : z ∈ UHPAn3) :
    eich (m + 1) (deriv g) z = - ((m + 1 : ℕ) : ℂ) * eich m g z := by
  have hdec' := expDecay_deriv_an3 hd hdec
  have hdcont := (hd.analyticOnNhd isOpen_UHP_an3).deriv.continuousOn
  have hcz : ContinuousWithinAt (fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
      (Ici 0) 0 := by
    have hga : ContinuousAt g (z + Complex.I * ((0:ℝ):ℂ)) := by
      have : z + Complex.I * ((0:ℝ):ℂ) = z := by simp
      rw [this]
      exact (hd.differentiableAt (isOpen_UHP_an3.mem_nhds hz)).continuousAt
    exact ((hga.comp (f := fun t : ℝ => z + Complex.I * (t:ℂ)) (by fun_prop)).mul
      (by fun_prop)).continuousWithinAt
  have key := integral_Ioi_of_hasDerivAt_of_tendsto (a := (0:ℝ)) (m := (0:ℂ))
    (f := fun t : ℝ => g (z + Complex.I * t) * (Complex.I * t) ^ (m + 1))
    (f' := fun t => eichIntAn3 (m + 1) (deriv g) z t + ((m + 1 : ℕ) : ℂ) * eichIntAn3 m g z t)
    hcz (fun t ht => (hasDerivAt_u_an3 hd (m + 1) hz ht).congr_deriv (by
      simp only [eichIntAn3]; push_cast; ring_nf))
    ((integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz).add
      ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _))
    (tendsto_u_an3 hdec (m + 1) hz)
  rw [integral_add (integrableOn_eichInt_an3 hdcont hdec' (m + 1) hz)
    ((integrableOn_eichInt_an3 hd.continuousOn hdec m hz).const_mul _), integral_const_mul] at key
  rw [eich_eq_an3, eich_eq_an3]
  have : (0:ℂ) - g (z + Complex.I * ((0:ℝ):ℂ)) * (Complex.I * ((0:ℝ):ℂ)) ^ (m + 1) = 0 := by
    simp
  rw [this] at key
  linear_combination key
theorem differentiableOn_eich_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : DifferentiableOn ℂ (eich m g) UHPAn3 := fun z hz =>
  (hasDerivAt_eich_an3 hd hdec m hz).differentiableAt.differentiableWithinAt
theorem eich_poly_zero_an3 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3) (hdec : ExpDecayAn3 g)
    (m : ℕ) : ∀ P : Polynomial ℂ, P.natDegree ≤ m → (∀ z ∈ UHPAn3, eich m g z = P.eval z) →
      ∀ z ∈ UHPAn3, g z = 0 := by
  induction m with
  | zero =>
    intro P hP h z hz
    have hPc := Polynomial.eq_C_of_natDegree_le_zero hP
    have hev : eich 0 g =ᶠ[𝓝 z] fun _ => P.coeff 0 := by
      filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
      rw [h y hy, hPc]; simp
    have h1 : HasDerivAt (eich 0 g) 0 z := (hasDerivAt_const z (P.coeff 0)).congr_of_eventuallyEq hev
    have h2 := hasDerivAt_eich_an3 hd hdec 0 hz
    rw [eich_zero_deriv_an3 hd hdec hz] at h2
    have := h1.unique h2
    exact neg_eq_zero.mp this.symm
  | succ m ih =>
    intro P hP h
    refine ih (Polynomial.C (-(((m + 1 : ℕ) : ℂ))⁻¹) * Polynomial.derivative P) ?_ ?_
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      have := Polynomial.natDegree_derivative_le P
      omega
    · intro z hz
      have hev : eich (m + 1) g =ᶠ[𝓝 z] fun y => P.eval y := by
        filter_upwards [isOpen_UHP_an3.mem_nhds hz] with y hy
        exact h y hy
      have h1 : HasDerivAt (eich (m + 1) g) (Polynomial.eval z (Polynomial.derivative P)) z :=
        (Polynomial.hasDerivAt P z).congr_of_eventuallyEq hev
      have h2 := hasDerivAt_eich_an3 hd hdec (m + 1) hz
      rw [eich_succ_deriv_an3 hd hdec m hz] at h2
      have := h1.unique h2
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      simp only [Polynomial.eval_mul, Polynomial.eval_C]
      rw [this]
      field_simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.Decay
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Filter Topology UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise
theorem slash_cuspForm_an3 (N : ℕ) [NeZero N] {k : ℤ} (hk : 0 < k)
    (f : CuspForm (Gamma0 N) k) (γ : SL(2, ℤ)) :
    ExpDecayAn3 (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) ∧
    DifferentiableOn ℂ (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0)
      UHPAn3 := by
  set σ : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hσ
  let f' := CuspForm.translate f σ
  have hf' : ⇑f' = ⇑f ∣[k] γ := CuspForm.coe_translate f γ
  haveI hΓ' : (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).IsArithmetic := by
    have e : (Matrix.GeneralLinearGroup.map (Rat.castHom ℝ))
        (Matrix.SpecialLinearGroup.mapGL ℚ γ) = σ := by
      ext i j
      simp [hσ, Matrix.SpecialLinearGroup.mapGL]
    have := Subgroup.IsArithmetic.conj (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
        (Gamma0 N)) (Matrix.SpecialLinearGroup.mapGL ℚ γ)⁻¹
    rw [map_inv, e] at this
    exact this
  have hh : 0 < (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty := Subgroup.strictWidthInfty_pos _
  have hmem := Subgroup.strictWidthInfty_mem_strictPeriods
    (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (Gamma0 N)))
  set h := (ConjAct.toConjAct σ⁻¹ • (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ)
      (Gamma0 N))).strictWidthInfty with hhdef
  have hbig := CuspFormClass.exp_decay_atImInfty f' hh hmem
  obtain ⟨C1, hC1pos, hC1⟩ := hbig.exists_pos
  have hC1' := hC1.bound
  rw [UpperHalfPlane.atImInfty, eventually_comap, eventually_atTop] at hC1'
  obtain ⟨Y, hY⟩ := hC1'
  obtain ⟨C0, hC0⟩ := CuspFormClass.exists_bound f'
  have hk2 : (0:ℝ) ≤ (k:ℝ) / 2 := by
    have : (0:ℝ) < k := by exact_mod_cast hk
    linarith
  have hhol : DifferentiableOn ℂ (f' ∘ UpperHalfPlane.ofComplex) UHPAn3 :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f')
  have hgeq : ∀ z : ℂ, (hz : 0 < z.im) →
      (fun z : ℂ => if h : 0 < z.im then (⇑f ∣[k] γ) (UpperHalfPlane.mk z h) else 0) z =
        f' (UpperHalfPlane.mk z hz) := fun z hz => by
    simp only [hz, dite_eq_left, hf']
  refine ⟨?_, ?_⟩
  · intro ε hε
    set c : ℝ := 2 * Real.pi / h with hc
    have hcpos : 0 < c := by positivity
    refine ⟨max C1 (|C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y)), c, hcpos, fun τ hτ => ?_⟩
    have hτ0 : 0 < τ.im := lt_of_lt_of_le hε hτ
    rw [hgeq τ hτ0]
    by_cases hYτ : Y ≤ τ.im
    · have := hY τ.im hYτ (UpperHalfPlane.mk τ hτ0) rfl
      simp only [UpperHalfPlane.mk_im] at this
      refine this.trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have e : -2 * Real.pi * τ.im / h = -c * τ.im := by rw [hc]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · push_neg at hYτ
      have h1 := hC0 (UpperHalfPlane.mk τ hτ0)
      simp only [UpperHalfPlane.mk_im] at h1
      have hp : ε ^ ((k:ℝ) / 2) ≤ τ.im ^ ((k:ℝ) / 2) := Real.rpow_le_rpow hε.le hτ hk2
      have hεp : 0 < ε ^ ((k:ℝ) / 2) := Real.rpow_pos_of_pos hε _
      have h2 : ‖f' (UpperHalfPlane.mk τ hτ0)‖ ≤ |C0| / ε ^ ((k:ℝ) / 2) := by
        refine h1.trans ?_
        calc C0 / τ.im ^ ((k:ℝ) / 2) ≤ |C0| / τ.im ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hτ0.le _)
          _ ≤ |C0| / ε ^ ((k:ℝ) / 2) :=
              div_le_div_of_nonneg_left (abs_nonneg _) hεp hp
      refine h2.trans ?_
      have h3 : 1 ≤ Real.exp (c * (Y - τ.im)) := Real.one_le_exp (by nlinarith)
      have h4 : Real.exp (c * Y) * Real.exp (-c * τ.im) = Real.exp (c * (Y - τ.im)) *
          1 := by rw [← Real.exp_add]; ring_nf
      calc |C0| / ε ^ ((k:ℝ) / 2) ≤ |C0| / ε ^ ((k:ℝ) / 2) * (Real.exp (c * Y) *
            Real.exp (-c * τ.im)) := by
            rw [h4, mul_one]
            exact le_mul_of_one_le_right (by positivity) h3
        _ = |C0| / ε ^ ((k:ℝ) / 2) * Real.exp (c * Y) * Real.exp (-c * τ.im) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · refine (hhol.congr fun z hz => ?_)
    have hz' : 0 < z.im := hz
    exact (hgeq z hz').trans (by rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz'])
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.BolAn1
section
noncomputable section
namespace RamanujanPeterssonGeneral
open Polynomial Set
def UHP_an1 : Set ℂ := {z | 0 < z.im}
lemma isOpen_UHP_an1 : IsOpen UHP_an1 := isOpen_lt continuous_const Complex.continuous_im
lemma ne_zero_of_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : z ≠ 0 := by
  intro h; have : (0 : ℝ) < z.im := hz; rw [h] at this; simp at this
lemma neg_inv_mem_UHP_an1 {z : ℂ} (hz : z ∈ UHP_an1) : -z⁻¹ ∈ UHP_an1 := by
  have hz' : (0 : ℝ) < z.im := hz
  show (0 : ℝ) < (-z⁻¹).im
  rw [Complex.neg_im, Complex.inv_im]
  simp only [neg_div, neg_neg]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr (ne_zero_of_mem_UHP_an1 hz)
  positivity
def Phi_an1 (a : ℤ) (H : ℂ → ℂ) : ℂ → ℂ := fun z => z ^ a * H (-z⁻¹)
lemma analyticOnNhd_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    AnalyticOnNhd ℂ (Phi_an1 a H) UHP_an1 := by
  intro z hz
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  refine AnalyticAt.mul ?_ ?_
  · exact (analyticAt_id.zpow hz0 : AnalyticAt ℂ (fun z : ℂ => z ^ a) z)
  · refine (hH _ (neg_inv_mem_UHP_an1 hz)).comp (f := fun z : ℂ => -z⁻¹) ?_
    exact (analyticAt_id.inv hz0).neg
set_option maxHeartbeats 800000 in
lemma hasDerivAt_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) {z : ℂ}
    (hz : z ∈ UHP_an1) :
    HasDerivAt (Phi_an1 a H) ((a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z) z := by
  have hz0 := ne_zero_of_mem_UHP_an1 hz
  have h1 : HasDerivAt (fun z : ℂ => z ^ a) ((a : ℂ) * z ^ (a - 1)) z := hasDerivAt_zpow a z (Or.inl hz0)
  have h2 : HasDerivAt (fun z : ℂ => -z⁻¹) ((z ^ 2)⁻¹) z := by
    exact ((hasDerivAt_inv hz0).neg).congr_deriv (by simp)
  have h3 : HasDerivAt H (deriv H (-z⁻¹)) (-z⁻¹) :=
    ((hH _ (neg_inv_mem_UHP_an1 hz)).differentiableAt).hasDerivAt
  have h4 := h3.comp z h2
  refine (h1.mul h4).congr_deriv ?_
  simp only [Phi_an1, Function.comp]
  rw [zpow_sub₀ hz0, zpow_sub₀ hz0]
  field_simp
lemma deriv_Phi_an1 (a : ℤ) {H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H UHP_an1) :
    EqOn (deriv (Phi_an1 a H)) (fun z => (a : ℂ) * Phi_an1 (a - 1) H z + Phi_an1 (a - 2) (deriv H) z)
      UHP_an1 :=
  fun _ hz => (hasDerivAt_Phi_an1 a hH hz).deriv
lemma iterate_deriv_congr_an1 {F G : ℂ → ℂ} (h : EqOn F G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] F) (deriv^[m] G) UHP_an1 := by
  induction m generalizing F G with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.deriv isOpen_UHP_an1)
lemma analyticOnNhd_iterate_deriv_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (m : ℕ) :
    AnalyticOnNhd ℂ (deriv^[m] F) UHP_an1 := by
  induction m generalizing F with
  | zero => exact hF
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    exact ih (hF.deriv)
lemma iterate_deriv_add_an1 {F G : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1)
    (hG : AnalyticOnNhd ℂ G UHP_an1) (m : ℕ) :
    EqOn (deriv^[m] (fun z => F z + G z)) (fun z => deriv^[m] F z + deriv^[m] G z) UHP_an1 := by
  induction m generalizing F G with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => F z + G z) (fun z => deriv F z + deriv G z) UHP_an1 := by
      intro z hz
      exact deriv_add (hF z hz).differentiableAt (hG z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv hG.deriv)
lemma iterate_deriv_const_mul_an1 {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F UHP_an1) (c : ℂ) (m : ℕ) :
    EqOn (deriv^[m] (fun z => c * F z)) (fun z => c * deriv^[m] F z) UHP_an1 := by
  induction m generalizing F with
  | zero => intro z _; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (deriv fun z => c * F z) (fun z => c * deriv F z) UHP_an1 := by
      intro z hz
      exact deriv_const_mul c (hF z hz).differentiableAt
    exact (iterate_deriv_congr_an1 h1 m).trans (ih hF.deriv)
theorem bol_an1 (m : ℕ) : ∀ {a : ℤ} {H : ℂ → ℂ}, a + 1 = (m : ℤ) → AnalyticOnNhd ℂ H UHP_an1 →
    EqOn (deriv^[m] (Phi_an1 a H)) (Phi_an1 (-a - 2) (deriv^[m] H)) UHP_an1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a H ha hH
    rcases m with _ | m
    · have : a = -1 := by push_cast at ha; omega
      subst this
      intro z _
      simp
    · have ha' : a = (m : ℤ) := by push_cast at ha; omega
      subst ha'
      rw [Function.iterate_succ_apply]
      have hA := analyticOnNhd_Phi_an1 ((m : ℤ) - 1) hH
      have hB := analyticOnNhd_Phi_an1 ((m : ℤ) - 2) hH.deriv
      have h1 : EqOn (deriv (Phi_an1 (m : ℤ) H))
          (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z + Phi_an1 ((m : ℤ) - 2) (deriv H) z)
          UHP_an1 := deriv_Phi_an1 _ hH
      have hAc : AnalyticOnNhd ℂ (fun z => ((m : ℤ) : ℂ) * Phi_an1 ((m : ℤ) - 1) H z) UHP_an1 :=
        fun z hz => analyticAt_const.mul (hA z hz)
      refine (iterate_deriv_congr_an1 h1 m).trans ?_
      refine (iterate_deriv_add_an1 hAc hB m).trans ?_
      intro z hz
      have e1 := iterate_deriv_const_mul_an1 hA ((m : ℤ) : ℂ) m hz
      have e2 := ih m (Nat.lt_succ_self m) (a := (m : ℤ) - 1) (H := H) (by ring) hH hz
      simp only at e1 ⊢
      rw [e1, e2]
      rcases m with _ | m'
      · simp [Phi_an1]
      · have hB' := ih m' (by omega) (a := ((m' + 1 : ℕ) : ℤ) - 2) (H := deriv H)
          (by push_cast; ring) hH.deriv
        have hder := (hB'.deriv isOpen_UHP_an1) hz
        have hAn : AnalyticOnNhd ℂ (deriv^[m'] (deriv H)) UHP_an1 :=
          analyticOnNhd_iterate_deriv_an1 hH.deriv m'
        have hd2 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        have hit : deriv^[m'] (deriv H) = deriv (deriv^[m'] H) :=
          (Function.iterate_succ_apply deriv m' H).symm.trans (Function.iterate_succ_apply' deriv m' H)
        have key : deriv^[m' + 1] (Phi_an1 (((m' + 1 : ℕ) : ℤ) - 2) (deriv H)) z =
            deriv (Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) (deriv^[m'] (deriv H))) z := by
          rw [Function.iterate_succ_apply']
          exact (hB'.deriv isOpen_UHP_an1) hz
        have hd3 := deriv_Phi_an1 (-(((m' + 1 : ℕ) : ℤ) - 2) - 2) hAn hz
        rw [key, hd3, hit]
        have e5 : deriv^[m' + 1 + 1] H = deriv (deriv (deriv^[m'] H)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [e5]
        have x1 : -(((m' + 1 : ℕ) : ℤ) - 1) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 1 := by ring
        have x2 : -(((m' + 1 : ℕ) : ℤ)) - 2 = -(((m' + 1 : ℕ) : ℤ) - 2) - 2 - 2 := by ring
        rw [x1, x2]
        rw [Function.iterate_succ_apply' deriv m' H]
        push_cast
        ring
lemma exists_antideriv_an1 (w : ℕ) {q : ℂ[X]} (hq : q ∈ degreeLT ℂ (w + 1)) :
    ∃ Q ∈ degreeLT ℂ (w + 2), derivative Q = q := by
  have hnd : q.natDegree < w + 1 := by
    by_cases h0 : q = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp hq)
  refine ⟨∑ i ∈ Finset.range (w + 1), C (q.coeff i / ((i : ℂ) + 1)) * X ^ (i + 1), ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i hi => ?_
    rw [Polynomial.mem_degreeLT]
    refine lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) ?_
    have := Finset.mem_range.mp hi
    exact_mod_cast (by omega : i + 1 < w + 2)
  · rw [Polynomial.derivative_sum]
    conv_rhs => rw [q.as_sum_range' (w + 1) hnd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_C_mul_X_pow]
    simp only [Nat.add_sub_cancel]
    congr 1
    have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    push_cast
    field_simp
    exact Polynomial.C_mul_X_pow_eq_monomial
theorem exists_poly_of_iterate_deriv_eq_zero_an1 (w : ℕ) : ∀ {P : ℂ → ℂ},
    AnalyticOnNhd ℂ P UHP_an1 → EqOn (deriv^[w + 1] P) 0 UHP_an1 →
    ∃ p ∈ degreeLT ℂ (w + 1), EqOn P (fun z => p.eval z) UHP_an1 := by
  induction w with
  | zero =>
    intro P hP h
    have hP' : DifferentiableOn ℂ P UHP_an1 := hP.differentiableOn
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, P x = P y := fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hP' (by simpa using h) hx hy
    refine ⟨C (P z0), ?_, fun z hz => ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_one)
    · simpa using hc z hz z0 hz0
  | succ w ih =>
    intro P hP h
    have h' : EqOn (deriv^[w + 1] (deriv P)) 0 UHP_an1 := by
      rw [← Function.iterate_succ_apply]; exact h
    obtain ⟨q, hq, hqe⟩ := ih hP.deriv h'
    obtain ⟨Q, hQ, hQd⟩ := exists_antideriv_an1 w hq
    have hdiff : DifferentiableOn ℂ (fun z => P z - Q.eval z) UHP_an1 :=
      hP.differentiableOn.sub (Polynomial.differentiable Q).differentiableOn
    have hz : EqOn (deriv fun z => P z - Q.eval z) 0 UHP_an1 := by
      intro z hz
      have h2 : deriv (fun z => P z - Q.eval z) z = deriv P z - (derivative Q).eval z :=
        ((hP z hz).differentiableAt.hasDerivAt.sub (Polynomial.hasDerivAt Q z)).deriv
      rw [h2, hQd, hqe hz]; simp
    obtain ⟨z0, hz0⟩ : ∃ z0 : ℂ, z0 ∈ UHP_an1 := ⟨Complex.I, by simp [UHP_an1]⟩
    have hc : ∀ x ∈ UHP_an1, ∀ y ∈ UHP_an1, (fun z => P z - Q.eval z) x = (fun z => P z - Q.eval z) y :=
      fun x hx y hy =>
      isOpen_UHP_an1.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hdiff hz hx hy
    refine ⟨Q + C (P z0 - Q.eval z0), ?_, fun z hz' => ?_⟩
    · refine Submodule.add_mem _ hQ ?_
      rw [Polynomial.mem_degreeLT]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.zero_lt_succ _)
    · have := hc z hz' z0 hz0
      simp only [Polynomial.eval_add, Polynomial.eval_C]
      linear_combination this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.EichIterAn1
section
noncomputable section
namespace RamanujanPeterssonGeneral
open Set
theorem analyticOnNhd_eich_an1 {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g UHPAn3)
    (hdec : ExpDecayAn3 g) (m : ℕ) : AnalyticOnNhd ℂ (eich m g) UHP_an1 :=
  (differentiableOn_eich_an3 hd hdec m).analyticOnNhd isOpen_UHP_an1
theorem iterate_deriv_eich_an1 (m : ℕ) : ∀ {g : ℂ → ℂ}, DifferentiableOn ℂ g UHPAn3 →
    ExpDecayAn3 g →
    EqOn (deriv^[m + 1] (eich m g)) (fun z => ((-1) ^ (m + 1) * (m.factorial : ℂ)) * g z)
      UHP_an1 := by
  induction m with
  | zero =>
    intro g hd hdec z hz
    have := (hasDerivAt_eich_an3 hd hdec 0 hz).deriv
    rw [eich_zero_deriv_an3 hd hdec hz] at this
    simp only [zero_add, Function.iterate_one]
    rw [this]
    simp
  | succ m ih =>
    intro g hd hdec
    rw [Function.iterate_succ_apply]
    have h1 : EqOn (deriv (eich (m + 1) g))
        (fun z => (-((m + 1 : ℕ) : ℂ)) * eich m g z) UHP_an1 := by
      intro z hz
      rw [(hasDerivAt_eich_an3 hd hdec (m + 1) hz).deriv, eich_succ_deriv_an3 hd hdec m hz]
    refine (iterate_deriv_congr_an1 h1 (m + 1)).trans ?_
    intro z hz
    have e1 := iterate_deriv_const_mul_an1 (analyticOnNhd_eich_an1 hd hdec m)
      (-((m + 1 : ℕ) : ℂ)) (m + 1) hz
    simp only at e1 ⊢
    rw [e1, ih hd hdec hz]
    simp only [Nat.factorial_succ]
    push_cast
    ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.Eichler.SPoly
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup MeasureTheory Set
open scoped MatrixGroups ModularForm
private lemma rowAct_matS_an1 {N : ℕ} (y : PVec N) :
    rowAct N y matS = ![y 1, -y 0] := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matS, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
private lemma fibre_matS_an1 {N : ℕ} [NeZero N] (x : PVec N) :
    (Finset.univ.filter fun y : PVec N => rowAct N y matS = x) = {![-x 1, x 0]} := by
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    rowAct_matS_an1]
  constructor
  · intro h
    have h0 : y 1 = x 0 := by simpa using congrFun h 0
    have h1 : -y 0 = x 1 := by simpa using congrFun h 1
    ext i
    fin_cases i
    · simp [← h1]
    · simpa using h0
  · intro h
    subst h
    ext i
    fin_cases i <;> simp
private lemma addOrderOf_S_an1 {N : ℕ} [NeZero N] {x : PVec N} (hx : addOrderOf x = N) :
    addOrderOf (![-x 1, x 0] : PVec N) = N := by
  let f : PVec N →+ PVec N := AddMonoidHom.mk' (fun y => ![-y 1, y 0]) (by
    intro a b
    ext i
    fin_cases i <;> simp <;> ring)
  have hf : Function.Injective f := by
    intro a b hab
    have h0 : -a 1 = -b 1 := by simpa [f] using congrFun hab 0
    have h1 : a 0 = b 0 := by simpa [f] using congrFun hab 1
    ext i
    fin_cases i
    · exact h1
    · simpa using h0
  have := addOrderOf_injective f hf x
  rw [hx] at this
  exact this
private lemma S_row_an1 (L : SL(2, ℤ)) :
    ((L * ModularGroup.S) 1 0 : ℤ) = L 1 1 ∧ ((L * ModularGroup.S) 1 1 : ℤ) = - L 1 0 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
private lemma slash_S_apply_an1 (h : UpperHalfPlane → ℂ) (k : ℤ) (τ : UpperHalfPlane) :
    (h ∣[k] ModularGroup.S) τ = h (ModularGroup.S • τ) * (τ : ℂ) ^ (-k) := by
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) ModularGroup.S)) (τ : ℂ) = τ := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_S]
  rw [ModularForm.SL_slash_def]
  simp only
  rw [hd]
theorem exists_poly_eichFam_S (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w)
    (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (x : PVec N) (hx : addOrderOf x = N) :
    ∃ P ∈ degreeLT ℂ (w + 1), ∀ z : ℂ, 0 < z.im →
      eichFam N w f x z - actF N w matS (eichFam N w f) x z = P.eval z := by
  set x' : PVec N := ![-x 1, x 0] with hx'
  have hx'o : addOrderOf x' = N := addOrderOf_S_an1 hx
  have hk : (0 : ℤ) < (w : ℤ) + 2 := by omega
  have hslash : ((⇑f ∣[((w : ℤ) + 2)] liftSL N x') ∣[((w : ℤ) + 2)] ModularGroup.S) =
      ⇑f ∣[((w : ℤ) + 2)] liftSL N x := by
    rw [← SlashAction.slash_mul]
    refine slash_eq_of_row_an1 f _ _ fun i => ?_
    have h' := congrFun (liftSL_row_an1 hx'o) 0
    have h'' := congrFun (liftSL_row_an1 hx'o) 1
    have h1 := congrFun (liftSL_row_an1 hx) 0
    have h2 := congrFun (liftSL_row_an1 hx) 1
    obtain ⟨e0, e1⟩ := S_row_an1 (liftSL N x')
    fin_cases i
    · show (((liftSL N x' * ModularGroup.S) 1 0 : ℤ) : ZMod N) = (((liftSL N x) 1 0 : ℤ) : ZMod N)
      rw [e0, h'', h1]
      simp [hx']
    · show (((liftSL N x' * ModularGroup.S) 1 1 : ℤ) : ZMod N) = (((liftSL N x) 1 1 : ℤ) : ZMod N)
      rw [e1]
      push_cast
      rw [h', h2]
      simp [hx']
  set g := famF N ((w : ℤ) + 2) f x with hgdef
  set g' := famF N ((w : ℤ) + 2) f x' with hg'def
  have hrel : ∀ z ∈ UHP_an1, g z = (z ^ (w + 2))⁻¹ * g' (-z⁻¹) := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hz2 : 0 < (-z⁻¹).im := neg_inv_mem_UHP_an1 hz
    have := congrFun hslash (UpperHalfPlane.mk z hz')
    rw [slash_S_apply_an1] at this
    have hS : ModularGroup.S • UpperHalfPlane.mk z hz' = UpperHalfPlane.mk (-z⁻¹) hz2 := by
      rw [UpperHalfPlane.modular_S_smul]
      ext
      simp only [UpperHalfPlane.mk_coe]
      exact inv_neg
    rw [hS] at this
    simp only [hgdef, hg'def, famF, dite_eq_left hz', dite_eq_left hz2]
    rw [← this]
    have e : (z : ℂ) ^ (-((w : ℤ) + 2)) = (z ^ (w + 2))⁻¹ := by
      rw [zpow_neg]
      congr 1
    simp only [UpperHalfPlane.mk_coe, e]
    ring
  obtain ⟨hdec, hd⟩ := slash_cuspForm_an3 N hk f (liftSL N x)
  obtain ⟨hdec', hd'⟩ := slash_cuspForm_an3 N hk f (liftSL N x')
  have hd1 : DifferentiableOn ℂ g UHPAn3 := hd
  have hdec1 : ExpDecayAn3 g := hdec
  have hd2 : DifferentiableOn ℂ g' UHPAn3 := hd'
  have hdec2 : ExpDecayAn3 g' := hdec'
  set c : ℂ := (-1) ^ (w + 1) * (w.factorial : ℂ) with hc
  have hE := iterate_deriv_eich_an1 w hd1 hdec1
  have hE' := iterate_deriv_eich_an1 w hd2 hdec2
  have hE'an := analyticOnNhd_eich_an1 hd2 hdec2 w
  have hEan := analyticOnNhd_eich_an1 hd1 hdec1 w
  have hKan := analyticOnNhd_Phi_an1 (w : ℤ) hE'an
  have hK : EqOn (deriv^[w + 1] (Phi_an1 (w : ℤ) (eich w g'))) (fun z => c * g z) UHP_an1 := by
    have hb := bol_an1 (w + 1) (a := (w : ℤ)) (H := eich w g') (by push_cast; ring) hE'an
    intro z hz
    rw [hb hz]
    simp only [Phi_an1]
    rw [hE' (neg_inv_mem_UHP_an1 hz), hrel z hz]
    have e : z ^ (-(w : ℤ) - 2) = (z ^ (w + 2))⁻¹ := by
      rw [show -(w : ℤ) - 2 = -((w + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
    rw [e]
    ring
  have hKc : AnalyticOnNhd ℂ (fun z => (-1 : ℂ) * Phi_an1 (w : ℤ) (eich w g') z) UHP_an1 :=
    fun y hy => analyticAt_const.mul (hKan y hy)
  have hP : EqOn (deriv^[w + 1] (fun z => eich w g z + (-1) * Phi_an1 (w : ℤ) (eich w g') z)) 0
      UHP_an1 := by
    intro z hz
    have := iterate_deriv_add_an1 hEan hKc (w + 1) hz
    rw [this]
    beta_reduce
    rw [iterate_deriv_const_mul_an1 hKan (-1) (w + 1) hz, hE hz]
    beta_reduce
    rw [hK hz, hc]
    simp only [Pi.zero_apply]
    ring
  obtain ⟨p, hp, hpe⟩ := exists_poly_of_iterate_deriv_eq_zero_an1 w
    (fun y hy => (hEan y hy).add (hKc y hy)) hP
  refine ⟨p, hp, fun z hz => ?_⟩
  have hzU : z ∈ UHP_an1 := hz
  have := hpe hzU
  have hj : jj matS z = z := by simp [jj, matS]
  have hm : mob matS z = -z⁻¹ := by
    simp only [mob, hj]
    simp [matS]
    field_simp
  unfold actF
  rw [fibre_matS_an1, Finset.sum_singleton, hj, hm]
  simp only [Pi.add_apply, Pi.mul_apply, Phi_an1, zpow_natCast] at this
  unfold eichFam
  linear_combination this
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.EigenPoly
section
noncomputable section
namespace RamanujanPeterssonGeneral.An4
open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset
theorem sum_form_w (w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  have h : P.natDegree < w + 1 := by
    rw [Polynomial.mem_degreeLT] at hP
    by_cases h0 : P = 0
    · simp [h0]
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hP
  conv_lhs => rw [Polynomial.as_sum_range' P (w + 1) h]
  simp [← Polynomial.C_mul_X_pow_eq_monomial]
theorem polyActW_eval (w : ℕ) (M : Mat2) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) (z : ℂ)
    (hz : jj M z ≠ 0) : (polyActW w M P).eval z = jj M z ^ w * P.eval (mob M z) := by
  conv_rhs => rw [sum_form_w w P hP]
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk, eval_finsetSum, eval_mul, eval_C,
    eval_pow, eval_X, eval_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have : jj M z ^ w = jj M z ^ i * jj M z ^ (w - i) := by rw [← pow_add]; congr 1; omega
  unfold mob
  rw [this, div_pow]
  field_simp
  unfold jj
  ring
theorem actN_eval (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ) (hz : jj M z ≠ 0) :
    (actN L w M Φ y).eval z = actF L w M (fun x t => (Φ x).eval t) y z := by
  show (∑ x with rowAct L x M = y, polyActW w M (Φ x)).eval z = _
  rw [eval_finsetSum, actF_def]
  exact Finset.sum_congr rfl fun x _ => polyActW_eval w M _ (hΦ x) z hz
theorem algActN_eval (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Φ : FunN L)
    (hΦ : ∀ x, Φ x ∈ degreeLT ℂ (w + 1)) (y : PVec L) (z : ℂ)
    (hz : ∀ M ∈ ξ.coeff.support, jj M z ≠ 0) :
    (algActN L w ξ Φ y).eval z = algActF L w ξ (fun x t => (Φ x).eval t) y z := by
  rw [algActF_def, linA]
  unfold algActN
  rw [LinearMap.sum_apply, Finset.sum_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [LinearMap.smul_apply, Pi.smul_apply, Polynomial.eval_smul,
    actN_eval L w M Φ hΦ y z (hz M hM), smul_eq_mul]
theorem funN_ext_upper {L : ℕ} {Φ Φ' : FunN L}
    (h : ∀ y z, 0 < z.im → (Φ y).eval z = (Φ' y).eval z) : Φ = Φ' :=
  funext fun y => eq_of_eval_eq_on_upper (h y)
end RamanujanPeterssonGeneral.An4
end
end
