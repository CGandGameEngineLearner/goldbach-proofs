module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.SubSubSubCancelRightSumSubDistrib
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.RangeCoeff

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

section General
variable {k : Type} [Field k] [DecidableEq k]

theorem onePointIdentity_47 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < matrixIdentityOnePoint (fun _ => a) N f g) (s : OnePoint k) : γ • onePoint_4 f g (γ • s) = onePoint_4 f g s := by
  obtain ⟨h₁, e₁, v₁⟩ := isCoprimeEqRangeCoeff γ (fun _ => a) N id (fun v => γ • v) h
  obtain ⟨h₂, e₂, v₂⟩ := isCoprimeEqAdd γ (fun _ => a) N id (fun v => γ • v) h₁
  set f₁ := rangeCoeff_9 γ (maxNatDegree f g) f
  set g₁ := rangeCoeff_9 γ (maxNatDegree f g) g
  set f₂ := C (γ 1 0) * g₁ + C (γ 1 1) * f₁
  set g₂ := C (γ 0 0) * g₁ + C (γ 0 1) * f₁
  have e₃ : matrixIdentityOnePoint (fun _ => a) N f₂ g₂ = stepBoundOnePoint (fun _ => a) N id (fun v => γ • γ • v) f₂ g₂ := by
    simp only [matrixIdentityOnePoint, stepBoundOnePoint, id]
    congr 1
    exact Finset.sum_congr rfl fun v hvImpl => by rw [hγ v hvImpl]
  have e₄ : stepBoundOnePoint (fun _ => a) N (fun v => γ • id v) (fun v => γ • v) f g = matrixIdentityOnePoint (fun _ => a) N f g := by
    simp only [matrixIdentityOnePoint, stepBoundOnePoint, id]
    congr 1
    exact Finset.sum_nbij' (fun v => γ • v) (fun v => γ • v) hN hN hγ hγ fun _ _ => rfl
  have e : matrixIdentityOnePoint (fun _ => a) N f₂ g₂ = matrixIdentityOnePoint (fun _ => a) N f g := by rw [e₃, e₂, e₁, e₄]
  have hValuationIff := mulCommIsUnitIffEq h₂ h (mulIdentity_183 (fun _ => ha) h₂ h (e ▸ hpos) hpos)
  rw [← v₁, ← v₂, hValuationIff]

def matrixGt_2 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of, show (4 : k) * -4 - -12 * 1 = -(2 * 2) by ring]
    exact neg_ne_zero.2 (mul_ne_zero h2 h2))

theorem matrixGtEqT (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    matrixGt_2 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := fun e => hs (by linear_combination e)
  rw [OnePoint.smul_some_eq_ite]
  simp only [matrixGt_2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hs', ite_false]
  rw [OnePoint.coe_eq_coe, div_eq_iff hs']
  linear_combination e

theorem sIdentity_53 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : matrixGt_2 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite] at hs
    simp [matrixGt_2] at hs
  | coe s =>
    rw [OnePoint.smul_some_eq_ite] at hs
    simp only [matrixGt_2, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul] at hs
    split_ifs at hs with h0
    · exact absurd hs (OnePoint.infty_ne_coe s)
    rw [OnePoint.coe_eq_coe, div_eq_iff h0] at hs
    have : (s - 6) * (s - 2) = 0 := by linear_combination -hs
    rcases mul_eq_zero.1 this with e | e
    · exact Or.inl (by rw [sub_eq_zero.1 e])
    · exact Or.inr (by rw [sub_eq_zero.1 e])

theorem matrixGtIdentity_2 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  matrixGtEqT h2 (fun e => mul_ne_zero h2 h2 (by linear_combination -e)) (by ring)

theorem matrixGtIdentity_9 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  matrixGtEqT h2 (fun e => one_ne_zero (α := k) (by linear_combination -e)) (by ring)

theorem matrixGtIdentity_5 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  matrixGtEqT h2 (fun e => h2 (by linear_combination -e)) (by ring)

theorem matrixGtIdentity_4 (h2 : (2 : k) ≠ 0) : matrixGt_2 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  matrixGtEqT h2 (fun e => h2 (by linear_combination e)) (by ring)
end General

variable {p : ℕ} [Fact p.Prime]

theorem zModIff_10 {v : OnePoint (ZMod p)} :
    v ∈ onePointZMod_5 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  simp only [onePointZMod_5, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨w, rfl | rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl | rfl) <;> simp

theorem zModNeZero_19 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast e))
  omega

theorem zModIdentity_83 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < matrixIdentityOnePoint (fun _ => a) (onePointZMod_5 p) f g) :
    onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      onePoint_4 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := zModNeZero_19 hp
  have hN : ∀ v ∈ onePointZMod_5 p, matrixGt_2 h2 • v ∈ onePointZMod_5 p ∧ matrixGt_2 h2 • matrixGt_2 h2 • v = v := by
    intro v hvImpl
    rcases zModIff_10.1 hvImpl with rfl | rfl | rfl <;> simp [zModIff_10, matrixGtIdentity_2, matrixGtIdentity_5, matrixGtIdentity_9]
  have := onePointIdentity_47 (matrixGt_2 h2) (fun v hvImpl => (hN v hvImpl).1) (fun v hvImpl => (hN v hvImpl).2) ha h hpos (6 : ZMod p)
  rw [matrixGtIdentity_4] at this
  exact sIdentity_53 h2 this

end ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory
