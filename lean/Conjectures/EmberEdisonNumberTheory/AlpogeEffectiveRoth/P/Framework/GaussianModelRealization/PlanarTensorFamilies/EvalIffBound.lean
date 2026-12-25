module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.TagKroneckerMap

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem evalIffIdentity (e : mvPolynomialMatrix A) (a b : ℝ) : (e.evalIff a).evalIff b = e.evalIff (b * a) := by
  simp only [mvPolynomialMatrix.evalIff, smul_smul, mul_assoc]

omit [Fintype A] in
theorem onePointIdentity_2 (e : mvPolynomialMatrix A) : e.up 0 = e := by
  simp only [mvPolynomialMatrix.up, add_zero]

omit [Fintype A] in
theorem evalIffIdentity_14 (e : mvPolynomialMatrix A) (c t : ℝ) : (e.up c).evalIff t = (e.evalIff t).up (t * c) := by
  simp only [mvPolynomialMatrix.up, mvPolynomialMatrix.evalIff, mul_add]
  rfl

theorem evalIffIdentity_6 (t : ℝ) : (mvPolynomialMatrix.subInProof_9 A).evalIff t = mvPolynomialMatrix.subInProof_9 A := by
  simp only [mvPolynomialMatrix.subInProof_9, mvPolynomialMatrix.evalIff, smul_zero, mul_zero]

theorem idealMembershipEqZero : (mvPolynomialMatrix.subInProof_9 A).idealMembership = 0 := by
  simp [mvPolynomialMatrix.subInProof_9, mvPolynomialMatrix.idealMembership]

theorem productSubmodulesIdentity {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, mvPolynomialMatrix (B p)) (c : P → ℝ) :
    (mvPolynomialMatrix.productSubmodules fun p => (e p).up (c p)) = (mvPolynomialMatrix.productSubmodules e).up (∑ p, c p) := by
  simp only [mvPolynomialMatrix.productSubmodules, mvPolynomialMatrix.up, sum_add_distrib]
  rfl

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (mvPolynomialMatrix.subInProof_9 A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  refine ⟨ω, fun h => ?_⟩
  have h1 : (mvPolynomialMatrix.subInProof_9 A).T ω (fun _ => ω) = 0 := congrFun h _
  simp [mvPolynomialMatrix.subInProof_9] at h1

theorem valueNeZero_156 (s : ℝ) {u : mvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) : (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  refine fun h => hx ?_
  have h1 : (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).T (Sum.rec (fun _ => ω) x) = 0 := congrFun h _
  simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.subInProof_9, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at h1
  rw [sum_eq_single ω (fun β _ hβ => by simp [hβ.symm]) (by simp), sum_eq_single ω
    (fun β _ hβ => by simp [hβ.symm]) (by simp)] at h1
  simpa using h1

theorem evalIffIdentity_11 (s t : ℝ) (τ u : mvPolynomialMatrix A) : evalEqZero (t * s) (τ.evalIff t) (u.evalIff t) = (evalEqZero s τ u).evalIff t := by
  simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.evalIff, kroneckerMapTraceEnd.leftInvSourceEq, mvPolynomialMatrix.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l => ext i; fin_cases i <;> simp
    | inr l => rfl
  · funext v
    cases v <;> rfl
  · ring

theorem evalIffEqZMod (hF : F.IsPositivelyHomogeneous) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : mvPolynomialMatrix A) :
    (evalEqZero (t * s) (τ.evalIff t) (u.evalIff t)).zMod_7 F = t * (evalEqZero s τ u).zMod_7 F := by
  rw [evalIffIdentity_11, kroneckerMapTraceEnd.evalIffEqZMod_2 F hF _ ht]

theorem zModIdentity_86 (s c : ℝ) (τ u : mvPolynomialMatrix A) : (evalEqZero s (τ.up c) u).zMod_7 F = (evalEqZero s τ u).zMod_7 F + c := by
  rw [← kroneckerMapTraceEnd.zModIdentity_21]
  congr 1
  simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, mvPolynomialMatrix.up]
  congr 1
  ring

theorem evalIffEqMvPolynomial (hF : F.IsPositivelyHomogeneous) {t : ℝ} (ht : 0 ≤ t) (τ : mvPolynomialMatrix A) : (τ.evalIff t).mvPolynomialInProof_4 F = t * τ.mvPolynomialInProof_4 F := by
  have h := evalIffEqZMod F hF 0 ht τ (mvPolynomialMatrix.subInProof_9 A)
  rwa [mul_zero, evalIffIdentity_6] at h

theorem mvPolynomialIdentity_114 (c : ℝ) (τ : mvPolynomialMatrix A) : (τ.up c).mvPolynomialInProof_4 F = τ.mvPolynomialInProof_4 F + c := zModIdentity_86 F 0 c τ _

theorem expIdentity_7 {a : kroneckerMapTraceEnd} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.zMod_7 F / G) := by simp [kroneckerMapTraceEnd.ex, h]

theorem zModEqZero_6 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) : (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F = 0 := by
  have h := oneIdentity_13 (A := A) F hs 1
  rwa [expIdentity_7 F (valueNeZero_156 s valueNeZero_43), div_one, Real.exp_eq_one_iff] at h

theorem zModBound_11 (s : ℝ) {τ u : mvPolynomialMatrix A} (h : (evalEqZero s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (evalEqZero 0 τ (mvPolynomialMatrix.subInProof_9 A)).T ≠ 0) :
    (evalEqZero s τ u).zMod_7 F ≤ (evalEqZero s (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F + τ.mvPolynomialInProof_4 F := by
  have cut := kroneckerMapTraceEnd.ZXCondition.zModBound F (zXConditionShift_2 s τ u) h
  rwa [kroneckerMapTraceEnd.submatrixIdentity_7 F (valueNeZero_156 s hu) (by exact hτ), kroneckerMapTraceEnd.shiftEqZMod F _ hτ] at cut

theorem zModBound_12 (a : kroneckerMapTraceEnd) (h : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (a.leftInvSourceEq ((1 - θ) • y + θ • y') ((1 - θ) • w + θ • w') ((1 - θ) * c + θ * c')).zMod_7 F ≤
      (1 - θ) * (a.leftInvSourceEq y w c).zMod_7 F + θ * (a.leftInvSourceEq y' w' c').zMod_7 F := by
  have key := kroneckerMapTraceEnd.addLePow_11 F a y y' w w' c c' hθ one_pos
  rw [expIdentity_7 F (by exact h), expIdentity_7 F (by exact h), expIdentity_7 F (by exact h), ← Real.exp_mul, ← Real.exp_mul,
    ← Real.exp_add, Real.exp_le_exp] at key
  simpa only [div_one, mul_comm] using key

theorem evalIffBound_3 {τ u : mvPolynomialMatrix A} (h : (evalEqZero 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (evalEqZero ((1 - θ) * s + θ * s') τ (u.evalIff ((1 - θ) * a + θ * a'))).zMod_7 F ≤
      (1 - θ) * (evalEqZero s τ (u.evalIff a)).zMod_7 F + θ * (evalEqZero s' τ (u.evalIff a')).zMod_7 F := by
  refine le_of_eq_of_le ?_ (zModBound_12 F (evalEqZero 0 τ u) h (evalEqZero s τ (u.evalIff a)).y (evalEqZero s' τ (u.evalIff a')).y
    (evalEqZero s τ (u.evalIff a)).wt (evalEqZero s' τ (u.evalIff a')).wt (evalEqZero s τ (u.evalIff a)).finsuppStrictBound (evalEqZero s' τ (u.evalIff a')).finsuppStrictBound hθ)
  congr 1
  simp only [evalEqZero, integralIdentityIdentity_2, kroneckerMapTraceEnd.up, kroneckerMapTraceEnd.leftInvSourceEq, mvPolynomialMatrix.evalIff]
  congr 1
  · funext v
    cases v with
    | inl l =>
      change _ = (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    | inr l =>
      change _ = (1 - θ) • a • u.d l + θ • a' • u.d l
      simp [add_smul, smul_smul]
  · funext v x
    cases v with
    | inl l =>
      change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    | inr l =>
      change _ * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · ring

end ArithmeticProofFramework.FlatRealization.FlatHyperfilterLeAtTopTheory
