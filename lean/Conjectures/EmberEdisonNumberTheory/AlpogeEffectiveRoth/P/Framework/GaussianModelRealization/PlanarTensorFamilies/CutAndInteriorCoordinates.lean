module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ComapSubmodule
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ExpIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
open Flat (Vleft)

variable (F : Flat) {A : Type} [Fintype A]

theorem keyProdIteZero {a b : kroneckerMapTraceEnd} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.supportLeUniv x ≤ b.supportLeUniv (ψ x)) : a.ZXCondition b := by
  refine (kroneckerMapTraceEnd.iffSubmonoid (K := fun x x' => aevalIdentity_3 (x' = ψ x)) (aevalIdentityMemSubmonoid b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).evalDistinct
  · rw [aevalIdentityIdentity_8, hT]
  · obtain rfl : x' = ψ x := aevalIdentityIffP.1 h'
    exact hw x (hT x ▸ h)

theorem zModBound_17 (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → EuclideanPlane) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.leftInvSourceEq y a.wt a.finsuppStrictBound).zMod_7 F ≤ a.zMod_7 F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := updateLeSSup F.toTensorValuation h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.d_eq_dist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T a.wt + a.finsuppStrictBound ≤ (polynomialGNonneg F.toTensorValuation a.y).sSupInProof_2 a.T a.wt + a.finsuppStrictBound + _
  linarith

private theorem zModBound_36 {a b : kroneckerMapTraceEnd} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.zMod_7 F ≤ b.zMod_7 F + s := by
  rw [kroneckerMapTraceEnd.expIdentity_20 F 1 ha, kroneckerMapTraceEnd.expIdentity_20 F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem recGtLeZMod {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → EuclideanPlane) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.recGt v₀ c q).zMod_7 F ≤ a.zMod_7 F + Real.pi * R * Real.log (Fintype.card M) :=
  zModBound_36 F ((kroneckerMapTraceEnd.evalDistinct_6 a v₀ c q).lamNeZero h0) h0 (kroneckerMapTraceEnd.recGtLeExp F a v₀ c q hR hq one_pos)

theorem zModBound_12 (a : kroneckerMapTraceEnd) (h0 : a.T ≠ 0) (y y' : a.V → EuclideanPlane) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.leftInvSourceEq (s • y + t • y') (s • w + t • w') (s * c + t * c')).zMod_7 F ≤
      s * (a.leftInvSourceEq y w c).zMod_7 F + t * (a.leftInvSourceEq y' w' c').zMod_7 F := by
  have h := (sSupGt F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') ≤
    s * (polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + t * (polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' at h
  change (polynomialGNonneg F.toTensorValuation (s • y + t • y')).sSupInProof_2 a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((polynomialGNonneg F.toTensorValuation y).sSupInProof_2 a.T w + c) + t * ((polynomialGNonneg F.toTensorValuation y').sSupInProof_2 a.T w' + c')
  linarith

theorem eqUpdateIffEq (a : kroneckerMapTraceEnd) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.leftInvSourceEq y w c = a.leftInvSourceEq y' w' c' := by rw [hy, hw, hc]

theorem addIdentity_172 (s t : ℝ) : (!₂[0, s] : EuclideanPlane) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem mulIdentity_333 (s t : ℝ) : s • (!₂[0, t] : EuclideanPlane) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem mulEqZero_9 : (!₂[0, 0] : EuclideanPlane) = 0 := by
  ext i
  fin_cases i <;> simp

theorem normEqS {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : EuclideanPlane)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def submoduleMatrixSubmodule (s : ℝ) (t u : mvPolynomialMatrix A) : kroneckerMapTraceEnd := integralIdentityIdentity_2 s t u fun β α => aevalIdentity_3 (β = α)

theorem zModIdentity_69 (s : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero s t u).zMod_7 F + s * Real.log (Fintype.card A) = (submoduleMatrixSubmodule s t u).zMod_7 F :=
  (congrArg (· + _) (kroneckerMapTraceEnd.zModIdentity_21 F (submoduleMatrixSubmodule s t u) _)).trans (neg_add_cancel_right ..)

theorem inlIdentity_32 (s : ℝ) (t u : mvPolynomialMatrix A) (z) :
    (submoduleMatrixSubmodule s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (aevalIdentityIdentity_7 β _)

theorem aevalIdentityIdentity_24 (ω : A) (z) : (mvPolynomialMatrix.subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := (aevalIdentityIdentity_5 1).trans (mul_one _)

theorem valueEqZero_217 (z) : (mvPolynomialMatrix.subInProof_9 A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero

theorem valueNeZero_43 [Nonempty A] : ∃ ω, (mvPolynomialMatrix.subInProof_9 A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (aevalIdentityIdentity_24 ..).trans_ne (aevalIdentityIffP.2 rfl)⟩⟩

def cutOutInWeightGt (s : ℝ) (u : mvPolynomialMatrix A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).X v := Sum.rec (fun _ => ω) x

theorem inlIdentitySumCongrEq (s : ℝ) (u : mvPolynomialMatrix A) (ω x) : (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T (cutOutInWeightGt s u ω x) = u.T ω x :=
  (inlIdentity_32 ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (aevalIdentityIdentity_24 ..)).trans (aevalIdentityIdentity_7 _ _))

theorem inlIdentityZeroAddEq (s : ℝ) (u : mvPolynomialMatrix A) (ω x) : (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).supportLeUniv (cutOutInWeightGt s u ω x) = u.supportLeUniv x :=
  (inlIdentity_5 ..).trans ((congrArg (· + _) (valueEqZero_217 _)).trans (zero_add _))

theorem valueNeZero_56 (s : ℝ) {u : mvPolynomialMatrix A} (hu : ∃ ω, u.T ω ≠ 0) : (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨cutOutInWeightGt s u ω x, (inlIdentitySumCongrEq ..).trans_ne hx⟩

section cutAndInteriorCoordinates
variable (s : ℝ) (u : mvPolynomialMatrix A) (m : ℕ)

def cutAndInteriorCoordinates : kroneckerMapTraceEnd := IteNeRightIffFlatTheory.productSubmodules fun _ : Fin m => submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u

variable {m} in
def cutAndInteriorCoordinates_2 (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (cutAndInteriorCoordinates s u m).X v :=
  fun p => cutOutInWeightGt s u (ω p.1) (x p.1) p.2

theorem cutAndInteriorCoordinatesEqProd (ω x) : (cutAndInteriorCoordinates s u m).T (cutAndInteriorCoordinates_2 s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).T (cutOutInWeightGt s u (ω p) (x p))) _ fun p => inlIdentitySumCongrEq s u (ω p) (x p)

theorem cutAndInteriorCoordinatesEqSum (ω x) : (cutAndInteriorCoordinates s u m).supportLeUniv (cutAndInteriorCoordinates_2 s u ω x) = ∑ p, u.supportLeUniv (x p) :=
  (IteNeRightIffFlatTheory.productSubmodulesEqSum ..).trans (sum_congr rfl fun p _ => inlIdentityZeroAddEq s u (ω p) (x p))

variable {u}
theorem cutAndInteriorCoordinatesNeZero (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).T ≠ 0 := IteNeRightIffFlatTheory.productSubmodulesNeZero fun _ => valueNeZero_56 s hu

theorem cutAndInteriorCoordinatesEqZMod (hu : ∃ ω, u.T ω ≠ 0) : (cutAndInteriorCoordinates s u m).zMod_7 F = m * (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) u).zMod_7 F := by
  rw [cutAndInteriorCoordinates, IteNeRightIffFlatTheory.productSubmodulesEqSum_2 F _ fun _ => valueNeZero_56 s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end cutAndInteriorCoordinates

theorem zModEqLog [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (submoduleMatrixSubmodule s (mvPolynomialMatrix.subInProof_9 A) (mvPolynomialMatrix.subInProof_9 A)).zMod_7 F = s * Real.log (Fintype.card A) := by
  have h := oneIdentity_13 (A := A) F hs 1
  rw [kroneckerMapTraceEnd.expIdentity_20 F 1 (a := evalEqZero s _ _) (valueNeZero_56 s valueNeZero_43), div_one, Real.exp_eq_one_iff] at h
  rw [← zModIdentity_69, h, zero_add]

end ArithmeticProofFramework.FlatRealization.ProdUnivSuccAboveSumUnivSuccAboveTheory
