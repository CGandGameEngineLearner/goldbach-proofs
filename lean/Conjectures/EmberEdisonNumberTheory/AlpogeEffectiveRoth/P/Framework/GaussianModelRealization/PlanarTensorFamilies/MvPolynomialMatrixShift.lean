module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.SupIdentity

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] (F : Flat)

theorem kroneckerMapTraceEnd.addIdentity_55 (a : kroneckerMapTraceEnd) (c : ℝ) (x) : (a.up c).supportLeUniv x = a.supportLeUniv x + c := (add_assoc _ _ _).symm

theorem kroneckerMapTraceEnd.ZXCondition.up {a b : kroneckerMapTraceEnd} (h : a.ZXCondition b) (c : ℝ) : (a.up c).ZXCondition (b.up c) :=
  Relation.ReflTransGen.lift (kroneckerMapTraceEnd.up · c) (fun a b ⟨S, hT, hw⟩ => ⟨S, hT, fun x x' h h' =>
    (a.addIdentity_55 c x).trans_le ((add_le_add_left (hw x x' h h') c).trans_eq (b.addIdentity_55 c x').symm)⟩) _ _ h

theorem kroneckerMapTraceEnd.zXConditionEq (G : ℝ) (a : kroneckerMapTraceEnd) (wt : ∀ v, a.X v → ℝ) (finsuppStrictBound : ℝ) (h : ∀ x, (a.leftInvSourceEq a.y wt finsuppStrictBound).supportLeUniv x = a.supportLeUniv x) :
    (a.leftInvSourceEq a.y wt finsuppStrictBound).ex F G = a.ex F G :=
  kroneckerMapTraceEnd.notNotIteTrueEq F G
    (kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).le)
    (kroneckerMapTraceEnd.ZXCondition.locComapSubmodule id (fun _ => rfl) (fun _ _ => 1) (fun _ => id) (fun _ => by simp; rfl) fun z _ => (h z).ge)

theorem kroneckerMapTraceEnd.shiftIdentity_6 (G : ℝ) (a : kroneckerMapTraceEnd) (c : EuclideanPlane) : (a.shift c).ex F G = a.ex F G := by
  by_cases h : a.T = 0
  · exact (ite_eq_left h).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).trans ((congrArg (fun r => Real.exp (r / G)) (a.shiftEqZMod F h c)).trans
      (ite_eq_right h).symm)

theorem kroneckerMapTraceEnd.reflTransGenEq {F F' : Flat} (h : ExpMulCondition F F') (G : ℝ) (a : kroneckerMapTraceEnd) : a.ex F' G = a.matrixGeneralLinearGroup.ex F G := by
  rw [kroneckerMapTraceEnd.ex, kroneckerMapTraceEnd.zModIdentity_65 h]
  rfl

theorem kroneckerMapTraceEnd.valueEqZero_84 (G : ℝ) {a : kroneckerMapTraceEnd} (h : a.T = 0) : a.ex F G = 0 := ite_eq_left h

def mvPolynomialMatrix.shift (e : mvPolynomialMatrix A) (p : EuclideanPlane) : mvPolynomialMatrix A := { e with d := fun l => e.d l + p }

omit [Fintype A] in
theorem mvPolynomialMatrix.Loc.shift {e e' : mvPolynomialMatrix A} (h : e.Loc e') (p : EuclideanPlane) : (e.shift p).Loc (e'.shift p) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, submonoidMembership_2 hK (· + p) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem inlIdentity_5 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integralIdentityIdentity_2 s t u k).supportLeUniv z = t.supportLeUniv (fun l => z (.inl l)) + u.supportLeUniv fun l => z (.inr l) := mvPolynomialMatrix.inlIdentity_4 t u z

private theorem shiftIdentity_18 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (z) :
    (integralIdentityIdentity_2 s t u k).T z = (((t.shift !₂[0, s]).mul u).natDegreeNeEval fun _ : Unit => Function.uncurry k).T () z :=
  (Fintype.sum_prod_type' _).symm.trans (sum_congr rfl fun _ _ => mul_assoc ..)

theorem shiftUncurry {s : ℝ} {t t' : mvPolynomialMatrix B} {u u' : mvPolynomialMatrix A} (h : t.Loc t') (h' : u.Loc u') (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).MatrixTranslateIsSymmPhaseCases (integralIdentityIdentity_2 s t' u' k) := by
  obtain ⟨K, hK, hT, hw⟩ := ((h.shift !₂[0, s]).mul h').natDegreeNeEval fun _ : Unit => Function.uncurry k
  exact kroneckerMapTraceEnd.iffSubmonoid hK (fun x => (shiftIdentity_18 s t u k x).trans ((hT () x).trans
    (sum_congr rfl fun x' _ => congrArg _ (shiftIdentity_18 s t' u' k x').symm)))
    fun x x' h₀ => hw () x x' ((shiftIdentity_18 s t' u' k x').symm.trans_ne h₀)

theorem zXCondition_4 {s : ℝ} {t t' : mvPolynomialMatrix B} {u u' : mvPolynomialMatrix A} (h : t.ZXCondition t') (h' : u.ZXCondition u') (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).ZXCondition (integralIdentityIdentity_2 s t' u' k) :=
  kroneckerMapTraceEnd.ZXCondition.trans (Relation.ReflTransGen.lift (integralIdentityIdentity_2 s · u k)
      (fun _ _ h => shiftUncurry (mvPolynomialMatrix.locIff.1 h).2 (mvPolynomialMatrix.Loc.reflImpl u) k) _ _ h)
    (Relation.ReflTransGen.lift (integralIdentityIdentity_2 s t' · k)
      (fun _ _ h => shiftUncurry (mvPolynomialMatrix.Loc.reflImpl t') (mvPolynomialMatrix.locIff.1 h).2 k) _ _ h')

theorem comapSubmoduleIdentity_10 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (φ : B' → B) (ψ : A' → A) {k' : B' → A' → ℚ} {k : B → A → ℚ}
    (h : ∀ f : B → A → ℚ, ∑ β, ∑ α, k' β α * f (φ β) (ψ α) = ∑ β, ∑ α, k β α * f β α) :
    integralIdentityIdentity_2 s (t.comapSubmodule φ) (u.comapSubmodule ψ) k' = integralIdentityIdentity_2 s t u k := by
  refine congrArg (integralIdentityIdentity_2 s t u k).evalIffShift (funext fun z => ?_)
  simp only [mul_assoc]
  exact h fun β α => t.T β (fun l => z (.inl l)) * u.T α fun l => z (.inr l)

theorem aevalIdentityIdentity_82 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    integralIdentityIdentity_2 s t u k = integralIdentityIdentity_2 s t (u.natDegreeNeEval k) fun β β' => aevalIdentity_3 (β = β') := by
  refine congrArg (integralIdentityIdentity_2 s t u k).evalIffShift (funext fun z => sum_congr rfl fun β _ => ?_)
  refine Eq.trans ?_ ((sum_congr rfl fun _ _ => mul_assoc ..).trans (aevalIdentityIdentity_7 β _)).symm
  exact ((mul_sum ..).trans (sum_congr rfl fun _ _ => (mul_left_comm ..).trans (mul_assoc ..).symm)).symm

theorem shiftUncurryLoc {s : ℝ} (t : mvPolynomialMatrix B) {u : mvPolynomialMatrix A} {u' : mvPolynomialMatrix A'} {k : B → A → ℚ} {k' : B → A' → ℚ}
    (h : (u.natDegreeNeEval k).Loc (u'.natDegreeNeEval k')) : (integralIdentityIdentity_2 s t u k).MatrixTranslateIsSymmPhaseCases (integralIdentityIdentity_2 s t u' k') := by
  rw [aevalIdentityIdentity_82 s t u, aevalIdentityIdentity_82 s t u']
  exact shiftUncurry (mvPolynomialMatrix.Loc.reflImpl t) h _

theorem addIdentity_217 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (c c' : ℝ) :
    integralIdentityIdentity_2 s (t.up c) (u.up c') k = (integralIdentityIdentity_2 s t u k).up (c + c') :=
  congrArg ((integralIdentityIdentity_2 s t u k).leftInvSourceEq (integralIdentityIdentity_2 s t u k).y (integralIdentityIdentity_2 s t u k).wt) (add_add_add_comm ..)

theorem zXConditionGt (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (c : ℚ) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u fun β α => c * k β α).ZXCondition (integralIdentityIdentity_2 s t u k) := by
  refine (shiftUncurryLoc t (mvPolynomialMatrix.Loc.locInProof_10 (e := u.natDegreeNeEval fun β α => c * k β α) (e' := u.natDegreeNeEval k) id
    (fun l _ _ h => h l rfl) (fun _ => c) (submonoidMembership c) (fun β x => ?_) fun _ _ _ => le_rfl)).evalDistinct
  exact (sum_congr rfl fun _ _ => mul_assoc ..).trans (mul_sum univ (fun α => k β α * u.T α x) c).symm

private theorem shiftGt_5 (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) (p q : EuclideanPlane)
    (h : !₂[0, s] + p = q) (h' : p = !₂[0, -s] + q) :
    ((integralIdentityIdentity_2 s t u k).shift p).ZXCondition ((integralIdentityIdentity_2 (-s) u t fun α β => k β α).shift q) := by
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule Sum.swap ?_ (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_) fun z _ => ?_
  · rintro (l | l)
    · exact (add_assoc ..).trans (congrArg _ h'.symm)
    · exact ((add_assoc ..).trans (congrArg _ h)).symm
  · rw [prod_const_one, one_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm ..)
  · refine ((inlIdentity_5 s t u k z).trans (Eq.symm ((inlIdentity_5 (-s) u t (fun α β => k β α) _).trans ?_))).le
    exact add_comm _ _

theorem addZeroFinCasesGt (G s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).ex F G = (integralIdentityIdentity_2 (-s) u t fun α β => k β α).ex F G := by
  have h : (!₂[0, s] : EuclideanPlane) + 0 = !₂[0, s] := add_zero _
  have h' : (0 : EuclideanPlane) = !₂[0, -s] + !₂[0, s] := by
    ext i
    fin_cases i <;> simp
  have h₂ := shiftGt_5 (-s) u t (fun α β => k β α) _ _ h'.symm (by rw [neg_neg, h])
  rw [neg_neg] at h₂
  rw [← kroneckerMapTraceEnd.shiftIdentity_6 F G _ 0, kroneckerMapTraceEnd.notNotIteTrueEq F G (shiftGt_5 s t u k _ _ h h') h₂, kroneckerMapTraceEnd.shiftIdentity_6]

theorem finCasesAddCommEq (s : ℝ) (t : mvPolynomialMatrix B) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s t u k).matrixGeneralLinearGroup = integralIdentityIdentity_2 (-s) t.matrixGeneralLinearGroup u.matrixGeneralLinearGroup k := by
  refine congrArg (fun y => (integralIdentityIdentity_2 s t u k).leftInvSourceEq y (integralIdentityIdentity_2 s t u k).wt (integralIdentityIdentity_2 s t u k).finsuppStrictBound) (funext ?_)
  rintro (l | l)
  · change recInProof_2 (t.d l + !₂[0, s]) = recInProof_2 (t.d l) + !₂[0, -s]
    ext i
    fin_cases i <;> simp [recInProof_2, add_comm]
  · rfl

end ArithmeticProofFramework.FlatRealization
