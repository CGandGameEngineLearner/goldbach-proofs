module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodulesEqProd

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
open mvPolynomialMatrix
variable {A B : Type} (F : Flat) {R : ℝ}

def endInProof_10 (Y : kroneckerMapTraceEnd) : mvPolynomialMatrix Unit := { L := Y.V, X := Y.X, T := fun _ => Y.T, d := Y.y, wt := Y.wt, finsuppStrictBound := Y.finsuppStrictBound }

def comapSubmodule_3 (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) : mvPolynomialMatrix A := (e.mul (endInProof_10 Y)).comapSubmodule (·, ())

theorem comapSubmoduleEqInl (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (z) :
    (comapSubmodule_3 e Y).supportLeUniv z = e.supportLeUniv (fun l => z (.inl l)) + Y.supportLeUniv fun v => z (.inr v) := inlIdentity_4 e (endInProof_10 Y) z

theorem comapSubmoduleIdentity_42 (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (c : ℝ) : (comapSubmodule_3 e Y).up c = comapSubmodule_3 (e.up c) Y :=
  congrArg (fun w => { comapSubmodule_3 e Y with finsuppStrictBound := w }) (add_right_comm ..)

variable [Fintype A] [Fintype B]

theorem comapSubmoduleZXCondition (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) (f : mvPolynomialMatrix B) : ((comapSubmodule_3 e Y).mul f).ZXCondition (comapSubmodule_3 (e.mul f) Y) := by
  refine ZXCondition.locComapSubmodule (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro ((l | l) | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inr l, rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩]
  · rw [prod_const_one, one_mul]
    exact mul_right_comm ..
  · refine ((inlIdentity_4 ..).trans ((congrArg (· + _) (comapSubmoduleEqInl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((comapSubmoduleEqInl ..).trans (congrArg (· + _) (inlIdentity_4 ..)))

theorem comapSubmoduleZXCondition_3 (f : mvPolynomialMatrix B) (e : mvPolynomialMatrix A) (Y : kroneckerMapTraceEnd) : (f.mul (comapSubmodule_3 e Y)).ZXCondition (comapSubmodule_3 (f.mul e) Y) := by
  refine ZXCondition.locComapSubmodule (fun | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr v => .inr (.inr v)) ?_ ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun ω z => ?_) fun ω z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rintro (l | l | l)
    exacts [Or.inr ⟨.inl (.inl l), rfl⟩, Or.inr ⟨.inl (.inr l), rfl⟩, Or.inr ⟨.inr l, rfl⟩]
  · rw [prod_const_one, one_mul]
    exact (mul_assoc ..).symm
  · refine ((inlIdentity_4 ..).trans ((congrArg (_ + ·) (comapSubmoduleEqInl ..)).trans ((add_assoc ..).symm.trans ?_))).le
    exact Eq.symm ((comapSubmoduleEqInl ..).trans (congrArg (· + _) (inlIdentity_4 ..)))

theorem comapSubmoduleZXCondition_2 {e e' : mvPolynomialMatrix A} (h : e.ZXCondition e') (Y : kroneckerMapTraceEnd) : (comapSubmodule_3 e Y).ZXCondition (comapSubmodule_3 e' Y) :=
  (h.mul (ZXCondition.reflImpl _)).comapSubmodule _

theorem comapSubmoduleZXCondition_4 (s : ℝ) (t : mvPolynomialMatrix B) (Y : kroneckerMapTraceEnd) (u : mvPolynomialMatrix A) (k : B → A → ℚ) :
    (integralIdentityIdentity_2 s (comapSubmodule_3 t Y) u k).ZXCondition ((integralIdentityIdentity_2 s t u k).mul (Y.shift !₂[0, s])) := by
  refine kroneckerMapTraceEnd.ZXCondition.locComapSubmodule (fun | .inl (.inl l) => .inl (.inl l) | .inl (.inr l) => .inr l | .inr v => .inl (.inr v)) ?_
    (fun _ _ => 1) (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
  · rintro ((l | l) | l) <;> rfl
  · rw [prod_const_one, one_mul]
    refine Eq.symm ((sum_mul ..).trans (sum_congr rfl fun β _ => (sum_mul ..).trans (sum_congr rfl fun α _ => ?_)))
    exact (mul_right_comm ..).trans (congrArg (· * _) (mul_assoc ..))
  · refine ((inlIdentity_5 ..).trans ((congrArg (· + _) (comapSubmoduleEqInl ..)).trans ((add_right_comm ..).trans ?_))).le
    exact Eq.symm ((IteNeRightIffFlatTheory.inlIdentity_4 ..).trans (congrArg (· + _) (inlIdentity_5 ..)))

theorem aevalIdentityIdentity_24 (ω : A) (z) : (subInProof_9 A).T ω z = aevalIdentity_3 (z () = ω) := (aevalIdentityIdentity_5 1).trans (mul_one _)

theorem valueEqZero_542 (z) : (subInProof_9 A).supportLeUniv z = 0 := (add_zero _).trans sum_const_zero

theorem aevalIdentityEqInr_2 (s : ℝ) (τ : mvPolynomialMatrix A) (z) : (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T z =
    τ.T (z (.inr ())) fun l => z (.inl l) := by
  refine (sum_congr rfl fun β _ => (sum_congr rfl fun α _ => mul_assoc ..).trans (aevalIdentityIdentity_7 β _)).trans ?_
  exact (sum_congr rfl fun β _ => (congrArg _ (aevalIdentityIdentity_24 ..)).trans (mul_comm ..)).trans (aevalIdentityIdentity_7 ..)

theorem shiftGtAevalIdentity (s : ℝ) (τ : mvPolynomialMatrix A) :
    (τ.shift !₂[0, s]).Loc (comapSubmodule_3 (subInProof_9 A) (integralIdentityIdentity_2 s τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α))) := by
  refine Loc.locInProof_5 (P := fun _ => A × ∀ l, τ.X l)
    (fun ω p => Sum.rec (fun _ => ω) (Sum.rec p.2 fun _ => p.1)) (fun _ p => τ.T p.1 p.2) (fun ω x => ?_)
    (K := fun x x' => aevalIdentity_3 ((x' (.inr (.inr ())) : A) = x' (.inl ())) * aevalIdentity_3 ((fun l => x' (.inr (.inl l))) = x))
    (mulMemSubmonoid (ProdCoeSortCondition.zModIff (z := 0) fun _ _ _ _ _ h => by rw [h (.inr (.inr ())) rfl, h (.inl ()) rfl])
      (aevalIdentityMemSubmonoid (τ.shift !₂[0, s]).d (fun l x x' => x' (.inr (.inl l)) = x l)
        (fun l _ _ _ _ h h' => by simp only [h l rfl, h' (.inr (.inl l)) rfl]) fun _ _ => funext_iff))
    (fun ω x => ?_) fun ω x p _ h => ?_
  · refine (congrArg₂ (· * ·) (aevalIdentityIdentity_24 ω fun l => x (.inl l)) (aevalIdentityEqInr_2 s τ fun l => x (.inr l))).trans ?_
    refine (congrArg _ (aevalIdentityIdentity_8 (J := A × ∀ l, τ.X l) (x (.inr (.inr ())), fun l => x (.inr (.inl l)))
      fun p => τ.T p.1 p.2).symm).trans ((mul_sum ..).trans (sum_congr rfl fun p _ => (mul_assoc ..).symm.trans ?_))
    refine congrArg (· * _) ((aevalIdentityIdentity_4 ..).symm.trans (congrArg aevalIdentity_3 (propext ⟨fun h => funext ?_, ?_⟩)))
    · obtain ⟨rfl, rfl⟩ := h
      rintro (l | l | l) <;> rfl
    · rintro rfl
      exact ⟨rfl, rfl⟩
  · refine (aevalIdentityIdentity_8 (J := A × ∀ l, τ.X l) (ω, x) fun p => τ.T p.1 p.2).symm.trans (sum_congr rfl fun p _ => ?_)
    exact congrArg (· * _) ((congrArg aevalIdentity_3 (propext Prod.ext_iff)).trans (aevalIdentityIdentity_4 ..))
  · obtain rfl : p.2 = x := aevalIdentityIffP.1 (right_ne_zero_of_mul h)
    refine Eq.ge ((comapSubmoduleEqInl ..).trans ((congrArg₂ (· + ·) (valueEqZero_542 _) (inlIdentity_5 ..)).trans ?_))
    exact (zero_add _).trans ((congrArg _ (valueEqZero_542 _)).trans (add_zero _))

theorem zXConditionShift (s s' : ℝ) (t u : mvPolynomialMatrix A) :
    (evalEqZero (s + s') t u).ZXCondition ((evalEqZero s (subInProof_9 A) u).mul ((evalEqZero s' t (subInProof_9 A)).shift !₂[0, s])) := by
  have h₁ (k) : integralIdentityIdentity_2 (s + s') t u k = integralIdentityIdentity_2 s (t.shift !₂[0, s']) u k := by
    refine congrArg (fun y => (integralIdentityIdentity_2 s t u k).leftInvSourceEq y (integralIdentityIdentity_2 s t u k).wt (integralIdentityIdentity_2 s t u k).finsuppStrictBound) (funext ?_)
    rintro (l | l)
    · change t.d l + !₂[0, s + s'] = t.d l + !₂[0, s'] + !₂[0, s]
      ext i
      fin_cases i <;> simp [add_assoc, add_comm]
    · rfl
  have h₂ (a b : kroneckerMapTraceEnd) (c c' : ℝ) (p : EuclideanPlane) : (a.up c).mul ((b.up c').shift p) = (a.mul (b.shift p)).up (c + c') :=
    congrArg (fun w => { a.mul (b.shift p) with finsuppStrictBound := w }) (add_add_add_comm ..)
  rw [withLpIdentity, withLpIdentity, withLpIdentity, h₁, h₂, add_mul, neg_add]
  exact ((shiftUncurry (shiftGtAevalIdentity s' t) (Loc.reflImpl u) _).evalDistinct.trans (comapSubmoduleZXCondition_4 ..)).up _

theorem pderivEqAeval (τ : mvPolynomialMatrix A) (hR : 0 ≤ R) (hτ : ∀ l, ‖τ.d l‖ ≤ R) : ∃ Y : kroneckerMapTraceEnd, Y.T ≠ 0 ∧ Y.zMod_7 F = τ.mvPolynomialInProof_4 F ∧
    (∀ v, ‖Y.y v‖ ≤ R) ∧ τ.ZXCondition (comapSubmodule_3 (subInProof_9 A) Y) := by
  have h0 : (!₂[0, 0] : EuclideanPlane) = 0 := by
    ext i
    fin_cases i <;> rfl
  by_cases h : (integralIdentityIdentity_2 0 τ (subInProof_9 A) fun β α => aevalIdentity_3 (β = α)).T = 0
  ·
    have inlInProof_57 (ω x) : τ.T ω x = 0 := (aevalIdentityEqInr_2 0 τ (Sum.rec x fun _ => ω)).symm.trans (congrFun h _)
    refine ⟨(kroneckerMapTraceEnd.mvPolynomialIdentity Unit τ.d).up (τ.mvPolynomialInProof_4 F), Function.ne_iff.2 ⟨fun _ => (), ?_⟩, ?_, hτ,
      Loc.evalDistinct ⟨_, submonoidMembership 0, fun ω x => ?_, fun _ _ _ _ h => absurd rfl h⟩ fun l => Or.inr ⟨.inr l, rfl⟩⟩
    · exact (ite_eq_left fun _ _ => rfl).trans_ne one_ne_zero
    · simp [kroneckerMapTraceEnd.zModIdentity_21, kroneckerMapTraceEnd.zModEqVleft]
    · simp [inlInProof_57]
  · have e := shiftGtAevalIdentity 0 τ
    rw [show τ.shift !₂[0, 0] = τ by simp only [mvPolynomialMatrix.shift, h0, add_zero]] at e
    refine ⟨_, h, ?_, ?_, e.evalDistinct fun l => Or.inr ⟨.inr (.inl l), ?_⟩⟩
    · rw [mvPolynomialMatrix.mvPolynomialInProof_4, withLpIdentity, kroneckerMapTraceEnd.zModIdentity_21, zero_mul, neg_zero, add_zero]
    · rintro (l | l)
      · exact (congrArg norm ((congrArg _ h0).trans (add_zero _))).trans_le (hτ l)
      · exact norm_zero.trans_le hR
    · exact (congrArg _ h0).trans (add_zero _)

end ArithmeticProofFramework.FlatRealization.ProdConstOnePropextTheory
