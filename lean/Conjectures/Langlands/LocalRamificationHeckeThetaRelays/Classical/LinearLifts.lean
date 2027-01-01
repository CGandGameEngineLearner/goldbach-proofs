import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Classical.Split

namespace LanglandsBCKit.LocalInterfaces

/-! Recover Weil–Deligne data from the subgroup restrictions of an
ordinary lift. Neither nilpotence nor covariance is an input. -/

noncomputable section
namespace LanglandsBCLocal.Weil.LinearLifts

open SemidirectProduct Parameters CategoryTheory

variable {W V : Type*} [Group W] [AddCommGroup V] [Module ℂ V] {q : ℕ}
  {d : W →* Multiplicative ℤ} {φ : W} {hq : 1 < q}

abbrev LinearSide (d : W →* Multiplicative ℤ) (hq : 1 < q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Lifts (splitProjection V W) (liftProjection d hq)

variable (A : LinearSide d hq V)

def total : Representation ℂ (Deligne d hq) V :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (read A))

def action : Representation ℂ W V := (total A).comp inr

def additive (t : ℂ) : Module.End ℂ V := total A (inl (Multiplicative.ofAdd t))

def logTerm : Module.End ℂ V := additive A 1 - 1

def Linear : Prop := ∀ t, additive A t = 1 + t • logTerm A

theorem nil (h : Linear A) : logTerm A ^ 2 = 0 := by
  have e : additive A (1 + 1) = additive A 1 * additive A 1 := by
    change total A (inl (Multiplicative.ofAdd (1 : ℂ) * Multiplicative.ofAdd (1 : ℂ))) = _
    rw [map_mul, map_mul]
    rfl
  rw [h, h, add_smul, one_smul, add_mul, one_mul, mul_add, mul_one, ← add_assoc 1] at e
  rw [pow_two]
  apply add_left_cancel (a := logTerm A)
  apply add_left_cancel (a := 1 + logTerm A)
  simpa only [add_zero, add_assoc] using e.symm

theorem covariance (h : Linear A) (w : W) (v : V) :
    action A w (logTerm A v) =
      (q : ℂ) ^ (-(d w).toAdd) • logTerm A (action A w v) := by
  let c := (q : ℂ) ^ (-(d w).toAdd)
  have e : inr w * inl (Multiplicative.ofAdd (1 : ℂ)) =
      (inl (Multiplicative.ofAdd c) : Deligne d hq) * inr w := by
    apply SemidirectProduct.ext
    · simp only [mul_left, left_inr, one_mul, right_inr, left_inl, map_one, mul_one]
      apply Multiplicative.toAdd.injective
      exact mul_one c
    · simp
  have e' : action A w * additive A 1 = additive A c * action A w := by
    unfold action additive
    rw [MonoidHom.comp_apply, ← map_mul, ← map_mul, e]
  rw [h, h, one_smul] at e'
  simpa only [mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, map_add,
    LinearMap.smul_apply, add_right_inj] using LinearMap.congr_fun e' v

theorem recover (h : Linear A) (a : Deligne d hq) :
    total A a = (1 + a.left.toAdd • logTerm A) * action A a.right := by
  rw [← h, additive, action, MonoidHom.comp_apply, ← map_mul]
  exact congrArg (total A) (inl_left_mul_inr_right a).symm

variable [TopologicalSpace W]

structure Regular (φ : W) (A : LinearSide d hq V) : Prop where
  degree : (d φ).toAdd = 1
  kernel : ∃ U : OpenSubgroup W, ∀ w ∈ U, action A w = 1
  semisimple : Module.End.IsSemisimple (action A φ)
  linear : Linear A

def objects (d : W →* Multiplicative ℤ) (φ : W) (hq : 1 < q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ObjectProperty (LinearSide d hq V) := Regular φ

abbrev Objects (d : W →* Multiplicative ℤ) (φ : W) (hq : 1 < q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] := (objects d φ hq V).FullSubcategory

def extract (h : Regular φ A) : Parameter d φ q V :=
  ⟨(action A, logTerm A), hq, h.degree, h.kernel, h.semisimple, ⟨2, nil A h.linear⟩,
    covariance A h.linear⟩

variable [Module.Finite ℂ V]

theorem inverse (h : Regular φ A) (hV : Module.finrank ℂ V = 2) :
    (extract A h).asLift hq hV = A := by
  apply readInjective
  apply MonoidHom.ext
  intro a
  apply Prod.ext
  · exact Units.ext (recover A h.linear a).symm
  · exact (DFunLike.congr_fun (over A) a).symm

variable (D : Parameter d φ q V) (size : 1 < q) (hV : Module.finrank ℂ V = 2)

theorem recoverAction : action (D.asLift size hV) = D.rep := by
  apply MonoidHom.ext
  intro w
  apply LinearMap.ext
  intro v
  change D.integrate size (D.square hV) (inr w) v = _
  simp [Parameter.integrate_apply]

theorem recoverAdditive (t : ℂ) :
    additive (D.asLift size hV) t = 1 + t • D.monodromy := by
  apply LinearMap.ext
  intro v
  change D.integrate size (D.square hV) (inl (Multiplicative.ofAdd t)) v = _
  simp [Parameter.integrate_apply]

theorem recoverLog : logTerm (D.asLift size hV) = D.monodromy := by
  rw [logTerm, recoverAdditive, one_smul, add_sub_cancel_left]

def includeParameter : Objects d φ size V :=
  ⟨D.asLift size hV, D.property.degree, by
    rw [recoverAction]
    exact D.property.kernel, by
    rw [recoverAction]
    exact D.property.semisimple, fun t => by rw [recoverAdditive, recoverLog]⟩

abbrev Labels (d : W →* Multiplicative ℤ) (φ : W) (hq : 1 < q)
    (V : Type*) [AddCommGroup V] [Module ℂ V] :=
  Quotient (isIsomorphicSetoid (Objects d φ hq V))

def toLabel : Labels d φ size V := Quotient.mk _ (includeParameter D size hV)

theorem toLabelEq (E : Parameter d φ q V) :
    toLabel D size hV = toLabel E size hV ↔ D.Same E := by
  rw [← D.liftEq E size hV]
  constructor
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact Quotient.sound (show Nonempty (_ ≅ _) from ⟨(objects d φ size V).ι.mapIso e⟩)
  · intro h
    obtain ⟨e⟩ := Quotient.exact h
    exact Quotient.sound (show Nonempty (_ ≅ _) from ⟨(objects d φ size V).isoMk e⟩)

def equivalence (d : W →* Multiplicative ℤ) (φ : W) (size : 1 < q)
    (hV : Module.finrank ℂ V = 2) : Weil.Classes d φ q V ≃ Labels d φ size V :=
  Equiv.ofBijective
    (Quotient.lift (fun D : Parameter d φ q V => toLabel D size hV)
      (fun D E => (toLabelEq D size hV E).mpr)) (by
    constructor
    · intro a b e
      induction a using Quotient.inductionOn with
      | _ X =>
        induction b using Quotient.inductionOn with
        | _ Y => exact Quotient.sound ((toLabelEq X size hV Y).mp e)
    · intro a
      induction a using Quotient.inductionOn with
      | _ X =>
        refine ⟨Quotient.mk _ (extract X.obj (φ := φ) X.property), ?_⟩
        apply congrArg (Quotient.mk _)
        exact ObjectProperty.FullSubcategory.ext (inverse X.obj X.property hV))

end LanglandsBCLocal.Weil.LinearLifts
end

end LanglandsBCKit.LocalInterfaces
