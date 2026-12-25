module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.TensorValuationMetrics.GrindPerm
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace hPowIdentity_7
open Finset MulUnusedSectionVarsTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D IsSymmSubCondition X : Type} [Fintype D] [Fintype IsSymmSubCondition]

abbrev FrameCondition (D IsSymmSubCondition : Type) := (Bool × D × D) ⊕ IsSymmSubCondition
abbrev TwoFamGenSymData (D IsSymmSubCondition : Type) := D × D × D × IsSymmSubCondition
abbrev isLeftIsRight (D IsSymmSubCondition : Type) := {k : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition // ¬ (k.2.1.isLeft ∧ k.2.2.isRight)}
def toAffinePoint_6 (g : TwoFamGenSymData D IsSymmSubCondition) : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition := (g.2.1, .inl (false, g.1, g.2.2.1), .inr g.2.2.2)
def expIdentity_5 (g : TwoFamGenSymData D IsSymmSubCondition) : D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition := (g.1, .inl (true, g.2.1, g.2.2.1), .inr g.2.2.2)
lemma elimSubtype : (Sum.elim Subtype.val (Sum.elim toAffinePoint_6 expIdentity_5) :
    isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition → D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition).Bijective := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩) (⟨a', ha'⟩ | ⟨a', b', c', d'⟩ | ⟨a', b', c', d'⟩) h <;>
      simp [toAffinePoint_6, expIdentity_5] at h ⊢ <;> grind
  · rintro ⟨k, ⟨_ | _, t, u⟩ | a, b | b⟩
    exacts [⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inr (.inl (t, k, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩,
      ⟨.inr (.inr (k, t, u, b)), rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩, ⟨.inl ⟨_, by simp⟩, rfl⟩]

def equivPerm : Bool → FrameCondition D IsSymmSubCondition → FrameCondition D IsSymmSubCondition
  | true, .inl (s, t, u) => .inl (s, u, t)
  | _, l => l
@[simp] lemma renameEqF (b) (l : FrameCondition D IsSymmSubCondition) : equivPerm b (equivPerm b l) = l := by cases b <;> rcases l with ⟨s, t, u⟩ | _ <;> rfl
@[simp] lemma equivPerm_26 (b) (l : IsSymmSubCondition) : equivPerm (D := D) b (.inr l) = .inr l := by cases b <;> rfl
def equivPermInvolutive (b b' : Bool) (k : isLeftIsRight D IsSymmSubCondition) : isLeftIsRight D IsSymmSubCondition := ⟨(k.1.1, equivPerm b k.1.2.1, equivPerm b' k.1.2.2), by
  rcases k with ⟨⟨k, ⟨s, t, u⟩ | a, ⟨s', t', u'⟩ | a'⟩, h⟩ <;> cases b <;> cases b' <;> exact h⟩
lemma involutiveGt (b : Bool) (b' : D → Bool) : Function.Involutive fun k : isLeftIsRight D IsSymmSubCondition => equivPermInvolutive b (b' k.1.1) k :=
  fun k => by simp [equivPermInvolutive]
def degreeEqValuation (π : D → Equiv.Perm X) : FrameCondition D IsSymmSubCondition → Equiv.Perm X := Sum.elim (fun l => π l.2.1) fun _ => 1
def existsCastSubmatrix (g : TwoFamGenSymData D IsSymmSubCondition) : Fin 4 → FrameCondition D IsSymmSubCondition := ![(toAffinePoint_6 g).2.1, (expIdentity_5 g).2.1, .inr g.2.2.2, .inr g.2.2.2]
def mvPolynomialIdentity_8 (π : D → Equiv.Perm X) (g : TwoFamGenSymData D IsSymmSubCondition) : Fin 4 → Equiv.Perm X := ![1, 1, π g.2.1, π g.1]

def sumLeIsNonarchimedean (π : D → Equiv.Perm X) : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition → Bool → Equiv.Perm X :=
  Sum.elim (fun k b => cond b (degreeEqValuation π k.1.2.2 * π k.1.1) (degreeEqValuation π k.1.2.1)) fun g b => π (cond b g.2.1 g.1)

end
end hPowIdentity_7
