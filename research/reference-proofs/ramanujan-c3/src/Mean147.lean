import Det147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

open Averaging
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {J : Subgroup (End ℂ V)ˣ} (P : End ℂ V)
  (b : Dual ℂ (regularTuples J 1))

def sample (J : Subgroup (End ℂ V)ˣ) (l : Dual ℂ (End ℂ V)) :
    regularTuples J 1 :=
  ⟨fun x => l (Integration.conjMap (x 0).val P),
    ((matrix_direct.mul (matrix_const P)).mul matrix_inverse) l⟩

def meanFunctional : Dual ℂ (Dual ℂ (End ℂ V)) where
  toFun l := b (sample P J l)
  map_add' := by
    intro l k
    rw [← map_add]
    rfl
  map_smul' := by
    intro c l
    rw [RingHom.id_apply,← map_smul]
    rfl

def conjugateAverage : End ℂ V :=
  (Module.evalEquiv ℂ _).symm (meanFunctional P b)

theorem average_eval (l : Dual ℂ (End ℂ V)) :
    l (conjugateAverage P b) = b (sample P J l) :=
  Module.apply_evalEquiv_symm_apply ℂ _ l (meanFunctional P b)

theorem sample_const (hb : b 1 = 1) (l : Dual ℂ (End ℂ V)) (c : ℂ)
    (h : ∀ g : J, l (Integration.conjMap g.val P) = c) :
    l (conjugateAverage P b) = c := by
  have e : sample P J l = c • 1 := by
    apply Subtype.ext
    funext x
    change l (Integration.conjMap (x 0).val P) = c * 1
    rw [h,mul_one]
  rw [average_eval,e,map_smul,hb,smul_eq_mul,mul_one]

#print axioms sample_const
