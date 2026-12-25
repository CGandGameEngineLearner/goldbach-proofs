module

public import Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.ConfigurationCorrectness
public import Conjectures.EmberEdisonNumberTheory.OpenAIEffectiveVojtaExtraction.DictionaryCorrectness
public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.ManySortedModel.SearchCorrectness

/-! The two effective Vojta solvers using the finite configuration and dictionary. -/

public section

namespace OAI.NumberTheory.EffectiveVojta.Extracted

open ManySortedModel

set_option autoImplicit false
set_option synthInstance.maxSize 1000

/-- The dictionary reproduces the request's full label trail. -/
theorem labels_agree : request.trail (labels ∘ Label.key) = request.trail id :=
  labels_agree_of_bound Jacobian.integer_jacobian_bound

/-- Every label required for the soundness proof has an entry. -/
theorem dictionary : Traceable request.trail :=
  ⟨labels, labels_agree⟩

/-- Search for an exceptional equation and a positive integer constant. -/
@[expose] noncomputable def solve : Input →. Cut × ℤ :=
  Algorithm.solve config.step

/-- Search for an exceptional equation with the given integer constant. -/
@[expose] noncomputable def prescribe : Input × ℤ →. Cut :=
  Algorithm.prescribe config.step

/-- The two partial recursive searches terminate and are correct on promised inputs. -/
theorem algorithms_correct : SolverSpecification solve prescribe := by
  unfold solve prescribe
  rw [config_eq]
  apply Algorithm.verified_of_sound request.cfg.step request.cfg.solve_partrec
  intro q hq
  obtain ⟨a, ha⟩ := Part.dom_iff_mem.mp (request.halts q hq)
  exact ⟨a, ha, request.sound dictionary q a ha⟩

/-- A uniform solver producing an exceptional equation and a positive constant. -/
theorem solve_correct : UniformSolver := algorithms_correct.theorems.1

/-- A uniform solver for prescribed constants in positive dimension. -/
theorem prescribed_correct : PrescribedConstantSolver := algorithms_correct.theorems.2

/-- The two solver specifications together with the geometric foundations. -/
theorem effective_truncated_height_inequality : EffectiveTruncatedHeightInequality :=
  ⟨solve_correct, prescribed_correct, foundations⟩

end OAI.NumberTheory.EffectiveVojta.Extracted
