import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Statements.EffectiveRoth
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.RothExplicitThreshold

theorem EffectiveRothProof.definitions_agree :
    @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @_root_.ExplicitBounds.RothTheorem.rothExplicitThreshold :=
  rfl

theorem EffectiveRothProof.statement_eq_proof_type :
    EffectiveRoth.Statement = (type_of% @ExplicitBounds.RothTheorem.effectiveRoth) :=
  rfl

theorem EffectiveRothProof.theoremProved : EffectiveRoth.Statement :=
  @ExplicitBounds.RothTheorem.effectiveRoth
