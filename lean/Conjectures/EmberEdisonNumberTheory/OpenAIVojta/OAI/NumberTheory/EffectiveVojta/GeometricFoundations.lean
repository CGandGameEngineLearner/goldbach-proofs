module

public import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Statements
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.AffinePresentation
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Contact.CountingFunction
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.InterpretingHeights
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.FixedRank.Comparison
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Vojta.Comparison.Counting
import Conjectures.EmberEdisonNumberTheory.OpenAIVojta.OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-! # Foundations for both modes -/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith

namespace OAI.NumberTheory.EffectiveVojta

theorem foundations : Foundations where
  variety π := FixedRank.variety π
  patches π _ U := Patch.exists_patch π U.2
  coverage := Problem.coverage
  equation P α q p F _ _ x := by
    have h : P.π.pt (Comparison.schemePoint x) = Sp.pt (algebraMap P.K F) :=
      Scheme.pt.ext x.property
    change (Comparison.schemePoint x).support ∉ q.outside α p ↔ _
    rw [q.mem_outside α p h, not_and, not_ne_iff]
    rfl
  field P x :=
    have := P.proper
    ⟨⟨Comparison.field x⟩, Comparison.fieldOfDefinition_subsingleton x⟩
  height g _ _ _ _ x :=
    ⟨g.nonempty_valueLists x, fun _ h =>
      ⟨g.exists_ne_zero_mem x h, (g.coordHeight_eq x h).symm⟩⟩
  normalization ys _ _ _ _ i := by
    conv_lhs => rw [← List.ofFn_get ys, List.map_ofFn, coordHeight_ofFn]
    rw [Function.comp_def, projectiveHeight_map, projectiveHeight_eq (Set.finite_range _)]
  finite P _ _ _ x := P.contact.finite_hit x
  reduction _ m _ _ _ x := m.reduction x
  homogeneous _ m _ _ _ x := m.foundations x

end OAI.NumberTheory.EffectiveVojta
