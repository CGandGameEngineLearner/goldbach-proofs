import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGeneratedCount
import Conjectures.YesMetaSetTheory.JensenSteelInternalThickHullStageReplay.Support.ComparisonSupport_CoveringTerminalFromComparison

/-!
# Theorem 3.1 terminal numbering from the sound non-weasel branch

The non-weasel branch supplies a κ-sound first projection and a standard
parameter.  The generated hull is the concrete finite support produced by that
soundness data.  `Ra_generated_d.number_l` turns this hull into the internal
ordinal numbering used by the terminal diagonal argument.

This file records the terminal interface after the soundness extraction.  The
comparison map and the terminal coding contradiction consume the returned
injection and its single-valued graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Data extracted from the κ-sound, non-weasel branch.  The fields
`projectum`, `standardParameter`, and `generated` are respectively the
projection at κ, the original standard parameter, and the actual generated
hull supplied by the soundness proof.  `generated` is the output of
`Ra_c1_d.generated_l` after its hull and cut are assembled as a
`Ra_generated_d` certificate.
-/
structure Js_terminal_sound_projection_d
    (ω κ A α C c R ρ p r : M.Domain) : Prop where
  projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ
  standardParameter : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p
  parameter_mem : M.mem p C
  generated : Ra_generated_d (ZF.modelsKP Z) ω A C r p
  generated_bound : ∀ i, M.mem i r → M.mem i κ ∨ i = κ

/-- A κ-sound projected hull has an actual internal numbering.  This removes
existence of the numbering from the terminal argument.  No membership of the
second compared model, no common full numbering, and no covering conclusion
are used here.
-/
theoremₛ js_cover_terminal_numbering_from_sound_projection_l
    {ω κ A α C c R ρ p r b B : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (κC : M.mem κ C)
    (ok : M.IsOrdinal α)
    (level : Ja_value_d A α C)
    (sound : Js_terminal_sound_projection_d Z ω κ A α C c R ρ p r)
    (ob : M.IsOrdinal b) (top : Ja_value_d A b B)
    (carrier : M.mem C B) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ := by
  exact Ra_generated_d.number_l Z hw lim κC ok level ob top carrier
    sound.generated_bound sound.generated

/-- The numbering graph obtained from the sound projection is single-valued.
This is the graph property needed by the terminal name evaluation relation.
-/
theoremₛ js_cover_terminal_numbering_graph_single_l
    {ω κ A α C c R ρ p r f x y z : M.Domain}
    (_sound : Js_terminal_sound_projection_d Z ω κ A α C c R ρ p r)
    (number : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ)
    (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z f) :
    y = z := by
  exact number.1.1.2 x y z xy xz

/-- Package the actual numbering with the graph property consumed by the
terminal coding layer.  The first component is produced by
`Ra_generated_d.number_l`; the second is its direct injectivity consequence.
-/
theoremₛ js_cover_terminal_numbering_package_from_sound_projection_l
    {ω κ A α C c R ρ p r b B : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ) (κC : M.mem κ C)
    (ok : M.IsOrdinal α)
    (level : Ja_value_d A α C)
    (sound : Js_terminal_sound_projection_d Z ω κ A α C c R ρ p r)
    (ob : M.IsOrdinal b) (top : Ja_value_d A b B)
    (carrier : M.mem C B) :
    ∃ f, M.mem f B ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f C κ ∧
      (∀ x y z, Rd_entry_d x y f → Rd_entry_d x z f → y = z) := by
  obtain ⟨f, hf, number⟩ := js_cover_terminal_numbering_from_sound_projection_l Z
    hw lim κC ok level sound ob top carrier
  exact ⟨f, hf, number, fun x y z xy xz =>
    js_cover_terminal_numbering_graph_single_l Z sound number xy xz⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
