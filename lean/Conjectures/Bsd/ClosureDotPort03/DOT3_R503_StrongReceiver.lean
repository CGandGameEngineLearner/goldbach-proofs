import Conjectures.Bsd.ClosureDotPort03.DOT3_R502_UniformIso
import Conjectures.Bsd.ClosureDotPort03.DOT3_R495_StrongBuilderPreserves
/-! Private conditional actual Strong assembly from ordinary coherent envelope map.
Actual Builder.ess/P_fin and uniform iso. No supplied full Strong; actual envelope
extension remains a separate premise. NEED-PC1. -/
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem strong_of_map_R503 {W V : Coh} [W.Strict] [V.Strict]
    (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
    (R : W.C.Ob → V.C.Ob → Prop) (h : Coh.Strong.Builder W V g R)
    (F : Coh.Map W V) (hov : F.Over g)
    (obj : ∀ ⦃A B⦄, R A B → F.c.ob A = B) :
    ∃ K : Coh.Strong W V, K.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → K.c.ob A = B := by
  have uniform {A : W.C.Ob} (ha : W.Bundle A) : UniformAt_R502 F A := by
    obtain ⟨B,B',f,r,hf,hi⟩ := h.ess ha
    apply uniform_forward_iso_R502 F f hf hi (h.bundle r).1
    intro n p t hp le
    rw [obj r, funext hov.cut]
    exact h.P_fin r p t hp le
  refine ⟨⟨F,?_⟩,hov,obj⟩
  intro A ha
  exact uniform ha

theorem strong_of_envelope_R503 {W V : Coh} [W.Strict] [V.Strict] [W.Metric] [V.Metric]
    (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
    (R : W.C.Ob → V.C.Ob → Prop) (h : Coh.Strong.Builder W V g R)
    (extend : (∀ ⦃A B X⦄, R A B → W.Reg A X → V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X) →
      ∃ F : Coh.Map W V, F.Over g ∧ ∀ ⦃A B⦄, R A B → F.c.ob A = B) :
    ∃ K : Coh.Strong W V, K.toMap.Over g ∧ ∀ ⦃A B⦄, R A B → K.c.ob A = B := by
  have pres : ∀ ⦃A B X⦄, R A B → W.Reg A X → V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X := by
    intro A B X r hx
    exact builderPreservesR495 g R h r hx
  obtain ⟨F,hov,obj⟩ := extend pres
  exact strong_of_map_R503 g R h F hov obj
end Dot3Private
