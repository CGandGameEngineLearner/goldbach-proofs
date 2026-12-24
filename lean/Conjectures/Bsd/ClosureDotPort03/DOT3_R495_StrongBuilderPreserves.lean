import Conjectures.Bsd.ClosureStrongBuilderPinCost
import Conjectures.Bsd.ClosureStrongRegPreserveOfPin

/-! Private local conditional Builder-preservation adapter.
Not a construction of Strong or the envelope extension.
NEED-PC1: strict kernel check, dependency union and trusted-principle review. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03

theorem builderPreservesR495 {W V : Coh} [W.Strict] [V.Strict]
    [W.Metric] [V.Metric] (g : W.G.Map V.G) [g.Total] [g.PP] [g.Sym] [g.Strict]
    (R : W.C.Ob → V.C.Ob → Prop) (h : Coh.Strong.Builder W V g R)
    {A : W.C.Ob} {B : V.C.Ob} {X : W.G.Cut}
    (r : R A B) (hx : W.Reg A X) :
    V.Reg B (g.cut X) ∧ V.deg B (g.cut X) = W.deg A X :=
  Conjectures.Bsd.ClosureStrongRegPreserveOfPin W V A B X (g.cut X)
    hx (h.bundle r).2 (fun t ht =>
      Conjectures.Bsd.ClosureStrongBuilderPinCost W V g R h A B X t t
        r hx.le (add_nonneg ht ht))
end Dot3Private
