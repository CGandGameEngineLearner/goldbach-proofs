import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.Back

/-!
Faithful signature-only mirror of C14/Affordable.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15.Coh

open Conjectures.Bsd.SeedC03
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.MegaC14C15.Sheet

/-- Regular dual cut of minimum slope at least -t in the dual convention. -/
structure Affordable (W : Coh) (A : W.C.Ob) (t : ℝ) (X : (Back W.G).Cut) : Prop
    extends Regular W A X where
  diff {Y} : Regular W A Y → Y ≤ X →
    cost W A X - cost W A Y ≤ t * (len X - len Y)

/-- Basic affordable cut rules on one arithmetic system. -/
class Affordable.Rules (W : Coh) [W.Metric] : Prop where
  cost_bound {A X t} : Affordable W A t X → cost W A X ≤ t * len X
  slope {A X t} : Regular W A X →
    (Affordable W A t X ↔ (W.D (bpre W A X)).H t = 0)
  semi {A t} : W.Semi A t → Affordable W A t (H W A).full
  free {A X} : Free W A X → Affordable W A 0 X
  map {A B X t} {f : (Back W.C).Arr} :
    Affordable W A t X → W.Bundle B → Arr.On f (obBack A) (obBack B) →
    Affordable W B t ((Harr W f).map X)
  mul {A B X Y t u} : Affordable W A t X → Affordable W B u Y →
    Affordable W (A * B) (t + u) (X * Y)
  sup {A X Y t} : Affordable W A t X → Affordable W A t Y →
    Affordable W A t (X ⊔ Y)
  join {A t} (s : Set (Back W.G).Cut) :
    W.Bundle A → (∀ X ∈ s, Affordable W A t X) →
    Affordable W A t (sSup s)

namespace Affordable

/-- Service providing affordable-cut rules across strict metric systems. -/
class API : Prop where
  rules {W : Coh} [W.Metric] [W.Strict] [W.TensorCompat] : Rules W

end Affordable

end Conjectures.Bsd.MegaC14C15.Coh
