import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08.TestsExt
import Conjectures.Bsd.ClosureP03TowerExistence.TowerAlgebra

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Grid hypotheses for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet} (F : Pen T C)

structure RawLex : Prop extends Grid F.supp F.dom, F.Act where
  exists_lex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → LexAt F u (q • HMat.diagId {i}) s t

/-- On-grid input sufficient to complete to Ex on upper closure. -/
structure RawEx : Prop extends Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → ExAt F u (q • HMat.diagId {i}) s t


def overDom (D : Set (HMat ℕ)) : Pen T C := { F with dom := D }

end Conjectures.Bsd.TowerUnified.Pen
