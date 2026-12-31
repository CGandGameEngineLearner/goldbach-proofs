
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Conductor
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Ramification
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.Counterexample
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.MVTorus
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.HasseArfSatake.TannDual


noncomputable section
namespace LanglandsGaloisGeo.HasseArfSatake

/-! # Volume III. Ramification and tensor reconstruction

The first reduction below only tests cyclic prime-power quotients.
The examples specialize the actual endomorphism monoids of the three
strong monoidal functors, including arbitrary dual words. -/

open Filtration

theorem hasseArf_primary {A : Type*} [CommGroup A] [Finite A] (D : Filtration A)
    (C : ∀ χ : A →* ℂˣ, Primary χ → CyclicInput D χ) :
    D.HasseArf := by
  refine D.primary_swan_iff.mpr fun χ hχ => ?_
  let Q := C χ hχ
  let := Q.groupU
  exact (D.line_of_quotient χ _ Q.herbrand
    (Q.quotient.hasseArf_of_reciprocity Q.units Q.theta Q.compatibility)).1

namespace Examples
open Tannaka.Mixed
variable (K : Type*) [Field K]

/-- Ordinary two-dimensional generator. -/
def gl₂ := endGL K 2

/-- Ordinary three-dimensional generator. -/
def gl₃ := endGL K 3

/-- Three-dimensional generator with fixed volume. -/
def sl₃ := endSL K 3

/-- Hyperbolic four-space with fixed alternating form. -/
def sp₄ := endSp K 2

end Examples
end LanglandsGaloisGeo.HasseArfSatake
