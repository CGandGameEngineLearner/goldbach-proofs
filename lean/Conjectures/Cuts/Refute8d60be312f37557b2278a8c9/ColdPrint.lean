import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.ColdPrice
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.ColdRibbon
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Contractions2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Moments
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.DisplacementProduct
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Windows4

/- Assemble the printer from the desk geometry and the rational cold price. -/

noncomputable section

namespace Conjectures.Bsd.BookModel.Cold

open Stamp SeedC03.HeckeWeil.AR

variable {I : Type 1} (u : Ultrafilter I) (D : Decor Empty)

def ribbon : Ribbon (sample u) D where
  hand _ := (sample u).raw D
  direct := (sample u).raw_direct_empty D
  tax_eq _ _ _ := rfl
  anti := by
    intro J H pos le L g bound
    exact le_rfl

theorem exists_printer [Nonempty I] :
    ∃ F : Print.Printer (setup u) D, F.Works ∧ F.Tested (ribbon u D) := by
  letI : DisplAPI.{1} := displAPI
  letI : RevalAPI.{1} := revalAPI
  letI : ProductDisplAPI.{1} := productDisplAPI
  letI : PP.Goal := PP.Target.realizes
  letI : Moment.Glue.API := Moment.Glue.api Moment.momentGoal
  letI : Print.Factory := Print.Table.factory
  exact Print.printers.realize (ribbon u D)

end Conjectures.Bsd.BookModel.Cold
