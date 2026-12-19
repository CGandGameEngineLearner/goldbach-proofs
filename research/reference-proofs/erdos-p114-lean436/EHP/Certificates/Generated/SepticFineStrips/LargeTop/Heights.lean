module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Cells045
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Cells046
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Cells047
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Cells048

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem heights : ∀ s, grid.valid 6 1 caps linear top s (table.height s) := by
  apply HeightTable.valid_of_cells
  change ∀ x : Fin 49, ∀ y : Fin 49, ∀ j : Fin 73, valid x.val y.val j.val
  rintro ⟨x,hx⟩ y j
  interval_cases x
  · exact cells00 y j
  · exact cells01 y j
  · exact cells02 y j
  · exact cells03 y j
  · exact cells04 y j
  · exact cells05 y j
  · exact cells06 y j
  · exact cells07 y j
  · exact cells08 y j
  · exact cells09 y j
  · exact cells10 y j
  · exact cells11 y j
  · exact cells12 y j
  · exact cells13 y j
  · exact cells14 y j
  · exact cells15 y j
  · exact cells16 y j
  · exact cells17 y j
  · exact cells18 y j
  · exact cells19 y j
  · exact cells20 y j
  · exact cells21 y j
  · exact cells22 y j
  · exact cells23 y j
  · exact cells24 y j
  · exact cells25 y j
  · exact cells26 y j
  · exact cells27 y j
  · exact cells28 y j
  · exact cells29 y j
  · exact cells30 y j
  · exact cells31 y j
  · exact cells32 y j
  · exact cells33 y j
  · exact cells34 y j
  · exact cells35 y j
  · exact cells36 y j
  · exact cells37 y j
  · exact cells38 y j
  · exact cells39 y j
  · exact cells40 y j
  · exact cells41 y j
  · exact cells42 y j
  · exact cells43 y j
  · exact cells44 y j
  · exact cells45 y j
  · exact cells46 y j
  · exact cells47 y j
  · exact cells48 y j

end EHP.Certificates.SepticFineStrips.LargeTop
