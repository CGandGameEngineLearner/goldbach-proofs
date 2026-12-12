import PublicBoxInputs
import DyadicDensity

namespace GoldbachResearch.ChenDensity

/-- Positive density in the prescribed band using the repository's public
box comparison and model lower bound. No separate block-density hypothesis. -/
theorem popular_band : PopularBand :=
  popular_band_of_core_count ChenPublicInputs.public_core_count

#print axioms popular_band

end GoldbachResearch.ChenDensity
