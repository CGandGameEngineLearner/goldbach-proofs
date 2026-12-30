-- Adapted for the Goldbach Watt proof from constantterm/gln 2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474.
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Unramifiedness
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Continuity
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.LefschetzTraceFormula
import Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtaleProperties
namespace EtaleCohomologyTheory
theorem weilCoh (l : ℕ) [Fact l.Prime] : UnitarySimilitudeShimura.WeilCoh (W l) where
  pull_id := W_pull_id
  pull_comp := W_pull_comp
  pull_tr := W_pull_tr
  tr_pull := W_tr_pull
  fin := W_fin
  pd := adic_poincare_duality l
  cont := W_cont
  unr := W_unr
  lefschetzWeights := weilCohomology_lefschetz_trace_formula
  conc := sum_smul_weilCohomology_op_eq_zero
theorem etCoh : ∀ (l : ℕ) [Fact l.Prime], ∃ W : UnitarySimilitudeShimura.Coh l, UnitarySimilitudeShimura.WeilCoh W ∧ PerfectRingCohomology.EtIn W :=
  fun l _ => ⟨W l, weilCoh l, etIn l⟩
end EtaleCohomologyTheory
