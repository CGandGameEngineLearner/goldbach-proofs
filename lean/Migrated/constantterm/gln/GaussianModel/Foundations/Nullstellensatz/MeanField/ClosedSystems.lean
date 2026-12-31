-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Nullstellensatz.MeanField.GibbsState
import GaussianModel.Foundations.Nullstellensatz.Spins.Limit
import GaussianModel.Foundations.Nullstellensatz.Flat.Defs
import GaussianModel.Foundations.Statement.Nullstellensatz.ClosedSystems

noncomputable section
namespace GaussianFoundations.Nullstellensatz
open _root_.GaussianFoundations.Flag Galois Set Filter Topology

namespace ClosedSystem
variable {K L Ω : Lin} [Tensor K] [Tensor L] [Complete L] [Tensor Ω] [Complete Ω] {s : ClosedSystem K} {j : SitedFieldEmbedding K L} {ρ : RankOneConstantFlag L}

theorem Solves.image (h : s.Solves j ρ) (σ : SitedFieldEmbedding L Ω) : s.Solves (σ.comp j) (img σ.toEmb ρ) :=
  have e := Map.isEmb_ofEmb (ι := Unit) σ.toEmb
  ⟨⟨fun t => σ.on (h.state.on t), IsWeight.map h.state.bounded _, (e.mean ρ).trans h.state.mean⟩, fun b m => (h.bound b m).map _,
    by simpa only [Nullstellensatz.entropy, e.law] using h.entropy,
    fun i => s.P.img_statePower h.state.bounded σ _ ▸ (h.pair i).trans (e.pair ..).ge⟩

end ClosedSystem

theorem Family.steps_img {K L : Lin} [Sited K] [Complete K] [Sited L] [Complete L] {I : Type} (σ : SitedFieldEmbedding K L) (C : I → RankOneConstantFlag K) :
    steps (fun i => img σ.toEmb (C i)) = (steps C).image σ := funext₂ fun n a => by
  simp [steps, tendsto_nhds_unique ((img σ.toEmb (C a.1)).tendsto_above a.2) ((σ.continuous.tendsto _).comp ((C a.1).tendsto_above a.2))]

end GaussianFoundations.Nullstellensatz
