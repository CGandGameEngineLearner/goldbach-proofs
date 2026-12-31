-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.LargeExtensions.Splitting.LimitStability
import GaussianModel.Foundations.LargeExtensions.Splitting.Compositum
import GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Splitting
open Lin.Sub Galois Topology
open Filter hiding map comap
variable {L K : Lin} [Tensor L] [Degrees L] {ι : Type} [Finite ι]

section
variable [Tensor K] [Degrees K]

structure IsCompletion (φ : Ext L K) : Prop where
  dense (ι : Type) [Finite ι] : DenseRange fun X : L.Sub ι => φ X
  div : Function.Surjective φ.div
  best {ι : Type} [Finite ι] {Y : K.Sub ι} : Bdl Y → ∀ ε > 0, ∃ X, Bdl X ∧ dist (φ X) Y ≤ ε ∧ ht X ≤ ht Y + ε

namespace IsCompletion
variable {φ : Ext L K} (h : IsCompletion φ)
include h

variable [Complete K]

end IsCompletion

theorem mem_closure_on [Invariant K] [Complete K] {S} {Y : K.Sub ι} (o : On S Y) : Y ∈ closure {X | Bdl X ∧ On S X} :=
  Metric.mem_closure_iff.2 fun _ e => let ⟨_, _, d⟩ := Tilt.exists_step_near Y e
    ⟨_, ⟨Tilt.bundle_tilt_step .., Tilt.All.on_step _ (by simpa) _⟩, (dist_comm ..).trans_lt d⟩

end

variable (L) [Invariant L] [PreModel₂ L]

end GaussianFoundations.Splitting
