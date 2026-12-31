-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.MaassForms.RemoteFields.Depth.Basic
import GaussianModel.Foundations.Motives.Reductions.Basic

namespace Maass.Reduction.Valuation
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Motives Lin.Sub Sheaf Filter Topology MeasureTheory Remote
noncomputable section

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] (v : L.Place) (a : ℝ) (X Y : L.Sub ι)

def excessAtDepth₂ : ℝ := rk X - meetAt v a X Y

@[simp] theorem excAt_nonneg : 0 ≤ excessAtDepth₂ v a X Y := sub_nonneg.2 (meetAt_le_left ..)
@[fun_prop] theorem continuous_excAt {α : Type*} [TopologicalSpace α] {X Y : α → L.Sub ι} (x : Continuous X) (y : Continuous Y) :
    Continuous fun t => excessAtDepth₂ v a (X t) (Y t) := by unfold excessAtDepth₂; fun_prop

variable {v a X Y} {b : ℝ}

theorem le_of_finiteHeight {f g : L.Sub ι → L.Sub ι → ℝ} (h : ∀ X Y, Bdl X → Bdl Y → f X Y ≤ g X Y)
    (c : Continuous fun p : L.Sub ι × L.Sub ι => f p.1 p.2 := by fun_prop) (d : Continuous fun p : L.Sub ι × L.Sub ι => g p.1 p.2 := by fun_prop) :
    ∀ X Y, f X Y ≤ g X Y := fun X Y =>
  (Degrees.dense.prod Degrees.dense).induction (P := fun p => f p.1 p.2 ≤ g p.1 p.2) (fun _ m => h _ _ m.1 m.2) (isClosed_le c d) (X, Y)

variable [Locals L] (r : RegularPlace v) (p : 0 < a)
include r p

theorem mul_excess_redAt (x : Bdl X) (y : Bdl Y) : a * exc (redAt v a X) (redAt v a Y) = lenTo (sheaf X ⊔ sheaf Y) v a - a * rk Y := by
  simp [← r.rk_imAt p, x, y, exc, mul_sub]

end
end Maass.Reduction.Valuation
