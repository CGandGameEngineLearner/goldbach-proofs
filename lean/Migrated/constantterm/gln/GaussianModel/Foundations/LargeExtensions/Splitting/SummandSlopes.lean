-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.LargeExtensions.Splitting.NearbyTilts
import GaussianModel.Foundations.LargeExtensions.Splitting.FreeObjectsToBundles

namespace GaussianFoundations.Splitting
open Lin.Sub Roots Topology MeasureTheory Set
open Filter hiding map comap
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] {S : Set Site}

namespace C4
variable (h : C4 L) {t : Tilt (L.Sub ι)} {t' : Tilt (L.Sub κ)} (D : ι → L.Div) (E : κ → L.Div) (o : t.All (On S).Mem) (o' : t'.All (On Sᶜ).Mem)
include h o o'

end C4

structure Tilt.Shared (t : Tilt (L.Sub ι)) (D : ι → L.Div) (c : Cut L) : Prop where
  splits : t.All c.Splits
  rk_eq (s) : rk (c.part (t.step D s)) = rk c.E * rk (t.step D s)

end GaussianFoundations.Splitting
