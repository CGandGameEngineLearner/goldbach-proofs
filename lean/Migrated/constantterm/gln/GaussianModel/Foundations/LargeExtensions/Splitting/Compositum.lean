-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.LargeExtensions.Splitting.CocycleSummands
import GaussianModel.Foundations.LargeExtensions.Splitting.CauchySequences
import GaussianModel.Foundations.LargeExtensions.Splitting.SummandSlopes
set_option maxHeartbeats 550000

noncomputable section
namespace GaussianFoundations
open Lin.Sub Galois Roots Topology Splitting
open Filter hiding map comap
variable {L Ω : Lin} {ι κ G : Type} [Finite ι] [Finite κ]

section
variable [Sited L] [Degrees L] [Sited Ω] [Degrees Ω]

def Splitting.KeepsSlopes (φ : Ext L Ω) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (t : Tilt (L.Sub ι)) (D w), (t.map (φ ·)).h0 (fun i => φ.div (D i)) w = t.h0 D w

theorem Splitting.bound_iff {D : ι → L.Div} {w m R' R} {a : NNReal} :
    Limit.Bound D w a R' R m ↔ (Tilt.cons a R' (.cons a R .nil)).h0 D (w - a) ≤ m + a * rk R' := by
  have e X : (Tilt.cons a R' (.cons a R .nil)).deg D X = deg D X + a * (rk X + rk R' - exc X R - exc R' X) := by
    simp [Tilt.deg, excess_eq_rank_sub_rank_inf₂, inf_comm R']; ring
  exact ⟨fun h => Tilt.h0_le _ _ fun X x => by linarith [h X x, e X], fun h X x => by linarith [(Tilt.le_h0 _ D x _).trans h, e X]⟩

theorem Splitting.KeepsSlopes.keeps {φ : Ext L Ω} (h : KeepsSlopes φ) : φ.Keeps := fun ι _ D w a m R' R p k => by
  lift a to NNReal using p
  rw [bound_iff] at k ⊢
  rw [φ.rk_eq]
  exact (h (Tilt.cons a R' (.cons a R .nil)) D (w - a)).trans_le k

end

namespace Splitting.Leg
variable [World L] [Tensor Ω] [Complete Ω] [Degrees Ω] [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] [BorelSpace G]
  [CompactSpace G] {σ : Setting L Ω G}

structure Gives (a : Leg σ) (φ : Ext L Ω) : Prop where
  bdl {ι : Type} [Finite ι] {Y : Ω.Sub ι} : On a.Tᶜ Y → (Bdl (a.av Y) ↔ Bdl Y)
  deg_eq {ι : Type} [Finite ι] {Y : Ω.Sub ι} (D) : On a.Tᶜ Y → Bdl Y → deg D (a.av Y) = deg (fun i => φ.div (D i)) Y

namespace Gives
variable [Invariant Ω] [SecondCountableTopology G] {a b : Leg σ} {φ : Ext L Ω} {t : Tilt (Ω.Sub ι)} {t' : Tilt (Ω.Sub κ)} {S : Set Site}

section
variable (h : a.Gives φ) (o : t.All (On a.Tᶜ).Mem) (D : ι → L.Div)
include h o

end

variable (h : ∀ g, (a.copy g).Gives φ)
include h

end Gives
end Splitting.Leg
end GaussianFoundations
