import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedTrace
import Mathlib.Topology.Order
import Mathlib.Topology.Bases


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open scoped Classical
variable {C : Coeff} {E : Type 1} [Category.{0} E] {H : Six.Grades C E}
  {A B D : E} {Z : FrobeniusSpace}

namespace Piece
variable (U : Set Z.Y) (h : ∀ x ∈ U, Z.fr x ∈ U)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev step : U → U := fun y => ⟨Z.fr y, h y y.property⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem iterate (r : ℕ) (y : U) :
    (↑((step U h)^[r] y) : Z.Y) = Z.fr^[r] y.val :=
  Function.Semiconj.iterate_right
    (show Function.Semiconj (Subtype.val : U → Z.Y) (step U h) Z.fr from fun _ => rfl) r y

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def space : FrobeniusSpace where
  Y := U
  fr := step U h
  finite r hr := by
    have := Z.finite r hr
    let f : {x // (step U h)^[r] x = x} → Z.Fix r :=
      fun x => ⟨x.val.val, (iterate U h r x.val).symm.trans (congrArg Subtype.val x.property)⟩
    exact Finite.of_injective f fun _ _ e => Subtype.ext (Subtype.ext (congrArg (Subtype.val : Z.Fix r → Z.Y) e))
  aut y := Z.aut y
  pos y := Z.pos y

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def fixed (r : ℕ) : (space U h).Fix r ≃ {x : Z.Fix r // x.val ∈ U} where
  toFun x := ⟨⟨x.val.val, (iterate U h r x.val).symm.trans
    (congrArg (Subtype.val : U → Z.Y) x.property)⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, Subtype.ext ((iterate U h r _).trans x.val.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Piece

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Both sides have the induced topology. The Frobenius need not be invertible. -/
structure OpenCut (Z : FrobeniusSpace) (T : TopologicalSpace Z.Y) where
  U : Set Z.Y
  opened : @IsOpen Z.Y T U
  stable : ∀ x, Z.fr x ∈ U ↔ x ∈ U

namespace OpenCut
variable {T : TopologicalSpace Z.Y} (j : OpenCut Z T)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev openedSpace := Piece.space j.U (fun x hx => (j.stable x).mpr hx)
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev closedSpace := Piece.space j.Uᶜ (fun x hx => mt (j.stable x).mp hx)
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev openTopology : TopologicalSpace j.openedSpace.Y := TopologicalSpace.induced Subtype.val T
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev closedTopology : TopologicalSpace j.closedSpace.Y := TopologicalSpace.induced Subtype.val T

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem closed : @IsClosed Z.Y T j.Uᶜ := j.opened.isClosed_compl

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def partition (r : ℕ) : (j.openedSpace.Fix r ⊕ j.closedSpace.Fix r) ≃ Z.Fix r :=
  (Equiv.sumCongr (Piece.fixed j.U _ r) (Piece.fixed j.Uᶜ _ r)).trans
    (Equiv.sumCompl (fun y : Z.Fix r => y.val ∈ j.U))

variable {a : Six.Cut H A} {b : Six.Cut H B} {d : Six.Cut H D}
  {s : ℕ → Z.Y → ℂ}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem glue (e : Excision H A B D)
    (hu : j.openedSpace.Lefschetz a.matrices (fun r y => s r y.val))
    (hz : j.closedSpace.Lefschetz d.matrices (fun r y => s r y.val)) :
    Z.Lefschetz b.matrices s := by
  intro r hr inst
  let := @Fintype.ofFinite (j.openedSpace.Fix r) (j.openedSpace.finite r hr)
  let := @Fintype.ofFinite (j.closedSpace.Fix r) (j.closedSpace.finite r hr)
  rw [e.add a b d, hu r hr, hz r hr,
    ← Equiv.sum_comp (j.partition r), Fintype.sum_sum_type]
  rfl
end OpenCut

/-- A finite sequence of open/closed cuts. Leaf comparisons are the only
local trace inputs. Internal comparisons and their signs are computed. -/
inductive Stratification (H : Six.Grades C E) :
    ∀ (Z : FrobeniusSpace), TopologicalSpace Z.Y → (ℕ → Z.Y → ℂ) →
    ∀ {A : E}, Six.Cut H A → ℕ → Prop where
  | leaf {Z : FrobeniusSpace} {T : TopologicalSpace Z.Y} {s : ℕ → Z.Y → ℂ}
      {A : E} {a : Six.Cut H A} (h : Z.Lefschetz a.matrices s) :
      Stratification H Z T s a 1
  | split {Z : FrobeniusSpace} {T : TopologicalSpace Z.Y} {s : ℕ → Z.Y → ℂ}
      {A B D : E} {a : Six.Cut H A} {b : Six.Cut H B} {d : Six.Cut H D} {m n : ℕ}
      (j : OpenCut Z T) (e : Excision H A B D)
      (left : Stratification H j.openedSpace j.openTopology (fun r y => s r y.val) a m)
      (right : Stratification H j.closedSpace j.closedTopology (fun r y => s r y.val) d n) :
      Stratification H Z T s b (m + n)

namespace Stratification
variable {T : TopologicalSpace Z.Y} {s : ℕ → Z.Y → ℂ} {b : Six.Cut H B} {n : ℕ}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem lefschetz (w : Stratification H Z T s b n) : Z.Lefschetz b.matrices s := by
  induction w with
  | leaf h => exact h
  | split j e _ _ l r => exact j.glue e l r

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem transfer (w : Stratification H Z T s b n) (e : B ≅ D) (d : Six.Cut H D) :
    Z.Lefschetz d.matrices s := by
  have h := b.transfer e w.lefschetz
  exact fun r hr => (independent d (b.transport e) r).trans (h r hr)

end Stratification

end LFInfra.StratifiedSixFunctors
