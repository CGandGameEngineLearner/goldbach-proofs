import Conjectures.Bsd.ClosureExportRadcomC06Ext9
import Conjectures.Goldbach.BsdClosureExportRadcomC03V2

/-! Private pressure invariance cut; original Hengbote/math@25d68c071b4859f800ddbe07a3d51f37830104d2
Hub/Compare/PressureIso.lean blob 04e57aed8c4d6fc31943560f71d316528f7c6d45.
Actual Mono.map_inf from Ext9 53ea164266a621e31c56292285a60626c0cfe4be,
Arr.len_map_add and Deg/Pens from C03V2 f11c4f723417491991d28dc6fbfcb95443e6d063.
No assumed Pressure or StrongBuild. Real regular-cut/degree transport remains explicit.
NEED-PC1: compile and exact transitive dependency audit. -/
namespace Dot3Private
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.HeckeWeil.AR

theorem mono_len_map_R497 {C : Sheet} [C.Length] (f : C.Arr) (hm : f.Mono)
    (X : C.Cut) (hx : X ≤ f.src.full) : len (f.map X) = len X := by
  have e := Sheet.Arr.len_map_add f hx
  rw [show f.ker = ⊥ from hm, inf_bot_eq, Sheet.Cut.len_bot, add_zero] at e
  exact e

theorem mono_loss_map_R497 {C : Sheet} [C.Length] {ι : Type*} [Fintype ι]
    (f : C.Arr) (hm : f.Mono) (p : Pens ι C.Cut) (X : C.Cut)
    (hx : X ≤ f.src.full) : (p.map f.map).loss (f.map X) = p.loss X := by
  unfold Pens.loss
  apply Finset.sum_congr rfl
  intro j _
  change p.w j * (len (f.map X) - len (f.map X ⊓ f.map (p.tgt j))) = _
  rw [← hm.map_inf, mono_len_map_R497 f hm X hx,
      mono_len_map_R497 f hm (X ⊓ p.tgt j) (inf_le_left.trans hx)]

theorem mono_pressure_map_R497 {C : Sheet} [C.Length] {ι : Type*} [Fintype ι]
    (f : C.Arr) (hm : f.Mono) (D E : Deg C.Cut ℝ) (p : Pens ι C.Cut) (t : ℝ)
    (host : ∀ ⦃X⦄, D.Reg X → X ≤ f.src.full)
    (forward : ∀ ⦃X⦄, D.Reg X → E.Reg (f.map X))
    (back : ∀ ⦃Y⦄, E.Reg Y → ∃ X, D.Reg X ∧ f.map X = Y)
    (deg_eq : ∀ ⦃X⦄, D.Reg X → E.deg (f.map X) = D.deg X) :
    E.P (p.map f.map) t = D.P p t := by
  have hs (X) (hX : D.Reg X) :
      (E.penalize (p.map f.map)).score (-t) (f.map X) =
      (D.penalize p).score (-t) X := by
    change E.deg (f.map X) - (p.map f.map).loss (f.map X) - (-t) * len (f.map X) =
      D.deg X - p.loss X - (-t) * len X
    rw [deg_eq hX, mono_loss_map_R497 f hm p X (host hX),
        mono_len_map_R497 f hm X (host hX)]
  unfold Deg.P Deg.H
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨X,hX,rfl⟩ := back hY
    exact ⟨X,hX,(hs X hX).symm⟩
  · rintro _ ⟨X,hX,rfl⟩
    exact ⟨_,forward hX,hs X hX⟩
end Dot3Private
