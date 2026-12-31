import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Twist
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RepresentationTheory.Coinvariants

namespace LanglandsBCKit.LocalInterfaces

/-! Tests on actual irreducible smooth representations. The vanishing
test uses the Jacquet space for the upper unipotent radical. The level
test is on the full principal congruence kernel at the standard vertex. -/

noncomputable section
namespace LanglandsBCLocal.GL2

universe u v
variable (F : Type u) [Field F]

abbrev GroupOf := GeneralLinear F 2

def upper : Multiplicative F →* GroupOf F :=
  Matrix.SpecialLinearGroup.toGL.comp (MonoidHom.mk'
    (fun t : Multiplicative F => Matrix.SpecialLinearGroup.transvection
      (show (0 : Fin 2) ≠ 1 by decide) t.toAdd)
    (fun _ _ => Matrix.SpecialLinearGroup.transvection_add _ _ _))

theorem upperDet (t : Multiplicative F) : Matrix.GeneralLinearGroup.det (upper F t) = 1 :=
  Units.ext (Matrix.SpecialLinearGroup.det_coe (Matrix.SpecialLinearGroup.transvection
    (show (0 : Fin 2) ≠ 1 by decide) t.toAdd))

variable {F} [TopologicalSpace F]

abbrev jacquet (X : Irrep.{u,v} (GroupOf F)) := Representation.Coinvariants (X.obj.ρ.comp (upper F))

theorem jacquetVanishing {X Y : Irrep.{u,v} (GroupOf F)} (e : X.obj.ρ.Equiv Y.obj.ρ)
    (h : Subsingleton (jacquet X)) : Subsingleton (jacquet Y) := by
  let f : Representation.IntertwiningMap (X.obj.ρ.comp (upper F)) (Y.obj.ρ.comp (upper F)) :=
    ⟨e.toLinearEquiv.toLinearMap, fun t => e.toIntertwiningMap.isIntertwining' (upper F t)⟩
  have sur : Function.Surjective (Representation.Coinvariants.map _ _ f) := by
    intro y
    obtain ⟨y, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    exact ⟨Representation.Coinvariants.mk _ x, rfl⟩
  exact sur.subsingleton

def Cuspidal : Irr.{u,v} (GroupOf F) → Prop :=
  Quotient.lift (fun X => Subsingleton (jacquet X)) (by
    intro X Y h
    obtain ⟨e⟩ := (X.classEq Y).mp (Quotient.sound h)
    exact propext ⟨jacquetVanishing e, jacquetVanishing e.symm⟩)

theorem cuspidalTwist [IsTopologicalRing F] (χ : characters Fˣ) (Y : Irr.{u,v} (GroupOf F)) :
    Cuspidal (determinantTwists F 2 χ Y) ↔ Cuspidal Y := by
  induction Y using Quotient.inductionOn with
  | _ X =>
    let ψ := pullCharacters (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F))
      Matrix.GeneralLinearGroup.continuous_det χ
    have h : (twistRep ψ X.obj.ρ).comp (upper F) = X.obj.ρ.comp (upper F) := by
      apply MonoidHom.ext
      intro t
      change (χ.val (Matrix.GeneralLinearGroup.det (upper F t)) : ℂ) • X.obj.ρ (upper F t) = _
      rw [upperDet, map_one, Units.val_one, one_smul]
      rfl
    change Subsingleton (Representation.Coinvariants ((twistRep ψ X.obj.ρ).comp (upper F))) ↔
      Subsingleton (Representation.Coinvariants (X.obj.ρ.comp (upper F)))
    rw [h]

variable [ValuativeRel F]

def Principal (g : GroupOf F) : Prop :=
  ∀ i j, ValuativeRel.valuation F ((g.val - 1) i j) < 1

def LevelOne (X : Irrep.{u,v} (GroupOf F)) : Prop :=
  ∃ x : X.obj.V, x ≠ 0 ∧ ∀ g : GroupOf F, Principal g → X.obj.ρ g x = x

theorem levelTransfer {X Y : Irrep.{u,v} (GroupOf F)} (e : X.obj.ρ.Equiv Y.obj.ρ)
    (h : LevelOne X) : LevelOne Y := by
  obtain ⟨x, hn, hx⟩ := h
  refine ⟨e x, (map_ne_zero_iff _ (EquivLike.injective e)).mpr hn, fun g hg => ?_⟩
  exact (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x).symm.trans
    (congrArg e (hx g hg))

def HasLevelOne : Irr.{u,v} (GroupOf F) → Prop :=
  Quotient.lift LevelOne (by
    intro X Y h
    obtain ⟨e⟩ := (X.classEq Y).mp (Quotient.sound h)
    exact propext ⟨levelTransfer e, levelTransfer e.symm⟩)

end LanglandsBCLocal.GL2
end

end LanglandsBCKit.LocalInterfaces
