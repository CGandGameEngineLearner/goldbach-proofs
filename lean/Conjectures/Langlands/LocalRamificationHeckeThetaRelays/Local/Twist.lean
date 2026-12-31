import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Smooth
import Mathlib.Topology.Algebra.Group.Matrix

namespace LanglandsBCKit.LocalInterfaces

/-! Twisting actual irreducible representations by arbitrary smooth
characters, including characters nontrivial on principal units. -/

noncomputable section
namespace LanglandsBCLocal

universe u v w

def characters (G : Type u) [Group G] [TopologicalSpace G] : Subgroup (G →* ℂˣ) where
  carrier := {χ | ∃ U : OpenSubgroup G, ∀ g ∈ U, χ g = 1}
  one_mem' := ⟨⊤, fun _ _ => rfl⟩
  mul_mem' := by
    rintro χ ψ ⟨U, hu⟩ ⟨V, hv⟩
    exact ⟨U ⊓ V, fun g h => by rw [MonoidHom.mul_apply, hu g h.1, hv g h.2, one_mul]⟩
  inv_mem' := by
    rintro χ ⟨U, hu⟩
    exact ⟨U, fun g h => by rw [MonoidHom.inv_apply, hu g h, inv_one]⟩

variable {G : Type u} [Group G] [TopologicalSpace G]
  {H : Type w} [Group H] [TopologicalSpace H]

def pullCharacters (f : G →* H) (hf : Continuous f) : characters H →* characters G where
  toFun χ := ⟨χ.val.comp f, by
    obtain ⟨U, hu⟩ := χ.property
    exact ⟨OpenSubgroup.comap f hf U, fun g hg => hu (f g) hg⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  {T : Type*} [AddCommGroup T] [Module ℂ T] (χ : characters G)

def twistRep (ρ : Representation ℂ G V) : Representation ℂ G V where
  toFun g := (χ.val g : ℂ) • ρ g
  map_one' := by simp
  map_mul' a b := by
    apply LinearMap.ext
    intro v
    simp only [map_mul, Units.val_mul, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, mul_smul]
    exact smul_comm _ _ _

theorem twistApply (ρ : Representation ℂ G V) (g : G) (x : V) :
    twistRep χ ρ g x = (χ.val g : ℂ) • ρ g x := rfl

theorem smoothTwist {ρ : Representation ℂ G V} (h : Smooth ρ) : Smooth (twistRep χ ρ) := by
  intro v
  obtain ⟨U, hu⟩ := h v
  obtain ⟨K, hk⟩ := χ.property
  exact ⟨U ⊓ K, fun g hg => by rw [twistApply, hu g hg.1, hk g hg.2, Units.val_one, one_smul]⟩

def twistSubobjects (ρ : Representation ℂ G V) :
    Subrepresentation ρ ≃o Subrepresentation (twistRep χ ρ) where
  toFun X := ⟨X.toSubmodule, fun g _ h =>
    X.toSubmodule.smul_mem _ (X.apply_mem_toSubmodule g h)⟩
  invFun X := ⟨X.toSubmodule, fun g _ h =>
    (X.toSubmodule.smul_mem_iff (χ.val g).ne_zero).mp (X.apply_mem_toSubmodule g h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def twistEquiv {ρ : Representation ℂ G V} {σ : Representation ℂ G T} (e : ρ.Equiv σ) :
    (twistRep χ ρ).Equiv (twistRep χ σ) :=
  Representation.Equiv.mk e.toLinearEquiv fun g => by
    apply LinearMap.ext
    intro x
    change e ((χ.val g : ℂ) • ρ g x) = (χ.val g : ℂ) • σ g (e x)
    rw [map_smul]
    exact congrArg ((χ.val g : ℂ) • ·) (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x)

theorem twistOne (ρ : Representation ℂ G V) : twistRep 1 ρ = ρ := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  change (1 : ℂ) • ρ g v = _
  exact one_smul _ _

theorem twistMul (ψ : characters G) (ρ : Representation ℂ G V) :
    twistRep (χ * ψ) ρ = twistRep χ (twistRep ψ ρ) := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  exact mul_smul (χ.val g : ℂ) (ψ.val g : ℂ) (ρ g v)

def twistIrrep (X : Irrep.{u,v} G) : Irrep.{u,v} G :=
  ⟨Rep.of (twistRep χ X.obj.ρ), smoothTwist χ X.property.1,
    (twistSubobjects χ X.obj.ρ).isSimpleOrder_iff.mp X.property.2⟩

def twistClass : Irr.{u,v} G → Irr.{u,v} G :=
  Quotient.lift (fun X : Irrep.{u,v} G => (twistIrrep χ X).isoClass) (by
    intro X Y h
    obtain ⟨e⟩ := (X.classEq Y).mp (Quotient.sound h)
    exact (Irrep.classEq _ _).mpr ⟨twistEquiv χ e⟩)

theorem twistClassOne (X : Irr.{u,v} G) : twistClass 1 X = X := by
  induction X using Quotient.inductionOn with
  | _ V =>
    apply (Irrep.classEq (twistIrrep 1 V) V).mpr
    change Nonempty ((twistRep 1 V.obj.ρ).Equiv V.obj.ρ)
    rw [twistOne]
    exact ⟨.refl _⟩

theorem twistClassMul (ψ : characters G) (X : Irr.{u,v} G) :
    twistClass (χ * ψ) X = twistClass χ (twistClass ψ X) := by
  induction X using Quotient.inductionOn with
  | _ V =>
    apply (Irrep.classEq (twistIrrep (χ*ψ) V) (twistIrrep χ (twistIrrep ψ V))).mpr
    change Nonempty ((twistRep (χ*ψ) V.obj.ρ).Equiv (twistRep χ (twistRep ψ V.obj.ρ)))
    rw [twistMul]
    exact ⟨.refl _⟩

def twistAction (G : Type u) [Group G] [TopologicalSpace G] :
    characters G →* Equiv.Perm (Irr.{u,v} G) where
  toFun χ :=
    { toFun := twistClass χ
      invFun := twistClass χ⁻¹
      left_inv := fun X => by rw [← twistClassMul, inv_mul_cancel, twistClassOne]
      right_inv := fun X => by rw [← twistClassMul, mul_inv_cancel, twistClassOne] }
  map_one' := Equiv.ext twistClassOne
  map_mul' χ ψ := Equiv.ext (twistClassMul χ ψ)

variable (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]

abbrev GeneralLinear (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) F

def determinantTwists (n : ℕ) : characters Fˣ →* Equiv.Perm (Irr.{u,v} (GeneralLinear F n)) :=
  (twistAction _).comp (pullCharacters Matrix.GeneralLinearGroup.det
    Matrix.GeneralLinearGroup.continuous_det)

end LanglandsBCLocal
end

end LanglandsBCKit.LocalInterfaces
