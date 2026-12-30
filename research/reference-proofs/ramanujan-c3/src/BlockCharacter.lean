import BlockDet
namespace ResearchSupport.Defs.Ramanujan.C3
open Module Field Integration
noncomputable section
variable {A V : Type} [Group A] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ A V} {L : Submodule ℂ V}

def blockAction (h : StableAt ρ L) : A →* End ℂ L where
  toFun a := (ρ a).restrict (fun x hx => h a x hx)
  map_one' := LinearMap.ext fun x => Subtype.ext (congrArg (fun T : End ℂ V => T x.val) (map_one ρ))
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (congrArg (fun T : End ℂ V => T x.val) (map_mul ρ a b))

variable {F : Type} [Field F] {m n r : ℕ} {B : MatrixFrame F m}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
    (s : GlobalLabel F ℓ ι B) {v u : Ramanujan.Place F} (p : PlaceLift v)
    (t : TameSystem p ℓ) (P : LocalWD p.frame (localDual B p))
    {U : Submodule ℂ (Fin m → ℂ)} (hl : StableAt (labelAction s) U)

def blockCharacter : absoluteGaloisGroup F →* ℂ :=
  LinearMap.det.comp (blockAction hl)

theorem character_of_lift (h : WDRestriction s p t P) (f : BlockLift P n U) :
    ‖LinearMap.det (f.linear (p.frame.frob,1))‖ =
    ‖blockCharacter s hl (p.toGlobal p.frame.frob)‖ := by
  have hs := (stable_restriction s p t P h U hl).2
  rw [block_det f _ (hs p.frame.frob)]
  apply ss_det (L := U) (labelAction s (p.toGlobal p.frame.frob))
    (P.r p.frame.frob).val h.1 (hl _) (hs p.frame.frob)
  intro x hx
  have e := hs p.frame.frob⁻¹ x hx
  rw [map_inv] at e
  exact e

theorem lift_radius_unit (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (h : WDRestriction s p t P) (f : BlockLift P n U)
    (hf : Set.Finite (blockCharacter s hl '' {g | FixesConstants g}))
    (a : PlaceLift u) (hu : UnitRoots (labelAction s (a.toGlobal a.frame.frob)))
    (he : SameRadius (f.linear (p.frame.frob,1))) :
    UnitRoots (f.linear (p.frame.frob,1)) := by
  apply radius_unit he
  rw [character_of_lift s p t P hl h f]
  exact character_places k _ hf p a (unit_det (restrict_roots hu U (hl _)))
