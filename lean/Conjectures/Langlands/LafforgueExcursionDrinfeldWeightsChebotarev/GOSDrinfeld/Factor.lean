
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Density
import Mathlib.RingTheory.Artinian.Module

/-! # Simple constituents and the multiplicity representation -/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module TensorProduct
open scoped MonoidAlgebra
universe u
variable {k G H : Type*} [Field k] [Group G] [Group H]
  {U V Z : Type u} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup Z] [Module k Z]

def inclusion {ρ : Representation k G U} (P : Subrepresentation ρ) :
    IntertwiningMap P.toRepresentation ρ := ⟨P.toSubmodule.subtype, fun _ => rfl⟩

theorem constituent (ρ : Representation k G U) [FiniteDimensional k U] [Nontrivial U] :
    ∃ P : Subrepresentation ρ, IsIrreducible P.toRepresentation := by
  have : Nontrivial ρ.asModule := show Nontrivial U from inferInstance
  have : IsArtinian k[G] ρ.asModule := isArtinian_of_tower k inferInstance
  obtain ⟨S, hs⟩ := IsAtomic.exists_atom (Submodule k[G] ρ.asModule)
  have : IsSimpleModule k[G] S := isSimpleModule_iff_isAtom.mpr hs
  let P := Subrepresentation.ofSubmodule' S
  let f := IntertwiningMap.equivLinearMapAsModule _ _ (inclusion P)
  let l := f.codRestrict S (fun x => x.property)
  have hb : Function.Bijective l :=
    ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h), fun x => ⟨⟨x.val, x.property⟩, rfl⟩⟩
  exact ⟨P, (irreducible_iff_isSimpleModule_asModule _).mpr
    (IsSimpleModule.congr (LinearEquiv.ofBijective l hb))⟩

def leftRep (τ : Representation k (G × H) Z) : Representation k G Z :=
  τ.comp (MonoidHom.inl G H)

def rightOperator (τ : Representation k (G × H) Z) (h : H) :
    IntertwiningMap (leftRep τ) (leftRep τ) where
  toLinearMap := τ (1, h)
  isIntertwining' g := by
    change τ (1, h) * τ (g, 1) = τ (g, 1) * τ (1, h)
    rw [← map_mul, ← map_mul]
    simp

def multiplicity (ρ : Representation k G U) (τ : Representation k (G × H) Z) :
    Representation k H (IntertwiningMap ρ (leftRep τ)) where
  toFun h := IntertwiningMap.llcomp _ _ _ (rightOperator τ h)
  map_one' := by
    ext f u
    change τ 1 (f u) = f u
    rw [map_one, one_apply_eq_self]
  map_mul' h i := by
    ext f u
    change τ (1, h * i) (f u) = τ (1, h) (τ (1, i) (f u))
    rw [← mul_apply_eq_comp, ← map_mul]
    simp

def evaluation (ρ : Representation k G U) (τ : Representation k (G × H) Z)
    (P : Subrepresentation (multiplicity ρ τ)) :
    IntertwiningMap (box ρ P.toRepresentation) τ where
  toLinearMap := TensorProduct.lift
    ((IntertwiningMap.toLinearMapl ρ (leftRep τ)).comp P.toSubmodule.subtype).flip
  isIntertwining' g := by
    apply TensorProduct.ext
    ext u f
    change τ (1, g.2) (f.val (ρ g.1 u)) = τ g (f.val u)
    rw [IntertwiningMap.isIntertwining]
    change τ (1, g.2) (τ (g.1, 1) (f.val u)) = _
    rw [← mul_apply_eq_comp, ← map_mul]
    simp

theorem evaluation_ne (ρ : Representation k G U) (τ : Representation k (G × H) Z)
    (P : Subrepresentation (multiplicity ρ τ)) [IsIrreducible P.toRepresentation] :
    evaluation ρ τ P ≠ 0 := by
  have := irred_nontrivial P.toRepresentation
  obtain ⟨f, hf⟩ := exists_ne (0 : P.toSubmodule)
  intro h
  apply hf
  apply Subtype.ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro u
  exact DFunLike.congr_fun h (u ⊗ₜ[k] f)

/-- A finite-dimensional simple representation bundled without any new instances. -/
structure SimpleRep (k G : Type*) [Field k] [Group G] where
  space : FGModuleCat.{u} k
  rep : Representation k G space
  simple : IsIrreducible rep

variable [IsAlgClosed k]

def evaluationIso (ρ : Representation k G U) (τ : Representation k (G × H) Z)
    [FiniteDimensional k U] [FiniteDimensional k Z] [IsIrreducible ρ] [IsIrreducible τ]
    (P : Subrepresentation (multiplicity ρ τ)) [IsIrreducible P.toRepresentation] :
    (box ρ P.toRepresentation).Equiv τ := by
  have := box_irreducible ρ P.toRepresentation
  exact (evaluation ρ τ P).ofBijective
    ((IsIrreducible.bijective_or_eq_zero _).resolve_right (evaluation_ne ρ τ P))

theorem factor (τ : Representation k (G × H) Z)
    [FiniteDimensional k Z] [IsIrreducible τ] :
    ∃ (L : SimpleRep.{u} k G) (R : SimpleRep.{u} k H),
      Nonempty ((box L.rep R.rep).Equiv τ) := by
  have := irred_nontrivial τ
  obtain ⟨P, hp⟩ := constituent (leftRep τ)
  have hne : inclusion P ≠ 0 := by
    have := irred_nontrivial P.toRepresentation
    obtain ⟨u, hu⟩ := exists_ne (0 : P.toSubmodule)
    exact fun he => hu (Subtype.ext (DFunLike.congr_fun he u))
  have : Nontrivial (IntertwiningMap P.toRepresentation (leftRep τ)) :=
    ⟨_, _, hne⟩
  obtain ⟨Q, hq⟩ := constituent (multiplicity P.toRepresentation τ)
  exact ⟨⟨FGModuleCat.of k P.toSubmodule, P.toRepresentation, hp⟩,
    ⟨FGModuleCat.of k Q.toSubmodule, Q.toRepresentation, hq⟩,
    ⟨evaluationIso P.toRepresentation τ Q⟩⟩

end LanglandsGaloisGeo.GOSDrinfeld
