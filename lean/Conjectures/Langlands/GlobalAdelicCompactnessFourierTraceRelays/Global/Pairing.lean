import Mathlib.LinearAlgebra.Dual.Lemmas
import Conjectures.Langlands.GlobalAdelicCompactnessFourierTraceRelays.Global.Residues
import Mathlib.RepresentationTheory.Irreducible

namespace LanglandsBCKit.GlobalInterfaces

/-! The second representation in the integral realizes a dual. Pairings
are bilinear. Any complex conjugation belongs to the realization of that
dual. Representability of the mixed form produces an intertwiner. -/

noncomputable section
namespace LanglandsBCGlobal.Pole

open Representation
variable {G V W U T : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W} {σ : Representation ℂ G U}

def Pair (ρ : Representation ℂ G V) (σ : Representation ℂ G U) :=
  {b : V →ₗ[ℂ] U →ₗ[ℂ] ℂ // ∀ g x y, b (ρ g x) (σ g y) = b x y}

namespace Pair

variable (P : Pair ρ σ) (D : Pair τ σ)

abbrev form : V →ₗ[ℂ] U →ₗ[ℂ] ℂ := P.1

theorem invariant (g : G) (x : V) (y : U) :
    P.form (ρ g x) (σ g y) = P.form x y := P.2 g x y

def Represented : Prop := LinearMap.range P.form ≤ LinearMap.range D.form

def Separates : Prop := Function.Injective D.form

theorem move (g : G) (x : V) (y : U) :
    P.form (ρ g x) y = P.form x (σ g⁻¹ y) := by
  simpa only [σ.self_inv_apply] using P.invariant g x (σ g⁻¹ y)

theorem descend (sep : D.Separates) (rep : P.Represented D) :
    ∃! f : ρ.IntertwiningMap τ, ∀ x, D.form (f x) = P.form x := by
  have h (x : V) : ∃ w, D.form w = P.form x := rep (LinearMap.mem_range_self P.form x)
  choose k hk using h
  let l : V →ₗ[ℂ] W :=
    { toFun := k
      map_add' := fun x y => sep (by rw [hk, map_add, map_add, hk, hk])
      map_smul' := fun c x => sep (by rw [hk, map_smul, map_smul, hk, RingHom.id_apply]) }
  have inter (g : G) : l.comp (ρ g) = (τ g).comp l := by
    apply LinearMap.ext
    intro x
    change k (ρ g x) = τ g (k x)
    apply sep
    rw [hk]
    apply LinearMap.ext
    intro y
    rw [D.move, hk, P.move]
  exact ⟨⟨l,inter⟩, hk, fun f hf =>
    IntertwiningMap.ext (LinearMap.ext fun x => sep ((hf x).trans (hk x).symm))⟩

def Samples (_P : Pair ρ σ) (T : Type*) := (T → V) × (T → U) × (T → ℂ)

namespace Samples

variable {P} (S : P.Samples T)

abbrev first : T → V := S.1

abbrev second : T → U := S.2.1

abbrev scale : T → ℂ := S.2.2

def residue (t : T) : ℂ := S.scale t * P.form (S.first t) (S.second t)

theorem diagonal {L : ℂ → ℂ} (family : Family L S.residue)
    (live : ∃ t, S.scale t ≠ 0 ∧ P.form (S.first t) (S.second t) ≠ 0) : Simple L := by
  obtain ⟨t, h, hp⟩ := live
  exact family.detect.mpr ⟨t, mul_ne_zero h hp⟩

theorem fromPole [ρ.IsIrreducible] [τ.IsIrreducible] {L : ℂ → ℂ}
    (family : Family L S.residue) (sep : D.Separates) (rep : P.Represented D)
    (pole : Simple L) : Nonempty (ρ.Equiv τ) := by
  obtain ⟨t, ht⟩ := family.detect.mp pole
  obtain ⟨f,hf,_⟩ := P.descend D sep rep
  have ne : f ≠ 0 := by
    intro h
    apply ht
    rw [residue, ← hf, h]
    change S.scale t * D.form 0 (S.second t) = 0
    rw [map_zero, LinearMap.zero_apply, mul_zero]
  exact ⟨f.ofBijective ((IsIrreducible.bijective_or_eq_zero f).resolve_right ne)⟩

end Samples
end Pair
end LanglandsBCGlobal.Pole
end

/-! Represent the mixed form using a single finite rank operator on the
test representation. Only one nonzero vector of the first representation
has to be fixed on pairing with that operator. This test uses no topology
on the group and no compact open subgroup at an infinite place. -/

noncomputable section
namespace LanglandsBCGlobal.Pole.Pair

open Representation
variable {G V W U : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W} {σ : Representation ℂ G U}
  (P : Pair ρ σ) (D : Pair τ σ)

def flip : Pair σ ρ := ⟨P.form.flip,fun g y x => P.invariant g x y⟩

def toDual : ρ.IntertwiningMap σ.dual :=
  ⟨P.form,fun g => LinearMap.ext fun x => LinearMap.ext (P.move g x)⟩

theorem separatesOf [ρ.IsIrreducible] (live : ∃ x y, P.form x y ≠ 0) :
    P.Separates := by
  apply (IsIrreducible.injective_or_eq_zero P.toDual).resolve_right
  obtain ⟨x,y,ne⟩ := live
  intro he
  apply ne
  change P.toDual x y = _
  rw [he]
  rfl

theorem representedOfVector [ρ.IsIrreducible] {x : V} (hx : x ≠ 0)
    (mem : P.form x ∈ LinearMap.range D.form) : P.Represented D := by
  let f := IntertwiningMap.equivLinearMapAsModule _ _ P.toDual
  let g := IntertwiningMap.equivLinearMapAsModule _ _ D.toDual
  let S := (LinearMap.range g).comap f
  have h : ρ.asModuleEquiv.symm x ∈ S := by
    obtain ⟨w,hw⟩ := mem
    exact ⟨τ.asModuleEquiv.symm w,congrArg σ.dual.asModuleEquiv.symm hw⟩
  have hs : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun e =>
    hx (by rw [e,Submodule.mem_bot] at h; exact ρ.asModuleEquiv.symm.map_eq_zero_iff.mp h)
  rintro _ ⟨v,rfl⟩
  have he : ρ.asModuleEquiv.symm v ∈ S := by rw [hs]; exact Submodule.mem_top
  obtain ⟨w,hw⟩ := he
  exact ⟨τ.asModuleEquiv w,congrArg σ.dual.asModuleEquiv hw⟩

theorem restrictSurjective (h : D.flip.Separates) (S : Submodule ℂ U)
    [FiniteDimensional ℂ S] (l : Module.Dual ℂ U) :
    ∃ w, ∀ u ∈ S, D.form w u = l u := by
  let r := (D.form.flip.comp S.subtype).flip
  have hr : Function.Injective r.flip := fun _ _ e => Subtype.ext (h e)
  obtain ⟨w,hw⟩ := (LinearMap.flip_injective_iff₂.mp hr) (l.comp S.subtype)
  exact ⟨w,fun u hu => DFunLike.congr_fun hw (⟨u,hu⟩ : S)⟩

def Slice : Prop :=
  ∃ (T : Module.End ℂ U) (A : Module.End ℂ W), FiniteDimensional ℂ (LinearMap.range T) ∧
    (∀ w u, D.form w (T u) = D.form (A w) u) ∧
    ∃ x, x ≠ 0 ∧ ∀ u, P.form x (T u) = P.form x u

theorem representedOfSlice [ρ.IsIrreducible] (h : D.flip.Separates) (s : P.Slice D) :
    P.Represented D := by
  obtain ⟨T,A,fin,adj,x,hx,fixed⟩ := s
  obtain ⟨w,hw⟩ := D.restrictSurjective h (LinearMap.range T) (P.form x)
  apply P.representedOfVector D hx
  refine ⟨A w,LinearMap.ext fun u => ?_⟩
  exact (adj w u).symm.trans ((hw (T u) (LinearMap.mem_range_self _ _)).trans (fixed u))

theorem sliceCriterion [ρ.IsIrreducible] [τ.IsIrreducible] [σ.IsIrreducible]
    (live : ∃ w u, D.form w u ≠ 0) (s : P.Slice D) : D.Separates ∧ P.Represented D := by
  refine ⟨D.separatesOf live,P.representedOfSlice D (D.flip.separatesOf ?_) s⟩
  obtain ⟨w,u,h⟩ := live
  exact ⟨u,w,h⟩

end LanglandsBCGlobal.Pole.Pair
end

end LanglandsBCKit.GlobalInterfaces
