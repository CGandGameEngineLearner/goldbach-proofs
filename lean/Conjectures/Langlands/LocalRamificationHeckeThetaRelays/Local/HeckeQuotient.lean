import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.HeckeReconstruction
import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.SimpleQuotient

namespace LanglandsBCKit.LocalInterfaces

/-! Smooth irreducible quotients of a compact induction are classified
with a chosen nonzero fixed vector. Forgetting the vector gives a
surjective, generally redundant, set of labels. -/

noncomputable section
namespace LanglandsBCLocal.Coset.Hecke

open Representation MulOpposite
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] {K : Level G}

abbrev quotientRep (P : KernelLattice K) := ofModule' (k := ℂ) (G := G) (Space K ⧸ P)

def quotientMap (P : KernelLattice K) : Test K (quotientRep P) where
  toLinearMap := (P.mkQ.restrictScalars ℂ).comp (action K.val).asModuleEquiv.symm.toLinearMap
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    change P.mkQ ((action K.val).asModuleEquiv.symm (action K.val g x)) = _
    rw [Representation.asModuleEquiv_symm_map_rho, map_smul]
    rfl

theorem onto (P : KernelLattice K) : Function.Surjective (quotientMap P) := by
  intro y
  obtain ⟨v,hv⟩ := P.mkQ_surjective y
  exact ⟨(action K.val).asModuleEquiv v, hv⟩

abbrev kernel {V : Type u} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (f : Test K ρ) : KernelLattice K :=
  LinearMap.ker (IntertwiningMap.equivLinearMapAsModule _ _ f)

theorem kernelQuotient (P : KernelLattice K) : kernel (quotientMap P) = P := by
  ext x
  exact Submodule.Quotient.mk_eq_zero P

theorem quotientSmooth [IsTopologicalGroup G] (P : KernelLattice K) : Smooth (quotientRep P) := by
  intro y
  obtain ⟨v,rfl⟩ := onto P y
  obtain ⟨U,hU⟩ := smooth K.val v
  exact ⟨U,fun g hg => by rw [← IntertwiningMap.isIntertwining, hU g hg]⟩

theorem quotientNonzero (P : KernelLattice K) (h : IsCoatom P) : quotientMap P ≠ 0 := by
  intro e
  apply h.1
  rw [← kernelQuotient P, e]
  exact top_unique (fun _ _ => rfl)

theorem quotientIrreducible (P : KernelLattice K) (h : IsCoatom P) : (quotientRep P).IsIrreducible := by
  let m := IntertwiningMap.equivLinearMapAsModule _ _ (quotientMap P)
  let e := m.quotKerEquivOfSurjective (onto P)
  rw [irreducible_iff_isSimpleModule_asModule, ← e.isSimpleModule_iff, isSimpleModule_iff_isCoatom]
  change IsCoatom (kernel (quotientMap P))
  rwa [kernelQuotient]

def simple [IsTopologicalGroup G] (P : KernelLattice K) (h : IsCoatom P) : Irrep.{u,u} G :=
  ⟨Rep.of (quotientRep P), quotientSmooth P, quotientIrreducible P h⟩

variable {V W : Type u} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}
  (f : Test K ρ) (g : Test K τ)

def annihilator : Ideal (End K)ᵐᵒᵖ := corner K (kernel f)

theorem mem (s : End K) : op s ∈ annihilator f ↔ f.comp s = 0 := by
  constructor
  · intro hs
    exact detect K.val (f := f.comp s) (g := 0) hs
  · intro h
    change f.comp s (delta K.val) = 0
    rw [h]
    rfl

variable {A : Space K →+ End K} (h : Compression A)
  [ρ.IsIrreducible] [τ.IsIrreducible]

theorem maximal (hf : f ≠ 0) : IsCoatom (kernel f) :=
  LinearMap.isCoatom_ker_of_surjective
    ((IsIrreducible.surjective_or_eq_zero f).resolve_right hf)

include h in
theorem compare (hf : f ≠ 0) (hg : g ≠ 0) (le : annihilator f ≤ annihilator g) :
    ∃ e : ρ.Equiv τ, ∀ v, e (f v) = g v := by
  have he : kernel f = kernel g :=
    (h.atMaximal _ (maximal f hf)).symm.trans
      ((congrArg (recover A) (((h.maximalIdeal _ (maximal f hf)).le_iff_eq
        (h.maximalIdeal _ (maximal g hg)).1).mp le).symm).trans (h.atMaximal _ (maximal g hg)))
  apply SimpleQuotient.compare f g _ hf hg
  ext v
  exact SetLike.ext_iff.mp he ((action K.val).asModuleEquiv.symm v)

end LanglandsBCLocal.Coset.Hecke
end

end LanglandsBCKit.LocalInterfaces
