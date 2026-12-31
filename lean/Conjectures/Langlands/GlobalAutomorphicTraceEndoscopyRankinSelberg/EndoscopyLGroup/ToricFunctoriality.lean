
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.CharacterAlgebra

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

open CharacterAlgebra

variable {I K X Y A B : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A] [AddCommGroup B]
  {Γ H G : Type} [Group Γ] [Group H] [Group G] {a : Γ →* MulAut H} {b : Γ →* MulAut G}

def restrictTorus (f : X →+ A) : Points A →* Points X where
  toFun t := t.comp f.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A toric restriction of an L-map. The Frobenius cocycle is allowed to
be a nontrivial torus translation; it must be fixed by the lifted Weyl action. -/
structure Toric (u : LHom a b) (σ : Γ) (P : RootDatum I X Y) (Q : RootDatum K A B)
    (i : Points A →* H) (j : Points X →* G) where
  lattice : X →+ A
  shift : Points X
  fiber : ∀ t, u.dual (i t) = j (restrictTorus lattice t)
  section_eq : u.cocycle σ = j shift
  intertwine : ∀ w ∈ weyl Q, ∃ v ∈ weyl P,
    (∀ x, lattice (v x) = w (lattice x)) ∧ prechar v shift = shift

namespace Toric
variable {u : LHom a b} {σ : Γ} {P : RootDatum I X Y} {Q : RootDatum K A B}
  {i : Points A →* H} {j : Points X →* G}
  (d : Toric u σ P Q i j)

def mapT (t : Points A) := restrictTorus d.lattice t * d.shift

def satakeMap : SpectralMap (dualSpec Q) (dualSpec P) where
  point := d.mapT
  reg := by
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    have h : (fun t : Points A => (t (.ofAdd (d.lattice x)) : ℂ)) ∈ (dualSpec Q).regular :=
      Algebra.subset_adjoin ⟨d.lattice x,rfl⟩
    exact (dualSpec Q).regular.mul_mem h
      ((dualSpec Q).regular.algebraMap_mem (d.shift (.ofAdd x) : ℂ))
  orbit := by
    rintro _ ⟨w,hw,rfl⟩ t
    obtain ⟨v,hv,e,f⟩ := d.intertwine w hw
    refine ⟨_,⟨v,hv,rfl⟩,?_⟩
    apply MonoidHom.ext
    intro x
    have h := DFunLike.congr_fun f x
    change t (.ofAdd (w (d.lattice x.toAdd))) * d.shift x =
      t (.ofAdd (d.lattice (v x.toAdd))) * prechar v d.shift x
    rw [h,e]

def unramified : Unramified u σ i j (dualSpec Q) (dualSpec P) where
  toSpectralMap := d.satakeMap
  restrict t := by
    change _ = j (restrictTorus d.lattice t * d.shift)
    rw [d.fiber, d.section_eq, map_mul]

def pull [Module.Free ℤ X] [Module.Free ℤ A] : fixed P →ₐ[ℂ] fixed Q :=
  d.satakeMap.hecke (satakeEquiv P) (satakeEquiv Q)

theorem pull_eval [Module.Free ℤ X] [Module.Free ℤ A] (p : fixed P) (t : Points A) :
    evaluate A (d.pull p).val t = evaluate X p.val (restrictTorus d.lattice t * d.shift) :=
  d.satakeMap.hecke_eval (satakeEquiv P) (satakeEquiv Q) p t

theorem split_formula [Module.Free ℤ X] [Module.Free ℤ A] (h : d.shift = 1) (p : fixed P) :
    (d.pull p).val = substitution d.lattice p.val := by
  apply CharacterAlgebra.faithful
  funext t
  rw [pull_eval, h, naturality]
  exact congrArg (evaluate X p.val) (mul_one (restrictTorus d.lattice t))

end Toric

end LanglandsGroups.EndoscopyLGroup
