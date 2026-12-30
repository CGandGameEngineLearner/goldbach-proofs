import PositiveRoot140
namespace ResearchSupport.Defs.Ramanujan.C3
open Module ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {m : ℕ} {W : Type} [Group W] [TopologicalSpace W]
  {D : WeilFrame W} {B : DualFrame W (Fin m → ℂ)}
namespace AmbientModels

open Matrix
variable {d : ℕ}


variable (B : DualFrame W (Fin m → ℂ)) (E : (End ℂ (Fin m → ℂ)) ≃ₐ[ℂ] (Matrix (Fin d) (Fin d) ℂ))

def imageRep : B.G →* (Matrix (Fin d) (Fin d) ℂ) :=
  E.toAlgHom.toMonoidHom.comp ((Units.coeHom _).comp B.G.subtype)

theorem image_test (X : (Matrix (Fin d) (Fin d) ℂ)) (hu : IsUnit X)
    (h : ∀ p : probe d, (∀ g, readPoly p (imageRep B E g) = 0) → readPoly p X = 0) :
    ∃ g, imageRep B E g = X := by
  let u := (hu.map E.symm).unit
  have he : u.val = E.symm X := IsUnit.unit_spec _
  have hg : u ∈ B.G := by
    apply closed_extension B
    intro p hp
    let q := MvPolynomial.rename (fun l : Dual ℂ (End ℂ (Fin m → ℂ)) => l.comp E.symm.toLinearMap) p
    have eh (Y : (Matrix (Fin d) (Fin d) ℂ)) : readPoly q Y = test p (E.symm Y) := by
      unfold readPoly q test
      rw [MvPolynomial.eval_rename]
      rfl
    rw [he,← eh]
    apply h q
    intro g
    rw [eh]
    change test p (E.symm (E g.val.val)) = 0
    rw [E.symm_apply_apply]
    exact hp _ g.property
  exact ⟨⟨u,hg⟩,show E u.val = _ by rw [he,E.apply_symm_apply]⟩

def StarImage : Prop := ∀ g, ∃ h, imageRep B E h = (imageRep B E g)ᴴ

theorem image_polar (hs : StarImage B E) (g : B.G) : ∃ p, PolarStep (imageRep B E) g p := by
  obtain ⟨a,ha⟩ := hs g
  obtain ⟨X,hx,he,ht⟩ := positive_fourth (imageRep B E g)
  rw [← ha,← map_mul] at he ht
  have hu : IsUnit X := by
    apply (isUnit_pow_iff (by decide : (4 : ℕ) ≠ 0)).mp
    rw [← he]
    exact (Group.isUnit _).map _
  obtain ⟨p,hp⟩ := image_test B E X hu fun q hq => ht q (fun n => by
    rw [← map_pow]
    exact hq _)
  exact ⟨p,by rw [hp,hx],by rw [hp,← ha,← map_mul,he]⟩

#print axioms image_polar
