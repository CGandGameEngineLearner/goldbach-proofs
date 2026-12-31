import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedTriangles


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits Module
open SixFunctors SixFunctors.Periodic
open scoped Classical
namespace Graded
variable {k Λ : Type} [Field k]
open scoped LFInfra.StratifiedSixFunctors.Graded
variable {X Y Z : Space k Λ}
open scoped LFInfra.StratifiedSixFunctors.Graded
open scoped LFInfra.StratifiedSixFunctors.Graded
open CategoryTheory.Triangulated

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Support can be read in any homogeneous basis. -/
def Supported (p : Colour Λ → Prop) (X : Space k Λ) : Prop := ∀ i, p (X.wt i)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Space.Pure.some {c} {z : X.V} (h : X.Pure c z) (nz : z ≠ 0) :
    ∃ i, X.wt i = c := by
  by_contra! e
  apply nz
  apply X.b.repr.injective
  ext i
  exact (h.coord i (e i)).trans (by simp)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem Supported.iso {p : Colour Λ → Prop} (h : Supported p X) (e : X ≅ Y) :
    Supported p Y := by
  intro i
  have nz : arrow e.inv (Y.b i) ≠ 0 := by
    intro t
    have eq : arrow e.hom (arrow e.inv (Y.b i)) = Y.b i :=
      DFunLike.congr_fun (congrArg (fun f : Y ⟶ Y => (arrow f).hom) e.inv_hom_id) _
    rw [t,map_zero] at eq
    exact Y.b.ne_zero i eq.symm
  obtain ⟨j,hj⟩ := (pure_map e.inv (Y.pure_b i)).some nz
  rw [← hj]
  exact h j

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem disjoint {p q : Colour Λ → Prop} (hp : Supported p X) (hq : Supported q Y)
    (ne : ∀ a, p a → q a → False) (f : X ⟶ Y) : f = 0 := by
  apply ext
  apply ModuleCat.hom_ext
  apply X.b.ext
  intro i
  change arrow f (X.b i) = 0
  by_contra h
  obtain ⟨j,hj⟩ := (pure_map f (X.pure_b i)).some h
  exact ne _ (hp i) (hj ▸ hq j)

namespace Piece
variable (p : Colour Λ → Prop) (X : Space k Λ)

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
def cut : X ⟶ X :=
  let f := X.b.constr k fun i => if p (X.wt i) then X.b i else 0
  ⟨ModuleCat.ofHom f,maps_basis _ fun i => by
    change X.Pure (X.wt i) (f (X.b i))
    rw [show f (X.b i) = _ from X.b.constr_basis k _ i]
    split
    · exact X.pure_b i
    exact map_zero _⟩

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cut_b (i : X.I) :
    arrow (cut p X) (X.b i) = if p (X.wt i) then X.b i else 0 := X.b.constr_basis k _ _

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pure {c} {z : X.V} (h : X.Pure c z) :
    arrow (cut p X) z = if p c then z else 0 := by
  let F := (arrow (cut p X)).hom
  have e : F.comp (X.pr c) = if p c then X.pr c else 0 := by
    apply X.b.ext
    intro i
    change arrow (cut p X) (X.pr c (X.b i)) = _
    by_cases e : X.wt i = c <;> by_cases hc : p c <;> simp [Space.pr_b,e,hc,cut_b]
  have a := DFunLike.congr_fun e z
  change X.pr c z = z at h
  rw [LinearMap.comp_apply,h] at a
  refine a.trans ?_
  split
  · exact h
  rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem natural (Y : Space k Λ) (f : X ⟶ Y) : cut p X ≫ f = f ≫ cut p Y := by
  apply ext
  apply ModuleCat.hom_ext
  apply X.b.ext
  intro i
  change arrow f (arrow (cut p X) (X.b i)) = arrow (cut p Y) (arrow f (X.b i))
  rw [cut_b,pure _ _ (pure_map f (X.pure_b i))]
  split <;> simp

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem comp (q : Colour Λ → Prop) :
    cut p X ≫ cut q X = cut (fun c => p c ∧ q c) X := by
  apply ext
  apply ModuleCat.hom_ext
  apply X.b.ext
  intro i
  change arrow (cut q X) (arrow (cut p X) (X.b i)) =
    arrow (cut (fun c => p c ∧ q c) X) (X.b i)
  by_cases a : p (X.wt i) <;> simp [cut_b,a]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem idem : cut p X ≫ cut p X = cut p X := by
  rw [comp]
  simp only [and_self]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem complementary : cut p X + cut (fun c => ¬p c) X = 𝟙 X := by
  apply ext
  apply ModuleCat.hom_ext
  apply X.b.ext
  intro i
  change arrow (cut p X) (X.b i) + arrow (cut (fun c => ¬p c) X) (X.b i) = X.b i
  by_cases h : p (X.wt i) <;> simp [cut_b,h]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev obj := Im.obj (cut p X)
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev inclusion : obj p X ⟶ X := Im.incl _
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
abbrev restrict : X ⟶ obj p X := Im.project _
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem factor : restrict p X ≫ inclusion p X = cut p X := Im.factor _
set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem full : inclusion p X ≫ restrict p X = 𝟙 _ := by
  apply eval_ext
  intro z
  obtain ⟨x,rfl⟩ := Im.onto (cut p X) z
  apply Im.inj (cut p X)
  exact DFunLike.congr_fun (congrArg (fun f : X ⟶ X => (arrow f).hom) (idem p X)) x

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem support : Supported p (obj p X) := by
  intro i
  change p (X.wt (Im.sel _ i))
  by_contra h
  apply Im.basis_ne (cut p X) i
  rw [cut_b,ite_eq_right h]

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem whole (h : Supported p X) : cut p X = 𝟙 X := by
  apply ext
  apply ModuleCat.hom_ext
  apply X.b.ext
  exact fun i => (cut_b p X i).trans (ite_eq_left (h i))

end Piece
end Graded

end LFInfra.StratifiedSixFunctors
end
