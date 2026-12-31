-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.Categories.Frames.WordSequences

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge Sorts
variable {κ ν : Type} [Finite κ] [Finite ν] {Z : Flow}

section
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D] [SmallCategory S]
  [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [HasFiniteBiproducts S] {ι : S ⥤ D} [ι.Braided] [ι.Additive] [Sorted ι]
  {U V V' W : S} (A : Z → Subobject (ι.obj W)) {X : Z → SumSubobject (ι.obj V) κ}

theorem Pad.apply_rep (p : Pad ι V V') (m : κ → (U ⟶ V)) (Y) :
    p (rep (fun i => ι.map (m i)) Y) = rep (fun i => ι.map ((β_ _ _).hom ≫ p.P ◁ m i ≫ p.u)) (tensorSubobject ι Y p.P) := by
  obtain ⟨E, f, -, rfl⟩ := exists_eq_image Y
  rw [cylinder_imageSubobject, rep_image, rep_image, Pad.apply_eq, up_im, push_im]; exact (im_eq_im (β_ E _).hom (by simp)).symm

def IsExpr (X : Z → SumSubobject (ι.obj V) κ) : Prop :=
  ∃ (U : S) (m : κ → (U ⟶ V)) (Y : _), Expression ι A Y ∧ ∀ u, X u = rep (fun i => ι.map (m i)) (Y u)

namespace IsExpr
variable {A}

theorem const {Y : SumSubobject _ κ} : strict ι V Y → IsExpr A fun _ => Y := fun ⟨U, m, e⟩ =>
  ⟨U, m, fun _ => ⊤, .strict ⟨U, 𝟙 U, by simp⟩, fun _ => (rep_top.trans e).symm⟩

theorem map (f : Mat κ ν) : IsExpr A X → IsExpr A fun u => (X u).map f := fun ⟨U, m, Y, h, e⟩ =>
  ⟨U, f.app m, Y, h, fun u => by ext; simp [e, map_app]⟩

theorem pad (p : Pad ι V V') : IsExpr A X → IsExpr A fun u => p (X u) := fun ⟨_, m, _, h, e⟩ =>
  ⟨_, _, _, h.cyl p.P, fun u => (congrArg (p ·) (e u)).trans (p.apply_rep m _)⟩

theorem back (n : κ → (U ⟶ V)) : IsExpr A X → Expression ι A fun u => back (fun i => ι.map (n i)) (X u) := fun ⟨_, m, _, h, e⟩ => by
  convert (h.img (strictMap (biproduct.lift m))).preimg (strictMap (biproduct.lift n))
  exact ext_elems fun a => by simp only [mem_back, e, mem_rep, mem_preimg, mem_img, ← (ev_map_sum ι V).1.eq_iff, ← ev_comp, ← ι.map_comp, biproduct.lift_π]

theorem fibre {X' : Z → SumSubobject (ι.obj V) ν} (f : Mat κ ν) : IsExpr A X → IsExpr A X' → IsExpr A fun u => X u ⊓ (X' u).comap f := fun ⟨U, m, _, h, e⟩ k =>
  ⟨U, m, _, h.inf (k.back (f.app m)), fun u => by ext; simp [e, map_app]; grind⟩

end IsExpr
end

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} {Λ : LimitCategory (fun _ => C) ξ} {Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'}
  {V : ConstSeq fun _ => C} (K : Completion C L)

end GaussianFoundations.Cat.Frames
