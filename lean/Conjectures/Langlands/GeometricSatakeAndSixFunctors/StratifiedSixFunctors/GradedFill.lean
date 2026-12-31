import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.GradedCone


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

variable {A B D Q R : Space k Λ}
  {f : X ⟶ Y} {u : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧}
  {g : A ⟶ B} {p : B ⟶ D} {q : D ⟶ A⟦(1 : ℤ)⟧}

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- Complete a map of triangles with the chosen *graded* splittings.
The second summand uses the actual shift of the first vertical map. -/
def complete (u : Y ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧) (p : B ⟶ D) (q : D ⟶ A⟦(1 : ℤ)⟧)
    (a : X ⟶ A) (b : Y ⟶ B) : Z ⟶ D :=
  (𝟙 Z - w ≫ split w) ≫ split u ≫ b ≫ p + w ≫ a⟦(1 : ℤ)⟧' ≫ split q

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem eq_apply {a : X ⟶ A} {b : Y ⟶ B}
    (e : f ≫ b = a ≫ g) (x : X.V) :
    arrow b (arrow f x) = arrow g (arrow a x) :=
  DFunLike.congr_fun (congrArg (fun t : X ⟶ B => (arrow t).hom) e) x

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem faces (h : Triangle f u w) (i : Triangle g p q)
    (a : X ⟶ A) (b : Y ⟶ B) (e : f ≫ b = a ≫ g) :
    u ≫ complete u w p q a b = b ≫ p ∧
      w ≫ a⟦(1 : ℤ)⟧' = complete u w p q a b ≫ q := by
  have eq := eq_apply e
  constructor
  · apply eval_ext
    intro y
    change arrow p (arrow b (arrow (split u) (arrow u y - arrow (split w)
      (next w (arrow u y))))) + arrow (split q) (arrow a (next w (arrow u y))) = arrow p (arrow b y)
    erw [h.vw.zero,map_zero,sub_zero,map_zero,map_zero,add_zero]
    obtain ⟨x,hx⟩ := (h.fv (arrow (split u) (arrow u y) - y)).mp
      (by rw [map_sub,split_spec,sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub,← map_sub,← hx,eq,i.fv.zero]
  apply eval_ext
  intro z
  obtain ⟨t,ht⟩ := (i.wf (arrow a (next w z))).mp (by rw [← eq,h.wf.zero,map_zero])
  change arrow a (next w z) =
    next q (arrow p (arrow b (arrow (split u) (z - arrow (split w) (next w z)))) +
    arrow (split q) (arrow a (next w z)))
  erw [map_add,i.vw.zero,zero_add,← ht,split_spec]
  rfl

set_option maxHeartbeats 350000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cancel_faces {l : Y ⟶ Q} {s : Q ⟶ R} {t : R ⟶ Y⟦(1 : ℤ)⟧}
    (h : Triangle f u w) (i : Triangle g p q) (j : Triangle l s t)
    {a : X ⟶ A} {b : Y ⟶ B} {c : A ⟶ Y} {d : B ⟶ Q}
    (e : f ≫ b = a ≫ g) (r : g ≫ d = c ≫ l) (ac : a ≫ c = f) (bd : b ≫ d = l)
    (z : Z.V) : arrow (complete p q s t c d) (arrow (complete u w p q a b) z) = 0 := by
  let y := arrow (split u) (z - arrow (split w) (next w z))
  have dd : arrow d (arrow b y) = arrow l y :=
    DFunLike.congr_fun (congrArg (fun x : Y ⟶ Q => (arrow x).hom) bd) y
  have vv : arrow (complete p q s t c d) (arrow p (arrow b y)) = 0 :=
    (eq_apply (faces i j c d r).1 (arrow b y)).trans ((congrArg (arrow s) dd).trans (j.fv.zero _))
  let x := arrow (complete u w p q a b) z
  have eq : next q x = arrow a (next w z) :=
    DFunLike.congr_fun (congrArg (fun x : Z ⟶ A⟦(1 : ℤ)⟧ => (arrow x).hom)
      (faces h i a b e).2.symm) z
  have cc : arrow c (arrow a (next w z)) = arrow f (next w z) :=
    DFunLike.congr_fun (congrArg (fun x : X ⟶ Y => (arrow x).hom) ac) (next w z)
  change arrow (complete p q s t c d) (arrow p (arrow b y) +
    arrow (split q) (arrow a (next w z))) = 0
  erw [map_add,vv,zero_add,← eq]
  change arrow s (arrow d (arrow (split p)
      (arrow (split q) (next q x) - arrow (split q) (next q (arrow (split q) (next q x)))))) +
      arrow (split t) (arrow c (next q (arrow (split q) (next q x)))) = 0
  erw [split_spec q,sub_self,eq,cc,h.wf.zero]
  simp
  exact map_zero _
end Graded

end LFInfra.StratifiedSixFunctors
end
