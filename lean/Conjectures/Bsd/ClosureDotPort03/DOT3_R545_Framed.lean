import Conjectures.Bsd.ClosureRadcomCubeLaw.Compat
noncomputable section
namespace Dot3Private
open Conjectures.Bsd.SeedEcTower AG AG.Space CategoryTheory
structure FramedR545 {K : Type} [Field K] (X : Space K) [Space.Group (X := X)] where
  val : X (LR.self K)
  basis : Line X → K
  basis_add : ∀ L M, basis (L + M) = basis L * basis M
  basis_rigid {L : Line X} {s : X.Fn} : L.Rigid 0 s → basis L = s val
namespace FramedR545
variable {K : Type} [Field K] {X Y Z : Space K}
  [Space.Group (X := X)] [Space.Group (X := Y)] [Space.Group (X := Z)]
theorem basis_zero (p : FramedR545 X) : p.basis 0 = 1 := p.basis_rigid Line.Rigid.one
theorem basis_ne_zero (p : FramedR545 X) (L : Line X) : p.basis L ≠ 0 := by
  have h := p.basis_add L (-L)
  rw [add_neg_cancel,basis_zero] at h
  exact left_ne_zero_of_mul (h ▸ one_ne_zero)
theorem zero_comp_of_additive {f : X ⟶ Y} (hf : f.Additive) : (0 : pt K ⟶ X) ≫ f = 0 := by
  apply Hom.ext
  intro R z
  exact hf.map_zero
def map (p : FramedR545 X) {f : X ⟶ Y} (hf : f.Additive) : FramedR545 Y where
  val := f p.val
  basis L := p.basis (L.pull f)
  basis_add L M := by rw [Line.pull_add,p.basis_add]
  basis_rigid hs := p.basis_rigid (hs.comap f (zero_comp_of_additive hf))
theorem map_map (p : FramedR545 X) {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f.Additive) (hg : g.Additive) :
    (p.map hf).map hg = p.map (hf.comp hg) := rfl
theorem map_congr (p : FramedR545 X) {f f' : X ⟶ Y} {hf : f.Additive} {hf' : f'.Additive} (e : f = f') :
    p.map hf = p.map hf' := by cases e; rfl
def eval (p : FramedR545 X) (L : Line X) : X.Fn →ₗ[K] K where
  toFun s := s p.val / p.basis L
  map_add' _ _ := add_div _ _ _
  map_smul' _ _ := mul_div_assoc _ _ _
theorem eval_apply (p : FramedR545 X) (L : Line X) (s : X.Fn) : p.eval L s = s p.val / p.basis L := rfl
theorem eval_mul (p : FramedR545 X) (L M : Line X) (s t : X.Fn) :
    p.eval (L + M) (s*t) = p.eval L s * p.eval M t := by
  rw [eval_apply,eval_apply,eval_apply,basis_add,div_mul_div_comm]
  rfl
theorem eval_rigid (p : FramedR545 X) {L : Line X} {s : X.Fn} (hs : L.Rigid 0 s) : p.eval L s = 1 := by
  rw [eval_apply,← p.basis_rigid hs,div_self (p.basis_ne_zero L)]
theorem eval_map (p : FramedR545 X) {f : X ⟶ Y} (hf : f.Additive) (L : Line Y) (s : Y.Fn) :
    (p.map hf).eval L s = p.eval (L.pull f) (f.comap s) := rfl
end FramedR545
end Dot3Private
