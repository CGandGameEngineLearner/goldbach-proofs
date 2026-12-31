import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.TwoStrata
import Conjectures.Langlands.GeometricSatakeAndSixFunctors.StratifiedSixFunctors.DiskDiagram
import Mathlib.Tactic.NormNum


noncomputable section
namespace LFInfra.StratifiedSixFunctors
open scoped LFInfra.StratifiedSixFunctors
open CategoryTheory CategoryTheory.Limits

open PerverseIC.Disk ZeroObject

open scoped LFInfra.StratifiedSixFunctors.PerverseIC.Disk
namespace DiskImage
variable {k : Type} [Field k] {M : ModuleCat k}

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def minEnd (f : M ⟶ M) : minimal M ⟶ minimal M := ⟨f, 0, by simp, by simp⟩
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def lowerEnd (f : M ⟶ M) : shriek M ⟶ shriek M := ⟨f, f, by simp, by simp⟩
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def upperEnd (f : M ⟶ M) : direct M ⟶ direct M := ⟨f, f, by simp, by simp⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def act (f : M ⟶ M) : image (comparison M) ⟶ image (comparison M) :=
  (imageIso M).hom ≫ minEnd f ≫ (imageIso M).inv

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem left (f : M ⟶ M) :
    lowerEnd f ≫ factorThruImage (comparison M) =
      factorThruImage (comparison M) ≫ act f := by
  have h : factorThruImage (comparison M) ≫ (imageIso M).hom = quotientMap M :=
    IsImage.e_isoExt_hom (Image.isImage _) (isImage M)
  rw [← cancel_mono (imageIso M).hom, Category.assoc, h, act]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, h]
  apply Map.ext
  · exact (Category.comp_id f).trans (Category.id_comp f).symm
  · exact (isZero_zero _).eq_of_tgt _ _

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem right (f : M ⟶ M) :
    act f ≫ image.ι (comparison M) = image.ι (comparison M) ≫ upperEnd f := by
  have h : (imageIso M).hom ≫ embedding M = image.ι (comparison M) :=
    IsImage.isoExt_hom_m (Image.isImage _) (isImage M)
  have e : minEnd f ≫ embedding M = embedding M ≫ upperEnd f := by
    apply Map.ext
    · exact (Category.comp_id f).trans (Category.id_comp f).symm
    · exact (isZero_zero _).eq_of_src _ _
  rw [← h, act]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, e]

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem unique (f : M ⟶ M) (g : image (comparison M) ⟶ image (comparison M))
    (h : g ≫ image.ι (comparison M) = image.ι (comparison M) ≫ upperEnd f) :
    g = act f := (cancel_mono _).mp (h.trans (right f).symm)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev stalk (M : ModuleCat k) := (nearby k).obj (image (comparison M))
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def identify (M : ModuleCat k) : stalk M ≅ M := (nearby k).mapIso (imageIso M)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem commutes (f : M ⟶ M) :
    (nearby k).map (act f) ≫ (identify M).hom = (identify M).hom ≫ f := by
  change (nearby k).map _ ≫ (nearby k).map _ = (nearby k).map _ ≫ (nearby k).map (minEnd f)
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, act]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

variable {C : Coeff}
open TwoStrata

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev plane (C : Coeff) := ModuleCat.of (CoeffField C) (CoeffField C × CoeffField C)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
local instance finite (C : Coeff) : Module.Finite (CoeffField C) (stalk (plane C)) := by
  let e := identify (plane C)
  apply Module.Finite.of_injective e.hom.hom
  exact (ModuleCat.mono_iff_injective e.hom).mp inferInstance

section RankTwo

variable (a b c : CoeffField C)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev F := ModuleCat.ofHom (upper a b c)
set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
abbrev imageRep : Rep C := rep ((nearby (CoeffField C)).map (act (F a b c))).hom

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
def equivalent : imageRep a b c ≅ rep (upper a b c) := by
  let e := identify (plane C)
  let f := (nearby (CoeffField C)).map (act (F a b c))
  have h : f ≫ e.hom = e.hom ≫ F a b c := commutes (F a b c)
  have g : F a b c ≫ e.inv = e.inv ≫ f := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  refine ⟨arrow e.hom.hom (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) x),
    arrow e.inv.hom (fun x => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom g) x), ?_, ?_⟩
  · exact Action.Hom.ext (FGModuleCat.hom_ext (congrArg ModuleCat.Hom.hom e.hom_inv_id))
  · exact Action.Hom.ext (FGModuleCat.hom_ext (congrArg ModuleCat.Hom.hom e.inv_hom_id))

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem comparisonLaw (m : ℤ) :
    points.Lefschetz (cut m (imageRep a b c)).matrices (TwoStrata.stalk m a b) ∧
    ∀ r, (cut m (imageRep a b c)).matrices.trace r =
      (-1 : ℂ)^m * (C.ι (a^r) + C.ι (b^r)) := by
  let δ := (equivalent a b c).symm
  let u := cut m (rep (upper a b c))
  exact ⟨(stratified m a b c).transfer δ _,
    fun r => (independent _ (u.transport δ) r).trans
      ((u.invariant δ r).symm.trans (double m a b c r))⟩

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem strict (C : Coeff) :
    ¬ Nonempty (shriek (plane C) ≅ image (comparison (plane C))) ∧
    ¬ Nonempty (direct (plane C) ≅ image (comparison (plane C))) := by
  have nz : ¬ IsZero (plane C) := by
    intro h
    have e := SixFunctors.Periodic.applyEq ((IsZero.iff_id_eq_zero _).mp h)
      ((1, 0) : CoeffField C × CoeffField C)
    exact one_ne_zero (α := CoeffField C) (congrArg Prod.fst e)
  exact ⟨(negativeShriek _ nz).2.2.2, negativeDirect _ nz⟩
end RankTwo

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The image itself, in degree −1 with a nontrivial Jordan block. -/
theorem iterateThree (C : Coeff) :
    (cut (-1) (imageRep (2 : CoeffField C) 2 1)).matrices.trace 3 = -16 := by
  rw [(comparisonLaw (2 : CoeffField C) 2 1 (-1)).2]
  rw [map_pow, map_ofNat]
  norm_num

end DiskImage

end LFInfra.StratifiedSixFunctors
