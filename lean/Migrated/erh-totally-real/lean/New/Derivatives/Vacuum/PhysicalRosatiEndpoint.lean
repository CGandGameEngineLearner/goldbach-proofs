import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.MarkedEndpointSections

/-! # Rosati comparisons for the physical endpoint on an integral basis -/

noncomputable section

namespace New.Pic

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Over
open scoped MonoidalCategory

variable {S : Scheme.{0}} {A B : Over S} [AddObj A] {c : Pic A.left}

/-- The cube identity gives integral additivity in the first variable of the
polarization pairing, including its rigidification at the identity. -/
theorem CubeLaw.pairing_add_left (hc : c.CubeLaw) (x y z : B ⟶ A) :
    c.pairing (x + y) z = c.pairing x z + c.pairing y z := by
  unfold pairing
  linear_combination (norm := module) hc x y z

/-- It suffices to test Rosati on an integral basis and on the two universal
points of the square. Pullback handles arbitrary test schemes. -/
theorem CubeLaw.rosati_of_basis_on_square {O ι : Type} [CommRing O] [StarRing O]
    [ModuleObj O A] (hc : c.CubeLaw) (b : Module.Basis ι ℤ O)
    (h : ∀ i, c.pairing (b i • fst A A) (snd A A) = c.pairing (fst A A) (star (b i) • snd A A))
    (a : O) (x y : B ⟶ A) : c.pairing (a • x) y = c.pairing x (star a • y) := by
  have comm (u v : B ⟶ A) : c.pairing u v = c.pairing v u := by
    simp [pairing, add_comm, sub_sub]
  let l : O →+ Pic B.left := {
    toFun r := c.pairing (r • x) y
    map_zero' := by simp [pairing]
    map_add' r t := by rw [add_smul, hc.pairing_add_left] }
  let r : O →+ Pic B.left := {
    toFun t := c.pairing x (star t • y)
    map_zero' := by simp [pairing]
    map_add' u v := by rw [star_add, add_smul, comm x, hc.pairing_add_left, comm _ x, comm _ x] }
  have e : l.toIntLinearMap = r.toIntLinearMap := by
    apply b.ext
    intro i
    change c.pairing (b i • x) y = c.pairing x (star (b i) • y)
    have nat (u v : A ⊗ A ⟶ A) : (c.pairing u v).pull (lift x y).left =
        c.pairing (lift x y ≫ u) (lift x y ≫ v) := by
      simp only [Pic.pairing, Pic.atPoint, map_add, map_sub, ← Pic.pull_comp, ← Over.comp_left,
        comp_add, comp_zero]
    have hxy := congrArg (Pic.pull (lift x y).left) (h i)
    simpa only [nat, ModuleObj.comp_smul, lift_fst, lift_snd] using hxy
  exact DFunLike.congr_fun e a

end New.Pic

namespace New.Parameters

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry NumberField
  MvPowerSeries Space Variety MarkedFrame
open scoped MonoidalCategory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
    {s p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- The local group, line and marked complex points of the global CM stage. -/
structure _root_.ERH.ThetaModel.PointedCMBase (P : Parameters k) (s p : ℕ) [Fact p.Prime] [PadicPlace p] where
  scheme : Over (Spec (CommRingCat.of (embValRing (p := p))))
  [abelian : IsAbelianScheme scheme]
  [action : ModuleObj (𝓞 (P.E s)) scheme]
  uniformisation : Uniformisation scheme (P.Φ s × Unit → ℂ)
  lineIndex : Type
  line : LineBundle scheme.left lineIndex
  lattice_eq : uniformisation.lattice = realLattice (P.E s) Unit
  cube : line.picClass.CubeLaw
  symmetric : line.picClass.pull (-𝟙 scheme).left = line.picClass
  equivariant : ∀ i z, let b := RingOfIntegers.basis (P.E s) i
    uniformisation.expMap (cmActionFock (P.E s) Unit b z) = b • uniformisation.expMap z

attribute [local instance] ERH.ThetaModel.PointedCMBase.abelian ERH.ThetaModel.PointedCMBase.action

/-- A tame projective theta presentation and integral marked Lie vectors on
the same base change of the physical group. -/
structure _root_.ERH.ThetaModel.PointedCMCharts (M : ERH.ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (B : ERH.ThetaModel.PointedCMBase P s p) where
  level : ℕ
  tame : p.Coprime level
  index : Type
  [finiteIndex : Finite index]
  system : LineBundle B.scheme.left index
  coords : (P.Φ s × Unit → ℂ) → index → ℂ
  character : (P.Φ s × Unit → ℂ) → ℂ
  theta : HasThetaCoords B.uniformisation.lattice (atGeneric B.uniformisation.expMap) system
    (pullForm (level • ContinuousLinearMap.id ℂ _) (fockForm _)) character coords
  projective : system.IsProjEmbedding B.scheme.hom
  class_eq : system.picClass = (B.line.pull (level • 𝟙 B.scheme).left).picClass
  semichar : ∀ γ ∈ idealLattice (P.E s) Unit,
    character (realImage γ) = (stdLattice.semichar (finiteImage (level • γ)))⁻¹
  tangent : ∀ i : P.Φ s × Unit, IsIntegralLieVector B.uniformisation (Pi.single i (M.s_upper i.1))

/-- Pointed charts of a CM model at one reading. -/
structure _root_.ERH.ThetaModel.PointedCMPresentation (M : ERH.ThetaModel P s) (p : ℕ) [Fact p.Prime] [PadicPlace p] where
  base : ERH.ThetaModel.PointedCMBase P s p
  charts : M.PointedCMCharts p base

/-- Equivariance on the order basis extends to every CM integer. The Rosati
identity on the marked line then supplies the chart-free presentation. -/
theorem _root_.ERH.ThetaModel.PointedCMPresentation.integralLiePresentation
    {M : ERH.ThetaModel P s} (C : M.PointedCMPresentation p) {d : ℕ}
    (dim : SmoothOfRelativeDimension d C.base.scheme.hom)
    (rosati : ∀ {B : Over (Spec (CommRingCat.of (embValRing (p := p))))}
      (a : 𝓞 (P.E s)) (x y : B ⟶ C.base.scheme),
      C.base.line.picClass.pairing (a • x) y = C.base.line.picClass.pairing x (star a • y)) :
    M.HasIntegralLiePresentation p := by
  let _ := C.base.abelian
  let _ := C.base.action
  let _ := C.charts.finiteIndex
  have he (a : 𝓞 (P.E s)) (z) : C.base.uniformisation.expMap (cmActionFock (P.E s) Unit a z) =
      a • C.base.uniformisation.expMap z := by
    let l : 𝓞 (P.E s) →+ (𝟙_ _ ⟶ C.base.scheme) := {
      toFun b := C.base.uniformisation.expMap (cmActionFock (P.E s) Unit b z)
      map_zero' := by simp
      map_add' b c := by simp }
    let r : 𝓞 (P.E s) →+ (𝟙_ _ ⟶ C.base.scheme) := {
      toFun b := b • C.base.uniformisation.expMap z
      map_zero' := zero_smul _ _
      map_add' b c := add_smul _ _ _ }
    have h : l.toIntLinearMap = r.toIntLinearMap :=
      (RingOfIntegers.basis (P.E s)).ext (fun i ↦ C.base.equivariant i z)
    exact DFunLike.congr_fun h a
  exact ⟨C.base.scheme, C.base.abelian, C.base.action, d, dim, C.base.uniformisation,
    C.base.lineIndex, C.charts.index, C.base.line, C.charts.finiteIndex,
    C.charts.level, C.charts.system, C.charts.coords, C.charts.character, C.charts.theta,
    C.base.lattice_eq, C.charts.tame, C.charts.projective, C.charts.class_eq,
    .of_cubeLaw_of_isSymmetric C.base.cube (Pic.isSymmetric_of_pull_neg C.base.symmetric),
    C.charts.semichar, he, rosati, C.charts.tangent⟩

end New.Parameters
