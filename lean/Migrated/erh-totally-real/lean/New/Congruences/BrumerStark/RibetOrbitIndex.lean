import Mathlib.RingTheory.TensorProduct.Free
import Lib.General.NumberTheory.CoefficientRings
import New.Congruences.BrumerStark.CyclicOrbitConductor
import New.Congruences.BrumerStark.RibetComponentPresentation
import New.Congruences.FirstOrder.RitterWeissLowerKernel

/-! # The reverse Ribet index on the projected Ritter–Weiss cone

After projecting the integral comparison square to a finite character order,
the cardinality in the smoothed class formula is that of its base-changed cone.
Identify its length with that of the determinant quotient using the actual
kernel differential. The nonvanishing character values are taken in their own
orbit rings.
-/

noncomputable section

namespace ERH.DKRibet

open New New.BrumerStark New.OddPart.RitterWeiss LinearMap Matrix Module
open scoped TensorProduct

variable {S L₀ L₁ G₀ G₁ : Type} [CommRing S]
  [AddCommGroup L₀] [Module S L₀] [AddCommGroup L₁] [Module S L₁]
  [AddCommGroup G₀] [Module S G₀] [AddCommGroup G₁] [Module S G₁]
  (P : TateSquare S L₀ L₁ G₀ G₁) (hv : Function.Surjective P.v)

/-- Cokernel coordinates for the projected cone. Surjectivity is required before
base change, and the two bases need only exist after projection. -/
def kernelMatrixCokernelEquiv {R : Type} [CommRing R] [Algebra S R]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Basis ι R (R ⊗[S] ker P.v)) (W : Basis ι R (R ⊗[S] ker P.b)) :
    ((ι → R) ⧸ range (toMatrix V W ((kernelDifferential P).baseChange R)).toLin') ≃ₗ[R]
      R ⊗[S] Nabla P := by
  let d := kernelDifferential P
  let q := (kernelCokernelEquiv P hv).toLinearMap ∘ₗ (range d).mkQ
  have hq : Function.Surjective q := (kernelCokernelEquiv P hv).surjective.comp (range d).mkQ_surjective
  have he : Function.Exact d q := LinearEquiv.postcomp_exact_iff_exact.2 d.exact_map_mkQ_range
  have heR : Function.Exact (d.baseChange R) (q.baseChange R) := lTensor_exact R he hq
  let M := toMatrix V W (d.baseChange R)
  let q' := q.baseChange R ∘ₗ W.equivFun.symm.toLinearMap
  have hex : Function.Exact M.toLin' q' := by
    apply Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := V.equivFun) (e₂ := W.equivFun)
      (e₃ := LinearEquiv.refl R _) _ _ heR
    · exact LinearMap.ext fun x ↦ (d.baseChange R).toMatrix_mulVec_repr V W x
    · exact LinearMap.ext fun x ↦ congrArg (q.baseChange R) (W.equivFun.symm_apply_apply x)
  exact hex.linearEquivOfSurjective ((LinearMap.lTensor_surjective R hq).comp W.equivFun.symm.surjective)

/-- Extend a basis chosen after the first scalar change to a basis after the
composite scalar change. -/
def projectedBasis {B R X ι : Type} [CommRing B] [CommRing R] [Algebra S B] [Algebra S R]
    [Algebra B R] [IsScalarTower S B R] [AddCommGroup X] [Module S X]
    (b : Basis ι B (B ⊗[S] X)) : Basis ι R (R ⊗[S] X) :=
  (Algebra.TensorProduct.basis R b).map (TensorProduct.AlgebraTensorModule.cancelBaseChange S B R R X)

/-- The matrix can be chosen after the integral minus projection even if no
free basis exists over the original integral group ring. -/
theorem kernelMatrix_projected {B : Type} (R : Type) [CommRing B] [CommRing R]
    [Algebra S B] [Algebra S R] [Algebra B R] [IsScalarTower S B R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Basis ι B (B ⊗[S] ker P.v)) (W : Basis ι B (B ⊗[S] ker P.b)) :
    (toMatrix (projectedBasis V) (projectedBasis W) ((kernelDifferential P).baseChange R)) =
      (algebraMap B R).mapMatrix (toMatrix V W ((kernelDifferential P).baseChange B)) := by
  have coords : toMatrix (projectedBasis V) (projectedBasis W) ((kernelDifferential P).baseChange R) =
      toMatrix (Algebra.TensorProduct.basis R V) (Algebra.TensorProduct.basis R W)
        (((kernelDifferential P).baseChange B).baseChange R) := by
    rw [baseChange_baseChange]
    rfl
  exact coords.trans (toMatrix_baseChange R _ V W)

/-- The determinant follows the same coefficient map as every matrix entry. -/
theorem kernelDet_projected {B : Type} (R : Type) [CommRing B] [CommRing R]
    [Algebra S B] [Algebra S R] [Algebra B R] [IsScalarTower S B R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Basis ι B (B ⊗[S] ker P.v)) (W : Basis ι B (B ⊗[S] ker P.b)) :
    (toMatrix (projectedBasis V) (projectedBasis W) ((kernelDifferential P).baseChange R)).det =
      algebraMap B R (toMatrix V W ((kernelDifferential P).baseChange B)).det := by
  rw [kernelMatrix_projected, RingHom.map_det]

include hv in
/-- A character seeing a quotient of the arithmetic cone forces a zero of
the kernel determinant in every choice of specialized bases. -/
theorem kernelDet_zero_of_visible_cone (K : Type) [Field K] [Algebra S K]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Basis ι K (K ⊗[S] ker P.v)) (W : Basis ι K (K ⊗[S] ker P.b))
    (visible : Nontrivial (K ⊗[S] Nabla P)) :
    (toMatrix V W ((kernelDifferential P).baseChange K)).det = 0 := by
  let A := toMatrix V W ((kernelDifferential P).baseChange K)
  by_contra hn
  have onto : Function.Surjective A.toLin' :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hn))
  let e := kernelMatrixCokernelEquiv P hv V W
  obtain ⟨z, hz⟩ := exists_ne (0 : K ⊗[S] Nabla P)
  obtain ⟨y, rfl⟩ := e.surjective z
  obtain ⟨x, rfl⟩ := (range A.toLin').mkQ_surjective y
  have hx : (range A.toLin').mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (onto x)
  exact hz (by rw [hx, map_zero])

/-- After projection the class term can acquire a kernel. The order of
the projected cone still divides the product of the projected class and
place orders, by right exactness. This includes empty character rosters. -/
theorem projectedConeCard_dvd {R X N Y : Type} [CommRing R] [Algebra S R]
    [AddCommGroup X] [Module S X] [AddCommGroup N] [Module S N] [AddCommGroup Y] [Module S Y]
    (a : X →ₗ[S] N) (q : N →ₗ[S] Y) (exactness : Function.Exact a q) (onto : Function.Surjective q) :
    Nat.card (R ⊗[S] N) ∣ Nat.card (R ⊗[S] X) * Nat.card (R ⊗[S] Y) := by
  let i := a.lTensor R
  have e := (lTensor_exact R exactness onto).linearEquivOfSurjective (lTensor_surjective R onto)
  have hc : Nat.card (R ⊗[S] N) = Nat.card (R ⊗[S] Y) * Nat.card (range i) := by
    rw [(range i).card_eq_card_quotient_mul_card, Nat.card_congr e.toEquiv, Nat.mul_comm]
  have hi : Nat.card (range i) ∣ Nat.card (R ⊗[S] X) := by
    refine ⟨Nat.card (ker i), ?_⟩
    rw [(ker i).card_eq_card_quotient_mul_card, Nat.card_congr i.quotKerEquivRange.toEquiv, Nat.mul_comm]
  rw [hc, Nat.mul_comm (Nat.card (R ⊗[S] X))]
  exact Nat.mul_dvd_mul_left _ hi

variable {B G J : Type} [CommRing B] [DVR B] [Finite (IsLocalRing.ResidueField B)]
  [CommGroup G] [Fintype J] {O : J → Type} [∀ i, CommRing (O i)] [∀ i, IsDomain (O i)]
  [∀ i, Algebra B (O i)] [∀ i, Module.Finite B (O i)] [∀ i, Module.IsTorsionFree B (O i)]
  [∀ i, Ring.HasFiniteQuotients (O i)] (χ : ∀ i, G →* (O i)ˣ)

local notation "R" => (orbitCharGroupRing B G O χ)

include hv in
/-- Convert the H5 count of the projected arithmetic cone into the comparison
used by the integral determinant caller. No character is required to reflect
units and no identification of individual determinant valuations is used. -/
theorem RibetIndexComparison.of_orbit_cone [Algebra S R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Basis ι R (R ⊗[S] ker P.v)) (W : Basis ι R (R ⊗[S] ker P.b)) (θ : R)
    (nonzero : ∀ i, θ.val i ≠ 0) (index : (orbitCharGroupRing B G O χ).toSubring.toAddSubgroup.index ≠ 0)
    (count : Nat.card (R ⊗[S] Nabla P) ∣ ∏ i, Nat.card (O i ⧸ Ideal.span {θ.val i})) :
    RibetIndexComparison (toMatrix V W ((kernelDifferential P).baseChange R)).det θ := by
  let := orbitCharGroupRing_moduleFinite B G O χ
  let := orbitCharGroupRing_moduleFree B G O χ
  have hcard := card_orbitCharGroupRing_quotient_span B G O χ θ nonzero index
  have (i : J) : Finite (O i ⧸ Ideal.span {θ.val i}) :=
    Ring.HasFiniteQuotients.finiteQuotient (by simp [nonzero i])
  have pos : 0 < ∏ i, Nat.card (O i ⧸ Ideal.span {θ.val i}) := Finset.prod_pos fun _ _ ↦ Nat.card_pos
  have : Finite (R ⧸ Ideal.span {θ}) := Nat.finite_of_card_ne_zero (hcard.trans_ne pos.ne')
  have : Finite (R ⊗[S] Nabla P) := Nat.finite_of_card_ne_zero (fun hz ↦
    pos.ne' (zero_dvd_iff.mp (hz ▸ count)))
  have e := (kernelMatrixCokernelEquiv P hv V W).restrictScalars B
  apply RibetIndexComparison.upperLength (O := B) Module.length_ne_top
  rw [← length_quotient_range_toLin'_eq_length_quotient_span_det, e.length_eq]
  exact length_le_of_card_le ((Nat.le_of_dvd pos count).trans_eq hcard.symm)

end ERH.DKRibet
