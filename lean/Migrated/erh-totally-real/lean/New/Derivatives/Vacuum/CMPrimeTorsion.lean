import Lib.GroupScheme.Raynaud.TameChartAction
import Lib.GroupScheme.Raynaud.CMKernelComponents
import Lib.GroupScheme.Raynaud.FormalPointSpecialization
import Lib.PadicHodge.PeriodRings.AxTheorem
import Lib.CM.Colmez.BaseChangeChart
import Lib.Weil.Construction.MarkedLieSignature
import Lib.GroupScheme.Raynaud.TameRootValuation
import Lib.GroupScheme.Raynaud.RationalPeriods
import Lib.Shimura.Uniformisation.LieExponential
import Lib.Shimura.AbelianScheme.CMScalarIsogeny
import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-! # Prime kernels on the marked cubical theta model

The action of the CM order on the rational period space determines the
degree of each prime kernel. Its Raynaud equations and cotangent module
are constructed on the integral model. The marked half-ideal comparison
also gives an explicit description of the torsion points when available.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space Matrix
open scoped Classical nonZeroDivisors

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k K : Type} [Field k] [NumberField k] [IsTotallyReal k] [Field K]
  {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {P : Parameters k} {s : ℕ} [ModuleObj (𝓞 (P.E s)) M.group]

/-- On the actual half-ideal theta uniformisation the geometric I-torsion is
O/I as a module over the order. No principality, separability assumption on
the special fibre, or integral choice of torsion points is needed. -/
def cmExpMap_idealTorsionEquiv (hu : HasCMUniformisation σ M P s)
    (act : ∀ (a : 𝓞 (P.E s)) (x : P.E s),
      cmExpMap hu (realImage fun _ : Unit ↦ a • x) = a • cmExpMap hu (realImage fun _ : Unit ↦ x))
    (I : Ideal (𝓞 (P.E s))) (hI : I ≠ ⊥) :
    Submodule.torsionBySet (𝓞 (P.E s)) (Over.mk (complexBase σ) ⟶ M.group) I ≃ₗ[𝓞 (P.E s)] 𝓞 (P.E s) ⧸ I := by
  let diag : P.E s →+ (Unit → P.E s) := AddMonoidHom.pi fun _ ↦ AddMonoidHom.id _
  let v := realImageHom.comp diag
  let p : P.E s →ₗ[𝓞 (P.E s)] (Over.mk (complexBase σ) ⟶ M.group) :=
    { (cmExpMap hu).comp v with map_smul' := act }
  let L := ((P.halfIdealDenom s : FractionalIdeal (𝓞 (P.E s))⁰ (P.E s)))⁻¹
  have ker : p.ker = L.coeToSubmodule := by
    ext x
    change cmExpMap hu (realImage (diag x)) = 0 ↔ x ∈ L
    rw [cmExpMap_eq_zero_iff, mem_realLattice]
    constructor
    · rintro ⟨l, hl, he⟩
      have eq : l = diag x := injective_realImageHom he
      exact (mem_idealLattice_unit_iff_mem_halfIdeal _).mp (eq ▸ hl)
    · intro hx
      exact ⟨diag x, (mem_idealLattice_unit_iff_mem_halfIdeal _).mpr hx, rfl⟩
  apply New.Raynaud.periodTorsionEquiv I hI L (inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr
    (P.halfIdealDenom_ne_bot (s := s)))) p ker
  intro y hy
  obtain ⟨z, rfl⟩ := surjective_cmExpMap hu y
  let n := I.absNorm
  have hn : n ≠ 0 := by simpa [n] using hI
  have hz : cmExpMap hu (n • z) = 0 := by
    rw [map_nsmul]
    simpa only [Nat.cast_smul_eq_nsmul] using
      (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨(n : 𝓞 (P.E s)), I.absNorm_mem⟩
  obtain ⟨l, -, hl⟩ := mem_realLattice.mp ((cmExpMap_eq_zero_iff hu _).mp hz)
  refine ⟨l () / n, congrArg (cmExpMap hu) ?_⟩
  apply nsmul_right_injective (M := (InfinitePlace (P.E s) × Unit → ℂ)) hn
  change n • v (l () / n) = n • z
  rw [← v.map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  exact hl

attribute [local instance] Ideal.Quotient.field ValuationRing.isLocalRing

section LocalBase

variable {R : Type} [CommRing R] [IsDomain R] [ValuationRing R] [CharZero R] [Algebra R ℂ]
  (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (𝓞 K)))
  (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ)

/-- Geometric points after local base change identify O-linearly with the
points of the original model for the specified embedding. -/
def localComplexPointsOver :
    (specOver R ℂ ⟶ (Over.pullback b).obj M.group)
      ≃ₗ[𝓞 (P.E s)] (Over.mk (complexBase σ) ⟶ M.group) := by
  let T := specOver R ℂ
  let i : (Over.map b).obj T ≅ Over.mk (complexBase σ) :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ complexBase σ = specMap (algebraMap R ℂ) ≫ b
      rw [Category.id_comp, hb])
  let base := New.Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 (P.E s)) b
  refine (base.pointEquiv (T := T)).trans
    { toFun := (i.inv ≫ ·), invFun := (i.hom ≫ ·)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }

omit [CharZero R] [Algebra R ℂ] in
/-- Nonzero order scalars on the local base change of the integral group. -/
theorem isIsogeny_baseScalar (a : 𝓞 (P.E s)) (ha : a ≠ 0) :
    IsIsogeny (a • 𝟙 ((Over.pullback b).obj M.group)) := New.Variety.isIsogeny_orderScalar a ha

omit [IsDomain R] [ValuationRing R] [CharZero R] in
include hb in
private theorem torsion_card_over {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) V)
    (rank : Module.finrank ℤ u.lattice = Module.finrank ℚ (P.E s))
    (w : FinPlace (P.E s)) :
    Nat.card (Submodule.torsionBySet (𝓞 (P.E s))
      (specOver R ℂ ⟶ (Over.pullback b).obj M.group) w.asIdeal) =
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) := by
  let c := complexBase σ
  let base := New.Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 (P.E s)) c
  let i := complexBaseIso σ
  let overBase : ComplexPoint ((Over.pullback c).obj M.group) ≃ₗ[𝓞 (P.E s)]
      (Over.mk c ⟶ M.group) := base.pointEquiv.trans
    { toFun := (i.hom ≫ ·), invFun := (i.inv ≫ ·)
      left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp
      map_add' := fun _ _ ↦ comp_add .., map_smul' := fun _ _ ↦ ModuleObj.comp_smul .. }
  let e := (localComplexPointsOver (M := M) (P := P) (s := s) _ hb).trans overBase.symm
  let same : Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal ≃
      Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal := e.toEquiv.subtypeEquiv fun x ↦ by
    change x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal ↔
      e x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal
    simp only [Submodule.mem_torsionBySet_iff, ← map_smul, map_eq_zero_iff e e.injective]
  obtain ⟨tor⟩ := u.nonempty_idealTorsionEquiv rank w.asIdeal w.ne_bot
  exact (Nat.card_congr (same.trans tor.toEquiv)).trans Nat.card_eq_fintype_card

include hb in
/-- The order on the integral group acts on the rational periods of any
complex uniformisation. Their rank determines the order-prime degree. -/
theorem exists_primeKernel_componentsOver {V : Type} [FinComplexSpace V]
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) V)
    (rank : Module.finrank ℤ u.lattice = Module.finrank ℚ (P.E s))
    (w : FinPlace (P.E s))
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R) :
    let A := (Over.pullback b).obj M.group
    let F := 𝓞 (P.E s) ⧸ w.asIdeal
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj F (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ IsAdditive j ∧
      New.Raynaud.RepresentsIdealKernel w.asIdeal j ∧ Module.finrank R B = Fintype.card F ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : 𝓞 (P.E s)) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk w.asIdeal a • x) ≫ j = a • (x ≫ j)) ∧
      (letI := New.Raynaud.affineBialgebra R B
       ∀ χ : MulChar F R,
         Nonempty (Module.Basis Unit R ((New.Raynaud.affineVectorSpaceAction (F := F) R B).component χ))) := by
  apply New.Raynaud.exists_primeKernel_components_of_card (K := ℂ) w ι (isIsogeny_baseScalar b)
  exact torsion_card_over b hb u rank w

end LocalBase

/-- A finite projective system on an abelian scheme gives a complex
uniformisation. Its period rank is twice the dimension of the fibre. -/
private theorem exists_projective_periods
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      ((Over.pullback (complexBase σ)).obj M.group).hom)
    {J : Type} [Finite J] (H : New.LineBundle M.X J) (emb : H.IsProjEmbedding M.group.hom) :
    ∃ u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (Fin (Fintype.card (InfinitePlace (P.E s))) → ℂ),
      Module.finrank ℤ u.lattice = Module.finrank ℚ (P.E s) := by
  let base := New.Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 (P.E s)) (complexBase σ)
  obtain ⟨u⟩ := (emb.of_isPullback base.isPullback).nonempty_uniformisation dim
  refine ⟨u, ?_⟩
  rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, finrank_eq_two_mul_card_infinitePlace]

/-- Reduction of the chosen CM embedding on its own prime residue field. -/
def cmPrimeResidue {E : Type} [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : E →+* ℂ) :
    𝓞 E ⧸ (placeOfEmb (ιₚ.comp τ)).asIdeal →+* IsLocalRing.ResidueField (embValRing (p := p)) := by
  let t := (τ.comp (algebraMap (𝓞 E) E)).codRestrict embValRing.toSubring
    (norm_ringOfIntegers_le (ιₚ.comp τ))
  apply Ideal.Quotient.lift _ ((IsLocalRing.residue embValRing).comp t)
  intro a ha
  rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact (mem_placeOfEmb _ a).mp ha

/-- The residue character on the entire CM order at one geometric reading. -/
def reducedCMEmbedding {E : Type} [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : E →+* ℂ) : 𝓞 E →+* IsLocalRing.ResidueField (embValRing (p := p)) :=
  (cmPrimeResidue p τ).comp (Ideal.Quotient.mk _)

private theorem residue_eq_iff_close {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (x y : embValRing (p := p)) : IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔
      ‖ιₚ (x : ℂ) - ιₚ (y : ℂ)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff,
    ← map_sub]
  rfl

/-- A single separating lift tests the two reduced embeddings on the entire
CM order, including the condition that they induce the same prime. -/
theorem close_iff_reducedCMEmbedding {E : Type} [Field E] [NumberField E]
    {p : ℕ} [Fact p.Prime] [PadicPlace p] (τ₀ τ : E →+* ℂ)
    (a : 𝓞 E) {r : ℕ+} (i : Fin r)
    (χ : MulChar (𝓞 E ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (embValRing (p := p)))
    (card : Fintype.card (𝓞 E ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) = p ^ (r : ℕ))
    (lift : ∀ y, IsLocalRing.residue _ (χ y) = cmPrimeResidue p τ₀ y)
    (sep : ∀ i j : Fin r, i ≠ j → IsUnit
      (χ (Ideal.Quotient.mk _ a) ^ p ^ i.val - χ (Ideal.Quotient.mk _ a) ^ p ^ j.val))
    (mem : a ^ Fintype.card (𝓞 E ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal)ˣ - 1 ∈
      (placeOfEmb (ιₚ.comp τ₀)).asIdeal)
    (away : ∀ v : FinPlace E, (p : 𝓞 E) ∈ v.asIdeal → v ≠ placeOfEmb (ιₚ.comp τ₀) → a ∈ v.asIdeal) :
    ‖ιₚ (τ a) - ιₚ ((χ (Ideal.Quotient.mk _ a) ^ p ^ i.val : embValRing) : ℂ)‖ < 1 ↔
      ∀ y : 𝓞 E, reducedCMEmbedding p τ y = reducedCMEmbedding p τ₀ y ^ p ^ i.val := by
  let w := placeOfEmb (ιₚ.comp τ₀)
  let F := 𝓞 E ⧸ w.asIdeal
  let q := Ideal.Quotient.mk w.asIdeal
  let ρ := cmPrimeResidue p τ₀
  let κ := IsLocalRing.ResidueField (embValRing (p := p))
  let x : embValRing (p := p) := ⟨τ a, norm_ringOfIntegers_le (ιₚ.comp τ) a⟩
  have test := residue_eq_iff_close x (χ (q a) ^ p ^ i.val)
  change (‖ιₚ (x : ℂ) - ιₚ _‖ < 1) ↔ _
  rw [← test, map_pow, lift]
  change reducedCMEmbedding p τ a = ρ (q a) ^ p ^ i.val ↔ _
  refine ⟨fun ha ↦ ?_, fun h ↦ h a⟩
  have above := natCast_mem_placeOfEmb (ιₚ.comp τ₀)
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    change (p : 𝓞 E ⧸ w.asIdeal) = 0
    rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem.mpr above])
  have qa : q a ≠ 0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    have h' : q a ^ Fintype.card Fˣ = 1 := by simpa [q, F, w, sub_eq_zero] using h
    intro zero
    simp [zero] at h'
  have samePlace : placeOfEmb (ιₚ.comp τ) = w := by
    by_contra ne
    have z := Ideal.Quotient.eq_zero_iff_mem.mpr (away _ (natCast_mem_placeOfEmb _) ne)
    have vanish : reducedCMEmbedding p τ a = 0 := by
      simp [reducedCMEmbedding, z]
    exact (pow_ne_zero _ ((map_ne_zero ρ).mpr qa)) (vanish ▸ ha.symm)
  have kernel : ∀ y ∈ w.asIdeal, reducedCMEmbedding p τ y = 0 := by
    intro y hy
    simp [reducedCMEmbedding, Ideal.Quotient.eq_zero_iff_mem.mpr (samePlace ▸ hy)]
  let f : F →+* κ := Ideal.Quotient.lift _ (reducedCMEmbedding p τ) kernel
  let g : F →+* κ := ρ.comp (iterateFrobenius F p i.val)
  have orbit : Function.Injective fun j : Fin r ↦ q a ^ p ^ j.val := by
    intro j k he
    by_contra ne
    have h₁ := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (sep j k ne)
    rw [map_sub, map_pow, map_pow, lift] at h₁
    apply h₁
    apply sub_eq_zero.mpr
    change ρ (q a) ^ p ^ j.val = ρ (q a) ^ p ^ k.val
    simpa only [map_pow] using congrArg ρ he
  have fg := New.Raynaud.residue_hom_ext_of_orbit card (q a) orbit f g (by
    change reducedCMEmbedding p τ a = ρ (q a ^ p ^ i.val)
    rwa [map_pow])
  intro y
  have h := DFunLike.congr_fun fg (q y)
  change reducedCMEmbedding p τ y = ρ (q y ^ p ^ i.val) at h
  change reducedCMEmbedding p τ y = ρ (q y) ^ p ^ i.val
  rwa [map_pow] at h

/-- The Raynaud equations, the cotangent and the ambient scalar action on
one specified closed immersion of the order-prime kernel. -/
def IsRaynaudPrimeKernel {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (A : Over (Spec (CommRingCat.of R))) [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    (w : FinPlace (P.E s)) (p : ℕ)
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R)
    (B : CommAlgCat R) (j : specOver R B ⟶ A) [AddObj (specOver R B)]
    [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)] : Prop :=
    let F := 𝓞 (P.E s) ⧸ w.asIdeal
    Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ IsAdditive j ∧
      New.Raynaud.RepresentsIdealKernel w.asIdeal j ∧ Module.finrank R B = Fintype.card F ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : 𝓞 (P.E s)) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk w.asIdeal a • x) ≫ j = a • (x ≫ j)) ∧
      (letI := New.Raynaud.affineBialgebra R B
       New.Raynaud.HasIntegralPresentation (New.Raynaud.affineVectorSpaceAction R B) p ι) ∧
      (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (U : A.left.Opens) (z : κ → Γ(A.left, U))
        (mat : 𝓞 (P.E s) → Matrix κ κ R), IsLieChart A (𝟙 _) U z mat →
        Nonempty ((New.Raynaud.sectionIdeal (New.Raynaud.affineCounit R B)).Cotangent ≃ₗ[R]
          ((κ → R) ⧸ New.Raynaud.chartIdealRelations w.asIdeal mat)))

/-- Fundamental eigenlines and the coordinate algebra on the very same
generators whose valuations are read on geometric points. -/
def IsFundamentalCoordinateSystem {F R : Type} [Field F] [Fintype F] [CommRing R]
    {B : CommAlgCat R} [AddObj (specOver R B)] [ModuleObj F (specOver R B)]
    (p : ℕ) {r : ℕ+} (χ : MulChar F R) (x : Fin r → B) (δ : Fin r → R) : Prop :=
  (letI := New.Raynaud.affineBialgebra R B
   ∀ i : Fin r, (New.Raynaud.affineVectorSpaceAction (F := F) R B).component (χ ^ p ^ i.val) = R ∙ x i) ∧
  ∃ φ : (MvPolynomial (Fin r) R ⧸ Ideal.span (Set.range fun i : Fin r ↦
      MvPolynomial.X i ^ p - MvPolynomial.C (δ i) * MvPolynomial.X (i + 1))) ≃ₐ[R] B,
    ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X i)) = x i

open Fin.NatCast in
private theorem IsRaynaudPrimeKernel.character_radii_with_presentation {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat) :
    ∃ (r : ℕ+) (x : Fin r → B) (δ : Fin r → R) (b : Fin r → ℚ)
      (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (u : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      IsFundamentalCoordinateSystem p χ x δ ∧
      (∀ t, IsLocalRing.residue R (χ t) = ι t) ∧
      (∀ i j : Fin r, i ≠ j → IsUnit (χ u ^ p ^ i.val - χ u ^ p ^ j.val)) ∧
      (∀ a : 𝓞 (P.E s), Ideal.Quotient.mk w.asIdeal a = u → ∀ i : Fin r,
        let S := New.Raynaud.chartCharacterRelations (New.Raynaud.chartIdealRelations w.asIdeal mat)
          (mat a) (χ u ^ p ^ i.val)
        Nonempty (((κ → R) ⧸ S) ≃ₗ[R] (R ⧸ Ideal.span {δ (i - 1)})) ∧
          New.Selmer.fittingIdeal S = Ideal.span {δ (i - 1)}) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧ (∀ i, δ i ∣ (p : R)) ∧
      New.Selmer.fittingIdeal (New.Raynaud.chartIdealRelations w.asIdeal mat) = Ideal.span {∏ i, δ i} ∧
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1)) ∧
      ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
        ∀ i : Fin r, f (x i) ≠ 0 ∧ -Real.logb p ‖f (x i)‖ =
          New.CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val := by
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  let := New.Raynaud.affineBialgebra R B
  let V := New.Raynaud.affineVectorSpaceAction (F := F) R B
  obtain ⟨_, _, closed, additive, represents, _, scalar, present, _⟩ := kernel
  let := Over.mono_of_mono_left j
  obtain ⟨r, χ, x, δ, card, lift, gen, rel, dvd, readings, rational, _, _, _, presentation, _, e, coords⟩ := present
  obtain ⟨b, hb, radii⟩ := rational
  obtain ⟨c, equivariant⟩ := represents.exists_cotangentChartEquiv chart
  obtain ⟨u, sep⟩ := New.Raynaud.exists_tame_separator card ι χ lift
  have det := New.Raynaud.chart_fitting_eq_product (c.symm.trans e)
  have prod : (∏ i, δ (i - 1)) = ∏ i, δ i := by
    simpa only [Equiv.subRight_apply] using (Equiv.subRight (1 : Fin r)).prod_comp δ
  rw [prod] at det
  refine ⟨r, x, δ, b, χ, u, card, ⟨gen,presentation⟩, lift, sep, ?_, rel, dvd, det, hb, fun f hf i ↦
    ⟨(readings ℂ_[p] f hf i).1, radii f hf i⟩⟩
  let ε := New.Raynaud.affineCounit R B
  let t := New.Raynaud.affineScalar R B (u : F)
  have ht : ε.comp t = ε := by
    apply specOver.map_bijective.injective
    simp [ε, t, ← specOver.map_comp]
  have hq : IsUnit ((Fintype.card F : R) - 1) := by
    rw [← _root_.Raynaud.card_units_cast]
    exact New.Raynaud.isUnit_card_units_of_embedding ι
  have mem (i : Fin r) : x i ∈ V.component (χ ^ p ^ i.val) := by
    rw [gen]
    exact Submodule.mem_span_singleton_self _
  have aug (i : Fin r) : x i ∈ New.Raynaud.sectionIdeal ε :=
    (V.mem_component_iff hq).mp (mem i) |>.1
  have eig (i : Fin r) : t (x i) = (χ u ^ p ^ i.val) • x i := by
    simpa [V, t, New.Raynaud.affineVectorSpaceAction_apply, MulChar.pow_apply_coe] using ((V.mem_component_iff hq).mp (mem i)).2 u
  let S := New.Raynaud.chartIdealRelations w.asIdeal mat
  let E := c.symm.trans e
  let f := E.toLinearMap.comp S.mkQ
  have ker : f.ker = S := by
    rw [LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr E.injective), Submodule.ker_mkQ]
  intro a ha i
  have compat : specOver.map t ≫ j = a • j := by
    rw [New.Raynaud.spec_affineScalar, ← ha]
    simpa using scalar _ a (𝟙 _)
  have action (k : κ) (l : Fin r) : f (mat a k) l = (χ u ^ p ^ l.val) • f (Pi.single k 1) l := by
    change e (c.symm (S.mkQ (mat a k))) l = _ • e (c.symm (S.mkQ (Pi.single k 1))) l
    rw [← equivariant a t ht compat k]
    exact New.Raynaud.sectionMap_coordinates ε x aug _ e coords t ht _ eig _ l
  obtain ⟨eqv⟩ := New.Raynaud.chartCharacterEquiv f (E.surjective.comp S.mkQ_surjective) ker action i (sep · i)
  refine ⟨⟨eqv⟩, ?_⟩
  simpa using New.Raynaud.chart_fitting_eq_product (d := fun _ : Unit ↦ δ (i - 1))
    (eqv.trans (LinearEquiv.funUnique Unit R _).symm)

open Fin.NatCast in
/-- The prime-torsion radii together with their individual character ideals in
the ambient Lie chart. Every lift of the same separating residue unit gives
the same row ideal. The scalar acts on the cotangent by the transpose. -/
theorem IsRaynaudPrimeKernel.exists_chart_character_radii {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat) :
    ∃ (r : ℕ+) (x : Fin r → B) (δ : Fin r → R) (b : Fin r → ℚ)
      (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (u : (𝓞 (P.E s) ⧸ w.asIdeal)ˣ),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      (∀ t, IsLocalRing.residue R (χ t) = ι t) ∧
      (∀ i j : Fin r, i ≠ j → IsUnit (χ u ^ p ^ i.val - χ u ^ p ^ j.val)) ∧
      (∀ a : 𝓞 (P.E s), Ideal.Quotient.mk w.asIdeal a = u → ∀ i : Fin r,
        let S := New.Raynaud.chartCharacterRelations (New.Raynaud.chartIdealRelations w.asIdeal mat)
          (mat a) (χ u ^ p ^ i.val)
        Nonempty (((κ → R) ⧸ S) ≃ₗ[R] (R ⧸ Ideal.span {δ (i - 1)})) ∧
          New.Selmer.fittingIdeal S = Ideal.span {δ (i - 1)}) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧ (∀ i, δ i ∣ (p : R)) ∧
      New.Selmer.fittingIdeal (New.Raynaud.chartIdealRelations w.asIdeal mat) = Ideal.span {∏ i, δ i} ∧
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1)) ∧
      ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
        ∀ i : Fin r, f (x i) ≠ 0 ∧ -Real.logb p ‖f (x i)‖ =
          New.CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val := by
  obtain ⟨r,x,δ,b,χ,u,card,_,rows⟩ := kernel.character_radii_with_presentation chart
  exact ⟨r,x,δ,b,χ,u,card,rows⟩

open Fin.NatCast in
private theorem IsRaynaudPrimeKernel.determinant_radii_with_presentation {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat) :
    ∃ (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (a : 𝓞 (P.E s))
      (x : Fin r → B) (δ : Fin r → R) (b : Fin r → ℚ),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      IsFundamentalCoordinateSystem p χ x δ ∧
      (∀ t, IsLocalRing.residue R (χ t) = ι t) ∧
      (∀ i j : Fin r, i ≠ j → IsUnit (χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val -
        χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ j.val)) ∧
      (a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1 ∈ w.asIdeal) ∧
      (a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1 ∉ w.asIdeal ^ 2) ∧
      (∀ v : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ v.asIdeal → v ≠ w → a ∈ v.asIdeal) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧ (∀ i, δ i ∣ (p : R)) ∧
      (∀ i : Fin r, let c := χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val
        let D := mat a - algebraMap R (Matrix κ κ R) c
        New.Raynaud.chartCharacterRelations (New.Raynaud.chartIdealRelations w.asIdeal mat) (mat a) c =
            Submodule.span R (Set.range D) ∧
          Associated D.det (δ (i - 1)) ∧
          ((∀ y : R, ‖algebraMap R ℂ_[p] y‖ ≤ 1) → -Real.logb p ‖algebraMap R ℂ_[p] D.det‖ = b i)) ∧
      ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
        ∀ i : Fin r, f (x i) ≠ 0 ∧
          -Real.logb p ‖f (x i)‖ = New.CarryWeight.radius p r (fun t ↦ b (t : Fin r)) i.val := by
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  obtain ⟨r,x,δ,b,χ,u,card,present,lift,sep,rows,rel,dvd,_,hb,radii⟩ := kernel.character_radii_with_presentation chart
  let n := Fintype.card Fˣ
  have hn : (n : F) ≠ 0 := by
    rw [show (n : F) = (Fintype.card F : F) - 1 from _root_.Raynaud.card_units_cast F F,
      FiniteField.cast_card_eq_zero, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hu : (u : F) ^ n = 1 := congrArg Units.val (pow_card_eq_one (x := u))
  obtain ⟨a,J,ha,fac,cop,mem,order,away⟩ := New.Raynaud.exists_tame_chart_lift w.asIdeal p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) above u n hn hu
  have char : (p : IsLocalRing.ResidueField R) = 0 := by
    rw [← map_natCast ι, ← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem.mpr above, map_zero]
  let ρ : 𝓞 (P.E s) →+* Matrix κ κ R := LinearMap.toMatrixAlgEquiv'.toRingHom.comp chart.tangentAction
  have same : (ρ : 𝓞 (P.E s) → Matrix κ κ R) = mat := funext fun y ↦
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' (mat y)
  refine ⟨r,χ,a,x,δ,b,card,present,lift,by rwa [ha],mem,order,?_,rel,dvd,?_,radii⟩
  · exact fun v hv hne ↦ away v.asIdeal inferInstance hv (fun eq ↦ hne (by ext; rw [eq]))
  intro i
  rw [ha]
  let c := χ u ^ p ^ i.val
  let D := mat a - algebraMap R (Matrix κ κ R) c
  have root : c ^ n = 1 := by
    change (χ u ^ p ^ i.val) ^ n = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, hu, map_one, one_pow]
  have span := New.Raynaud.character_relations_of_tame_lift w.asIdeal J a n p fac cop char ρ c root
  simp only [same] at span
  have associated : Associated D.det (δ (i - 1)) := by
    apply Ideal.span_singleton_eq_span_singleton.mp
    rw [← New.Selmer.fittingIdeal_span_range, ← span]
    exact (rows a ha i).2
  refine ⟨span, associated, fun bounded ↦ ?_⟩
  have le {v t : R} (h : v ∣ t) : ‖algebraMap R ℂ_[p] t‖ ≤ ‖algebraMap R ℂ_[p] v‖ := by
    obtain ⟨y,rfl⟩ := h
    rw [map_mul,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (bounded y)
  have norms := le_antisymm (le associated.symm.dvd) (le associated.dvd)
  change -Real.logb p ‖algebraMap R ℂ_[p] D.det‖ = _
  rw [norms]
  simpa using hb (i - 1)

open Fin.NatCast in
/-- On the actual prime kernel one order element computes every fundamental
row length. For row i its shifted tangent matrix alone presents the cyclic
cotangent. The determinant gives the rational valuation entering every
nonzero torsion point's radius, with no integral eigenbasis assumption. -/
theorem IsRaynaudPrimeKernel.exists_chart_determinant_radii {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat) :
    ∃ (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (a : 𝓞 (P.E s))
      (x : Fin r → B) (δ : Fin r → R) (b : Fin r → ℚ),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      (∀ t, IsLocalRing.residue R (χ t) = ι t) ∧
      (∀ i j : Fin r, i ≠ j → IsUnit (χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val -
        χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ j.val)) ∧
      (a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1 ∈ w.asIdeal) ∧
      (a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1 ∉ w.asIdeal ^ 2) ∧
      (∀ v : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ v.asIdeal → v ≠ w → a ∈ v.asIdeal) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧ (∀ i, δ i ∣ (p : R)) ∧
      (∀ i : Fin r, let c := χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val
        let D := mat a - algebraMap R (Matrix κ κ R) c
        New.Raynaud.chartCharacterRelations (New.Raynaud.chartIdealRelations w.asIdeal mat) (mat a) c =
            Submodule.span R (Set.range D) ∧
          Associated D.det (δ (i - 1)) ∧
          ((∀ y : R, ‖algebraMap R ℂ_[p] y‖ ≤ 1) → -Real.logb p ‖algebraMap R ℂ_[p] D.det‖ = b i)) ∧
      ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
        ∀ i : Fin r, f (x i) ≠ 0 ∧
          -Real.logb p ‖f (x i)‖ = New.CarryWeight.radius p r (fun t ↦ b (t : Fin r)) i.val := by
  obtain ⟨r,χ,a,x,δ,b,card,_,rows⟩ := kernel.determinant_radii_with_presentation above chart
  exact ⟨r,χ,a,x,δ,b,card,rows⟩

open Polynomial Fin.NatCast in
/-- The single generic CM tangent signature gives the H.1 row lengths
on the actual kernel. Each marked embedding in the same residue class
contributes 1/e to that row, including at wildly ramified primes. -/
theorem IsRaynaudPrimeKernel.exists_cmType_torsion_radii {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat)
    (bounded : ∀ y : R, ‖algebraMap R ℂ_[p] y‖ ≤ 1)
    {T : Type} [Fintype T] (τ : T → P.E s →+* ℂ_[p])
    (signature : ∀ a : 𝓞 (P.E s), ((mat a).map (algebraMap R ℂ_[p])).charpoly =
      ∏ t, (Polynomial.X - C (τ t a))) :
    ∃ (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (a : 𝓞 (P.E s))
      (x : Fin r → B) (δ : Fin r → R),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      IsFundamentalCoordinateSystem p χ x δ ∧
      (a ^ Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal)ˣ - 1 ∈ w.asIdeal) ∧
      (∀ v : FinPlace (P.E s), (p : 𝓞 (P.E s)) ∈ v.asIdeal → v ≠ w → a ∈ v.asIdeal) ∧
      (∀ y, IsLocalRing.residue R (χ y) = ι y) ∧
      (∀ i j : Fin r, i ≠ j → IsUnit (χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val -
        χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ j.val)) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧
      let c := fun i : Fin r ↦ algebraMap R ℂ_[p] (χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val)
      let b := fun i : Fin r ↦ ((Finset.univ.filter fun t ↦ ‖τ t a - c i‖ < 1).card : ℚ) /
        (w.asIdeal.ramificationIdx ℤ : ℚ)
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ (i - 1))‖ = (b i : ℝ)) ∧
        ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
          ∀ i : Fin r, f (x i) ≠ 0 ∧
            -Real.logb p ‖f (x i)‖ = New.CarryWeight.radius p r (fun t ↦ b (t : Fin r)) i.val := by
  obtain ⟨r,χ,a,x,δ,b,card,present,lift,separate,mem,first,away,rel,_,det,radii⟩ :=
    kernel.determinant_radii_with_presentation above chart
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  let n := Fintype.card Fˣ
  have cop : p.Coprime n := by
    apply (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
    rw [show n = p ^ (r : ℕ) - 1 by rw [← card]; exact Fintype.card_units F]
    intro h
    have h₁ := dvd_pow_self p r.ne_zero
    have h₂ := Nat.dvd_sub h₁ h
    have pos := Nat.pow_pos (Fact.out : p.Prime).pos (n := (r : ℕ))
    exact (Fact.out : p.Prime).not_dvd_one (by rwa [show p ^ (r : ℕ) - (p ^ (r : ℕ) - 1) = 1 by omega] at h₂)
  let g := algebraMap R ℂ_[p]
  let c (i : Fin r) := χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val
  let d (i : Fin r) := ((Finset.univ.filter fun t ↦ ‖τ t a - g (c i)‖ < 1).card : ℚ) /
    (w.asIdeal.ramificationIdx ℤ : ℚ)
  have hu : (Ideal.Quotient.mk w.asIdeal a) ^ n = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr mem
    simpa [n, F, sub_eq_zero] using h
  have hroot (i : Fin r) : g (c i) ^ n = 1 := by
    change g (χ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val) ^ n = 1
    rw [← map_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, hu, map_one, one_pow, map_one]
  have norms (i : Fin r) :
      ‖g (mat a - algebraMap R (Matrix κ κ R) (c i)).det‖ =
        ‖((mat a).map g - algebraMap ℂ_[p] (Matrix κ κ ℂ_[p]) (g (c i))).det‖ := by
    rw [RingHom.map_det, map_sub]
    change ‖((mat a).map g - _).det‖ = _
    congr 3
    ext k l
    simp [RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, apply_ite g]
  have lengths (i : Fin r) : (b i : ℝ) = (d i : ℝ) := by
    rw [← (det i).2.2 bounded, norms i]
    simpa [d] using New.Raynaud.logb_norm_shifted_det w a cop mem first away τ _ (signature a) (hroot i)
  have same : b = d := funext fun i ↦ Rat.cast_injective (α := ℝ) (lengths i)
  refine ⟨r,χ,a,x,δ,card,present,mem,away,lift,separate,rel,?_,fun f hf i ↦ ?_⟩
  · intro i
    have assoc := (det i).2.1
    obtain ⟨u,hu⟩ := assoc
    have norm1 : ‖g u.val‖ = 1 := by
      have h : ‖g u.val‖ * ‖g (↑u⁻¹ : R)‖ = 1 := by rw [← norm_mul,← map_mul,Units.mul_inv,map_one,norm_one]
      nlinarith [mul_le_of_le_one_right (norm_nonneg (g u.val)) (bounded (↑u⁻¹ : R)), bounded u.val]
    have normeq := congrArg (fun y : R ↦ ‖g y‖) hu
    rw [map_mul,norm_mul,norm1,mul_one] at normeq
    change -Real.logb p ‖g (δ (i - 1))‖ = (d i : ℝ)
    rw [← normeq]
    exact ((det i).2.2 bounded).trans (lengths i)
  · simpa only [same] using radii f hf i

open Fin.NatCast in
/-- The actual p-adic radii of the prime-torsion points and the determinant
ideal of any integral Lie chart, on the same fundamental generators. -/
theorem IsRaynaudPrimeKernel.exists_chart_torsion_radii {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [Algebra R ℂ_[p]]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R} {B : CommAlgCat R}
    {j : specOver R B ⟶ A} [AddObj (specOver R B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j)
    {κ : Type} [Fintype κ] [DecidableEq κ] {U : A.left.Opens} {z : κ → Γ(A.left, U)}
    {mat : 𝓞 (P.E s) → Matrix κ κ R} (chart : IsLieChart A (𝟙 _) U z mat) :
    ∃ (r : ℕ+) (x : Fin r → B) (δ : Fin r → R) (b : Fin r → ℚ),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧ (∀ i, δ i ∣ (p : R)) ∧
      New.Selmer.fittingIdeal (New.Raynaud.chartIdealRelations w.asIdeal mat) = Ideal.span {∏ i, δ i} ∧
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ i)‖ = b (i + 1)) ∧
      ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
        ∀ i : Fin r, f (x i) ≠ 0 ∧ -Real.logb p ‖f (x i)‖ =
          New.CarryWeight.radius p r (fun j ↦ b (j : Fin r)) i.val := by
  obtain ⟨r, x, δ, b, _, _, card, _, _, _, rel, dvd, det, hb, radii⟩ :=
    kernel.exists_chart_character_radii chart
  exact ⟨r, x, δ, b, card, rel, dvd, det, hb, radii⟩

/-- The Raynaud presentation and residue scalar maps on one finite flat
closed subgroup representing the ideal kernel. -/
def HasRaynaudPrimeKernel {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    (A : Over (Spec (CommRingCat.of R))) [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    (w : FinPlace (P.E s)) (p : ℕ)
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R) : Prop :=
    let F := 𝓞 (P.E s) ⧸ w.asIdeal
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj F (specOver R B)),
      IsRaynaudPrimeKernel A w p ι B j

private theorem primeKernel_equations {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CharZero R] [Algebra R ℂ] (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (𝓞 K)))
    (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ)
    {V : Type} [FinComplexSpace V] (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group) V)
    (rank : Module.finrank ℤ u.lattice = Module.finrank ℚ (P.E s))
    (p : ℕ) [Fact p.Prime] (w : FinPlace (P.E s)) (hp : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R)
    (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (hχ : ∀ a, IsLocalRing.residue R (χ a) = ι a) :
    HasRaynaudPrimeKernel (P := P) (s := s) ((Over.pullback b).obj M.group) w p ι := by
  have : CharP (𝓞 (P.E s) ⧸ w.asIdeal) p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact hp)
  obtain ⟨B, j, group, module, hfin, hflat, closed, additive, kernel, degree, scalars, bases⟩ :=
    exists_primeKernel_componentsOver b hb u rank w ι
  let := group
  let := module
  let := New.Raynaud.affineBialgebra R B
  let := closed
  let := additive
  let := Over.mono_of_mono_left j
  exact ⟨B, j, group, module, hfin, hflat, closed, additive, kernel, degree, scalars,
    New.Raynaud.presentation_of_character_bases _ ι χ hχ bases,
    fun κ _ _ U z mat chart ↦ kernel.nonempty_cotangentChartEquiv chart⟩

/-- Raynaud's equations over the original Henselian valuation ring. Only
the coefficient residue field contains the chosen residue embedding. The
prime-torsion points can split after extending the fraction field. -/
theorem exists_henselianPrimeKernel_presentation {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [CharZero R] [Algebra R ℂ] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (𝓞 K)))
    (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      ((Over.pullback (complexBase σ)).obj M.group).hom)
    {J : Type} [Finite J] (H : New.LineBundle M.X J) (emb : H.IsProjEmbedding M.group.hom)
    (p : ℕ) [Fact p.Prime] (w : FinPlace (P.E s)) (hp : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R) :
    HasRaynaudPrimeKernel (P := P) (s := s) ((Over.pullback b).obj M.group) w p ι := by
  obtain ⟨χ, hχ, -⟩ := New.Raynaud.existsUnique_henselianFundamentalCharacter ι
  obtain ⟨u, rank⟩ := exists_projective_periods dim H emb
  exact primeKernel_equations b hb u rank p w hp ι χ hχ

open scoped TensorProduct in
/-- For each quotient of the Henselian DVR the primitive marked direction
belongs to the Raynaud kernel exactly when the quotient kills the marked
ideal. The equations and the tangent use the same closed immersion. -/
theorem exists_henselianPrimeKernel_marked_readings {R : Type} [CommRing R] [IsDomain R] [ValuationRing R]
    [IsPrincipalIdealRing R] [CharZero R] [Algebra R ℂ] [HenselianRing R (IsLocalRing.maximalIdeal R)]
    (b : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (𝓞 K)))
    (hb : specMap (algebraMap R ℂ) ≫ b = complexBase σ)
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      ((Over.pullback (complexBase σ)).obj M.group).hom)
    {J : Type} [Finite J] (H : New.LineBundle M.X J) (emb : H.IsProjEmbedding M.group.hom)
    (p : ℕ) [Fact p.Prime] (w : FinPlace (P.E s)) (hp : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField R)
    {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {U : ((Over.pullback b).obj M.group).left.Opens}
    {z : ι' → Γ(((Over.pullback b).obj M.group).left, U)} {mat : 𝓞 (P.E s) → Matrix ι' ι' R}
    (chart : IsLieChart ((Over.pullback b).obj M.group) (𝟙 _) U z mat)
    (mark : 𝓞 (P.E s) →+* R)
    (multiplicity : Module.finrank (FractionRing R) ((FractionRing R) ⊗[R]
      MarkedCotangent.Raw (chartCotangentAction mat) mark) = 1) :
    let A := (Over.pullback b).obj M.group
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)),
      IsRaynaudPrimeKernel A w p ι B j ∧
      New.Raynaud.HasMarkedKernelReadings w.asIdeal j (𝟙 _) z mat mark := by
  obtain ⟨B, j, group, scalars, kernel⟩ :=
    exists_henselianPrimeKernel_presentation b hb dim H emb p w hp ι
  let := group
  let := scalars
  have represents : New.Raynaud.RepresentsIdealKernel w.asIdeal j := kernel.2.2.2.2.1
  exact ⟨B, j, group, scalars, kernel,
    represents.exists_primitive_quotient_readings chart (FractionRing R) mark multiplicity⟩

private theorem integralBase_complex (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    specMap (algebraMap (embValRing (p := p)) ℂ) ≫ integralBase σ p = complexBase σ := by
  unfold integralBase complexBase specMap
  rw [← Spec.map_comp]
  rfl

/-- On the geometric valuation ring, the marked place supplies its own
residue embedding and all tame roots of unity. -/
theorem exists_integralPrimeKernel_presentation_of_dimension
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s)))
      ((Over.pullback (complexBase σ)).obj M.group).hom)
    {J : Type} [Finite J] (H : New.LineBundle M.X J) (emb : H.IsProjEmbedding M.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.E s →+* ℂ) :
    HasRaynaudPrimeKernel (P := P) (s := s) ((Over.pullback (integralBase σ p)).obj M.group)
      (placeOfEmb (ιₚ.comp τ)) p (cmPrimeResidue p τ) := by
  obtain ⟨χ, hχ, -⟩ := New.Raynaud.existsUnique_geometricFundamentalCharacter embValRing (cmPrimeResidue p τ)
  obtain ⟨u, rank⟩ := exists_projective_periods dim H emb
  exact primeKernel_equations _ (integralBase_complex p) u rank
    p _ (natCast_mem_placeOfEmb _) _ χ hχ

omit [ModuleObj (𝓞 (P.E s)) M.group] in
private theorem marked_period_rank (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
    (InfinitePlace (P.E s) × Unit → ℂ)) : Module.finrank ℤ u.lattice = Module.finrank ℚ (P.E s) := by
  rw [ZLattice.rank ℝ, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_unit, mul_one, finrank_eq_two_mul_card_infinitePlace]

/-- With the marked half-ideal uniformisation, a projective system of
arbitrary index type suffices. The lift of the ambient order through the
universal exponential supplies the rational period action. -/
theorem exists_integralPrimeKernel_presentation_of_uniformisation (hu : HasCMUniformisation σ M P s)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.E s →+* ℂ) :
    HasRaynaudPrimeKernel (P := P) (s := s) ((Over.pullback (integralBase σ p)).obj M.group)
      (placeOfEmb (ιₚ.comp τ)) p (cmPrimeResidue p τ) := by
  obtain ⟨u, -⟩ := hu
  obtain ⟨χ, hχ, -⟩ := New.Raynaud.existsUnique_geometricFundamentalCharacter embValRing (cmPrimeResidue p τ)
  exact primeKernel_equations _ (integralBase_complex p) u (marked_period_rank u)
    p _ (natCast_mem_placeOfEmb _) _ χ hχ

open Fin.NatCast in
/-- On the physical cubical group the marked half-ideal multiplication on
rational labels determines the lengths and point radii on its own closed
prime kernel. Differentiation on the complex fibre computes the signature
of the integral chart before it is read at p. -/
theorem exists_markedPrimeKernel_torsion_radii
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ₀ : P.E s →+* ℂ) :
    let w := placeOfEmb (ιₚ.comp τ₀)
    let R := embValRing (p := p)
    letI : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
    let A := (Over.pullback (integralBase σ p)).obj M.group
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)),
      IsRaynaudPrimeKernel A w p (cmPrimeResidue p τ₀) B j ∧
      ∃ (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R)
      (x : Fin r → B) (δ : Fin r → R),
      Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
      IsFundamentalCoordinateSystem p χ x δ ∧
      (∀ y, IsLocalRing.residue R (χ y) = cmPrimeResidue p τ₀ y) ∧
      (∀ i, x i ^ p = δ i • x (i + 1)) ∧
      let b := fun i : Fin r ↦ ((Finset.univ.filter fun t : InfinitePlace (P.E s) ↦
        ∀ y : 𝓞 (P.E s), reducedCMEmbedding p (Φ t) y = reducedCMEmbedding p τ₀ y ^ p ^ i.val).card : ℚ) /
        (w.asIdeal.ramificationIdx ℤ : ℚ)
      (∀ i, -Real.logb p ‖algebraMap R ℂ_[p] (δ (i - 1))‖ = (b i : ℝ)) ∧
        ∀ f : B →ₐ[R] ℂ_[p], f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) →
          ∀ i : Fin r, f (x i) ≠ 0 ∧
            -Real.logb p ‖f (x i)‖ = New.CarryWeight.radius p r (fun t ↦ b (t : Fin r)) i.val := by
  let R := embValRing (p := p)
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let b := integralBase σ p
  let w := placeOfEmb (ιₚ.comp τ₀)
  obtain ⟨χ,hχ,-⟩ := New.Raynaud.existsUnique_geometricFundamentalCharacter embValRing (cmPrimeResidue p τ₀)
  obtain ⟨B,j,grp,modl,kernel⟩ := primeKernel_equations b (integralBase_complex p) u
    (marked_period_rank u) p w (natCast_mem_placeOfEmb _) _ χ hχ
  let := grp
  let := modl
  obtain ⟨U,z,mat,chart⟩ := New.exists_isLieChart (O := 𝓞 (P.E s)) dim b
  have complexChart := chart (φ := CommRingCat.ofHom (algebraMap R ℂ)) (integralBase_complex p)
  have intChart : IsLieChart M.group (𝟙 _ ≫ b) U z mat := by
    simpa using chart (φ := 𝟙 _) (by simp : Spec.map (𝟙 _) ≫ b = b)
  have loc := IsLieChart.baseChange (New.Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 (P.E s)) b) intChart
  let τ (t : InfinitePlace (P.E s)) := ιₚ.comp (Φ t)
  have signature (a : 𝓞 (P.E s)) : ((mat a).map (algebraMap R ℂ_[p])).charpoly =
      ∏ t : InfinitePlace (P.E s), (Polynomial.X - Polynomial.C (τ t a)) := by
    have hc := u.charpoly_of_rational_readings mark
      (New.Variety.isGroupBaseChange_counit (A := M.group) (O := 𝓞 (P.E s)) (complexBase σ)) complexChart a
    have hp := congrArg (Polynomial.map ιₚ) hc
    rw [Matrix.charpoly_map]
    have coeff : algebraMap R ℂ_[p] = ιₚ.comp (algebraMap R ℂ) := RingHom.ext fun _ ↦ rfl
    rw [coeff]
    simpa [Matrix.charpoly_map, Polynomial.map_map, Polynomial.map_prod, τ] using hp
  obtain ⟨r,μ,a,x,δ,card,presents,mem,away,lift,sep,rel,readings⟩ :=
    kernel.exists_cmType_torsion_radii (natCast_mem_placeOfEmb _) loc (fun y ↦ y.property) τ signature
  refine ⟨B,j,grp,modl,kernel,r,μ,x,δ,card,presents,lift,rel,?_⟩
  have rows (i : Fin r) (t : InfinitePlace (P.E s)) :=
    close_iff_reducedCMEmbedding τ₀ (Φ t) a i μ card lift sep mem away
  let c (i : Fin r) := algebraMap R ℂ_[p] (μ (Ideal.Quotient.mk w.asIdeal a) ^ p ^ i.val)
  have counts (i : Fin r) :
      (Finset.univ.filter fun t ↦ ‖τ t a - c i‖ < 1) =
        (Finset.univ.filter fun t ↦ ∀ y, reducedCMEmbedding p (Φ t) y =
          reducedCMEmbedding p τ₀ y ^ p ^ i.val) := by
    apply Finset.filter_congr
    intro t _
    exact rows i t
  simp only [← counts]
  exact readings

open scoped TensorProduct in
/-- An ambient character detected on a specified nonidentity point of the
physical prime kernel. Its unique integral restrictions to all finite flat
torsion subgroups are given by the same character. On this point the
normalized valuation of the character minus one is exactly 1/(p-1). -/
theorem IsRaynaudPrimeKernel.exists_detecting_cartier_character
    {O : ValuationSubring ℂ} {A : Over (Spec (CommRingCat.of O))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField O} {B : CommAlgCat O}
    {j : specOver O B ⟶ A} [AddObj (specOver O B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver O B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (f : B →ₐ[O] ℂ) (hf : f ≠ (Algebra.ofId O ℂ).comp (New.Raynaud.affineCounit O B)) :
    ∃ (Ψ : AddChar (specOver O ℂ ⟶ A) ℂ) (y : B),
      New.Raynaud.affineCounit O B y = 1 ∧ New.Raynaud.affineComul O B y = y ⊗ₜ[O] y ∧
      (∀ h : B →ₐ[O] ℂ, h y = Ψ (specOver.map h ≫ j)) ∧
      IsPrimitiveRoot (f y) p ∧ -Real.logb p ‖ιₚ (f y) - 1‖ = 1 / ((p : ℝ) - 1) := by
  obtain ⟨fin,flat,closed,additive,_,_,_,_,_⟩ := kernel
  let := Over.mono_of_mono_left j
  let T := specOver O ℂ ⟶ specOver O B
  let e : (B →ₐ[O] ℂ) ≃ T := Equiv.ofBijective _ specOver.map_bijective
  let := Fintype.ofFinite (B →ₐ[O] ℂ)
  let : Fintype T := Fintype.ofEquiv _ e
  have nonzero : (specOver.map f : T) ≠ 0 := by
    intro h
    apply hf
    apply specOver.map_bijective.injective
    simpa [← specOver.map_comp, New.Raynaud.spec_affineCounit] using h
  obtain ⟨χ,detected⟩ := AddChar.exists_apply_ne_zero.mpr nonzero
  let inc := IsAddMonHom.addMonoidHom j (specOver O ℂ)
  obtain ⟨Ψ,extend⟩ := New.Raynaud.extend_complex_character inc (fun _ _ eq ↦ (cancel_mono j).mp eq) χ
  let y := New.Raynaud.integralRestriction O B j Ψ
  have read (h : B →ₐ[O] ℂ) := New.Raynaud.integralRestriction_read O B j Ψ h
  have eq : f y = χ (specOver.map f) := (read f).trans (extend _)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  have char : (p : F) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem.mpr above]
  have killed : p • (specOver.map f : T) = 0 := by rw [← Nat.cast_smul_eq_nsmul F p, char, zero_smul]
  have root : (f y) ^ p = 1 := by rw [eq, ← χ.map_nsmul_eq_pow, killed, χ.map_zero_eq_one]
  have hp := (Fact.out : p.Prime)
  have primitive : IsPrimitiveRoot (f y) p := IsPrimitiveRoot.iff_orderOf.mpr
    ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one root) |>.resolve_left
      (fun h ↦ detected (eq ▸ orderOf_eq_one_iff.mp h)))
  obtain ⟨aug,coproduct⟩ := New.Raynaud.integralRestriction_groupLike O B j Ψ
  refine ⟨Ψ,y,aug,coproduct,read,primitive,?_⟩
  have hz : IsPrimitiveRoot (ιₚ (f y)) (p ^ (0+1)) := by simpa using primitive.map_of_injective ιₚ.injective
  have powNorm := New.Period.norm_zeta_sub_one_pow hz
  rw [zero_add, pow_one, Nat.totient_prime hp, norm_p_eq_inv] at powNorm
  have logs := congrArg (Real.logb p) powNorm
  rw [Real.logb_pow, Nat.cast_sub hp.one_le, Nat.cast_one, Real.logb_inv,
    Real.logb_self_eq_one (by exact_mod_cast hp.one_lt)] at logs
  apply (eq_div_iff (by exact sub_ne_zero.mpr (by exact_mod_cast hp.ne_one) : (p : ℝ) - 1 ≠ 0)).mpr
  linarith [mul_comm ((p : ℝ) - 1) (Real.logb p ‖ιₚ (f y) - 1‖)]

/-- At the given finite reading, geometric points of the base-changed group
identify O-linearly with complex points of the original marked group. -/
def localComplexPoints (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    (specOver (embValRing (p := p)) ℂ ⟶ (Over.pullback (integralBase σ p)).obj M.group)
      ≃ₗ[𝓞 (P.E s)] (Over.mk (complexBase σ) ⟶ M.group) :=
  localComplexPointsOver _ (integralBase_complex p)

/-- Nonzero order scalars on the integral theta model at any place. -/
theorem isIsogeny_integralScalar (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (a : 𝓞 (P.E s)) (ha : a ≠ 0) :
    IsIsogeny (a • 𝟙 ((Over.pullback (integralBase σ p)).obj M.group)) := isIsogeny_baseScalar _ a ha

open scoped TensorProduct in
/-- The dual Tate character at the physical prime kernel. Its value is a
primitive root at a nonidentity point and its integral representative is
the restriction of level one of a single compatible tower. -/
theorem IsRaynaudPrimeKernel.exists_detecting_cartier_tower
    {O : ValuationSubring ℂ} {A : Over (Spec (CommRingCat.of O))} [AddObj A]
    [ModuleObj (𝓞 (P.E s)) A] [IsSeparated A.hom]
    {w : FinPlace (P.E s)} {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField O} {B : CommAlgCat O}
    {j : specOver O B ⟶ A} [AddObj (specOver O B)] [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver O B)]
    (kernel : IsRaynaudPrimeKernel A w p ι B j) (above : (p : 𝓞 (P.E s)) ∈ w.asIdeal)
    (isog : ∀ n : ℕ, IsIsogeny (((p : 𝓞 (P.E s)) ^ n) • 𝟙 A)) :
    ∃ (f : B →ₐ[O] ℂ) (Ψ : AddChar (specOver O ℂ ⟶ A) ℂ)
      (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) O A p Ψ) (t : T.ring 1 →ₐ[O] B),
      let y := t (T.character 1)
      f ≠ (Algebra.ofId O ℂ).comp (New.Raynaud.affineCounit O B) ∧
      specOver.map t ≫ T.inclusion 1 = j ∧
      New.Raynaud.affineCounit O B y = 1 ∧ New.Raynaud.affineComul O B y = y ⊗ₜ[O] y ∧
      (∀ h : B →ₐ[O] ℂ, h y = Ψ (specOver.map h ≫ j)) ∧
      IsPrimitiveRoot (f y) p ∧ -Real.logb p ‖ιₚ (f y) - 1‖ = 1 / ((p : ℝ) - 1) := by
  have hker := kernel
  obtain ⟨fin,flat,closed,additive,rep,rank,_,_,_⟩ := hker
  have card := New.Raynaud.finrank_eq_card_geometric_points (K := ℂ) O
    (inferInstance : Mono (𝟙 (specOver O B))) (fun a b d ↦ ⟨a-b+d,by simp⟩)
  let := Fintype.ofFinite (B →ₐ[O] ℂ)
  let : Nontrivial (B →ₐ[O] ℂ) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card,← card,rank]
    exact Fintype.one_lt_card)
  obtain ⟨f,hf⟩ := exists_ne ((Algebra.ofId O ℂ).comp (New.Raynaud.affineCounit O B))
  obtain ⟨Ψ,y,aug,group,read,prim,val⟩ := kernel.exists_detecting_cartier_character above f hf
  obtain ⟨T⟩ := New.Raynaud.nonempty_cartierTorsionTower O A p isog Ψ
  have killed := (Submodule.mem_torsionBySet_iff _ _).mp ((rep j).mp ⟨𝟙 _,by simp⟩)
    ⟨(p : 𝓞 (P.E s)),above⟩
  obtain ⟨i,hi⟩ := (T.kernel 1).exists_comp_eq j (by simpa using killed)
  obtain ⟨t,rfl⟩ := specOver.map_bijective.surjective i
  have eq : t (T.character 1) = y := by
    by_contra ne
    obtain ⟨g,detect⟩ := New.Variety.cartier ℂ (inferInstance : Mono (𝟙 (specOver O B)))
      (fun a b d ↦ ⟨a-b+d,by simp⟩) (sub_ne_zero.mpr ne)
    apply detect
    rw [map_sub,sub_eq_zero,← AlgHom.comp_apply,T.read,read,← specOver.map_comp,Category.assoc,hi]
  exact ⟨f,Ψ,T,t,by simpa only [eq] using And.intro hf ⟨hi,aug,group,read,prim,val⟩⟩

/-- The full marked embedding takes values in the geometric valuation ring. -/
def integralCMEmbedding {E : Type} [Field E] [NumberField E] (p : ℕ) [Fact p.Prime] [PadicPlace p]
    (τ : E →+* ℂ) : 𝓞 E →+* embValRing (p := p) :=
  (τ.comp (algebraMap (𝓞 E) E)).codRestrict embValRing.toSubring (norm_ringOfIntegers_le (ιₚ.comp τ))

/-- The primitive integral columns that occur in the complex chart derivative
form a basis after the actual p-adic embedding. Each column may have a
different normalization, and the inverse need only be over the field. -/
theorem exists_inverse_marked_columns {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    {p : ℕ} [Fact p.Prime] [PadicPlace p]
    (D : (κ × Unit → ℂ) ≃ₗ[ℂ] (ι → ℂ)) (v : κ → ι → ℂ) (c : κ → ℂ) (nz : ∀ l, c l ≠ 0)
    (read : ∀ l, D (Pi.single (l,()) (c l)) = v l) :
    let V : Matrix ι κ ℂ_[p] := fun i l ↦ ιₚ (v l i)
    ∃ W : Matrix κ ι ℂ_[p], V * W = 1 ∧ W * V = 1 := by
  classical
  let b := (((Pi.basisFun ℂ (κ × Unit)).reindex (Equiv.prodUnique κ Unit)).unitsSMul
    (fun l ↦ Units.mk0 (c l) (nz l))).map D
  let e := Pi.basisFun ℂ ι
  have hb (l : κ) : b l = v l := by
    rw [← read l]
    dsimp only [b, Module.Basis.map_apply]
    apply congrArg D
    rw [Module.Basis.unitsSMul_apply,Module.Basis.reindex_apply,Pi.basisFun_apply]
    change c l • Pi.single (l,()) (1 : ℂ) = _
    ext i
    by_cases h : i = (l,())
    · subst i; simp
    · simp [Pi.single_eq_of_ne h]
  have eq : (e.toMatrix b).map ιₚ = (fun i l ↦ ιₚ (v l i) : Matrix ι κ ℂ_[p]) := by
    ext i l
    change ιₚ ((Pi.basisFun ℂ ι).repr (b l) i) = _
    simp [hb]
  refine ⟨(b.toMatrix e).map ιₚ,?_,?_⟩
  · rw [← eq,← Matrix.map_mul,Module.Basis.toMatrix_mul_toMatrix_flip]
    exact (ιₚ.mapMatrix (m := ι)).map_one
  · rw [← eq,← Matrix.map_mul,Module.Basis.toMatrix_mul_toMatrix_flip]
    exact (ιₚ.mapMatrix (m := κ)).map_one

/-- Primitive generators of all the marked quotient duals in a single
chart of the ambient group. Each nonzero dual-number point belongs to
this particular kernel on precisely the quotients killing the marked ideal. -/
def HasMarkedPrimeKernelColumns {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    (w : FinPlace (P.E s)) {B : CommAlgCat (embValRing (p := p))} (j : specOver embValRing B ⟶ A) : Prop :=
  let R := embValRing (p := p)
  let d := Fintype.card (InfinitePlace (P.E s))
  ∃ (U : A.left.Opens) (z : Fin d → Γ(A.left,U)) (m : 𝓞 (P.E s) → Matrix (Fin d) (Fin d) R)
    (D : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (Fin d → ℂ)), IsLieChart A (𝟙 _) U z m ∧
    New.Raynaud.HasFormalKernelCoordinates w.asIdeal j z ∧
    ∀ τ : InfinitePlace (P.E s), ∃ (i : Fin d) (v : Fin d → R) (q : ℂ), v i = 1 ∧ q ≠ 0 ∧
      D (Pi.single (τ, ()) q) = (algebraMap R ℂ) ∘ v ∧
      (∀ a, m a *ᵥ v = integralCMEmbedding p (Φ τ) a • v) ∧
      New.Raynaud.IsMarkedKernelColumn w.asIdeal j (𝟙 _) z m (integralCMEmbedding p (Φ τ))
        v (Pi.single i 1)

private theorem markedPrimeKernel_columns
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] {w : FinPlace (P.E s)}
    {B : CommAlgCat (embValRing (p := p))}
    {j : specOver embValRing B ⟶ (Over.pullback (integralBase σ p)).obj M.group}
    (rep : New.Raynaud.RepresentsIdealKernel w.asIdeal j) : HasMarkedPrimeKernelColumns w j := by
  let R := embValRing (p := p)
  let b := integralBase σ p
  let geom := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M.group) (complexBase σ)
  obtain ⟨U,z,m,D,chart,_,columns⟩ := u.exists_primitive_marked_fock_chart (B := CommRingCat.of R) ℂ b
    (integralBase_complex p) (u.fockCMAction_of_rational_readings mark) geom (by simp) dim
  let base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) (A := M.group) b
  have hc : IsLieChart M.group (𝟙 _ ≫ b) U z m := by simpa using chart
  have loc := IsLieChart.baseChange base hc
  refine ⟨_,_,m,D,loc,rep.hasFormalKernelCoordinates loc,fun τ ↦ ?_⟩
  let χ := integralCMEmbedding p (Φ τ)
  obtain ⟨i,v,q,unit,nz,read,dual,eigen⟩ := columns τ χ (fun _ ↦ rfl)
  have eig := (eigen v).mpr (by simp [unit])
  refine ⟨i,v,q,unit,nz,read,eig,rep.isMarkedKernelColumn loc χ dual ?_ eig⟩
  simp [single_dotProduct,unit]

/-- The coefficient extension of the original valuation ring along the
chosen geometric p-adic embedding. -/
@[instance_reducible] def geometricChartAlgebra (p : ℕ) [Fact p.Prime] [PadicPlace p] :
    Algebra (embValRing (p := p)) (valRingCp p) :=
  ((ιₚ.comp embValRing.subtype).codRestrict (valRingCp p) fun x ↦ x.property).toAlgebra

private theorem geometricChartComplete (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : valRingCp p)}) (valRingCp p) := by
  let : ThePrime p := ⟨⟩
  exact New.instIsAdicCompleteOCSpanSingletonSetCast (p := p)

open Fin.NatCast in
/-- In an occupied residue cycle every fundamental coordinate has positive
valuation, including those indexed by unoccupied rows of that cycle. -/
private theorem radius_pos_of_occupied {p : ℕ} [Fact p.Prime] {r : ℕ+} (b : Fin r → ℚ)
    (nn : ∀ j, 0 ≤ b j) {k : Fin r} (occupied : 0 < b k) (i : Fin r) :
    0 < New.CarryWeight.radius p r (fun n ↦ b (n : Fin r)) i.val := by
  let hp := (Fact.out : p.Prime)
  let a : Fin r := k - i - 1
  have index : (((i.val + a.val + 1) % (r : ℕ) : ℕ) : Fin r) = k := by
    change ((((i.val + a.val + 1 : ℕ) : Fin r).val : Fin r)) = k
    simp [a, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
  unfold New.CarryWeight.radius
  apply div_pos _ (sub_pos.mpr (one_lt_pow₀ (by exact_mod_cast hp.one_lt) r.ne_zero))
  apply Finset.sum_pos' (fun j _ ↦ mul_nonneg (by positivity) (nn _))
  exact ⟨a.val, Finset.mem_range.mpr a.isLt, mul_pos (pow_pos (by exact_mod_cast hp.pos) _) (index ▸ occupied)⟩

/-- The finite kernel point over the chosen geometric field restricts to the
valuation ring in the very same embedding. -/
private def integralKernelReading {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {B : CommAlgCat (embValRing (p := p))} [Module.Finite embValRing B]
    (f : B →ₐ[embValRing] ℂ) :
    letI := geometricChartAlgebra p
    B →ₐ[embValRing] valRingCp p := by
  let R := embValRing (p := p)
  let := geometricChartAlgebra p
  let h : B →+* ℂ_[p] := ιₚ.comp f.toRingHom
  have mem (z : B) : h z ∈ valRingCp p := by
    obtain ⟨c,hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp ((Algebra.IsIntegral.isIntegral (R := R) z).map f)
    change ιₚ (f z) ∈ valRingCp p
    rw [← hc]
    exact c.property
  exact ⟨h.codRestrict _ mem, fun a ↦ Subtype.ext (congrArg ιₚ (f.commutes a))⟩

private theorem span_p_radical_of_small {p : ℕ} [Fact p.Prime] (z : valRingCp p)
    (small : ‖(z : ℂ_[p])‖ < 1) : z ∈ (Ideal.span {(p : valRingCp p)}).radical := by
  have pn : 0 < ‖(p : ℂ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pn small
  refine ⟨n, Ideal.mem_span_singleton.mpr ((valRingCp.dvd_iff_norm_le _ _).mpr ?_)⟩
  simpa using hn.le

/-- The coordinate ideal of an integral geometric point is finitely generated.
Reduction by that ideal is the zero section, and on an occupied cycle the
ideal is contained in the radical of (p). -/
private theorem IsFundamentalCoordinateSystem.pointIdeal
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {w : FinPlace (P.E s)}
    {B : CommAlgCat (embValRing (p := p))} [AddObj (specOver embValRing B)]
    [ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver embValRing B)]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A]
    (j : specOver embValRing B ⟶ A) [IsAdditive j]
    (ρ : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField embValRing)
    {r : ℕ+} {χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) embValRing} {x : Fin r → B}
    {δ : Fin r → embValRing} (coords : IsFundamentalCoordinateSystem p χ x δ) :
    letI := geometricChartAlgebra p
    ∀ (f : B →ₐ[embValRing] valRingCp p), (∀ i, ‖(f (x i) : ℂ_[p])‖ < 1) →
    ∃ N : Ideal (valRingCp p), N.FG ∧ N ≤ (Ideal.span {(p : valRingCp p)}).radical ∧
      specOver.map (Ideal.Quotient.mkₐ embValRing N) ≫ (specOver.map f ≫ j) = 0 := by
  let R := embValRing (p := p)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  let := geometricChartAlgebra p
  let := New.Raynaud.affineBialgebra R B
  let V := New.Raynaud.affineVectorSpaceAction (F := F) R B
  intro f small
  let N := Ideal.span (Set.range fun i ↦ f (x i))
  let π := Ideal.Quotient.mkₐ R N
  let ε := New.Raynaud.affineCounit R B
  have hq : IsUnit ((Fintype.card F : R) - 1) := by
    rw [← _root_.Raynaud.card_units_cast]
    exact New.Raynaud.isUnit_card_units_of_embedding ρ
  have hx (i : Fin r) : ε (x i) = 0 := by
    have mem : x i ∈ V.component (χ ^ p ^ i.val) := by rw [coords.1 i]; exact Submodule.mem_span_singleton_self _
    exact ((V.mem_component_iff hq).mp mem).1
  let g := (Algebra.ofId R (valRingCp p ⧸ N)).comp ε
  obtain ⟨φ, hφ⟩ := coords.2
  let q := Ideal.Quotient.mkₐ R (Ideal.span (Set.range fun i : Fin r ↦
    MvPolynomial.X i ^ p - MvPolynomial.C (δ i) * MvPolynomial.X (i + 1)))
  have eq : ((π.comp f).comp φ.toAlgHom).comp q = (g.comp φ.toAlgHom).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change π (f (φ (Ideal.Quotient.mk _ (MvPolynomial.X i)))) = algebraMap R _ (ε (φ (Ideal.Quotient.mk _ (MvPolynomial.X i))))
    rw [hφ,hx,map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i))
  have same : π.comp f = g := by
    ext1 v
    obtain ⟨u,rfl⟩ := φ.surjective v
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective u
    exact DFunLike.congr_fun eq t
  refine ⟨N, Submodule.fg_span (Set.finite_range _), Ideal.span_le.mpr ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact span_p_radical_of_small _ (small i)
  · rw [← Category.assoc, specOver.map_comp, same]
    rw [show specOver.map g = _ from (specOver.map_comp _ _).symm, Category.assoc,
      show specOver.map ε = 0 from New.Raynaud.spec_affineCounit R B]
    simp

section Tame

open New.Raynaud New.Raynaud.CartierTorsionTower MvPowerSeries

variable {p : ℕ} [Fact p.Prime] [PadicPlace p] {τ₀ : P.E s →+* ℂ}
local notation "𝒱" => (embValRing (p := p))
local notation "𝒟" => valRingCp p
local notation "𝓌" => placeOfEmb (ιₚ.comp τ₀)
local notation "𝔉" => (𝓞 (Parameters.E P s) ⧸ IsDedekindDomain.HeightOneSpectrum.asIdeal 𝓌)

variable {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {ι : Type} [Fintype ι] {U : A.left.Opens} {z : ι → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A} {B : CommAlgCat (embValRing (p := p))}
    {j : specOver (embValRing (p := p)) B ⟶ A} [AddObj (specOver (embValRing (p := p)) B)] [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)]
    {r : ℕ+} {χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (embValRing (p := p))} {x : Fin r → B} {δ : Fin r → (embValRing (p := p))}

local notation "ΠD" => MvPowerSeries ι 𝒟

/-- On a physical marked column the supported substitution has zero
linear action at the other primes and acts by the lifted Frobenius
character on each indexed residue row. -/
def HasMarkedTameLinearPart (r : ℕ+) (τ₀ τ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (embValRing (p := p)))
    (v : ι → embValRing (p := p))
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD)) : Prop :=
  letI := geometricChartAlgebra p
  let col := algebraMap 𝒱 𝒟 ∘ v
  (placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp τ₀) → ∃ n : Fin r,
    ∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ n.val) ∧
  ∀ u, let J : Matrix ι ι 𝒟 := fun i j ↦ coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i))
       (placeOfEmb (ιₚ.comp τ) ≠ placeOfEmb (ιₚ.comp τ₀) → J *ᵥ col = 0) ∧
         ∀ n : ℕ, (∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ n) →
           J *ᵥ col = algebraMap 𝒱 𝒟 (χ u ^ p ^ n) • col

theorem markedTameLinearPart {m : 𝓞 (P.E s) → Matrix ι ι (embValRing (p := p))}
    (chart : IsLieChart A (𝟙 _) U z m) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    (L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)) (hL : letI := geometricChartAlgebra p; IsTameChartAction hY p 𝓌 L)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ u, IsLocalRing.residue 𝒱 (χ u) = cmPrimeResidue p τ₀ u)
    (τ : P.E s →+* ℂ) (v : ι → 𝒱) (eig : ∀ a, m a *ᵥ v = integralCMEmbedding p τ a • v) :
    HasMarkedTameLinearPart r τ₀ τ χ v L := by
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  let θ := integralCMEmbedding p τ
  have char : (Nat.card 𝔉 : IsLocalRing.ResidueField 𝒱) = 0 := by
    rw [Nat.card_eq_fintype_card, ← map_natCast (cmPrimeResidue p τ₀), Nat.cast_card_eq_zero, map_zero]
  constructor
  · intro same
    let F := 𝓞 (P.E s) ⧸ (𝓌).asIdeal
    let q := Ideal.Quotient.mk (𝓌).asIdeal
    let : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
      rw [← map_natCast q, Ideal.Quotient.eq_zero_iff_mem.mpr (natCast_mem_placeOfEmb _)])
    let g := Ideal.Quotient.lift (𝓌).asIdeal (reducedCMEmbedding p τ) (fun t ht ↦ by
      simp [reducedCMEmbedding,Ideal.Quotient.eq_zero_iff_mem.mpr (same ▸ ht)])
    obtain ⟨n,hn⟩ := exists_frobenius_reading p (cmPrimeResidue p τ₀) g card
    exact ⟨n,fun t ↦ hn (q t)⟩
  intro u
  constructor
  · intro ne
    have eq := hL.mulVec_of_residue (hY := hY) (p := p) (w := 𝓌) chart θ v eig u 0
      (zero_pow (Nat.card_pos (α := 𝔉)).ne') char (fun t _ away ↦ ?_)
    · simpa using eq
    · change reducedCMEmbedding p τ t = _
      rw [reducedCMEmbedding,RingHom.comp_apply,away _ ne (natCast_mem_placeOfEmb _),map_zero,map_zero]
  · intro n row
    apply hL.mulVec_of_residue (hY := hY) (p := p) (w := 𝓌) chart θ v eig
    · rw [← pow_mul, Nat.mul_comm, pow_mul, ← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
    · exact char
    · intro t ht _
      change reducedCMEmbedding p τ t = _
      rw [row,map_pow,lift]
      change cmPrimeResidue p τ₀ (Ideal.Quotient.mk (𝓌).asIdeal t) ^ p ^ n = _
      rw [ht]

private theorem place_eq_of_reduced_row (τ : P.E s →+* ℂ) (n : ℕ)
    (row : ∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ n) :
    placeOfEmb (ιₚ.comp τ) = placeOfEmb (ιₚ.comp τ₀) := by
  apply IsDedekindDomain.HeightOneSpectrum.ext
  ext a
  have mem (σ : P.E s →+* ℂ) : a ∈ (placeOfEmb (ιₚ.comp σ)).asIdeal ↔ reducedCMEmbedding p σ a = 0 := by
    rw [reducedCMEmbedding,RingHom.comp_apply,_root_.map_eq_zero,Ideal.Quotient.eq_zero_iff_mem]
  rw [mem,mem,row]
  simp [(Fact.out : p.Prime).ne_zero]

private theorem marked_row_unique (τ : P.E s →+* ℂ)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    {i j : Fin r} (hi : ∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ i.val)
    (hj : ∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ j.val) : i = j := by
  by_contra ne
  obtain ⟨u,ord⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := 𝔉ˣ)).mp inferInstance
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (u : 𝔉)
  have sep := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr
    (unit_sub_of_tame_generator card (cmPrimeResidue p τ₀) χ lift u ord i j ne)
  rw [map_sub,map_pow,map_pow,lift] at sep
  apply sep
  apply sub_eq_zero.mpr
  simpa only [reducedCMEmbedding,RingHom.comp_apply,ha] using (hi a).symm.trans (hj a)

private theorem map_eigencolumns {R K α β : Type} [CommRing R] [CommRing K]
    [Fintype α] [Fintype β] [DecidableEq β] (f : R →+* K)
    (A : Matrix α α R) (v : β → α → R) (c : β → R) (eig : ∀ l, A *ᵥ v l = c l • v l) :
    let V : Matrix α β K := fun i l ↦ f (v l i)
    A.map f * V = V * diagonal (f ∘ c) := by
  intro V
  apply Matrix.ext
  intro i l
  rw [mul_diagonal,mul_comm (V i l)]
  have eq := congrArg (fun t : α → R ↦ f (t i)) (eig l)
  change (∑ x, f (A i x) * f (v l x)) = f (c l) * f (v l i)
  simpa only [mulVec,dotProduct,Pi.smul_apply,smul_eq_mul,map_mul,map_sum] using eq

open scoped Classical in
/-- One label for each CM mark, read on the full order, together with both
diagonal actions on the very same matrix of primitive tangent columns. -/
def HasMarkedEigenbasis [DecidableEq ι] (τ₀ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) 𝒱)
    (m : 𝓞 (P.E s) → Matrix ι ι 𝒱)
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (v : InfinitePlace (P.E s) → ι → 𝒱) (r : ℕ+) : Prop :=
  let V : Matrix ι (InfinitePlace (P.E s)) ℂ_[p] := fun i l ↦ ιₚ (v l i : ℂ)
  ∃ (W : Matrix (InfinitePlace (P.E s)) ι ℂ_[p]) (lab : InfinitePlace (P.E s) → Option (Fin r)),
    V * W = 1 ∧ W * V = 1 ∧
    (∀ l k, lab l = some k ↔ ∀ a, reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p τ₀ a ^ p ^ k.val) ∧
    (∀ a, (m a).map (ιₚ.comp embValRing.subtype) * V = V * diagonal (fun l : InfinitePlace (P.E s) ↦ ιₚ (Φ l (a : P.E s)))) ∧
    (∀ u, Matrix.of (fun i j ↦ ((coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i)) : 𝒟) : ℂ_[p])) * V =
      V * diagonal (fun l ↦ (lab l).elim 0 (fun k ↦ ιₚ (χ u : ℂ) ^ p ^ k.val))) ∧
    ∀ (π : 𝓞 (P.E s)), π ∈ (placeOfEmb (ιₚ.comp τ₀)).asIdeal → π ∉ (placeOfEmb (ιₚ.comp τ₀)).asIdeal ^ 2 →
      ∀ l, lab l ≠ none → ‖ιₚ (Φ l π)‖ = (p : ℝ) ^ (-(1 / ((placeOfEmb (ιₚ.comp τ₀)).asIdeal.ramificationIdx ℤ : ℝ)))

theorem hasMarkedEigenbasis [DecidableEq ι]
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)}
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    (D : (InfinitePlace (P.E s) × Unit → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (v : InfinitePlace (P.E s) → ι → 𝒱) (c : InfinitePlace (P.E s) → ℂ) (nz : ∀ l, c l ≠ 0)
    (read : ∀ l, D (Pi.single (l,()) (c l)) = (algebraMap 𝒱 ℂ) ∘ v l)
    (eig : ∀ l a, m a *ᵥ v l = integralCMEmbedding p (Φ l) a • v l)
    (tame : ∀ l, HasMarkedTameLinearPart r τ₀ (Φ l) χ (v l) L) : HasMarkedEigenbasis τ₀ χ m L v r := by
  classical
  let := geometricChartAlgebra p
  let row (l : InfinitePlace (P.E s)) (k : Fin r) := ∀ a, reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p τ₀ a ^ p ^ k.val
  let lab (l : InfinitePlace (P.E s)) := if h : ∃ k, row l k then some h.choose else none
  have test (l k) : lab l = some k ↔ row l k := by
    dsimp only [lab]
    split_ifs with h
    · rw [Option.some.injEq]
      exact ⟨fun eq ↦ eq ▸ h.choose_spec,fun hk ↦ marked_row_unique (Φ l) card lift h.choose_spec hk⟩
    · constructor
      · intro impossible; cases impossible
      · intro hk; exact (h ⟨_,hk⟩).elim
  obtain ⟨W,left,right⟩ := exists_inverse_marked_columns (p := p) D _ c nz read
  refine ⟨W,lab,left,right,test,fun a ↦ map_eigencolumns (ιₚ.comp embValRing.subtype) (m a) v
    (fun l ↦ integralCMEmbedding p (Φ l) a) (fun l ↦ eig l a),?_,?_⟩
  · intro u
    let E : Matrix ι ι 𝒟 := fun i j ↦ coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i))
    let col l := algebraMap 𝒱 𝒟 ∘ v l
    let ev l : 𝒟 := (lab l).elim 0 fun k ↦ algebraMap 𝒱 𝒟 (χ u ^ p ^ k.val)
    have eq (l) : E *ᵥ col l = ev l • col l := by
      cases h : lab l with
      | some k => simpa only [ev,h,Option.elim_some] using ((tame l).2 u).2 k.val ((test l k).mp h)
      | none =>
        have away : placeOfEmb (ιₚ.comp (Φ l)) ≠ 𝓌 := by
          intro atw
          obtain ⟨k,hk⟩ := (tame l).1 atw
          simpa only [h,reduceCtorEq] using (test l k).mpr hk
        simpa only [ev,h,Option.elim_none,zero_smul] using ((tame l).2 u).1 away
    have mat := map_eigencolumns (valRingCp p).subtype E col ev eq
    have eval (l) : ((ev l : 𝒟) : ℂ_[p]) = (lab l).elim 0 (fun k ↦ ιₚ (χ u : ℂ) ^ p ^ k.val) := by
      cases h : lab l with
      | none => simp [ev,h]
      | some k => simp only [ev,h,Option.elim_some,map_pow]; rfl
    have hs : (valRingCp p).subtype ∘ ev = (fun l ↦ (lab l).elim 0 (fun k ↦ ιₚ (χ u : ℂ) ^ p ^ k.val)) := funext eval
    rw [hs] at mat
    exact mat
  · intro π mem first l hl
    obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp hl
    have same := place_eq_of_reduced_row (Φ l) k.val ((test l k).mp hk)
    have val := logb_norm_uniformizer (ιₚ.comp (Φ l)) π (same ▸ mem) (same ▸ first)
    rw [same] at val
    have hpp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have nzπ : π ≠ 0 := fun eq ↦ first (eq ▸ Ideal.zero_mem _)
    have nz : ιₚ (Φ l π) ≠ 0 := (map_ne_zero ιₚ).mpr ((map_ne_zero (Φ l)).mpr ((IsFractionRing.injective (𝓞 (P.E s)) (P.E s)).ne nzπ))
    rw [← val,neg_neg,RingHom.comp_apply,Real.rpow_logb (zero_lt_one.trans hpp) hpp.ne' (norm_pos_iff.mpr nz)]

/-- Exact eigenfunctions on the ambient completed chart. Their global
order translates on every reading of this immersion are the translates
of the given finite-algebra generators, including at the detecting point. -/
def IsTameKernelLiftFamily (τ₀ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) 𝒱) (x : Fin r → B)
    (j : specOver 𝒱 B ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  let w' := placeOfEmb (ιₚ.comp τ₀)
  IsTameChartAction hY p w' L ∧
    (∀ i, constantCoeff (H i) = 0) ∧
    (∀ i u, L u (H i) = algebraMap 𝒱 𝒟 ((χ ^ p ^ i.val) u) • H i) ∧
    ∀ (e : ΠD →ₐ[𝒟] 𝒟) (g : B →ₐ[𝒱] 𝒟),
      specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map g ≫ j →
      (∀ i, e (H i) = g (x i)) ∧
      (∀ l : ι, e (L 1 (MvPowerSeries.X l)) = e (MvPowerSeries.X l)) ∧
      ∀ b : 𝓞 (P.E s), ∀ i, e (formalOrderPullback hY 𝒟 b (H i)) =
        algebraMap 𝒱 𝒟 ((χ ^ p ^ i.val) (Ideal.Quotient.mk w'.asIdeal b)) * g (x i)

/-- The projected lifts agree with the finite-algebra generators on every
test algebra factoring through a finite mixed jet, including tangent tests
in characteristic p. Their joint vanishing detects the zero kernel point. -/
def ReadsTameKernelJets (x : Fin r → B) (j : specOver (embValRing (p := p)) B ⟶ A)
    (Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A)
    (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  ∀ (C : Type) [CommRing C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C]
    (e : ΠD →ₐ[𝒟] C) (g : B →ₐ[𝒱] C),
    (∃ n, ∀ F ∈ jetIdeal (Ideal.span {(p : 𝒟)}) n, e F = 0) →
    specOver.map ((e.restrictScalars 𝒱).comp chartCoefficientMap) ≫ Y = specOver.map g ≫ j →
    (∀ i, e (H i) = g (x i)) ∧ ((∀ i, e (H i) = 0) → specOver.map g ≫ j = 0)

private theorem IsFundamentalCoordinateSystem.algHom_ext
    (coords : IsFundamentalCoordinateSystem p χ x δ) {C : Type} [CommRing C] [Algebra 𝒱 C]
    (f g : B →ₐ[𝒱] C) (same : ∀ i, f (x i) = g (x i)) : f = g := by
  obtain ⟨φ,hφ⟩ := coords.2
  let q := Ideal.Quotient.mkₐ 𝒱 (Ideal.span (Set.range fun i : Fin r ↦
    MvPolynomial.X i ^ p - MvPolynomial.C (δ i) * MvPolynomial.X (i + 1)))
  have eq : (f.comp φ.toAlgHom).comp q = (g.comp φ.toAlgHom).comp q := by
    apply MvPolynomial.algHom_ext
    intro i
    change f (φ (Ideal.Quotient.mk _ (MvPolynomial.X i))) = g (φ (Ideal.Quotient.mk _ (MvPolynomial.X i)))
    rw [hφ,same]
  ext1 y
  obtain ⟨z,rfl⟩ := φ.surjective y
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun eq z

set_option maxHeartbeats 450000 in
/-- Raynaud's fundamental character is preserved by lifting the actual
kernel generators to the ambient completed chart and taking their tame
character projectors there. -/
theorem IsRaynaudPrimeKernel.exists_tameKernelLiftFamily
    (kernel : IsRaynaudPrimeKernel A 𝓌 p (cmPrimeResidue p τ₀) B j)
    (coords : IsFundamentalCoordinateSystem p χ x δ)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {d : ℕ} (dim : SmoothOfRelativeDimension d A.hom) :
    ∃ (L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)) (H : Fin r → ΠD), IsTameKernelLiftFamily τ₀ χ x j hY L H ∧ ReadsTameKernelJets x j Y H := by
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  let := kernel.2.2.1
  let := kernel.2.2.2.1
  let := affineBialgebra 𝒱 B
  let V := affineVectorSpaceAction (F := 𝔉) 𝒱 B
  have small (e : ΠD →ₐ[𝒟] 𝒟) (i : ι) : e (MvPowerSeries.X i) ∈ (Ideal.span {(p : 𝒟)}).radical :=
    span_p_radical_of_small _ (lt_of_le_of_ne (e (MvPowerSeries.X i)).property
      (fun h ↦ not_isUnit_eval_X e i (New.isUnit_integer_iff_norm_eq_one.mpr h)))
  let σ := formalOrderPullback hY 𝒟
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let ψ (i : Fin r) := (χ ^ p ^ i.val).ringHomComp (algebraMap 𝒱 𝒟)
  have unit : IsUnit (Fintype.card 𝔉ˣ : 𝒱) := isUnit_card_units_of_embedding (cmPrimeResidue p τ₀)
  have hq : IsUnit ((Fintype.card 𝔉 : 𝒱) - 1) := _root_.Raynaud.card_units_cast 𝔉 𝒱 ▸ unit
  have mem (i : Fin r) : x i ∈ V.component (χ ^ p ^ i.val) := by
    rw [coords.1 i]
    exact Submodule.mem_span_singleton_self _
  have aug (i : Fin r) : affineCounit 𝒱 B (x i) = 0 := ((V.mem_component_iff hq).mp (mem i)).1
  have eig (i : Fin r) (u : 𝔉) : affineScalar 𝒱 B u (x i) = (χ ^ p ^ i.val) u • x i :=
    V.act_apply_of_mem hq (mem i) u
  obtain ⟨L,hL⟩ := exists_tameChartAction (D := 𝒟) hY p 𝓌 dim (natCast_mem_placeOfEmb _)
  obtain ⟨W,h,_,_,restrict⟩ := RepresentsIdealKernel.exists_function_series
    (Y := Y) kernel.2.2.2.2.1 hY.2.1 x aug
  let Z (i : Fin r) := c (PointFn.ofSection (h i) _ Y.left)
  let H (i : Fin r) := tameProjection L (ψ i) (Z i)
  have shifted {C : Type} [CommRing C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C]
      (e : ΠD →ₐ[𝒟] C) (g : B →ₐ[𝒱] C)
      (joint : specOver.map ((e.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j) (b : 𝓞 (P.E s)) :
      specOver.map ((((e.comp (σ b)).restrictScalars 𝒱).comp c)) ≫ Y =
        specOver.map (g.comp (affineScalar 𝒱 B (Ideal.Quotient.mk (𝓌).asIdeal b))) ≫ j := by
    let q := (e.restrictScalars 𝒱).comp c
    let ρ := substAlgHom (R := 𝒱) (hY.2.2.2 b).choose
    have eq : ((e.comp (σ b)).restrictScalars 𝒱).comp c = q.comp ρ :=
      AlgHom.ext fun G ↦ congrArg e (formalOrderPullback_map hY 𝒟 b G)
    rw [eq,← specOver.map_comp,Category.assoc,(hY.2.2.2 b).choose_spec,ModuleObj.comp_smul,
      show specOver.map q ≫ Y = _ from joint,← specOver.map_comp,Category.assoc,spec_affineScalar,
      ← Category.assoc,ModuleObj.comp_smul,Category.comp_id]
    exact (kernel.2.2.2.2.2.2.1 _ b _).symm
  have uniform {C : Type} [CommRing C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C]
      (e : ΠD →ₐ[𝒟] C) (g : B →ₐ[𝒱] C)
      (joint : specOver.map ((e.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j)
      (resolve : ∀ (u : 𝔉) (F : ΠD) (v : C),
        (∀ b : 𝓞 (P.E s), Ideal.Quotient.mk (𝓌).asIdeal b = u → e (σ b F) = v) → e (L u F) = v)
      (i : Fin r) : e (H i) = g (x i) := by
    have read (u : 𝔉) : e (L u (Z i)) = ψ i u • g (x i) := by
      apply resolve
      intro b hb
      let g' := g.comp (affineScalar 𝒱 B (Ideal.Quotient.mk (𝓌).asIdeal b))
      have out := (restrict C g' (((e.comp (σ b)).restrictScalars 𝒱).comp c) (shifted e g joint b)).1 i
      change e (σ b (Z i)) = g (affineScalar 𝒱 B (Ideal.Quotient.mk (𝓌).asIdeal b) (x i)) at out
      rw [hb,eig,map_smul] at out
      change e (σ b (Z i)) = algebraMap 𝒱 𝒟 ((χ ^ p ^ i.val) u) • g (x i)
      simpa only [IsScalarTower.algebraMap_smul] using out
    apply evaluate_tameProjection_smul L (ψ i) (by simpa using unit.map (algebraMap 𝒱 𝒟)) _ e _ _ (fun u ↦ read u)
    simpa [_root_.Raynaud.apply_zero] using read 0
  have atIntegral (e : ΠD →ₐ[𝒟] 𝒟) (g : B →ₐ[𝒱] 𝒟)
      (he : specOver.map ((e.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j) :=
    uniform e g he (hL.evaluate (hY := hY) (p := p) (w := 𝓌) e.toRingHom (small e))
  have origin : specOver.map (((seriesOrigin (R := 𝒟) (ι := ι)).restrictScalars 𝒱).comp c) ≫ Y =
      specOver.map ((Algebra.ofId 𝒱 𝒟).comp (affineCounit 𝒱 B)) ≫ j := by
    have eq : ((seriesOrigin (R := 𝒟) (ι := ι)).restrictScalars 𝒱).comp c =
        (Algebra.ofId 𝒱 𝒟).comp (seriesOrigin (R := 𝒱)) := AlgHom.ext fun G ↦ constantCoeff_map (algebraMap 𝒱 𝒟) G
    rw [eq,← specOver.map_comp,Category.assoc,hY.2.1,comp_zero,← specOver.map_comp,
      Category.assoc,spec_affineCounit]
    simp
  refine ⟨L,H,⟨hL,fun i ↦ (atIntegral _ _ origin i).trans (by simp [aug]),fun i u ↦ ?_,
    fun e g joint ↦ ⟨atIntegral e g joint,fun l ↦ ?_,fun b i ↦ ?_⟩⟩,?_⟩
  · by_cases hu : u = 0
    · subst u
      simpa [_root_.Raynaud.apply_zero] using tameProjection_complement L (ψ i) (Z i)
    · exact tameProjection_eigen L (ψ i) (Z i) (Units.mk0 u hu)
  · refine hL.evaluate (hY := hY) (p := p) (w := 𝓌) e.toRingHom (small e) 1 (MvPowerSeries.X l) _ ?_
    intro b hb
    let q := (e.restrictScalars 𝒱).comp c
    have same : b • (specOver.map q ≫ Y) = (1 : 𝓞 (P.E s)) • (specOver.map q ≫ Y) := by
      rw [one_smul,show specOver.map q ≫ Y = _ from joint,← kernel.2.2.2.2.2.2.1, hb,one_smul]
    rw [formalOrderPullback_X]
    change q (parameterValue z (b • Y) l) = e (MvPowerSeries.X l)
    rw [scalar_parameters_pull hY q, same,← scalar_parameters_pull hY q 1,one_smul,hY.2.2.1]
    exact congrArg e (MvPowerSeries.map_X (algebraMap 𝒱 𝒟) l)
  · have read := atIntegral _ _ (shifted e g joint b) i
    change e (σ b (H i)) = g (affineScalar 𝒱 B _ (x i)) at read
    rw [eig,map_smul,Algebra.smul_def] at read
    exact read

  · intro C _ _ _ _ e g jet he
    obtain ⟨n,hn⟩ := jet
    have values := uniform e g he (hL.evaluate_jet (hY := hY) (p := p) (w := 𝓌) e.toRingHom hn)
    refine ⟨values,fun vanish ↦ ?_⟩
    let counit := (Algebra.ofId 𝒱 C).comp (affineCounit 𝒱 B)
    have same : g = counit := coords.algHom_ext _ _ fun i ↦ by
      rw [← values,vanish]
      simp [counit,aug]
    rw [same,show specOver.map counit = _ from (specOver.map_comp _ _).symm,Category.assoc,spec_affineCounit]
    simp

/-- The actual ambient gradients distinguish the tangent vectors killed by
the prime ideal, after any characteristic-p coefficient extension. -/
def SeparatesPrimeKernelTangents (I : Ideal (𝓞 (P.E s)))
    (m : 𝓞 (P.E s) → Matrix ι ι (embValRing (p := p))) (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  ∀ (C : Type) [CommRing C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C],
    (p : C) = 0 → ∀ v : ι → C, (∀ a ∈ I, (m a).map (algebraMap 𝒱 C) *ᵥ v = 0) →
    (∀ k, ∑ i, algebraMap 𝒟 C (coeff (Finsupp.single i 1) (H k)) * v i = 0) → v = 0

omit [AddObj (specOver (embValRing (p := p)) B)] in
/-- Lift a vector in the common nullspace of the ideal matrices to the
actual kernel over dual numbers and read its Raynaud generators there. -/
theorem ReadsTameKernelJets.separates {H : Fin r → ΠD}
    (jets : ReadsTameKernelJets x j Y H) (center : ∀ k, constantCoeff (H k) = 0)
    {I : Ideal (𝓞 (P.E s))} (rep : RepresentsIdealKernel I j)
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) : SeparatesPrimeKernelTangents I m H := by
  let := geometricChartAlgebra p
  intro C _ _ _ _ hp v inKer zero
  let Q := TrivSqZeroExt C C
  obtain ⟨e,vars,jet,linear⟩ := exists_firstOrderReading (R := 𝒟) p hp v
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let q := (e.restrictScalars 𝒱).comp c
  let y := specOver.map q ≫ Y
  have tors : y ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ I := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    apply (scalar_chart_eq_zero_iff hY q a.val).mpr
    intro i
    change e ((parameterValue z (a.val • Y) i).map (algebraMap 𝒱 𝒟)) = 0
    rw [← formalOrderPullback_X hY,linear _ (formalOrderPullback_center hY 𝒟 _ _)]
    simp only [formalOrderPullback_X,coeff_map,coeff_scalar_parameter chart hY,← IsScalarTower.algebraMap_apply]
    exact congrArg TrivSqZeroExt.inr (congrFun (inKer a.val a.property) i)
  obtain ⟨b,hb⟩ := (rep y).mpr tors
  obtain ⟨g,rfl⟩ : ∃ g : B →ₐ[𝒱] Q, specOver.map g = b := specOver.map_bijective.surjective b
  have vanish (k : Fin r) : e (H k) = 0 := by
    rw [linear _ (center k),zero]
    rfl
  have yzero := (jets Q e g ⟨2,jet⟩ hb.symm).2 vanish
  have kill : (1 : 𝓞 (P.E s)) • y = 0 := by rw [one_smul,← hb,yzero]
  have all := (scalar_chart_eq_zero_iff hY q 1).mp kill
  funext i
  have eq := all i
  rw [one_smul,hY.2.2.1] at eq
  change e (MvPowerSeries.map (algebraMap 𝒱 𝒟) (MvPowerSeries.X i)) = 0 at eq
  rw [map_X,vars] at eq
  exact congrArg TrivSqZeroExt.snd eq

omit [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)] in
/-- The gradient of each projected coordinate is the corresponding integral
tame eigenrow, functorially in the coefficient map. -/
theorem IsTameKernelLiftFamily.gradient_eigen
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD}
    (family : IsTameKernelLiftFamily τ₀ χ x j hY L H) {C : Type} [CommRing C]
    (φ : 𝒟 →+* C) (u : 𝔉ˣ) (k : Fin r) :
    letI := geometricChartAlgebra p
    let g := fun i ↦ φ (coeff (Finsupp.single i 1) (H k))
    let E : Matrix ι ι C := fun i j ↦ φ (coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i)))
    g ᵥ* E = φ (algebraMap 𝒱 𝒟 (χ u ^ p ^ k.val)) • g := by
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  funext i
  have chain := coeff_linear_pullback (L u) (family.1.center (hY := hY) (p := p) (w := 𝓌) u) (H k) i
  rw [family.2.2.1,MulChar.pow_apply_coe,map_smul] at chain
  simpa only [vecMul,dotProduct,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] using congrArg φ chain.symm

omit [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)] in
/-- The lifted generator of the marked character has unit differential on
the actual primitive column. This follows by testing that column in the
residue-field tangent of the finite kernel. -/
theorem IsTameKernelLiftFamily.unit_marked_gradient {m : 𝓞 (P.E s) → Matrix ι ι 𝒱}
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD}
    (family : IsTameKernelLiftFamily τ₀ χ x j hY L H)
    (sep : SeparatesPrimeKernelTangents (𝓌).asIdeal m H)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    (τ : P.E s →+* ℂ) (v : ι → 𝒱) {b : ι} (prim : v b = 1)
    (eig : ∀ a, m a *ᵥ v = integralCMEmbedding p τ a • v) (tame : HasMarkedTameLinearPart r τ₀ τ χ v L)
    (k : Fin r) (row : ∀ a, reducedCMEmbedding p τ a = reducedCMEmbedding p τ₀ a ^ p ^ k.val) :
    letI := geometricChartAlgebra p
    IsUnit (∑ i, coeff (Finsupp.single i 1) (H k) * algebraMap 𝒱 𝒟 (v i)) := by
  classical
  let := geometricChartAlgebra p
  let K := IsLocalRing.ResidueField 𝒟
  let ρ := IsLocalRing.residue 𝒟
  let f := ρ.comp (algebraMap 𝒱 𝒟)
  let : Algebra 𝒱 K := f.toAlgebra
  let : IsScalarTower 𝒱 𝒟 K := .of_algebraMap_eq' rfl
  let V := f ∘ v
  let G (s : Fin r) (i : ι) := ρ (coeff (Finsupp.single i 1) (H s))
  have hp : (p : K) = 0 := by
    rw [← map_natCast ρ]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (fun h ↦
      (New.norm_p_lt_one (p := p) (F := ℂ_[p])).ne (New.isUnit_integer_iff_norm_eq_one.mp h))
  have same := place_eq_of_reduced_row τ k.val row
  have kill (a : 𝓞 (P.E s)) (ha : a ∈ (𝓌).asIdeal) : (m a).map f *ᵥ V = 0 := by
    have small := (mem_placeOfEmb (ιₚ.comp τ) a).mp (same ▸ ha)
    have z : f (integralCMEmbedding p τ a) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr (fun h ↦ small.ne (New.isUnit_integer_iff_norm_eq_one.mp h))
    funext i
    change ((m a).map f *ᵥ (f ∘ v)) i = 0
    rw [← f.map_mulVec,eig,Pi.smul_apply,smul_eq_mul,map_mul,z,zero_mul]
  obtain ⟨u,ord⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := 𝔉ˣ)).mp inferInstance
  let J : Matrix ι ι 𝒟 := fun i j ↦ coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i))
  let μ (s : Fin r) := f (χ u ^ p ^ s.val)
  have ev : J.map ρ *ᵥ V = μ k • V := by
    funext i
    change (J.map ρ *ᵥ (ρ ∘ (algebraMap 𝒱 𝒟 ∘ v))) i = _
    rw [← ρ.map_mulVec,((tame.2 u).2 k.val row),Pi.smul_apply,smul_eq_mul,map_mul]
    rfl
  have off (s : Fin r) (ne : s ≠ k) : G s ⬝ᵥ V = 0 := by
    have roweig : G s ᵥ* J.map ρ = μ s • G s := family.gradient_eigen ρ u s
    have distinct : μ s - μ k ≠ 0 := by
      rw [show μ s - μ k = f (χ u ^ p ^ s.val - χ u ^ p ^ k.val) from (map_sub f _ _).symm]
      exact ((unit_sub_of_tame_generator card (cmPrimeResidue p τ₀) χ lift u ord s k ne).map f).ne_zero
    have eq := dotProduct_mulVec (G s) (J.map ρ) V
    rw [roweig,ev,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at eq
    exact (mul_eq_zero.mp (show (μ s - μ k) * (G s ⬝ᵥ V) = 0 by rw [sub_mul,eq,sub_self])).resolve_left distinct
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  intro zero
  have allzero (s : Fin r) : G s ⬝ᵥ V = 0 := by
    by_cases eq : s = k
    · subst s; simpa only [G,V,f,dotProduct,Function.comp_apply,RingHom.comp_apply,map_sum,map_mul] using zero
    · exact off s eq
  have bad := congrFun (sep K hp V kill allzero) b
  simp [V,prim] at bad

/-- The gradients and their successive uniformizer translates, restricted
to the actual tame eigenspace, give its coordinates over each residue field. -/
def IsResidueCyclicChart (τ₀ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) 𝒱)
    (m : 𝓞 (P.E s) → Matrix ι ι (embValRing (p := p))) (a : 𝓞 (P.E s))
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  let w' := placeOfEmb (ιₚ.comp τ₀)
  let F := 𝓞 (P.E s) ⧸ w'.asIdeal
  let u := Ideal.Quotient.mk w'.asIdeal a
  ∀ (C : Type) [Field C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C], (p : C) = 0 →
    let E : Matrix ι ι C := fun i j ↦ algebraMap 𝒟 C (coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i)))
    let M := (m (a ^ Fintype.card Fˣ - 1)).map (algebraMap 𝒱 C)
    ∀ k : Fin r, let S := Module.End.eigenspace E.mulVecLin (algebraMap 𝒱 C (χ u ^ p ^ k.val))
      ∃ b : S ≃ₗ[C] (Fin (Module.finrank C S) → C), ∀ v i, b v i =
        (fun j ↦ algebraMap 𝒟 C (coeff (Finsupp.single j 1) (H k))) ⬝ᵥ ((M ^ i.val) *ᵥ v.val)

omit [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)] in
theorem IsTameKernelLiftFamily.residueCyclicChart
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD}
    (family : IsTameKernelLiftFamily τ₀ χ x j hY L H) (sep : SeparatesPrimeKernelTangents (𝓌).asIdeal m H)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    (a : 𝓞 (P.E s)) (u : 𝔉ˣ) (hu : Ideal.Quotient.mk (𝓌).asIdeal a = u) (ord : orderOf u = Nat.card 𝔉ˣ)
    (mem : a ^ Fintype.card 𝔉ˣ - 1 ∈ (𝓌).asIdeal)
    (relations : chartIdealRelations (𝓌).asIdeal m = Submodule.span 𝒱 (Set.range (m (a ^ Fintype.card 𝔉ˣ - 1)))) :
    IsResidueCyclicChart τ₀ χ m a L H := by
  classical
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  intro C _ _ _ _ hp
  dsimp only
  rw [hu]
  let M := (m (a ^ Fintype.card 𝔉ˣ - 1)).map (algebraMap 𝒱 C)
  let E : Matrix ι ι C := fun i j ↦ algebraMap 𝒟 C (coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i)))
  let G : Matrix (Fin r) ι C := fun k j ↦ algebraMap 𝒟 C (coeff (Finsupp.single j 1) (H k))
  let μ (k : Fin r) := algebraMap 𝒱 C (χ u ^ p ^ k.val)
  obtain ⟨comm,nil⟩ := family.1.nilpotent_supported_jacobian (hY := hY) (p := p) (w := 𝓌)
    chart (algebraMap 𝒟 C) hp mem u
  rw [← IsScalarTower.algebraMap_eq 𝒱 𝒟 C] at comm nil
  have eigen (k : Fin r) : G k ᵥ* E = μ k • G k := by
    simpa only [μ,IsScalarTower.algebraMap_apply 𝒱 𝒟 C] using family.gradient_eigen (algebraMap 𝒟 C) u k
  have dist : Function.Injective μ := by
    intro i j equal
    by_contra ne
    have unit := (unit_sub_of_tame_generator card (cmPrimeResidue p τ₀) χ lift u ord i j ne).map (algebraMap 𝒱 C)
    rw [map_sub,show algebraMap 𝒱 C (χ u ^ p ^ i.val) = _ from equal,sub_self] at unit
    exact not_isUnit_zero unit
  intro k
  apply character_iterates_equiv M E G μ comm nil eigen dist _ k
  · exact ((u.isUnit.map χ.toMonoidHom).pow _ |>.map (algebraMap 𝒱 C)).ne_zero
  · intro v hπ hG
    exact sep C hp v (fun _ ha ↦ mulVec_eq_zero_of_chartIdealRelations relations v hπ ha) (fun i ↦ congrFun hG i)

/-- The specified cyclic rows split the supported integral cotangent module.
The length of each block is read off the corresponding residue eigenspace. -/
def HasIntegralCyclicInverse (τ₀ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) 𝒱)
    (m : 𝓞 (P.E s) → Matrix ι ι (embValRing (p := p))) (a : 𝓞 (P.E s))
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  let F := 𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal
  let u := Ideal.Quotient.mk (placeOfEmb (ιₚ.comp τ₀)).asIdeal a
  let K := IsLocalRing.ResidueField 𝒟
  let ρ := IsLocalRing.residue 𝒟
  let E : Matrix ι ι K := fun i j ↦ ρ (coeff (Finsupp.single j 1) (L u (MvPowerSeries.X i)))
  let d (k : Fin r) := Module.finrank K (Module.End.eigenspace E.mulVecLin
    (ρ (algebraMap 𝒱 𝒟 (χ u ^ p ^ k.val))))
  let M := (m (a ^ Fintype.card Fˣ - 1)).map (algebraMap 𝒱 𝒟)
  let U : Matrix (Σ k, Fin (d k)) ι 𝒟 := fun t ↦ (fun j ↦ coeff (Finsupp.single j 1) (H t.1)) ᵥ* M ^ t.2.val
  ∃ V : Matrix ι (Σ k, Fin (d k)) 𝒟, U * V = 1 ∧ V * U =
    (fun i j ↦ coeff (Finsupp.single j 1) (L 1 (MvPowerSeries.X i))) ∧
    ∀ ℓ : ι → 𝒟, ∃ (c : Fin r → 𝒟) (t : ι → 𝒟),
      ℓ = (∑ k, c k • fun j ↦ coeff (Finsupp.single j 1) (H k)) + t ᵥ* M

omit [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)] in
theorem IsTameKernelLiftFamily.integralCyclicInverse
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y} {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD}
    (family : IsTameKernelLiftFamily τ₀ χ x j hY L H)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    (a : 𝓞 (P.E s)) (u : 𝔉ˣ) (hu : Ideal.Quotient.mk (𝓌).asIdeal a = u) (ord : orderOf u = Nat.card 𝔉ˣ)
    (mem : a ^ Fintype.card 𝔉ˣ - 1 ∈ (𝓌).asIdeal)
    (relations : chartIdealRelations (𝓌).asIdeal m = Submodule.span 𝒱 (Set.range (m (a ^ Fintype.card 𝔉ˣ - 1))))
    (sep : SeparatesPrimeKernelTangents (𝓌).asIdeal m H) (cyclic : IsResidueCyclicChart τ₀ χ m a L H) :
    HasIntegralCyclicInverse τ₀ χ m a L H := by
  classical
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  let K := IsLocalRing.ResidueField 𝒟
  let ρ := IsLocalRing.residue 𝒟
  let f := ρ.comp (algebraMap 𝒱 𝒟)
  let : Algebra 𝒱 K := f.toAlgebra
  let : IsScalarTower 𝒱 𝒟 K := .of_algebraMap_eq' rfl
  let n := Fintype.card 𝔉ˣ
  let M := (m (a ^ n - 1)).map (algebraMap 𝒱 𝒟)
  let G : Matrix (Fin r) ι 𝒟 := fun k j ↦ coeff (Finsupp.single j 1) (H k)
  let J := family.1.jacobianAction (hY := hY) (p := p) (w := 𝓌) (RingHom.id 𝒟)
  let B := family.1.jacobianAction (hY := hY) (p := p) (w := 𝓌) ρ
  let mK := M.map ρ
  let μ (k : Fin r) := f (χ u ^ p ^ k.val)
  let d (k : Fin r) := Module.finrank K (Module.End.eigenspace (B u).mulVecLin (μ k))
  let U : Matrix (Σ k, Fin (d k)) ι 𝒟 := fun t ↦ G t.1 ᵥ* (M ^ t.2.val)
  have hp : (p : K) = 0 := by
    rw [← map_natCast ρ]
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    exact fun h ↦ (New.norm_p_lt_one (p := p) (F := ℂ_[p])).ne (New.isUnit_integer_iff_norm_eq_one.mp h)
  have hM : mK = (m (a ^ n - 1)).map (algebraMap 𝒱 K) := rfl
  have ep : (B u) ^ n = B 1 := by
    change (B u) ^ Fintype.card 𝔉ˣ = _
    rw [Fintype.card_units]
    exact (tame_action_powers B u).1
  have eig (k : Fin r) : (G.map ρ) k ᵥ* B u = μ k • (G.map ρ) k := family.gradient_eigen ρ u k
  have root (k : Fin r) : μ k ^ n = 1 := by
    have un : (u : 𝔉) ^ n = 1 := congrArg Units.val (pow_card_eq_one (x := u))
    change f (χ u ^ p ^ k.val) ^ n = _
    rw [← map_pow,← pow_mul,Nat.mul_comm,pow_mul,← map_pow,un,map_one,one_pow,map_one]
  have unit (k : Fin r) : μ k ≠ 0 := ((u.isUnit.map χ.toMonoidHom).pow _ |>.map f).ne_zero
  have hn : (n : K) ≠ 0 := by
    have h := (isUnit_card_units_of_embedding (cmPrimeResidue p τ₀)).map f
    simpa only [map_natCast] using h.ne_zero
  have dist : Function.Injective μ := by
    intro k l eq
    by_contra ne
    have h := (unit_sub_of_tame_generator card (cmPrimeResidue p τ₀) χ lift u ord k l ne).map f
    rw [map_sub,show f (χ u ^ p ^ k.val) = _ from eq,sub_self] at h
    exact not_isUnit_zero h
  have nil (v : 𝔉) := family.1.nilpotent_supported_jacobian (hY := hY) (p := p) (w := 𝓌) chart ρ hp mem v
  have commute (v : 𝔉) : Commute mK (B v) := (nil v).1
  have full := separates_uniformizer_iterates mK (B 1) (G.map ρ) (commute 1) (nil 1).2
    (fun v hπ hG ↦ sep K hp v (fun _ ha ↦ mulVec_eq_zero_of_chartIdealRelations relations v (hM ▸ hπ) ha)
      fun i ↦ congrFun hG i)
  have coord := cyclic K hp
  dsimp only at coord
  rw [hu] at coord
  have idem : J 1 * J 1 = J 1 := by rw [← map_mul,one_mul]
  have idemK : B 1 * B 1 = B 1 := by rw [← map_mul,one_mul]
  obtain ⟨V,lV,rV⟩ := exists_inverse_of_character_iterates mK (B u) (B 1) (G.map ρ) μ n hn ep
    (commute u) eig root unit dist full coord idemK
  have reduced : U.map ρ = (fun t : Σ k, Fin (d k) ↦ (G.map ρ) t.1 ᵥ* mK ^ t.2.val) := by
    ext t j
    change ρ ((G t.1 ᵥ* M ^ t.2.val) j) = _
    rw [ρ.map_vecMul]
    have pw : (M ^ t.2.val).map ρ = mK ^ t.2.val := (ρ.mapMatrix (m := ι)).map_pow M t.2.val
    rw [pw]
    rfl
  have sup : U * J 1 = U := by
    apply Matrix.ext
    intro t j
    have e := family.gradient_eigen (RingHom.id 𝒟) (1 : 𝔉ˣ) t.1
    change G t.1 ᵥ* J 1 = _ at e
    simp only [Units.val_one,map_one,one_pow,RingHom.id_apply,one_smul] at e
    have com := family.1.commute_global_jacobian (hY := hY) (p := p) (w := 𝓌) chart (a ^ n - 1) 1
    change Commute M (J 1) at com
    change ((G t.1 ᵥ* M ^ t.2.val) ᵥ* J 1) j = _
    rw [vecMul_vecMul,(com.pow_left _).eq,← vecMul_vecMul,e]
  dsimp only [HasIntegralCyclicInverse]
  rw [hu]
  have left : U.map ρ * V = 1 := by rw [reduced]; exact lV.trans (by ext i j; simp [Matrix.one_apply])
  have right : V * U.map ρ = (J 1).map ρ := by rw [reduced]; exact rV
  obtain ⟨W,hW,hP⟩ := lift_inverse_on_projector (J 1) U idem sup V left right
  refine ⟨W,hW,hP,fun ℓ ↦ row_presentation_of_residue_separation G M (fun v hπ hG ↦ ?_) ℓ⟩
  exact sep K hp v (fun _ ha ↦ mulVec_eq_zero_of_chartIdealRelations relations v (hM ▸ hπ) ha) (fun i ↦ congrFun hG i)

/-- One global representative of a uniformizer gives all ideal relations.
On the supported tangent in characteristic p finitely many consecutive
uniformizer translates of the actual Raynaud gradients separate vectors. -/
def HasUniformizerTangentTests (τ₀ : P.E s →+* ℂ)
    (χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) 𝒱)
    (m : 𝓞 (P.E s) → Matrix ι ι (embValRing (p := p)))
    (L : (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) →ₙ* (ΠD →ₐ[𝒟] ΠD))
    (H : Fin r → ΠD) : Prop :=
  letI := geometricChartAlgebra p
  let w' := placeOfEmb (ιₚ.comp τ₀)
  let F := 𝓞 (P.E s) ⧸ w'.asIdeal
  ∃ a : 𝓞 (P.E s), let π := a ^ Fintype.card Fˣ - 1
    orderOf (Ideal.Quotient.mk w'.asIdeal a) = Fintype.card Fˣ ∧
    π ∈ w'.asIdeal ∧ π ∉ w'.asIdeal ^ 2 ∧
    chartIdealRelations w'.asIdeal m = Submodule.span 𝒱 (Set.range (m π)) ∧ IsResidueCyclicChart τ₀ χ m a L H ∧
    HasIntegralCyclicInverse τ₀ χ m a L H ∧
    (∀ v : FinPlace (P.E s), v ≠ w' → (p : 𝓞 (P.E s)) ∈ v.asIdeal → a ∈ v.asIdeal) ∧
    ∀ (C : Type) [CommRing C] [Algebra 𝒱 C] [Algebra 𝒟 C] [IsScalarTower 𝒱 𝒟 C],
      (p : C) = 0 →
      let M := (m π).map (algebraMap 𝒱 C)
      let J : Matrix ι ι C := fun i j ↦ algebraMap 𝒟 C (coeff (Finsupp.single j 1) (L 1 (MvPowerSeries.X i)))
      let G : Matrix (Fin r) ι C := fun k i ↦ algebraMap 𝒟 C (coeff (Finsupp.single i 1) (H k))
      Commute M J ∧ IsNilpotent (M * J) ∧
      ∃ n : ℕ, ∀ v, J *ᵥ v = v → (∀ k < n, G *ᵥ ((M ^ k) *ᵥ v) = 0) → v = 0

omit [AddObj (specOver (embValRing (p := p)) B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver (embValRing (p := p)) B)] in
theorem SeparatesPrimeKernelTangents.hasUniformizerTangentTests
    {m : 𝓞 (P.E s) → Matrix ι ι 𝒱} (chart : IsLieChart A (𝟙 _) U z m)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)} {H : Fin r → ΠD} (family : IsTameKernelLiftFamily τ₀ χ x j hY L H)
    (card : Fintype.card 𝔉 = p ^ (r : ℕ)) (lift : ∀ t, IsLocalRing.residue 𝒱 (χ t) = cmPrimeResidue p τ₀ t)
    (sep : SeparatesPrimeKernelTangents (𝓌).asIdeal m H) :
    HasUniformizerTangentTests τ₀ χ m L H := by
  classical
  let := geometricChartAlgebra p
  let F := 𝓞 (P.E s) ⧸ (𝓌).asIdeal
  obtain ⟨u,ord⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Fˣ)).mp inferInstance
  let n := Fintype.card Fˣ
  have hn : (n : F) ≠ 0 := by
    rw [show (n : F) = (Fintype.card F : F) - 1 from _root_.Raynaud.card_units_cast F F,
      FiniteField.cast_card_eq_zero,zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  have hu : (u : F) ^ n = 1 := congrArg Units.val (pow_card_eq_one (x := u))
  obtain ⟨a,J,ha,fac,cop,mem,order,away⟩ := exists_tame_chart_lift (𝓌).asIdeal p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) (natCast_mem_placeOfEmb _) u n hn hu
  let π := a ^ n - 1
  let ρ : 𝓞 (P.E s) →+* Matrix ι ι 𝒱 := LinearMap.toMatrixAlgEquiv'.toRingHom.comp chart.tangentAction
  have same : (ρ : 𝓞 (P.E s) → Matrix ι ι 𝒱) = m := funext fun b ↦
    LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' (m b)
  have char : (p : IsLocalRing.ResidueField 𝒱) = 0 := by
    rw [← map_natCast (cmPrimeResidue p τ₀),← map_natCast (Ideal.Quotient.mk (𝓌).asIdeal),
      Ideal.Quotient.eq_zero_iff_mem.mpr (natCast_mem_placeOfEmb _),map_zero]
  have rows := chartIdealRelations_of_coprime_factor (𝓌).asIdeal J π fac p cop char ρ
  rw [same] at rows
  have cyclic := family.residueCyclicChart chart sep card lift a u ha ord mem rows
  refine ⟨a,?_,mem,order,rows,cyclic,family.integralCyclicInverse chart card lift a u ha ord mem rows sep cyclic,
    fun v ne hv ↦ away v.asIdeal inferInstance hv (fun eq ↦ ne (by ext; rw [eq])),?_⟩
  · rw [ha,orderOf_units,ord,Nat.card_eq_fintype_card]
  intro C _ _ _ _ hp
  obtain ⟨comm,nil⟩ := family.1.nilpotent_supported_jacobian (hY := hY) (p := p) (w := 𝓌)
    chart (algebraMap 𝒟 C) hp mem 1
  rw [← IsScalarTower.algebraMap_eq 𝒱 𝒟 C] at comm nil
  refine ⟨comm,nil,separates_uniformizer_iterates _ _ _ comm nil fun v hπ hG ↦ ?_⟩
  exact sep C hp v (fun _ ha ↦ mulVec_eq_zero_of_chartIdealRelations rows v hπ ha) (fun i ↦ congrFun hG i)

/-- The integral evaluations and translates of the same projected functions. -/
theorem IsRaynaudPrimeKernel.hasTameKernelLifts
    (kernel : IsRaynaudPrimeKernel A 𝓌 p (cmPrimeResidue p τ₀) B j)
    (coords : IsFundamentalCoordinateSystem p χ x δ)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    {d : ℕ} (dim : SmoothOfRelativeDimension d A.hom) :
    ∃ (L : 𝔉 →ₙ* (ΠD →ₐ[𝒟] ΠD)) (H : Fin r → ΠD), IsTameKernelLiftFamily τ₀ χ x j hY L H := by
  obtain ⟨L,H,h,_⟩ := kernel.exists_tameKernelLiftFamily coords hY dim
  exact ⟨L,H,h⟩

end Tame

/-- Values of the integral Cartier series, lifts of the fundamental coordinates
and the CM scalar equations on one evaluated ambient chart. -/
def IsGeometricKernelEvaluation {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (embValRing (p := p))} {Ψ : AddChar (specOver embValRing ℂ ⟶ A) ℂ}
    (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) embValRing A p Ψ)
    (t : T.ring 1 →ₐ[embValRing] B) (j : specOver embValRing B ⟶ A)
    (I : Ideal (𝓞 (P.E s))) (f : B →ₐ[embValRing] ℂ) {r : ℕ+} (x : Fin r → B)
    {ι : Type} (Y : specOver embValRing (MvPowerSeries ι (embValRing (p := p))) ⟶ A)
    {U : A.left.Opens} (z : ι → Γ(A.left,U)) : Prop :=
  let R := embValRing (p := p)
  let E := valRingCp p
  letI := geometricChartAlgebra p
  ∃ (G : MvPowerSeries ι E) (e : MvPowerSeries ι E →ₐ[E] E),
      let c := New.Raynaud.CartierTorsionTower.chartCoefficientMap (O := R) (D := E) (ι := ι)
      let q := (e.restrictScalars R).comp c
      MvPowerSeries.constantCoeff G = 1 ∧ T.RepresentsCharacterSeries (specOver.map c ≫ Y) G ∧
      (e G : ℂ_[p]) = ιₚ (f (t (T.character 1))) ∧
      (∃ g : B →ₐ[R] E, (∀ v, (g v : ℂ_[p]) = ιₚ (f v)) ∧
        specOver.map q ≫ Y = specOver.map g ≫ j) ∧
      (∀ a ∈ I, ∀ i, q (New.Raynaud.parameterValue z (a • Y) i) = 0) ∧
      (∃ (W : A.left.Opens) (h : Fin r → Γ(A.left,W)), IsAffineOpen W ∧
        (∀ k, MvPowerSeries.constantCoeff (PointFn.ofSection (h k) _ Y.left) = 0 ∧
          (q (PointFn.ofSection (h k) _ Y.left) : ℂ_[p]) = ιₚ (f (x k))) ∧
        ∀ a ∈ I, ∀ k, q (PointFn.ofSection (h k) _ (a • Y).left) = 0) ∧
      (∃ d : ι →₀ ℕ, d ≠ 0 ∧ ‖ιₚ (f (t (T.character 1))) - 1‖ ≤
        ‖((MvPowerSeries.coeff d G : E) : ℂ_[p]) * d.prod (fun i n ↦ (e (MvPowerSeries.X i) : ℂ_[p]) ^ n)‖) ∧
      (∀ hY : New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y,
        New.Raynaud.formalOrderPullback hY E (p : 𝓞 (P.E s)) G = G ^ p) ∧
      ∀ H : MvPowerSeries ι E, HasSum (fun d : ι →₀ ℕ ↦ ((MvPowerSeries.coeff d H : E) : ℂ_[p]) *
        d.prod (fun i n ↦ (e (MvPowerSeries.X i) : ℂ_[p]) ^ n)) (e H : ℂ_[p])

/-- Specialization at the detecting point in an occupied cycle. The unique
representing series gives the same primitive root as the finite character.
All scalar equations vanish at the same tuple. Every value is the sum of
the corresponding series in the chosen completion. -/
def ReadsGeometricKernelPoint {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [AddObj A] [ModuleObj (𝓞 (P.E s)) A]
    {B : CommAlgCat (embValRing (p := p))} {Ψ : AddChar (specOver embValRing ℂ ⟶ A) ℂ}
    (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) embValRing A p Ψ)
    (t : T.ring 1 →ₐ[embValRing] B) (j : specOver embValRing B ⟶ A)
    (I : Ideal (𝓞 (P.E s))) (f : B →ₐ[embValRing] ℂ) {r : ℕ+} (x : Fin r → B) : Prop :=
  let R := embValRing (p := p)
  ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)),
    IsEtaleChart A.hom U z → ∀ Y : specOver R (MvPowerSeries ι R) ⟶ A,
    New.Raynaud.IsFormalScalarChart (O := 𝓞 (P.E s)) z Y →
      IsGeometricKernelEvaluation T t j I f x Y z

open Fin.NatCast in
private theorem readsGeometricKernelPoint_of_occupied {p : ℕ} [Fact p.Prime] [PadicPlace p]
    {τ₀ : P.E s →+* ℂ} {A : Over (Spec (CommRingCat.of (embValRing (p := p))))}
    [AddObj A] [ModuleObj (𝓞 (P.E s)) A] {B : CommAlgCat (embValRing (p := p))}
    [AddObj (specOver embValRing B)]
    [ModuleObj (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) (specOver embValRing B)]
    {j : specOver embValRing B ⟶ A} {Ψ : AddChar (specOver embValRing ℂ ⟶ A) ℂ}
    {T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) embValRing A p Ψ}
    {t : T.ring 1 →ₐ[embValRing] B} {r : ℕ+}
    {χ : MulChar (𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal) embValRing}
    {x : Fin r → B} {δ : Fin r → embValRing} {f : B →ₐ[embValRing] ℂ}
    (coords : IsFundamentalCoordinateSystem p χ x δ)
    (kernel : IsRaynaudPrimeKernel A (placeOfEmb (ιₚ.comp τ₀)) p (cmPrimeResidue p τ₀) B j)
    (b : Fin r → ℚ) (nn : ∀ i, 0 ≤ b i)
    (radii : ∀ i, f (x i) ≠ 0 ∧ -Real.logb p ‖ιₚ (f (x i))‖ =
      New.CarryWeight.radius p r (fun n ↦ b (n : Fin r)) i.val)
    (charts : letI := geometricChartAlgebra p
              T.HasKernelCharacterCharts (valRingCp p) t j (placeOfEmb (ιₚ.comp τ₀)).asIdeal)
    (prim : IsPrimitiveRoot (f (t (T.character 1))) p) {l : Fin r} (occupied : 0 < b l) :
    ReadsGeometricKernelPoint T t j (placeOfEmb (ιₚ.comp τ₀)).asIdeal f x := by
  let R := embValRing (p := p)
  let E := valRingCp p
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  let := kernel.1
  let := kernel.2.2.2.1
  let := kernel.2.2.1
  let g := integralKernelReading f
  have small (i : Fin r) : ‖(g (x i) : ℂ_[p])‖ < 1 := by
    have nz : ιₚ (f (x i)) ≠ 0 := (map_ne_zero_iff ιₚ ιₚ.injective).mpr (radii i).1
    apply (Real.logb_neg_iff (b := (p : ℝ)) (by exact_mod_cast (Fact.out : p.Prime).one_lt) (norm_pos_iff.mpr nz)).mp
    have positive := radius_pos_of_occupied (p := p) b nn occupied i
    have pos : (0 : ℝ) < New.CarryWeight.radius p r (fun n ↦ b (n : Fin r)) i.val := by exact_mod_cast positive
    linarith [(radii i).2]
  obtain ⟨N,fg,sub,zero⟩ := coords.pointIdeal j (cmPrimeResidue p τ₀) g small
  have prime : (IsLocalRing.maximalIdeal E).IsPrime := inferInstance
  have pmax : (Ideal.span {(p : E)}) ≤ IsLocalRing.maximalIdeal E :=
    ((Ideal.span_singleton_le_iff_mem _).mpr (by
      change ¬ IsUnit (p : valRingCp p)
      intro unit
      exact (New.norm_p_lt_one (F := ℂ_[p]) (p := p)).ne (New.isUnit_integer_iff_norm_eq_one.mp unit)))
  have hmax := sub.trans (prime.radical_le_iff.mpr pmax)
  intro ι _ U z et Y hY
  obtain ⟨G,⟨one,rep,reads⟩,_⟩ := charts ι U z et Y hY
  have origin : LandsIn (0 : specOver R R ⟶ A).left U := by
    rw [← hY.2.1]
    exact hY.1.comp _
  have land := New.Raynaud.landsIn_of_quotient_zero _ N hmax zero origin
  obtain ⟨e,ev,values,scalars,reductions⟩ := New.Raynaud.CartierTorsionTower.ReadsKernelOnChart.adic T reads g land origin N fg sub zero
  let c := New.Raynaud.CartierTorsionTower.chartCoefficientMap (O := R) (D := E) (ι := ι)
  let q := (e.restrictScalars R).comp c
  have joint : specOver.map q ≫ Y = specOver.map g ≫ j := by
    apply New.Raynaud.eq_of_adic_reductions (Ideal.span {(p : E)}) pmax
    intro n
    simpa only [← Category.assoc,specOver.map_comp] using reductions n
  let F := 𝓞 (P.E s) ⧸ (placeOfEmb (ιₚ.comp τ₀)).asIdeal
  let := New.Raynaud.affineBialgebra R B
  let V := New.Raynaud.affineVectorSpaceAction (F := F) R B
  have hq : IsUnit ((Fintype.card F : R) - 1) := by
    rw [← _root_.Raynaud.card_units_cast]
    exact New.Raynaud.isUnit_card_units_of_embedding (cmPrimeResidue p τ₀)
  have aug (i : Fin r) : New.Raynaud.affineCounit R B (x i) = 0 := by
    have mem : x i ∈ V.component (χ ^ p ^ i.val) := by
      rw [coords.1 i]
      exact Submodule.mem_span_singleton_self _
    exact ((V.mem_component_iff hq).mp mem).1
  obtain ⟨W,h,aff,con,restrict⟩ := New.Raynaud.RepresentsIdealKernel.exists_function_series
    (Y := Y) kernel.2.2.2.2.1 hY.2.1 x aug
  obtain ⟨readX,vanish⟩ := restrict E g q joint
  have sums (H : MvPowerSeries ι E) : HasSum (fun d : ι →₀ ℕ ↦ ((MvPowerSeries.coeff d H : E) : ℂ_[p]) *
      d.prod (fun i n ↦ (e (MvPowerSeries.X i) : ℂ_[p]) ^ n)) (e H : ℂ_[p]) := by
    have h := New.Raynaud.CartierTorsionTower.hasSum_of_integralEvaluation e.toRingHom
      (fun i ↦ sub (values i).2) H
    exact h.congr_fun fun d ↦ congrArg (fun v : E ↦ (v : ℂ_[p]) * _) (e.commutes (MvPowerSeries.coeff d H)).symm
  have val : (e G : ℂ_[p]) = ιₚ (f (t (T.character 1))) := congrArg (fun v : E ↦ (v : ℂ_[p])) ev
  have nz : (e G : ℂ_[p]) ≠ 1 := by
    rw [val, ← map_one ιₚ]
    exact ιₚ.injective.ne (prim.ne_one (Fact.out : p.Prime).one_lt)
  have det := New.Raynaud.CartierTorsionTower.exists_detecting_monomial G e one nz sums
  rw [val] at det
  exact ⟨G,e,one,rep,val,⟨g,fun _ ↦ rfl,joint⟩,scalars,
    ⟨W,h,aff,fun i ↦ ⟨con i,congrArg (fun v : E ↦ (v : ℂ_[p])) (readX i)⟩,vanish⟩,det,fun hZ ↦ New.Raynaud.character_formalOrderPullback_nat hZ p T rep p (Fact.out : p.Prime).pos,sums⟩

open Fin.NatCast in
/-- The selected kernel, its integral equations, and a single detecting
Cartier character on its actual points and infinitesimal thickenings. -/
def HasMarkedCartierTowerAt (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ₀ : P.E s →+* ℂ)
    (A : Over (Spec (CommRingCat.of (embValRing (p := p))))) [AddObj A] [ModuleObj (𝓞 (P.E s)) A] : Prop :=
    let w := placeOfEmb (ιₚ.comp τ₀)
    let R := embValRing (p := p)
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B)),
      IsRaynaudPrimeKernel A w p (cmPrimeResidue p τ₀) B j ∧ HasMarkedPrimeKernelColumns w j ∧
      ∃ (r : ℕ+) (χ : MulChar (𝓞 (P.E s) ⧸ w.asIdeal) R) (x : Fin r → B) (δ : Fin r → R)
        (f : B →ₐ[R] ℂ) (Ψ : AddChar (specOver R ℂ ⟶ A) ℂ)
        (T : New.Raynaud.CartierTorsionTower (S := 𝓞 (P.E s)) R A p Ψ) (t : T.ring 1 →ₐ[R] B),
        letI := geometricChartAlgebra p
        let y := t (T.character 1)
        let b := fun i : Fin r ↦ ((Finset.univ.filter fun l : InfinitePlace (P.E s) ↦
          ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) a =
            reducedCMEmbedding p τ₀ a ^ p ^ i.val).card : ℚ) / (w.asIdeal.ramificationIdx ℤ : ℚ)
        Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
        (∀ u, IsLocalRing.residue R (χ u) = cmPrimeResidue p τ₀ u) ∧
        IsFundamentalCoordinateSystem p χ x δ ∧
        (∀ i, x i ^ p = δ i • x (i + 1)) ∧ T.HasKernelCharacterCharts (valRingCp p) t j w.asIdeal ∧
        specOver.map t ≫ T.inclusion 1 = j ∧
        IsPrimitiveRoot (f y) p ∧ -Real.logb p ‖ιₚ (f y) - 1‖ = 1 / ((p : ℝ) - 1) ∧
        (∀ i : Fin r, f (x i) ≠ 0 ∧
          -Real.logb p ‖ιₚ (f (x i))‖ = New.CarryWeight.radius p r (fun n ↦ b (n : Fin r)) i.val) ∧
        ((∃ (i : Fin r) (l : InfinitePlace (P.E s)), ∀ a : 𝓞 (P.E s),
          reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p τ₀ a ^ p ^ i.val) →
          ReadsGeometricKernelPoint T t j w.asIdeal f x) ∧
        ∀ (C : Type) [CommRing C] [Algebra R C] (h : B →ₐ[R] C)
          (g a : ℕ) (hd : SmoothOfRelativeDimension g A.hom) (hp : (p : C) ^ a = 0)
          (I : Ideal C) (nil : IsNilpotent I)
          (zero : specOver.map (Ideal.Quotient.mkₐ R I) ≫ (specOver.map h ≫ j) = 0),
          T.formalCharacter hd hp I nil ⟨specOver.map h ≫ j,zero⟩ = h y

open Fin.NatCast in
/-- The detecting Tate character and the Raynaud point of H.1 §3 on one
local model. Its level-one restriction reads a primitive p-th root on
the very point having all the marked torsion-coordinate radii. -/
theorem exists_markedPrimeKernel_cartier_tower
    (u : Uniformisation ((Over.pullback (complexBase σ)).obj M.group)
      (InfinitePlace (P.E s) × Unit → ℂ))
    (mark : ∀ (a : 𝓞 (P.E s)) (γ : Unit → P.E s),
      u.expMap (realImage (a.val • γ)) = a • u.expMap (realImage γ))
    (dim : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) M.group.hom)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ₀ : P.E s →+* ℂ) :
    HasMarkedCartierTowerAt (P := P) (s := s) p τ₀ ((Over.pullback (integralBase σ p)).obj M.group) := by
  let R := embValRing (p := p)
  let : Algebra R ℂ_[p] := (ιₚ.comp embValRing.subtype).toAlgebra
  let A := (Over.pullback (integralBase σ p)).obj M.group
  obtain ⟨B,j,grp,act,kernel,r,χ,x,δ,card,coords,lift,rel,_,points⟩ :=
    exists_markedPrimeKernel_torsion_radii u mark dim p τ₀
  let := grp
  let := act
  have iso (n : ℕ) : IsIsogeny (((p : 𝓞 (P.E s)) ^ n) • 𝟙 A) :=
    isIsogeny_integralScalar p _ (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  obtain ⟨f,Ψ,T,t,hf,square,_,_,_,prim,val⟩ :=
    kernel.exists_detecting_cartier_tower (natCast_mem_placeOfEmb _) iso
  let read : ℂ →ₐ[R] ℂ_[p] := ⟨ιₚ, fun _ ↦ rfl⟩
  have ne : read.comp f ≠ (Algebra.ofId R ℂ_[p]).comp (New.Raynaud.affineCounit R B) := by
    intro eq
    apply hf
    ext z
    exact ιₚ.injective (DFunLike.congr_fun eq z)
  let := geometricChartAlgebra p
  let := geometricChartComplete p
  have hd : SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) A.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (.of_hasPullback M.group.hom (integralBase σ p)) dim
  have series := T.hasKernelCharacterCharts (E := valRingCp p) hd kernel.2.2.2.2.1 t square
  let w := placeOfEmb (ιₚ.comp τ₀)
  let marks (i : Fin r) := Finset.univ.filter fun l : InfinitePlace (P.E s) ↦
    ∀ a : 𝓞 (P.E s), reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p τ₀ a ^ p ^ i.val
  let b (i : Fin r) : ℚ := (marks i).card / (w.asIdeal.ramificationIdx ℤ : ℚ)
  have radii (i : Fin r) : f (x i) ≠ 0 ∧ -Real.logb p ‖ιₚ (f (x i))‖ =
      New.CarryWeight.radius p r (fun n ↦ b (n : Fin r)) i.val := by
    obtain ⟨nz,radius⟩ := points (read.comp f) ne i
    exact ⟨fun h ↦ nz (by simp [h]),radius⟩
  refine ⟨B,j,grp,act,kernel,markedPrimeKernel_columns u mark dim p kernel.2.2.2.2.1,
    r,χ,x,δ,f,Ψ,T,t,card,lift,coords,rel,series,square,prim,val,radii,?_,?_⟩
  · rintro ⟨i,l,hi⟩
    have occ : 0 < (marks i).card := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    exact readsGeometricKernelPoint_of_occupied coords kernel b (fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      radii series prim (div_pos (by exact_mod_cast occ) (by exact_mod_cast w.asIdeal.ramificationIdx_pos ℤ) : 0 < b i)
  · intro C _ _ h g a hd hp I nil zero
    exact T.formalCharacter_of_factor hd hp nil ⟨_,zero⟩ (h.comp t)
      (by rw [← specOver.map_comp, Category.assoc, square])

/-- Raynaud's augmented bases on the prime kernel of the actual local theta
model. The output constructs the group, degree, residue action and Fourier
components from its uniformisation, its order action on rational lifts and
a projective system in a power of its theta class. -/
theorem exists_integralPrimeKernel_components (hu : HasCMUniformisation σ M P s)
    (act : ∀ (a : 𝓞 (P.E s)) (x : P.E s),
      cmExpMap hu (realImage fun _ : Unit ↦ a • x) = a • cmExpMap hu (realImage fun _ : Unit ↦ x))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (w : IsDedekindDomain.HeightOneSpectrum (𝓞 (P.E s)))
    (ι : 𝓞 (P.E s) ⧸ w.asIdeal →+* IsLocalRing.ResidueField (embValRing (p := p))) :
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase σ p)).obj M.group
    let F := 𝓞 (P.E s) ⧸ w.asIdeal
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj F (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ IsAdditive j ∧
      New.Raynaud.RepresentsIdealKernel w.asIdeal j ∧ Module.finrank R B = Fintype.card F ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : 𝓞 (P.E s)) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk w.asIdeal a • x) ≫ j = a • (x ≫ j)) ∧
      (letI := New.Raynaud.affineBialgebra R B
       ∀ χ : MulChar F R,
         Nonempty (Module.Basis Unit R ((New.Raynaud.affineVectorSpaceAction (F := F) R B).component χ))) := by
  apply New.Raynaud.exists_primeKernel_components_of_card (K := ℂ) w ι (isIsogeny_integralScalar p)
  let e := localComplexPoints (σ := σ) (M := M) (P := P) (s := s) p
  let same : Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal ≃
      Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal := e.toEquiv.subtypeEquiv fun x ↦ by
    change x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal ↔
      e x ∈ Submodule.torsionBySet (𝓞 (P.E s)) _ w.asIdeal
    simp only [Submodule.mem_torsionBySet_iff, ← map_smul, map_eq_zero_iff e e.injective]
  let tor := cmExpMap_idealTorsionEquiv hu act w.asIdeal w.ne_bot
  exact (Nat.card_congr (same.trans tor.toEquiv)).trans Nat.card_eq_fintype_card

/-- The equations of the integral prime kernel at the place induced by τ.
The same closed immersion carries the residue action of the ambient order
and the Raynaud presentation of its augmented coordinate bialgebra. -/
theorem exists_integralPrimeKernel_presentation (hu : HasCMUniformisation σ M P s)
    (act : ∀ (a : 𝓞 (P.E s)) (x : P.E s),
      cmExpMap hu (realImage fun _ : Unit ↦ a • x) = a • cmExpMap hu (realImage fun _ : Unit ↦ x))
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.E s →+* ℂ) :
    let w := placeOfEmb (ιₚ.comp τ)
    let R := embValRing (p := p)
    let A := (Over.pullback (integralBase σ p)).obj M.group
    let F := 𝓞 (P.E s) ⧸ w.asIdeal
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj F (specOver R B)),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ IsAdditive j ∧
      New.Raynaud.RepresentsIdealKernel w.asIdeal j ∧ Module.finrank R B = Fintype.card F ∧
      (∀ (T : Over (Spec (CommRingCat.of R))) (a : 𝓞 (P.E s)) (x : T ⟶ specOver R B),
        (Ideal.Quotient.mk w.asIdeal a • x) ≫ j = a • (x ≫ j)) ∧
      (letI := New.Raynaud.affineBialgebra R B
       New.Raynaud.HasIntegralPresentation (New.Raynaud.affineVectorSpaceAction R B) p (cmPrimeResidue p τ)) := by
  let w := placeOfEmb (ιₚ.comp τ)
  let F := 𝓞 (P.E s) ⧸ w.asIdeal
  let ι := cmPrimeResidue p τ
  have : CharP F p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr (by
    change (p : 𝓞 (P.E s) ⧸ w.asIdeal) = 0
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
    exact natCast_mem_placeOfEmb _)
  obtain ⟨B, j, group, module, hfin, hflat, closed, additive, kernel, degree, scalars, bases⟩ :=
    exists_integralPrimeKernel_components hu act p w ι
  let := group
  let := module
  let := New.Raynaud.affineBialgebra (embValRing (p := p)) B
  obtain ⟨χ, hχ, -⟩ := New.Raynaud.existsUnique_geometricFundamentalCharacter embValRing ι
  exact ⟨B, j, group, module, hfin, hflat, closed, additive, kernel, degree, scalars,
    New.Raynaud.presentation_of_character_bases _ ι χ hχ bases⟩

end ERH.VacuumDescent.CubicalFibreModel
