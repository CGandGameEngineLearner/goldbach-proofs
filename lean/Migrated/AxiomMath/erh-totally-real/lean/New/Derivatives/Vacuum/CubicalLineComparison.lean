import Lib.Shimura.AbelianScheme.CubeLaw
import New.Derivatives.Vacuum.CubicalFibreEvaluation
import New.Derivatives.Vacuum.ProductGerms
import New.Derivatives.Divisibility.CubicalMultiplication

/-! # The ternary comparison of a rigidified physical line at an odd prime

The parallelogram law gives a global frame for the square of the cube line.
In odd residue characteristic an integral square of a normalized formal germ
has an integral normalized square root.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry New MvPowerSeries

namespace New.Pic.ParallelogramLaw

variable {S : Scheme.{0}} {A T : Over S} [AddObj A] {c : Pic A.left}

/-- Twice the polarization is additive. Taking the sum of the two parallelogram
identities avoids division by two in the Picard group of the test scheme. -/
theorem two_nsmul_pairing_add (h : c.ParallelogramLaw) (x y z : T ⟶ A) :
    2 • c.pairing (x + y) z = 2 • (c.pairing x z + c.pairing y z) := by
  have hneg : c.pairing (x - y) z + c.pairing (y - x) z = 0 := by
    simpa [neg_sub, Pic.pairing] using h.pairing_add_add_pairing_sub (0 : T ⟶ A) (x - y) z
  have h1 := h.pairing_add_add_pairing_sub x y z
  have h2 := h.pairing_add_add_pairing_sub y x z
  rw [add_comm y x] at h2
  linear_combination (norm := module) h1 + h2 - hneg

/-- The doubled class satisfies the ordinary cube law on every family of test points. -/
theorem cubeLaw_twice (h : c.ParallelogramLaw) : (2 • c).CubeLaw := by
  intro T x y z
  have he := h.two_nsmul_pairing_add x y z
  simp only [Pic.atPoint, map_nsmul, Pic.pairing] at he ⊢
  linear_combination (norm := module) he

end New.Pic.ParallelogramLaw

namespace ERH.VacuumDescent.CubicalFibreModel

variable {B : Scheme.{0}} (M : CubicalFibreModel B) {T : Over B} (x y z : T ⟶ M.group)

private def cubeNumerator :=
  (((M.line.pull (x + y + z).left).mul (M.line.pull x.left)).mul (M.line.pull y.left)).mul (M.line.pull z.left)

private def cubeDenominator :=
  (((M.line.pull (x + y).left).mul (M.line.pull (x + z).left)).mul (M.line.pull (y + z).left)).mul
    (M.line.pull (0 : T ⟶ M.group).left)

/-- The square of the cube comparison on the integral model, as a line bundle over
the test scheme carrying the three points. -/
def squaredCubeLine := ((M.cubeDenominator x y z).pow 2).mul ((M.cubeNumerator x y z).pow 2).inv

private theorem isFrame_pow_two_mul_inv {X : Scheme.{0}} {I : Type}
    {D N : New.LineBundle X I} {f} (hf : (D.mul N.inv).IsFrame f) :
    ((D.pow 2).mul (N.pow 2).inv).IsFrame (fun j R t ↦ ∏ a : Fin 2, f (j.1 a, j.2 a) R t) := by
  have land (j) (R : CommRingCat) (t : Spec R ⟶ X)
      (ht : LandsIn t (((D.pow 2).mul (N.pow 2).inv).opens j)) (a : Fin 2) :
      LandsIn t ((D.mul N.inv).opens (j.1 a, j.2 a)) :=
    landsIn_inf.mpr ⟨(landsIn_iInf _).mp (landsIn_inf.mp ht).1 a,
      (landsIn_iInf _).mp (landsIn_inf.mp ht).2 a⟩
  refine ⟨⟨fun j R S g t ht ↦ ?_, fun j k R t hj hk ↦ ?_⟩, fun j R t hj ↦ ?_⟩
  · rw [map_prod]
    exact Finset.prod_congr rfl fun a _ ↦ hf.1.1 _ g t (land _ _ _ ht a)
  · change (∏ a : Fin 2, f _ R t) =
      (((D.pow 2).mul (N.pow 2).inv).transition j k R t) * _
    simp only [New.LineBundle.mul_transition, New.LineBundle.inv_transition, New.LineBundle.pow,
      New.LineBundle.pi_transition, Pi.mul_apply, Finset.prod_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ hf.1.2 _ _ R t (land _ _ _ hj a) (land _ _ _ hk a)
  · exact IsUnit.prod_univ_iff.mpr fun a ↦ hf.2 _ R t (land _ _ _ hj a)

/-- A frame of the unsquared comparison on the actual integral line induces the
squared frame by taking the product of its two local coefficients. -/
theorem exists_cubeFrame_with_square (h : M.line.picClass.CubeLaw) :
    let D := M.cubeDenominator x y z
    let N := M.cubeNumerator x y z
    ∃ f, (D.mul N.inv).IsFrame f ∧
      (M.squaredCubeLine x y z).IsFrame (fun j R t ↦ ∏ a : Fin 2, f (j.1 a,j.2 a) R t) := by
  let D := M.cubeDenominator x y z
  let N := M.cubeNumerator x y z
  have cls : D.picClass = N.picClass := by
    simpa only [D, N, cubeNumerator, cubeDenominator, New.LineBundle.picClass_mul,
      Pic.atPoint, Pic.pull_picClass] using (h x y z).symm
  obtain ⟨f,hf⟩ := New.LineBundle.picClass_eq_iff.mp cls
  exact ⟨f, hf, isFrame_pow_two_mul_inv hf⟩

/-- Construct a global integral frame of the squared cube line on the actual model. -/
theorem exists_squaredCubeFrame (h : M.line.picClass.ParallelogramLaw) :
    ∃ f, (M.squaredCubeLine x y z).IsFrame f := by
  change ((M.cubeDenominator x y z).pow 2).IsIsomorphic ((M.cubeNumerator x y z).pow 2)
  apply New.LineBundle.picClass_eq_iff.mp
  have he := h.cubeLaw_twice x y z
  simpa only [cubeNumerator, cubeDenominator, New.LineBundle.picClass_pow, New.LineBundle.picClass_mul,
    smul_add, Pic.atPoint, Pic.pull_picClass, map_nsmul] using he.symm

/-- Rigidify the chosen squared cube frame at the origin of an integral
power-series-valued point. -/
def normalizedSquaredCube {σ : Type} {p : ℕ} [Fact p.Prime]
    (h : M.line.picClass.ParallelogramLaw)
    (t : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ T.left)
    (j) (ht : LandsIn t ((M.squaredCubeLine x y z).opens j)) : (MvPowerSeries σ (valRingCp p))ˣ :=
  let f := (M.exists_squaredCubeFrame x y z h).choose
  let H : (MvPowerSeries σ (valRingCp p))ˣ :=
    ((M.exists_squaredCubeFrame x y z h).choose_spec.2 j _ t ht : IsUnit (f j _ t)).unit
  H / Units.map MvPowerSeries.C.toMonoidHom (Units.map constantCoeff.toMonoidHom H)

theorem normalizedSquaredCube_one {σ : Type} {p : ℕ} [Fact p.Prime]
    (h : M.line.picClass.ParallelogramLaw)
    (t : Spec (CommRingCat.of (MvPowerSeries σ (valRingCp p))) ⟶ T.left) (j ht) :
    constantCoeff (M.normalizedSquaredCube x y z h t j ht).val = 1 := by
  unfold normalizedSquaredCube
  dsimp only
  change (Units.map constantCoeff.toMonoidHom (_ / _)).val = 1
  rw [map_div]
  have hC (v : (valRingCp p)ˣ) :
      Units.map (constantCoeff (σ := σ)).toMonoidHom (Units.map MvPowerSeries.C.toMonoidHom v) = v :=
    Units.ext (constantCoeff_C _)
  rw [hC, div_self', Units.val_one]

/-- Read the doubled cube line in the physical formal chart. The only comparison
in this argument is the equality of the normalized physical germ with the specified
normalized algebraic frame of the squared cube line. -/
theorem hasIntegralCube_of_squaredFrame {σ : Type} [Fintype σ] {p : ℕ} [Fact p.Prime]
    (hp3 : 3 ≤ p) (h : M.line.picClass.ParallelogramLaw)
    (t : Spec (CommRingCat.of (MvPowerSeries (Fin 3 × σ) (valRingCp p))) ⟶ T.left)
    (j ht) (Z : σ → MvPowerSeries σ ℂ_[p]) (hZ : ∀ i, constantCoeff (Z i) = 0)
    (u : (MvPowerSeries σ ℂ_[p])ˣ) (h₀ : constantCoeff u.val = 1)
    (hread : (CubicalMultiplication.ternaryQuotient (CubicalMultiplication.blockFrame Z hZ u)).val ^ 2 =
      seriesToCp (M.normalizedSquaredCube x y z h t j ht).val) :
    CubicalMultiplication.HasIntegralCube Z hZ u :=
  CubicalMultiplication.hasIntegralCube_of_square Z hZ hp3 u h₀ ⟨_, hread.symm⟩

end ERH.VacuumDescent.CubicalFibreModel


namespace ERH.VacuumDescent.CubicalFibreModel

open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.Over
open Filter Topology
open scoped BigOperators

private structure AnalyticBasis {X : Scheme.{0}} {I V : Type} [FinComplexSpace V]
    (L : New.LineBundle X I) (e : V → (Spec (CommRingCat.of ℂ) ⟶ X)) where
  basis : V → I → ℂ
  nonzero : ∀ z i, LandsIn (e z) (L.opens i) → basis z i ≠ 0
  analytic : ∀ z i, LandsIn (e z) (L.opens i) → AnalyticAt ℂ (basis · i) z
  transition : ∀ z i j, LandsIn (e z) (L.opens i) → LandsIn (e z) (L.opens j) →
    basis z i * L.transition i j _ (e z) = basis z j

namespace AnalyticBasis

variable {X Y : Scheme.{0}} {I J V W : Type} [FinComplexSpace V] [FinComplexSpace W]
variable {L : New.LineBundle X I} {N : New.LineBundle X J} {e : V → (Spec (CommRingCat.of ℂ) ⟶ X)}

private def pull (b : AnalyticBasis L e) (q : Y ⟶ X) (e' : W → (Spec (CommRingCat.of ℂ) ⟶ Y))
    (f : W → V) (hf : ∀ z, AnalyticAt ℂ f z) (he : ∀ z, e' z ≫ q = e (f z)) :
    AnalyticBasis (L.pull q) e' where
  basis z i := b.basis (f z) i
  nonzero z i hi := b.nonzero _ _ (he z ▸ landsIn_preimage.mp hi)
  analytic z i hi := (b.analytic _ _ (he z ▸ landsIn_preimage.mp hi)).comp (hf z)
  transition z i j hi hj := by
    change _ * L.transition i j _ (e' z ≫ q) = _
    rw [he]
    exact b.transition _ _ _ (he z ▸ landsIn_preimage.mp hi) (he z ▸ landsIn_preimage.mp hj)

private def mul (b : AnalyticBasis L e) (b' : AnalyticBasis N e) : AnalyticBasis (L.mul N) e where
  basis z ij := b.basis z ij.1 * b'.basis z ij.2
  nonzero z ij hi := mul_ne_zero (b.nonzero _ _ (landsIn_inf.mp hi).1) (b'.nonzero _ _ (landsIn_inf.mp hi).2)
  analytic z ij hi := (b.analytic _ _ (landsIn_inf.mp hi).1).mul (b'.analytic _ _ (landsIn_inf.mp hi).2)
  transition z ij kl hi hj := by
    obtain ⟨hi₁,hi₂⟩ := landsIn_inf.mp hi
    obtain ⟨hj₁,hj₂⟩ := landsIn_inf.mp hj
    simp only [New.LineBundle.mul_transition, Pi.mul_apply]
    rw [mul_mul_mul_comm (b.basis z ij.1) _ _ _, b.transition _ _ _ hi₁ hj₁, b'.transition _ _ _ hi₂ hj₂]

private def inv (b : AnalyticBasis L e) : AnalyticBasis L.inv e where
  basis z i := (b.basis z i)⁻¹
  nonzero z i h := inv_ne_zero (b.nonzero _ _ h)
  analytic z i h := (b.analytic _ _ h).inv (b.nonzero _ _ h)
  transition z i j hi hj := by
    change (b.basis z i)⁻¹ * L.transition j i _ (e z) = (b.basis z j)⁻¹
    have he := b.transition z j i hj hi
    field_simp [b.nonzero z i hi, b.nonzero z j hj]
    exact (mul_comm ..).trans he

private def pow (b : AnalyticBasis L e) (n : ℕ) : AnalyticBasis (L.pow n) e where
  basis z j := ∏ i, b.basis z (j i)
  nonzero z j h := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ b.nonzero _ _ ((landsIn_iInf _).mp h i))
  analytic z j h := by
    exact Finset.analyticAt_fun_prod _ (fun i _ ↦ b.analytic _ _ ((landsIn_iInf _).mp h i))
  transition z i j hi hj := by
    simp only [New.LineBundle.pow, New.LineBundle.pi_transition, Finset.prod_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun a _ ↦ b.transition _ _ _ ((landsIn_iInf _).mp hi a) ((landsIn_iInf _).mp hj a)

private def value (b : AnalyticBasis L e) (s : I → PointFn X) (z : V) :=
  let j := (L.exists_landsIn (e z)).choose
  b.basis z j * s j _ (e z)

private theorem value_eq (b : AnalyticBasis L e) {s : I → PointFn X} (hs : L.IsSection s)
    (z : V) (i : I) (hi : LandsIn (e z) (L.opens i)) : b.value s z = b.basis z i * s i _ (e z) := by
  let j := (L.exists_landsIn (e z)).choose
  have hj := (L.exists_landsIn (e z)).choose_spec
  change b.basis z j * s j _ (e z) = _
  rw [hs.2 j i _ _ hj hi, ← mul_assoc, b.transition _ j i hj hi]

private theorem analytic_value (b : AnalyticBasis L e) {s : I → PointFn X} (hs : L.IsSection s)
    (he : ∀ z, HolomorphicAt e z) (z : V) : AnalyticAt ℂ (b.value s) z := by
  obtain ⟨i, hi⟩ := L.exists_landsIn (e z)
  obtain ⟨hnear, ha⟩ := he z (hs.1 i) hi
  exact ((b.analytic z i hi).mul ha).congr (hnear.mono fun w hw ↦ (b.value_eq hs w i hw).symm)

end AnalyticBasis

open NumberField New.Space New.Variety

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E] {σ : K →+* ℂ}
variable {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))} (C : SignedCharts σ M E)

local notation "V₁" => InfinitePlace E × Unit → ℂ
local notation "T₃" => M.group ⊗ (M.group ⊗ M.group)

/-- The three projections of the cube comparison. -/
abbrev proj₃ (A : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) :
    Fin 3 → (A.group ⊗ (A.group ⊗ A.group) ⟶ A.group) :=
  ![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _]

/-- The three independent points of the signed cover as one complex point of the product. -/
abbrev SignedCharts.lift₃ (z : Fin 3 → V₁) : Over.mk (complexBase σ) ⟶ T₃ :=
  lift (C.expMap (z 0)) (lift (C.expMap (z 1)) (C.expMap (z 2)))

private theorem SignedCharts.lift₃_proj (z : Fin 3 → V₁) (i : Fin 3) :
    C.lift₃ z ≫ proj₃ M i = C.expMap (z i) := by
  fin_cases i <;> simp [SignedCharts.lift₃, proj₃]

/-- The three signed lifts form a holomorphic family on the integral product.
The two successive fibre products are taken over the affine arithmetic base (ZERO `HasProjEmbedding`). -/
theorem SignedCharts.holomorphic_lift₃ (z : Fin 3 → V₁) :
    HolomorphicAt (fun w ↦ (C.lift₃ w).left) z := by
  have pair {A B : Over (Spec (CommRingCat.of (𝓞 K)))}
      (u : (Fin 3 → V₁) → (Over.mk (complexBase σ) ⟶ A))
      (v : (Fin 3 → V₁) → (Over.mk (complexBase σ) ⟶ B))
      (hu : HolomorphicAt (fun w ↦ (u w).left) z) (hv : HolomorphicAt (fun w ↦ (v w).left) z) :
      HolomorphicAt (fun w ↦ (lift (u w) (v w)).left) z := by
    apply HasGermAt.of_isPullback (IsPullback.of_hasPullback A.hom B.hom)
    · exact (by simpa only [show ∀ w, (lift (u w) (v w)).left ≫ CategoryTheory.Limits.pullback.fst A.hom B.hom =
          (u w).left from fun w ↦ congrArg Over.Hom.left (lift_fst (u w) (v w))] using hu)
    · exact (by simpa only [show ∀ w, (lift (u w) (v w)).left ≫ CategoryTheory.Limits.pullback.snd A.hom B.hom =
          (v w).left from fun w ↦ congrArg Over.Hom.left (lift_snd (u w) (v w))] using hv)
  have h (j : Fin 3) : HolomorphicAt (fun w : Fin 3 → V₁ ↦ (C.expMap (w j)).left) z :=
    (C.holomorphic _).comp ((ContinuousLinearMap.proj j : (Fin 3 → V₁) →L[ℂ] V₁).analyticAt _)
  exact pair _ _ (h 0) (pair _ _ (h 1) (h 2))

private def SignedCharts.lineBasis : AnalyticBasis M.line C.point :=
  ⟨C.basis, C.nonzero, C.analytic, C.transition⟩

/-- A sum of projections, together with the additive coordinate on the covering vector space. -/
private structure Face (C : SignedCharts σ M E) where
  mor : T₃ ⟶ M.group
  coord : (Fin 3 → V₁) → V₁
  analytic : ∀ z, AnalyticAt ℂ coord z
  reads : ∀ z, C.lift₃ z ≫ mor = C.expMap (coord z)

namespace Face

private abbrev single (i : Fin 3) : Face C :=
  ⟨proj₃ M i, (· i), fun _ ↦ (ContinuousLinearMap.proj i : (Fin 3 → V₁) →L[ℂ] V₁).analyticAt _, fun z ↦ C.lift₃_proj z i⟩

private abbrev zero : Face C :=
  ⟨0, fun _ ↦ 0, fun _ ↦ analyticAt_const, fun z ↦ by simp⟩

private abbrev add (a b : Face C) : Face C :=
  ⟨a.mor + b.mor, fun z ↦ a.coord z + b.coord z, fun z ↦ (a.analytic z).add (b.analytic z), fun z ↦ by
    rw [comp_add, a.reads, b.reads, map_add]⟩

private def basis (a : Face C) : AnalyticBasis (M.line.pull a.mor.left) (fun w ↦ (C.lift₃ w).left) :=
  C.lineBasis.pull a.mor.left _ a.coord a.analytic fun z ↦ congrArg Over.Hom.left (a.reads z)

end Face

private def SignedCharts.squaredBasis :
    AnalyticBasis (M.squaredCubeLine (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)) (fun w ↦ (C.lift₃ w).left) :=
  let x := Face.single C 0
  let y := Face.single C 1
  let z := Face.single C 2
  let num := (((((x.add C y).add C z).basis C).mul (x.basis C)).mul (y.basis C)).mul (z.basis C)
  let den := (((((x.add C y).basis C).mul ((x.add C z).basis C)).mul ((y.add C z).basis C))).mul ((Face.zero C).basis C)
  (den.pow 2).mul (num.pow 2).inv

/-- The same chart is used at all representatives of a complex scheme point. -/
private def chartAt (q : Spec (CommRingCat.of ℂ) ⟶ M.X) : M.chart := (M.line.exists_landsIn q).choose

private theorem lands_chartAt (q : Spec (CommRingCat.of ℂ) ⟶ M.X) :
    LandsIn q (M.line.opens (chartAt q)) := (M.line.exists_landsIn q).choose_spec

private def SignedCharts.β (v : V₁) := C.basis v (chartAt (C.point v))

private theorem SignedCharts.β_ne (v : V₁) : C.β v ≠ 0 := C.nonzero _ _ (lands_chartAt _)

private theorem SignedCharts.β_period (l : Unit → E) (hl : l ∈ idealLattice E Unit) (v : V₁) :
    C.β (v + realImage l) = ahMultiplier l v * C.β v := by
  have he : C.point (v + realImage l) = C.point v := by simp [SignedCharts.point, C.period l hl]
  unfold SignedCharts.β
  rw [he, C.automorphy l hl _ _ (lands_chartAt _)]

private def cubeIndex (q : Over.mk (complexBase σ) ⟶ T₃) :=
  let x := proj₃ M 0
  let y := proj₃ M 1
  let z := proj₃ M 2
  let J (a : T₃ ⟶ M.group) := chartAt (q ≫ a).left
  ((fun _ : Fin 2 ↦ (((J (x + y), J (x + z)), J (y + z)), J 0)),
   (fun _ : Fin 2 ↦ (((J (x + y + z), J x), J y), J z)))

private theorem lands_cubeIndex (q : Over.mk (complexBase σ) ⟶ T₃) :
    LandsIn q.left ((M.squaredCubeLine (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).opens (cubeIndex q)) := by
  simp only [squaredCubeLine, cubeDenominator, cubeNumerator, cubeIndex, New.LineBundle.mul_opens,
    New.LineBundle.inv_opens, New.LineBundle.pow, New.LineBundle.pi_opens, New.LineBundle.pull_opens,
    landsIn_inf, landsIn_iInf, landsIn_preimage, ← Over.comp_left, lands_chartAt, and_self, implies_true]

private def cubeScalar {V : Type} [AddCommMonoid V] (b : V → ℂ) (x y z : V) : ℂ :=
  (b (x+y) * b (x+z) * b (y+z) * b 0 / (b (x+y+z) * b x * b y * b z)) ^ 2

private theorem SignedCharts.basis_cubeIndex (v : Fin 3 → V₁) :
    C.squaredBasis.basis v (cubeIndex (C.lift₃ v)) = cubeScalar C.β (v 0) (v 1) (v 2) := by
  simp only [SignedCharts.squaredBasis, Face.basis, AnalyticBasis.mul, AnalyticBasis.pow,
    AnalyticBasis.inv, Face.add, Face.single, Face.zero, AnalyticBasis.pull, SignedCharts.lineBasis,
    cubeScalar, SignedCharts.β, cubeIndex, comp_add, comp_zero, C.lift₃_proj, ← map_add,
    ← map_zero C.expMap, SignedCharts.point, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    div_eq_mul_inv, mul_pow, inv_pow]

private theorem ahMultiplier_cube (l : Unit → E) (x y z : V₁) :
    ahMultiplier l (x+y) * ahMultiplier l (x+z) = ahMultiplier l (x+y+z) * ahMultiplier l x := by
  simp only [ahMultiplier, mul_mul_mul_comm (_⁻¹) _ (_⁻¹) _, ← Complex.exp_add]
  congr 2
  have hadd (u v : V₁) :
      fockForm (InfinitePlace E × Unit) (realImage l) (u + v) =
        fockForm (InfinitePlace E × Unit) (realImage l) u +
          fockForm (InfinitePlace E × Unit) (realImage l) v :=
    map_add _ u v
  rw [hadd x y, hadd x z, hadd (x + y) z, hadd x y]
  set fx := fockForm (InfinitePlace E × Unit) (realImage l) x
  set fy := fockForm (InfinitePlace E × Unit) (realImage l) y
  set fz := fockForm (InfinitePlace E × Unit) (realImage l) z
  set fl := fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) / 2
  ring

private theorem cancel_cube_multipliers (a b c d x y z t u v w r : ℂ)
    (h : a*b = c*d) (hc : c*d ≠ 0) :
    (a*x * (b*y) * z * t) / (c*u * (d*v) * w * r) = (x*y*z*t)/(u*v*w*r) := by
  rw [show a*x * (b*y) * z * t = (a*b) * (x*y*z*t) by ac_rfl,
    show c*u * (d*v) * w * r = (c*d) * (u*v*w*r) by ac_rfl, h, mul_div_mul_left _ _ hc]

private theorem cubeScalar_shift {V : Type} [AddCommMonoid V] (b j : V → ℂ) (t x y z : V)
    (hb : ∀ w, b (w + t) = j w * b w) (hj : ∀ w, j w ≠ 0)
    (h : j (x+y) * j (x+z) = j (x+y+z) * j x) :
    cubeScalar b (x + t) y z = cubeScalar b x y z := by
  unfold cubeScalar
  rw [show x + t + y + z = x + y + z + t by ac_rfl,
    add_right_comm x t y, add_right_comm x t z, hb (x+y+z), hb (x+y), hb (x+z), hb x]
  exact congrArg (· ^ 2) (cancel_cube_multipliers _ _ _ _ _ _ _ _ _ _ _ _ h (mul_ne_zero (hj _) (hj _)))

private theorem SignedCharts.cubeScalar_period (l : Unit → E) (hl : l ∈ idealLattice E Unit) (x y z : V₁) :
    cubeScalar C.β (x + realImage l) y z = cubeScalar C.β x y z :=
  cubeScalar_shift C.β (ahMultiplier l) (realImage l) x y z (C.β_period l hl)
    (fun _ ↦ mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)) (ahMultiplier_cube l x y z)

omit [CMType E] [WeilData E] in
private theorem cubeScalar_swap (b : V₁ → ℂ) (x y z : V₁) : cubeScalar b x y z = cubeScalar b y x z := by
  simp only [cubeScalar, add_comm, add_left_comm, mul_comm, mul_left_comm, mul_assoc]

omit [CMType E] [WeilData E] in
private theorem cubeScalar_cycle (b : V₁ → ℂ) (x y z : V₁) : cubeScalar b x y z = cubeScalar b z x y := by
  simp only [cubeScalar, add_comm, add_left_comm, mul_comm, mul_left_comm, mul_assoc]

private theorem constant_on_signed_cover {g : V₁ → ℂ} (hd : Differentiable ℂ g)
    (hper : ∀ l ∈ idealLattice E Unit, ∀ v, g (v + realImage l) = g v) (v : V₁) : g v = g 0 := by
  have hmem : g ∈ RealComplexForm.thetaSpace (L := realLattice E Unit) 1 0 := by
    refine ⟨hd, fun l hl z ↦ ?_⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_realLattice.mp hl
    simpa using hper γ hγ z
  have hdata : IsAppellHumbert (L := realLattice E Unit) 0 1 := by simp [isAppellHumbert_iff]
  simpa using hdata.apply_smul_of_nonpos hmem v (by simp) 1

private theorem SignedCharts.squaredValue_const
    {s} (hs : (M.squaredCubeLine (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).IsSection s) (v : Fin 3 → V₁) :
    C.squaredBasis.value s v = C.squaredBasis.value s 0 := by
  let G := C.squaredBasis.value s
  have hG (w : Fin 3 → V₁) : G w = cubeScalar C.β (w 0) (w 1) (w 2) *
      s (cubeIndex (C.lift₃ w)) _ (C.lift₃ w).left := by
    rw [show G w = _ from C.squaredBasis.value_eq hs w _ (lands_cubeIndex (C.lift₃ w)), C.basis_cubeIndex]
  let q (x y z : V₁) := lift (C.expMap x) (lift (C.expMap y) (C.expMap z))
  have hG₃ (x y z : V₁) : G ![x,y,z] = cubeScalar C.β x y z * s (cubeIndex (q x y z)) _ (q x y z).left :=
    hG ![x,y,z]
  have slice (f : V₁ → Fin 3 → V₁) (hf : ∀ w, AnalyticAt ℂ f w)
      (hper : ∀ l ∈ idealLattice E Unit, ∀ w, G (f (w + realImage l)) = G (f w)) (w : V₁) :
      G (f w) = G (f 0) := constant_on_signed_cover
        (g := fun w ↦ G (f w)) (fun w ↦ ((C.squaredBasis.analytic_value hs C.holomorphic_lift₃ _).comp (hf w)).differentiableAt) hper w
  have hf {f : V₁ → Fin 3 → V₁} (w : V₁)
      (h : ∀ i, AnalyticAt ℂ (fun z ↦ f z i) w) : AnalyticAt ℂ f w := AnalyticAt.pi h
  let a := v 0
  let b := v 1
  let c := v 2
  have he : v = ![a,b,c] := by ext i; fin_cases i <;> rfl
  change G v = G 0
  rw [he]
  calc
    G ![a,b,c] = G ![0,b,c] := by
      apply slice (fun w ↦ ![w,b,c]) _ _ a
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃, C.cubeScalar_period l hl]
        simp only [q, map_add, C.period l hl, add_zero]
    _ = G ![0,0,c] := by
      apply slice (fun w ↦ ![0,w,c]) _ _ b
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃]
        simp only [q, map_add, C.period l hl, add_zero]
        rw [cubeScalar_swap C.β 0 (w + _), C.cubeScalar_period l hl, cubeScalar_swap C.β w 0]
    _ = G ![0,0,0] := by
      apply slice (fun w ↦ ![0,0,w]) _ _ c
      · intro w; apply hf; intro i; fin_cases i <;> first | exact analyticAt_id | exact analyticAt_const
      · intro l hl w
        rw [hG₃, hG₃]
        simp only [q, map_add, C.period l hl, add_zero]
        rw [cubeScalar_cycle C.β 0 0 (w + _), C.cubeScalar_period l hl, ← cubeScalar_cycle C.β 0 0 w]
    _ = G 0 := by congr 1; ext i; fin_cases i <;> rfl

/-- The common chart on all eight faces and both copies of the squared cube line. -/
def diagonalCubeIndex {I : Type} (i : I) :=
  ((fun _ : Fin 2 ↦ (((i,i),i),i)), (fun _ : Fin 2 ↦ (((i,i),i),i)))

private theorem SignedCharts.basis_diagonal (w : Fin 3 → V₁) (i : M.chart) :
    C.squaredBasis.basis w (diagonalCubeIndex i) = cubeScalar (C.basis · i) (w 0) (w 1) (w 2) := by
  simp only [SignedCharts.squaredBasis, Face.basis, AnalyticBasis.mul, AnalyticBasis.pow,
    AnalyticBasis.inv, Face.add, Face.single, Face.zero, AnalyticBasis.pull, SignedCharts.lineBasis,
    cubeScalar, diagonalCubeIndex, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_eq_mul_inv,
    mul_pow, inv_pow]

/-- The squared cube line on the universal triple of points. -/
abbrev tripleLine (A : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) :=
  A.squaredCubeLine (proj₃ A 0) (proj₃ A 1) (proj₃ A 2)

/-- The common trivialization of all faces contains the identity over any
base-valued test point whose identity is in the original chart. -/
theorem lands_diagonal_zero_over {S : Scheme.{0}} (β : S ⟶ Spec (CommRingCat.of (𝓞 K)))
    (i : M.chart) (hi : LandsIn (0 : Over.mk β ⟶ M.group).left (M.line.opens i)) :
    LandsIn (0 : Over.mk β ⟶ T₃).left ((tripleLine M).opens (diagonalCubeIndex i)) := by
  have proj (j : Fin 3) : (0 : Over.mk β ⟶ T₃) ≫ proj₃ M j = 0 := by
    fin_cases j <;> simp [proj₃, ← Category.assoc, AddMonObj.zero_comp]
  simpa only [tripleLine, squaredCubeLine, cubeDenominator, cubeNumerator, diagonalCubeIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pow, New.LineBundle.pi_opens,
    New.LineBundle.pull_opens, landsIn_inf, landsIn_iInf, landsIn_preimage, ← Over.comp_left,
    comp_add, comp_zero, proj, add_zero, and_self, forall_const] using hi

theorem SignedCharts.lands_diagonal_zero (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) :
    LandsIn (C.lift₃ 0).left ((tripleLine M).opens (diagonalCubeIndex i)) := by
  simp only [tripleLine, squaredCubeLine, cubeDenominator, cubeNumerator, diagonalCubeIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pow, New.LineBundle.pi_opens,
    New.LineBundle.pull_opens, landsIn_inf, landsIn_iInf, landsIn_preimage, ← Over.comp_left,
    comp_add, comp_zero, C.lift₃_proj, Pi.zero_apply, map_zero, add_zero, and_self]
  intro _
  simpa only [SignedCharts.point, map_zero] using hi

/-- The normalized coefficient of any global frame of the squared cube line is the square of the
ternary quotient of the signed analytic basis on a common chart. -/
theorem SignedCharts.squaredCubeFrame_ratio
    {f} (hf : (M.squaredCubeLine (proj₃ M 0) (proj₃ M 1) (proj₃ M 2)).IsFrame f)
    (i : M.chart) (hi : LandsIn (C.point 0) (M.line.opens i)) (w : Fin 3 → V₁)
    (hw : LandsIn (C.lift₃ w).left ((tripleLine M).opens (diagonalCubeIndex i))) :
    f (diagonalCubeIndex i) _ (C.lift₃ w).left / f (diagonalCubeIndex i) _ (C.lift₃ 0).left =
      ((C.basis (w 0 + w 1 + w 2) i * C.basis (w 0) i * C.basis (w 1) i * C.basis (w 2) i) /
       (C.basis (w 0 + w 1) i * C.basis (w 0 + w 2) i * C.basis (w 1 + w 2) i * C.basis 0 i)) ^ 2 := by
  let j := diagonalCubeIndex i
  have hz := C.lands_diagonal_zero i hi
  have h := C.squaredValue_const hf.1 w
  rw [C.squaredBasis.value_eq hf.1 w j hw, C.squaredBasis.value_eq hf.1 0 j hz,
    C.basis_diagonal, C.basis_diagonal] at h
  have hn := C.squaredBasis.nonzero w j hw
  rw [C.basis_diagonal] at hn
  have hb : cubeScalar (C.basis · i) 0 0 0 = 1 := by simp [cubeScalar, C.nonzero 0 i hi]
  simp only [Pi.zero_apply, hb, one_mul] at h
  apply (div_eq_iff (hf.2 j _ _ hz).ne_zero).mpr
  rw [← h]
  change _ = _ * (cubeScalar (C.basis · i) (w 0) (w 1) (w 2) * _)
  conv_rhs => arg 1; change (_ / _) ^ 2; rw [← inv_div, inv_pow]
  exact (inv_mul_cancel_left₀ hn _).symm

/-- Any zero point on `M.group^(⊗3)` lands in the diagonal chart of `tripleLine M` whenever the
corresponding zero point on `M.group` lands in `M.line.opens i`. -/
theorem landsIn_tripleLine_diagonal_of_zero
    {S₀ : Over (Spec (CommRingCat.of (𝓞 K)))} (z₀ : S₀ ⟶ M.group ⊗ (M.group ⊗ M.group))
    (hproj : ∀ a : Fin 3, z₀ ≫ proj₃ M a = 0) (i : M.chart)
    (hi : LandsIn (0 : S₀ ⟶ M.group).left (M.line.opens i)) :
    LandsIn z₀.left ((tripleLine M).opens (diagonalCubeIndex i)) := by
  simp only [tripleLine, squaredCubeLine, cubeDenominator, cubeNumerator, diagonalCubeIndex,
    New.LineBundle.mul_opens, New.LineBundle.inv_opens, New.LineBundle.pow, New.LineBundle.pi_opens,
    New.LineBundle.pull_opens, landsIn_inf, landsIn_iInf, landsIn_preimage, ← Over.comp_left,
    comp_add, comp_zero, hproj, add_zero, and_self]
  intro _
  exact hi

/-! ### Symmetry and diagonal Rosati line bundles on `M.group` -/

/-- The symmetry comparison bundle `[-1]^* L ⊗ L⁻¹` on `M.group`. -/
def symmetryLine {B : Scheme.{0}} (M : CubicalFibreModel B) :=
  (M.line.pull (-𝟙 M.group).left).mul M.line.inv

/-- `ParallelogramLaw` gives `[-1]^* L ≅ L`, hence a global integral frame of `symmetryLine M`. -/
theorem exists_symmetryFrame {B : Scheme.{0}} (M : CubicalFibreModel B)
    (h : M.line.picClass.ParallelogramLaw) :
    ∃ f, (symmetryLine M).IsFrame f := by
  change (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line
  apply New.LineBundle.picClass_eq_iff.mp
  have h1 := h (0 : M.group ⟶ M.group) (𝟙 M.group)
  simp only [zero_add, zero_sub] at h1
  have heq : M.line.picClass.atPoint (-𝟙 M.group) = M.line.picClass.atPoint (𝟙 M.group) := by
    rw [smul_add] at h1
    linear_combination (norm := module) h1
  simpa only [Pic.atPoint, Over.id_left, Pic.pull_id, ← Pic.pull_picClass] using heq

private theorem realImage_neg (l : Unit → E) : realImage (-l) = -realImage l := by
  ext x; simp [realImage_apply, neg_div]

private theorem ahMultiplier_neg (l : Unit → E) (z : V₁) :
    ahMultiplier (-l) (-z) = ahMultiplier l z := by
  have hrl : realImage (-l) = -realImage l := realImage_neg l
  have hfl : finiteImage (-l) = -finiteImage l := map_neg _ l
  simp only [ahMultiplier, stdLattice.semichar, hrl, hfl, fockForm_apply, dotProduct,
    Pi.star_apply, Pi.neg_apply, star_neg, neg_mul, mul_neg, neg_neg]

/-- Normalized ratio of any global frame of `symmetryLine M` on a single chart `i`. -/
theorem SignedCharts.symmetryFrame_ratio
    {f} (hf : (symmetryLine M).IsFrame f) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) (v : V₁)
    (hv : LandsIn (C.point v) ((symmetryLine M).opens (i, i))) :
    f (i, i) _ (C.point v) / f (i, i) _ (C.point 0) =
      (C.basis v i / C.basis 0 i) / (C.basis (-v) i / C.basis 0 i) := by
  have hneg_pt (w : V₁) : C.point w ≫ (-𝟙 M.group).left = C.point (-w) := by
    have hcomp : C.expMap w ≫ (-𝟙 M.group) = -C.expMap w := by
      apply eq_neg_of_add_eq_zero_left
      calc C.expMap w ≫ (-𝟙 M.group) + C.expMap w
          = C.expMap w ≫ (-𝟙 M.group) + C.expMap w ≫ 𝟙 M.group := by rw [Category.comp_id]
        _ = C.expMap w ≫ (-𝟙 M.group + 𝟙 M.group) := (comp_add _ _ _).symm
        _ = 0 := by rw [neg_add_cancel, comp_zero]
    change (C.expMap w ≫ (-𝟙 M.group)).left = (C.expMap (-w)).left
    rw [hcomp, map_neg]
  let b_sym : AnalyticBasis (symmetryLine M) C.point :=
    (C.lineBasis.pull (-𝟙 M.group).left C.point (fun w ↦ -w) (fun _ ↦ analyticAt_id.neg) hneg_pt).mul
      C.lineBasis.inv
  have hval_const : b_sym.value f v = b_sym.value f 0 := by
    apply constant_on_signed_cover (g := b_sym.value f)
      (fun w ↦ (b_sym.analytic_value hf.1 C.holomorphic w).differentiableAt)
    intro l hl w
    let j : M.chart × M.chart := (chartAt (C.point (-w)), chartAt (C.point w))
    have hlands (u : V₁) (hu1 : C.point (-u) = C.point (-w)) (hu2 : C.point u = C.point w) :
        LandsIn (C.point u) ((symmetryLine M).opens j) := by
      simp only [symmetryLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
        New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hneg_pt, j]
      refine ⟨?_, ?_⟩
      · rw [hu1]; exact lands_chartAt _
      · rw [hu2]; exact lands_chartAt _
    have hrl : -(w + realImage l) = -w + realImage (-l) := by
      rw [neg_add, realImage_neg]
    have hper1 : C.point (-(w + realImage l)) = C.point (-w) := by
      rw [hrl]; simp [SignedCharts.point, C.period (-l) (neg_mem hl)]
    have hper2 : C.point (w + realImage l) = C.point w := by
      simp [SignedCharts.point, C.period l hl]
    rw [b_sym.value_eq hf.1 (w + realImage l) j (hlands _ hper1 hper2),
      b_sym.value_eq hf.1 w j (hlands _ rfl rfl), hper2]
    congr 1
    change C.basis (-(w + realImage l)) (chartAt (C.point (-w))) *
        (C.basis (w + realImage l) (chartAt (C.point w)))⁻¹ =
      C.basis (-w) (chartAt (C.point (-w))) * (C.basis w (chartAt (C.point w)))⁻¹
    rw [hrl, C.automorphy (-l) (neg_mem hl) (-w) _ (lands_chartAt _),
      C.automorphy l hl w _ (lands_chartAt _), ahMultiplier_neg]
    have hah : ahMultiplier l w ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    field_simp [hah, C.nonzero (-w) _ (lands_chartAt _), C.nonzero w _ (lands_chartAt _)]
  have hz : LandsIn (C.point 0) ((symmetryLine M).opens (i, i)) := by
    simp only [symmetryLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
      New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hneg_pt, neg_zero]
    exact ⟨hi, hi⟩
  rw [b_sym.value_eq hf.1 v (i, i) hv, b_sym.value_eq hf.1 0 (i, i) hz] at hval_const
  change (C.basis (-v) i * (C.basis v i)⁻¹) * f (i, i) _ (C.point v) =
    (C.basis (-0) i * (C.basis 0 i)⁻¹) * f (i, i) _ (C.point 0) at hval_const
  have hb0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi
  have hbv : C.basis v i ≠ 0 := C.nonzero v i (landsIn_inf.mp hv).2
  have hbnv : C.basis (-v) i ≠ 0 := by
    have h1 := landsIn_preimage.mp (landsIn_inf.mp hv).1
    rw [hneg_pt v] at h1
    exact C.nonzero (-v) i h1
  have hf0 : f (i, i) _ (C.point 0) ≠ 0 := (hf.2 (i, i) _ _ hz).ne_zero
  simp only [neg_zero, mul_inv_cancel₀ hb0, one_mul] at hval_const
  set b0 := C.basis 0 i
  set bv := C.basis v i
  set bnv := C.basis (-v) i
  set fv := f (i, i) _ (C.point v)
  set f0 := f (i, i) _ (C.point 0)
  field_simp [hb0, hbv, hbnv, hf0] at hval_const ⊢
  linear_combination hval_const

/-- The diagonal Rosati comparison bundle
`((2α)^* L ⊗ (α^* L)⁻¹ ⊗ (α^* L)⁻¹) ⊗ ((1 + ᾱα)^* L ⊗ L⁻¹ ⊗ ((ᾱα)^* L)⁻¹)⁻¹` on `M.group`. -/
def rosatiDiagLine {B : Scheme.{0}} (M : CubicalFibreModel B) [ModuleObj (𝓞 E) M.group]
    (α : 𝓞 E) :=
  let m (a : 𝓞 E) := (a • 𝟙 M.group).left
  ((M.line.pull (m (2 * α))).mul ((M.line.pull (m α)).inv.mul (M.line.pull (m α)).inv)).mul
    ((M.line.pull (m (1 + star α * α))).mul (M.line.inv.mul (M.line.pull (m (star α * α))).inv)).inv

omit [WeilData E] in
/-- Integral Rosati adjunction at `(α • 𝟙, α • 𝟙)` produces a global frame of `rosatiDiagLine M α`. -/
theorem exists_rosatiDiagFrame {B : Scheme.{0}} (M : CubicalFibreModel B)
    [ModuleObj (𝓞 E) M.group] (α : 𝓞 E)
    (hros : M.line.picClass.pairing (α • 𝟙 M.group) (α • 𝟙 M.group) =
      M.line.picClass.pairing (𝟙 M.group) (star α • (α • 𝟙 M.group))) :
    ∃ f, (rosatiDiagLine (E := E) M α).IsFrame f := by
  change ((M.line.pull ((2 * α) • 𝟙 M.group).left).mul
      ((M.line.pull (α • 𝟙 M.group).left).inv.mul (M.line.pull (α • 𝟙 M.group).left).inv)).IsIsomorphic
    ((M.line.pull ((1 + star α * α) • 𝟙 M.group).left).mul
      (M.line.inv.mul (M.line.pull ((star α * α) • 𝟙 M.group).left).inv))
  apply New.LineBundle.picClass_eq_iff.mp
  have h2α : α • 𝟙 M.group + α • 𝟙 M.group = (2 * α) • 𝟙 M.group := by
    rw [two_mul, add_smul]
  have hst : star α • (α • 𝟙 M.group) = (star α * α) • 𝟙 M.group := by
    rw [mul_smul]
  have h1st : 𝟙 M.group + (star α * α) • 𝟙 M.group = (1 + star α * α) • 𝟙 M.group := by
    rw [add_smul, one_smul]
  simp only [Pic.pairing, h2α, hst, h1st] at hros
  have heq : M.line.picClass.atPoint ((2 * α) • 𝟙 M.group) -
      M.line.picClass.atPoint (α • 𝟙 M.group) - M.line.picClass.atPoint (α • 𝟙 M.group) =
      M.line.picClass.atPoint ((1 + star α * α) • 𝟙 M.group) -
      M.line.picClass.atPoint (𝟙 M.group) - M.line.picClass.atPoint ((star α * α) • 𝟙 M.group) := by
    linear_combination (norm := module) hros
  have hinv_cls {J : Type} (N : New.LineBundle M.group.left J) : N.inv.picClass = -N.picClass :=
    eq_neg_of_add_eq_zero_right N.picClass_mul_inv
  simp only [New.LineBundle.picClass_mul, hinv_cls, ← Pic.pull_picClass]
  simp only [Pic.atPoint, Over.id_left, Pic.pull_id] at heq
  linear_combination (norm := abel) heq

private theorem ahMultiplier_rosati_ratio (α : E) (l : Unit → E) (z : V₁) :
    ahMultiplier ((2 * α) • l) (cmDiag (2 * α) z) /
        (ahMultiplier (α • l) (cmDiag α z) * ahMultiplier (α • l) (cmDiag α z)) =
      ahMultiplier ((1 + star α * α) • l) (cmDiag (1 + star α * α) z) /
        (ahMultiplier l z * ahMultiplier ((star α * α) • l) (cmDiag (star α * α) z)) := by
  have hsem (a : E) :
      stdLattice.semichar (finiteImage (a • l)) =
        stdLattice.selfDualAddChar E (algebraMap E (𝔸f E) (star a * a) *
          (stdLattice.traceOneAdele * stdLattice.half * star (finiteImage l) ⬝ᵥ finiteImage l)) := by
    have hf : finiteImage (a • l) = (algebraMap E (𝔸f E) a) • finiteImage l := by
      rw [map_smul, ← algebraMap_smul (𝔸f E)]
    rw [stdLattice.semichar, hf, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [star_algebraMap_finAdele, map_mul]; ring
  have hsem_eq :
      (stdLattice.semichar (finiteImage ((2 * α) • l)))⁻¹ /
        ((stdLattice.semichar (finiteImage (α • l)))⁻¹ * (stdLattice.semichar (finiteImage (α • l)))⁻¹) =
      (stdLattice.semichar (finiteImage ((1 + star α * α) • l)))⁻¹ /
        ((stdLattice.semichar (finiteImage l))⁻¹ * (stdLattice.semichar (finiteImage ((star α * α) • l)))⁻¹) := by
    have h1 : stdLattice.semichar (finiteImage l) =
        stdLattice.semichar (finiteImage ((1 : E) • l)) := by rw [one_smul]
    rw [h1]
    simp only [hsem, div_eq_mul_inv, ← AddChar.map_add_eq_mul, ← AddChar.map_neg_eq_inv]
    congr 1
    set X : 𝔸f E := stdLattice.traceOneAdele * stdLattice.half * star (finiteImage l) ⬝ᵥ finiteImage l
    have hst : star (star α * α) = star α * α := by rw [star_mul, star_star, mul_comm]
    have h2 : star (2 * α) * (2 * α) = 4 * (star α * α) := by rw [star_mul, star_ofNat]; ring
    have h1s : star (1 + star α * α) * (1 + star α * α) =
        1 + 2 * (star α * α) + (star α * α) * (star α * α) := by
      rw [star_add, star_one, hst]; ring
    rw [h2, h1s, star_one, one_mul, hst]
    simp only [map_add, map_one, map_mul, map_ofNat]
    ring
  have hfock (a : E) (u w : V₁) :
      fockForm (InfinitePlace E × Unit) (cmDiag a u) (cmDiag a w) =
        ∑ x : InfinitePlace E × Unit, Φ x.1 (star a * a) * (star (u x) * w x) := by
    simp only [fockForm_apply, dotProduct, Pi.star_apply, cmDiag_apply, star_mul',
      map_mul, map_star_complex]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
  have hfock_eq (u w : V₁) :
      fockForm (InfinitePlace E × Unit) (cmDiag (2 * α) u) (cmDiag (2 * α) w) -
        (fockForm (InfinitePlace E × Unit) (cmDiag α u) (cmDiag α w) +
         fockForm (InfinitePlace E × Unit) (cmDiag α u) (cmDiag α w)) =
      fockForm (InfinitePlace E × Unit) (cmDiag (1 + star α * α) u) (cmDiag (1 + star α * α) w) -
        (fockForm (InfinitePlace E × Unit) u w +
         fockForm (InfinitePlace E × Unit) (cmDiag (star α * α) u) (cmDiag (star α * α) w)) := by
    have hcm1 (v : V₁) : cmDiag (1 : E) v = v := by ext x; simp [cmDiag_apply]
    have h1 : fockForm (InfinitePlace E × Unit) u w =
        fockForm (InfinitePlace E × Unit) (cmDiag (1 : E) u) (cmDiag (1 : E) w) := by
      rw [hcm1, hcm1]
    rw [h1]
    simp only [hfock, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hst : star (star α * α) = star α * α := by rw [star_mul, star_star, mul_comm]
    have hL : star (2 * α) * (2 * α) = 4 * (star α * α) := by rw [star_mul, star_ofNat]; ring
    have hR : star (1 + star α * α) * (1 + star α * α) =
        1 + 2 * (star α * α) + (star α * α) * (star α * α) := by
      rw [star_add, star_one, hst]; ring
    rw [hL, hR, star_one, one_mul, hst]
    simp only [map_add, map_one, map_mul, map_ofNat]
    ring
  simp only [ahMultiplier, ← cmDiag_realImage]
  set s2 := (stdLattice.semichar (finiteImage ((2 * α) • l)))⁻¹
  set sa := (stdLattice.semichar (finiteImage (α • l)))⁻¹
  set s1s := (stdLattice.semichar (finiteImage ((1 + star α * α) • l)))⁻¹
  set s1 := (stdLattice.semichar (finiteImage l))⁻¹
  set ss := (stdLattice.semichar (finiteImage ((star α * α) • l)))⁻¹
  set E2 := Complex.exp (fockForm (InfinitePlace E × Unit) (cmDiag (2 * α) (realImage l)) (cmDiag (2 * α) z) +
      fockForm (InfinitePlace E × Unit) (cmDiag (2 * α) (realImage l)) (cmDiag (2 * α) (realImage l)) / 2)
  set Ea := Complex.exp (fockForm (InfinitePlace E × Unit) (cmDiag α (realImage l)) (cmDiag α z) +
      fockForm (InfinitePlace E × Unit) (cmDiag α (realImage l)) (cmDiag α (realImage l)) / 2)
  set E1s := Complex.exp (fockForm (InfinitePlace E × Unit) (cmDiag (1 + star α * α) (realImage l)) (cmDiag (1 + star α * α) z) +
      fockForm (InfinitePlace E × Unit) (cmDiag (1 + star α * α) (realImage l)) (cmDiag (1 + star α * α) (realImage l)) / 2)
  set E1 := Complex.exp (fockForm (InfinitePlace E × Unit) (realImage l) z +
      fockForm (InfinitePlace E × Unit) (realImage l) (realImage l) / 2)
  set Es := Complex.exp (fockForm (InfinitePlace E × Unit) (cmDiag (star α * α) (realImage l)) (cmDiag (star α * α) z) +
      fockForm (InfinitePlace E × Unit) (cmDiag (star α * α) (realImage l)) (cmDiag (star α * α) (realImage l)) / 2)
  have hexp : E2 / (Ea * Ea) = E1s / (E1 * Es) := by
    dsimp only [E2, Ea, E1s, E1, Es]
    rw [← Complex.exp_add, ← Complex.exp_sub, ← Complex.exp_add, ← Complex.exp_sub]
    apply congrArg Complex.exp
    have h1 := hfock_eq (realImage l) z
    have h2 := hfock_eq (realImage l) (realImage l)
    have hlin (a2 aa a1s a1 as b2 ba b1s b1 bs : ℂ)
        (h1 : a2 - (aa + aa) = a1s - (a1 + as)) (h2 : b2 - (ba + ba) = b1s - (b1 + bs)) :
        a2 + b2 / 2 - (aa + ba / 2 + (aa + ba / 2)) =
          a1s + b1s / 2 - (a1 + b1 / 2 + (as + bs / 2)) := by
      linear_combination h1 + (1 / 2 : ℂ) * h2
    exact hlin _ _ _ _ _ _ _ _ _ _ h1 h2
  have hfactor (a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℂ)
      (ha : a1 / (a2 * a2) = a3 / (a4 * a5)) (hb : b1 / (b2 * b2) = b3 / (b4 * b5)) :
      (a1 * b1) / ((a2 * b2) * (a2 * b2)) = (a3 * b3) / ((a4 * b4) * (a5 * b5)) := by
    calc (a1 * b1) / ((a2 * b2) * (a2 * b2))
        = (a1 / (a2 * a2)) * (b1 / (b2 * b2)) := by ring
      _ = (a3 / (a4 * a5)) * (b3 / (b4 * b5)) := by rw [ha, hb]
      _ = (a3 * b3) / ((a4 * b4) * (a5 * b5)) := by ring
  exact hfactor s2 sa s1s s1 ss E2 Ea E1s E1 Es hsem_eq hexp

private theorem rosati_div_eq_one {a2 aa a1s a1 as : ℂ}
    (haa : aa ≠ 0) (ha1s : a1s ≠ 0) (ha1 : a1 ≠ 0) (has : as ≠ 0)
    (hrat : a2 / (aa * aa) = a1s / (a1 * as)) :
    (a2 * (aa⁻¹ * aa⁻¹)) * (a1s * (a1⁻¹ * as⁻¹))⁻¹ = 1 := by
  field_simp [haa, ha1s, ha1, has] at hrat ⊢
  linear_combination hrat

private theorem rosati_mul_split (x2 xa x1s x1 xs y2 ya y1s y1 ys : ℂ)
    (hx : (x2 * (xa⁻¹ * xa⁻¹)) * (x1s * (x1⁻¹ * xs⁻¹))⁻¹ = 1) :
    (x2 * y2 * ((xa * ya)⁻¹ * (xa * ya)⁻¹)) * (x1s * y1s * ((x1 * y1)⁻¹ * (xs * ys)⁻¹))⁻¹ =
      (y2 * (ya⁻¹ * ya⁻¹)) * (y1s * (y1⁻¹ * ys⁻¹))⁻¹ := by
  calc (x2 * y2 * ((xa * ya)⁻¹ * (xa * ya)⁻¹)) * (x1s * y1s * ((x1 * y1)⁻¹ * (xs * ys)⁻¹))⁻¹
      = ((x2 * (xa⁻¹ * xa⁻¹)) * (x1s * (x1⁻¹ * xs⁻¹))⁻¹) *
        ((y2 * (ya⁻¹ * ya⁻¹)) * (y1s * (y1⁻¹ * ys⁻¹))⁻¹) := by
        simp only [mul_inv_rev, inv_inv]; ring
    _ = (y2 * (ya⁻¹ * ya⁻¹)) * (y1s * (y1⁻¹ * ys⁻¹))⁻¹ := by rw [hx, one_mul]

private theorem rosati_zero_one {b0 : ℂ} (hb0 : b0 ≠ 0) :
    (b0 * (b0⁻¹ * b0⁻¹)) * (b0 * (b0⁻¹ * b0⁻¹))⁻¹ = 1 := by
  field_simp [hb0]

private theorem rosati_final_ratio {b0 b2 ba b1s bv bs fv f0 : ℂ}
    (hb0 : b0 ≠ 0) (h1 : b2 ≠ 0) (h2 : ba ≠ 0) (h3 : b1s ≠ 0) (h4 : bv ≠ 0) (h5 : bs ≠ 0)
    (hf0 : f0 ≠ 0) (heq : (b2 * (ba⁻¹ * ba⁻¹)) * (b1s * (bv⁻¹ * bs⁻¹))⁻¹ * fv = f0) :
    fv / f0 = ((b1s / b0) / ((bv / b0) * (bs / b0))) / ((b2 / b0) / ((ba / b0) * (ba / b0))) := by
  field_simp [hb0, h1, h2, h3, h4, h5, hf0] at heq ⊢
  linear_combination heq

private theorem landsIn_rosatiDiagLine_iff [ModuleObj (𝓞 E) M.group]
    (hcm : ∀ (a : 𝓞 E) z, C.expMap (cmDiag (a : E) z) = a • C.expMap z)
    (α : 𝓞 E) (w : V₁) (j2 ja1 ja2 j1s j1 js : M.chart) :
    LandsIn (C.point w) ((rosatiDiagLine (E := E) M α).opens ((j2, (ja1, ja2)), (j1s, (j1, js)))) ↔
      (LandsIn (C.point (cmDiag ((2 * α : 𝓞 E) : E) w)) (M.line.opens j2) ∧
       LandsIn (C.point (cmDiag (α : E) w)) (M.line.opens ja1) ∧
       LandsIn (C.point (cmDiag (α : E) w)) (M.line.opens ja2)) ∧
      (LandsIn (C.point (cmDiag ((1 + star α * α : 𝓞 E) : E) w)) (M.line.opens j1s) ∧
       LandsIn (C.point w) (M.line.opens j1) ∧
       LandsIn (C.point (cmDiag ((star α * α : 𝓞 E) : E) w)) (M.line.opens js)) := by
  have hpt (a : 𝓞 E) : C.point w ≫ (a • 𝟙 M.group).left = C.point (cmDiag (a : E) w) := by
    change (C.expMap w ≫ (a • 𝟙 M.group)).left = (C.expMap (cmDiag (a : E) w)).left
    rw [ModuleObj.comp_smul, Category.comp_id, hcm]
  simp only [rosatiDiagLine, New.LineBundle.mul_opens, New.LineBundle.inv_opens,
    New.LineBundle.pull_opens, landsIn_inf, landsIn_preimage, hpt]

/-- Normalized ratio of any global frame of `rosatiDiagLine M α` on a single chart `i`. -/
theorem SignedCharts.rosatiDiagFrame_ratio [ModuleObj (𝓞 E) M.group]
    (hcm : ∀ (a : 𝓞 E) z, C.expMap (cmDiag (a : E) z) = a • C.expMap z) (α : 𝓞 E)
    {f} (hf : (rosatiDiagLine (E := E) M α).IsFrame f) (i : M.chart)
    (hi : LandsIn (C.point 0) (M.line.opens i)) (v : V₁)
    (hv : LandsIn (C.point v) ((rosatiDiagLine (E := E) M α).opens ((i, (i, i)), (i, (i, i))))) :
    f ((i, (i, i)), (i, (i, i))) _ (C.point v) / f ((i, (i, i)), (i, (i, i))) _ (C.point 0) =
      ((C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) v) i / C.basis 0 i) /
        ((C.basis v i / C.basis 0 i) * (C.basis (cmDiag ((star α * α : 𝓞 E) : E) v) i / C.basis 0 i))) /
      ((C.basis (cmDiag ((2 * α : 𝓞 E) : E) v) i / C.basis 0 i) /
        ((C.basis (cmDiag (α : E) v) i / C.basis 0 i) *
         (C.basis (cmDiag (α : E) v) i / C.basis 0 i))) := by
  have hpt (a : 𝓞 E) (w : V₁) : C.point w ≫ (a • 𝟙 M.group).left = C.point (cmDiag (a : E) w) := by
    change (C.expMap w ≫ (a • 𝟙 M.group)).left = (C.expMap (cmDiag (a : E) w)).left
    rw [ModuleObj.comp_smul, Category.comp_id, hcm]
  let mkB (a : 𝓞 E) : AnalyticBasis (M.line.pull (a • 𝟙 M.group).left) C.point :=
    C.lineBasis.pull (a • 𝟙 M.group).left C.point (cmDiag (a : E))
      (fun w ↦ (cmDiag (a : E)).analyticAt w) (hpt a)
  let b_ros : AnalyticBasis (rosatiDiagLine (E := E) M α) C.point :=
    ((mkB (2 * α)).mul ((mkB α).inv.mul (mkB α).inv)).mul
      ((mkB (1 + star α * α)).mul (C.lineBasis.inv.mul (mkB (star α * α)).inv)).inv
  have hsmul_mem (a : 𝓞 E) {l : Unit → E} (hl : l ∈ idealLattice E Unit) :
      (a : E) • l ∈ idealLattice E Unit := by
    rw [mem_idealLattice] at hl ⊢
    intro u
    have hf : finiteImage ((a : E) • l) = (algebraMap E (𝔸f E) (a : E)) • finiteImage l := by
      rw [map_smul, ← algebraMap_smul (𝔸f E)]
    rw [hf, Pi.smul_apply, smul_eq_mul]
    exact mul_mem (algebraMap_mem_Ô.mpr a.2) (hl u)
  have hval_const : b_ros.value f v = b_ros.value f 0 := by
    apply constant_on_signed_cover (g := b_ros.value f)
      (fun w ↦ (b_ros.analytic_value hf.1 C.holomorphic w).differentiableAt)
    intro l hl w
    let j :=
      ((chartAt (C.point (cmDiag ((2 * α : 𝓞 E) : E) w)),
        (chartAt (C.point (cmDiag (α : E) w)), chartAt (C.point (cmDiag (α : E) w)))),
       (chartAt (C.point (cmDiag ((1 + star α * α : 𝓞 E) : E) w)),
        (chartAt (C.point w), chartAt (C.point (cmDiag ((star α * α : 𝓞 E) : E) w)))))
    have hper_a (a : 𝓞 E) :
        C.point (cmDiag (a : E) (w + realImage l)) = C.point (cmDiag (a : E) w) := by
      rw [map_add, cmDiag_realImage]
      have hp := C.period ((a : E) • l) (hsmul_mem a hl)
      simp only [SignedCharts.point, map_add, hp, add_zero]
    have hper1 : C.point (w + realImage l) = C.point w := by simp [SignedCharts.point, C.period l hl]
    have hlands_w : LandsIn (C.point w) ((rosatiDiagLine (E := E) M α).opens j) :=
      (landsIn_rosatiDiagLine_iff C hcm α w _ _ _ _ _ _).mpr
        ⟨⟨lands_chartAt _, lands_chartAt _, lands_chartAt _⟩,
         ⟨lands_chartAt _, lands_chartAt _, lands_chartAt _⟩⟩
    have hlands_wl : LandsIn (C.point (w + realImage l)) ((rosatiDiagLine (E := E) M α).opens j) :=
      (landsIn_rosatiDiagLine_iff C hcm α (w + realImage l) _ _ _ _ _ _).mpr
        ⟨⟨by rw [hper_a]; exact lands_chartAt _, by rw [hper_a]; exact lands_chartAt _,
          by rw [hper_a]; exact lands_chartAt _⟩,
         ⟨by rw [hper_a]; exact lands_chartAt _, by rw [hper1]; exact lands_chartAt _,
          by rw [hper_a]; exact lands_chartAt _⟩⟩
    rw [b_ros.value_eq hf.1 (w + realImage l) j hlands_wl,
      b_ros.value_eq hf.1 w j hlands_w, hper1]
    congr 1
    have hauto (a : 𝓞 E) :
        C.basis (cmDiag (a : E) (w + realImage l)) (chartAt (C.point (cmDiag (a : E) w))) =
          ahMultiplier ((a : E) • l) (cmDiag (a : E) w) *
            C.basis (cmDiag (a : E) w) (chartAt (C.point (cmDiag (a : E) w))) := by
      rw [map_add, cmDiag_realImage]
      exact C.automorphy ((a : E) • l) (hsmul_mem a hl) (cmDiag (a : E) w) _ (lands_chartAt _)
    change (C.basis (cmDiag ((2 * α : 𝓞 E) : E) (w + realImage l)) _ *
        ((C.basis (cmDiag (α : E) (w + realImage l)) _)⁻¹ *
         (C.basis (cmDiag (α : E) (w + realImage l)) _)⁻¹)) *
      (C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) (w + realImage l)) _ *
        ((C.basis (w + realImage l) _)⁻¹ *
         (C.basis (cmDiag ((star α * α : 𝓞 E) : E) (w + realImage l)) _)⁻¹))⁻¹ =
      (C.basis (cmDiag ((2 * α : 𝓞 E) : E) w) _ *
        ((C.basis (cmDiag (α : E) w) _)⁻¹ * (C.basis (cmDiag (α : E) w) _)⁻¹)) *
      (C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) w) _ *
        ((C.basis w _)⁻¹ * (C.basis (cmDiag ((star α * α : 𝓞 E) : E) w) _)⁻¹))⁻¹
    rw [hauto (2 * α), hauto α, hauto (1 + star α * α), hauto (star α * α),
      C.automorphy l hl w _ (lands_chartAt _)]
    have hcoe2 : ((2 * α : 𝓞 E) : E) = 2 * (α : E) := by push_cast; rfl
    have hcoes : ((star α * α : 𝓞 E) : E) = star (α : E) * (α : E) := by push_cast; rfl
    have hcoe1s : ((1 + star α * α : 𝓞 E) : E) = 1 + star (α : E) * (α : E) := by push_cast; rfl
    rw [hcoe2, hcoes, hcoe1s]
    have hah (γ : Unit → E) (u : V₁) : ahMultiplier γ u ≠ 0 :=
      mul_ne_zero (inv_ne_zero (semichar_ne_zero _)) (Complex.exp_ne_zero _)
    exact rosati_mul_split _ _ _ _ _ _ _ _ _ _
      (rosati_div_eq_one (hah _ _) (hah _ _) (hah _ _) (hah _ _)
        (ahMultiplier_rosati_ratio (α : E) l w))
  let j₀ := ((i, (i, i)), (i, (i, i)))
  have hz : LandsIn (C.point 0) ((rosatiDiagLine (E := E) M α).opens j₀) := by
    rw [landsIn_rosatiDiagLine_iff C hcm α 0]
    simp only [map_zero, hi, and_self]
  rw [b_ros.value_eq hf.1 v j₀ hv, b_ros.value_eq hf.1 0 j₀ hz] at hval_const
  change ((C.basis (cmDiag ((2 * α : 𝓞 E) : E) v) i *
      ((C.basis (cmDiag (α : E) v) i)⁻¹ * (C.basis (cmDiag (α : E) v) i)⁻¹)) *
    (C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) v) i *
      ((C.basis v i)⁻¹ * (C.basis (cmDiag ((star α * α : 𝓞 E) : E) v) i)⁻¹))⁻¹) *
      f j₀ _ (C.point v) =
    ((C.basis (cmDiag ((2 * α : 𝓞 E) : E) 0) i *
      ((C.basis (cmDiag (α : E) 0) i)⁻¹ * (C.basis (cmDiag (α : E) 0) i)⁻¹)) *
    (C.basis (cmDiag ((1 + star α * α : 𝓞 E) : E) 0) i *
      ((C.basis 0 i)⁻¹ * (C.basis (cmDiag ((star α * α : 𝓞 E) : E) 0) i)⁻¹))⁻¹) *
      f j₀ _ (C.point 0) at hval_const
  simp only [map_zero] at hval_const
  have hb0 : C.basis 0 i ≠ 0 := C.nonzero 0 i hi
  have hv_all := (landsIn_rosatiDiagLine_iff C hcm α v i i i i i i).mp hv
  rw [rosati_zero_one hb0, one_mul] at hval_const
  exact rosati_final_ratio hb0 (C.nonzero _ i hv_all.1.1) (C.nonzero _ i hv_all.1.2.1)
    (C.nonzero _ i hv_all.2.1) (C.nonzero _ i hv_all.2.2.1) (C.nonzero _ i hv_all.2.2.2)
    (hf.2 j₀ _ _ hz).ne_zero hval_const

end ERH.VacuumDescent.CubicalFibreModel
